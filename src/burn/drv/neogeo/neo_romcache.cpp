// Sprite and sample ROM cache: keeps the decoded C and V ROMs of big Neo Geo
// games in a file, mapped into memory, instead of in allocated memory.
//
// The sprite (C) and sample (V) ROMs are most of a Neo Geo game: King of
// Fighters '98 needs 80 MB of them, more than a handheld with 128 MB of RAM
// has free. A shared file mapping holds the same bytes, but the kernel can
// drop its pages when memory runs short and read them back from the file the
// next time they are used, so the game no longer has to fit in RAM.
//
// First launch (NEO_CACHE_BUILD): the file is created at its full size and
// mapped writable, and the normal loading code (ROM loading, decryption,
// sprite decoding, the drivers' own fix-ups) runs unchanged on the mapping.
// After BurnDrvInit() returns, NeoCacheFinish() writes the mapping back and
// marks the file complete.
//
// Later launches (NEO_CACHE_HIT): the complete file is mapped read-only, and
// the work that produced its contents is skipped. NeoLoadSprites(),
// NeoDecodeSprites(), NeoLoadADPCM() and every driver fix-up that writes to
// the sprite or sample ROMs check NeoCacheHit(). Two things the loader
// derives from the sprite data are recorded in the file during the build and
// played back: the text data NeoCMCExtractSData() takes from the end of the
// sprite ROMs, and the tile transparency table NeoInitSprites() makes. Text,
// 68K and Z80 ROMs are loaded and fixed up as before on every launch. A
// write to the cached data that this code does not know about faults on the
// read-only mapping instead of silently giving wrong data.
//
// Only the first cartridge slot is cached; multi-slot MVS setups keep the
// rest in memory.

#include "neogeo.h"

char   szNeoCacheDir[1024]  = "";	// set by the frontend; empty: no cache
INT32  nNeoCacheSetting     = 1;	// 0: off, 1: big games only, 2: every game
UINT32 nNeoCacheExtraKey    = 0;	// set by the frontend from the ROM files
INT32  nNeoCacheMode        = NEO_CACHE_OFF;

#if defined(__unix__) || defined(__APPLE__)

#include <errno.h>
#include <stdlib.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#define NEO_CACHE_MAGIC		"FBA2012 NEOCACHE"
#define NEO_CACHE_VERSION	1
#define NEO_CACHE_ALIGN		0x10000		// any page size up to 64 KB
#define NEO_CACHE_TEXTS		4
// "big games": sprite and sample ROMs of at least this many bytes. Below
// that a game fits in memory with room to spare on a 128 MB device (Metal
// Slug X, 58 MB, leaves 23 MB free inside RetroArch); from 60 MB up (Real
// Bout Fatal Fury 2, Last Blade 2, Metal Slug 4, then King of Fighters '98
// and the other 80 MB games) it is tight or does not fit.
#define NEO_CACHE_AUTO_MIN	(60 << 20)

enum { NC_SPRITE = 0, NC_ADPCMA, NC_ADPCMB, NC_ATTRIB, NC_TEXT, NC_REGIONS };

struct NeoCacheHeader {
	char   magic[16];
	UINT32 version;
	UINT32 complete;				// 1 once the data is on the card
	UINT32 key;
	UINT32 nTexts;					// text extractions recorded
	UINT32 offset[NC_REGIONS];
	UINT32 size[NC_REGIONS];
	UINT32 textSize[NEO_CACHE_TEXTS];
	char   name[32];
};

static NeoCacheHeader hdr;
static char   szPath[1100];
static INT32  fd = -1;
static UINT8* pBase = NULL;
static size_t nTotal = 0;
static UINT32 nTextUsed = 0;		// build: bytes of text recorded
static UINT32 nTextNext = 0;		// hit: next text record to play back
static bool   bBuildFailed = false;

static UINT32 Fnv1a(UINT32 h, const void* p, size_t n)
{
	const UINT8* b = (const UINT8*)p;
	while (n--) {
		h ^= *b++;
		h *= 0x01000193;
	}
	return h;
}

// Everything the cached bytes depend on: the driver, its ROM list, the region
// sizes, the format, and (from the frontend) the size and time of the files.
static UINT32 CacheKey()
{
	UINT32 h = 0x811c9dc5;
	UINT32 v = NEO_CACHE_VERSION;
	const char* name = BurnDrvGetTextA(DRV_NAME);
	struct BurnRomInfo ri;

	h = Fnv1a(h, &v, sizeof(v));
	h = Fnv1a(h, name, strlen(name));
	for (INT32 i = 0; BurnDrvGetRomInfo(&ri, i) == 0; i++) {
		h = Fnv1a(h, &ri.nLen, sizeof(ri.nLen));
		h = Fnv1a(h, &ri.nCrc, sizeof(ri.nCrc));
		h = Fnv1a(h, &ri.nType, sizeof(ri.nType));
	}
	h = Fnv1a(h, hdr.size, sizeof(hdr.size));
	h = Fnv1a(h, &nNeoCacheExtraKey, sizeof(nNeoCacheExtraKey));
	return h;
}

static void CacheClose()
{
	if (pBase)
		munmap(pBase, nTotal);
	if (fd >= 0)
		close(fd);
	pBase = NULL;
	fd = -1;
	nTotal = 0;
}

static bool CacheOpenHit()
{
	NeoCacheHeader h;
	struct stat st;

	fd = open(szPath, O_RDONLY);
	if (fd < 0)
		return false;
	if (pread(fd, &h, sizeof(h), 0) != (ssize_t)sizeof(h) ||
		memcmp(h.magic, hdr.magic, sizeof(h.magic)) || h.version != hdr.version ||
		h.complete != 1 || h.key != hdr.key || h.nTexts > NEO_CACHE_TEXTS ||
		memcmp(h.offset, hdr.offset, sizeof(h.offset)) ||
		memcmp(h.size, hdr.size, sizeof(h.size)) ||
		fstat(fd, &st) || (size_t)st.st_size < nTotal) {
		CacheClose();
		return false;
	}
	pBase = (UINT8*)mmap(NULL, nTotal, PROT_READ, MAP_SHARED, fd, 0);
	if (pBase == MAP_FAILED) {
		pBase = NULL;
		CacheClose();
		return false;
	}
	hdr = h;
	nTextNext = 0;
	return true;
}

static bool CacheOpenBuild()
{
	static UINT8 zero[1 << 20];

	mkdir(szNeoCacheDir, 0755);
	fd = open(szPath, O_RDWR | O_CREAT | O_TRUNC, 0644);
	if (fd < 0) {
		fprintf(stderr, "[FBA cache] cannot create %s: %s\n", szPath, strerror(errno));
		return false;
	}
	// Write the whole file out first: filesystems without sparse files
	// (exFAT, FAT) would otherwise fill the gaps in on the first write into
	// the middle of the mapping, and a full card shows up here, before any
	// loading, instead of as a fault in the middle of it.
	hdr.complete = 0;
	for (size_t done = 0; done < nTotal; ) {
		size_t n = nTotal - done < sizeof(zero) ? nTotal - done : sizeof(zero);
		ssize_t w = write(fd, zero, n);

		if (w != (ssize_t)n) {
			fprintf(stderr, "[FBA cache] cannot write %s: %s\n", szPath,
				w < 0 ? strerror(errno) : "card full?");
			CacheClose();
			unlink(szPath);
			return false;
		}
		done += n;
	}
	// the header says "not complete" until NeoCacheFinish()
	if (pwrite(fd, &hdr, sizeof(hdr), 0) != (ssize_t)sizeof(hdr)) {
		CacheClose();
		unlink(szPath);
		return false;
	}
	pBase = (UINT8*)mmap(NULL, nTotal, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
	if (pBase == MAP_FAILED) {
		pBase = NULL;
		CacheClose();
		unlink(szPath);
		return false;
	}
	nTextUsed = 0;
	bBuildFailed = false;
	return true;
}

INT32 NeoCacheBegin(UINT32 nSprite, UINT32 nADPCMA, UINT32 nADPCMB, UINT32 nAttrib, UINT32 nText)
{
	UINT32 next = NEO_CACHE_ALIGN;		// the header's own 64 KB

	if (nNeoActiveSlot != 0)		// other slots: in memory, slot 0 untouched
		return NEO_CACHE_OFF;
	nNeoCacheMode = NEO_CACHE_OFF;
	CacheClose();
	if (!szNeoCacheDir[0] || nNeoCacheSetting == 0)
		return nNeoCacheMode;
	if (nNeoCacheSetting == 1 && (UINT64)nSprite + nADPCMA + nADPCMB < NEO_CACHE_AUTO_MIN)
		return nNeoCacheMode;

	memset(&hdr, 0, sizeof(hdr));
	memcpy(hdr.magic, NEO_CACHE_MAGIC, sizeof(hdr.magic));
	hdr.version = NEO_CACHE_VERSION;
	hdr.size[NC_SPRITE] = nSprite;
	hdr.size[NC_ADPCMA] = nADPCMA;
	hdr.size[NC_ADPCMB] = nADPCMB;
	hdr.size[NC_ATTRIB] = nAttrib;
	hdr.size[NC_TEXT]   = NEO_CACHE_TEXTS * (nText > 0x80000 ? nText : 0x80000);
	for (INT32 i = 0; i < NC_REGIONS; i++) {
		hdr.offset[i] = next;
		next += (hdr.size[i] + NEO_CACHE_ALIGN - 1) & ~(NEO_CACHE_ALIGN - 1);
	}
	nTotal = next;
	strncpy(hdr.name, BurnDrvGetTextA(DRV_NAME), sizeof(hdr.name) - 1);
	hdr.key = CacheKey();
	snprintf(szPath, sizeof(szPath), "%s/%s.cache", szNeoCacheDir, hdr.name);

	if (CacheOpenHit()) {
		nNeoCacheMode = NEO_CACHE_HIT;
		fprintf(stderr, "[FBA cache] using %s (%u MB)\n", szPath, (UINT32)(nTotal >> 20));
	} else {
		nTotal = next;
		if (CacheOpenBuild()) {
			nNeoCacheMode = NEO_CACHE_BUILD;
			fprintf(stderr, "[FBA cache] building %s (%u MB)\n", szPath, (UINT32)(nTotal >> 20));
		}
	}
	return nNeoCacheMode;
}

UINT8* NeoCacheRegion(INT32 nRegion)
{
	if (!pBase || nNeoActiveSlot != 0 || nRegion < 0 || nRegion >= NC_REGIONS || !hdr.size[nRegion])
		return NULL;
	return pBase + hdr.offset[nRegion];
}

UINT8* NeoCacheSpriteROM() { return NeoCacheRegion(NC_SPRITE); }
UINT8* NeoCacheADPCMAROM() { return NeoCacheRegion(NC_ADPCMA); }
UINT8* NeoCacheADPCMBROM() { return NeoCacheRegion(NC_ADPCMB); }

// NeoCMCExtractSData(): true if the text data was played back from the cache
bool NeoCacheTextPlayback(UINT8* pDest, INT32 nSize)
{
	UINT32 offset = 0;

	if (nNeoCacheMode != NEO_CACHE_HIT || nNeoActiveSlot != 0)
		return false;
	if (nTextNext >= hdr.nTexts || hdr.textSize[nTextNext] != (UINT32)nSize) {
		fprintf(stderr, "[FBA cache] %s: text extraction %u was not recorded\n", szPath, nTextNext);
		return false;
	}
	for (UINT32 i = 0; i < nTextNext; i++)
		offset += hdr.textSize[i];
	memcpy(pDest, pBase + hdr.offset[NC_TEXT] + offset, nSize);
	nTextNext++;
	return true;
}

void NeoCacheTextRecord(const UINT8* pData, INT32 nSize)
{
	if (nNeoCacheMode != NEO_CACHE_BUILD || nNeoActiveSlot != 0)
		return;
	if (hdr.nTexts >= NEO_CACHE_TEXTS || nTextUsed + nSize > hdr.size[NC_TEXT]) {
		fprintf(stderr, "[FBA cache] %s: no room to record text data\n", szPath);
		bBuildFailed = true;
		return;
	}
	memcpy(pBase + hdr.offset[NC_TEXT] + nTextUsed, pData, nSize);
	hdr.textSize[hdr.nTexts++] = nSize;
	nTextUsed += nSize;
}

// NeoInitSprites(): true if the tile table was played back from the cache
bool NeoCacheTileAttrib(INT32 nSlot, UINT8* pAttrib, UINT32 nSize, bool bStore)
{
	if (nSlot != 0 || nSize != hdr.size[NC_ATTRIB] || !pBase)
		return false;
	if (bStore && nNeoCacheMode == NEO_CACHE_BUILD)
		memcpy(pBase + hdr.offset[NC_ATTRIB], pAttrib, nSize);
	if (!bStore && nNeoCacheMode == NEO_CACHE_HIT) {
		memcpy(pAttrib, pBase + hdr.offset[NC_ATTRIB], nSize);
		return true;
	}
	return false;
}

// ---- scattered sprite ROM writes while a cache is built
//
// NeoCMCDecrypt() writes every 4 MB block it decrypts word by word all over
// the sprite ROM (up to 64 MB). Memory cannot hold all of that while a cache
// is built, so the kernel writes pages of the mapping back to the card while
// later words still land in them, and each such write then waits for the card
// again: a King of Fighters build would take hours. While a cache is built the
// words therefore go to a temporary file first, sorted by the 256 KB of
// sprite ROM they belong to, and NeoCacheScatterEnd() then fills the sprite
// ROM 256 KB at a time, in order, in the order the words were written.

#define SC_SHIFT	16			// a region: 64K words, 256 KB
#define SC_BUF		4096		// words kept in memory per region

struct ScChunk { UINT32 region, count; off_t pos; };

static UINT32*  scBase = NULL;	// the sprite ROM being filled
static UINT32   scWords, scRegions;
static UINT32*  scData = NULL;	// scRegions * SC_BUF words
static UINT16*  scOff = NULL;	// and their offsets in the region
static UINT32*  scCount = NULL;
static ScChunk* scChunk = NULL;	// what the temporary file holds, in order
static UINT32   scChunks, scChunkCap;
static INT32    scFd = -1;
static off_t    scPos;
static bool     scFailed;

static void ScatterFree()
{
	free(scData); free(scOff); free(scCount); free(scChunk);
	scData = NULL; scOff = NULL; scCount = NULL; scChunk = NULL;
	if (scFd >= 0)
		close(scFd);
	scFd = -1;
	scBase = NULL;
}

static bool WriteAll(INT32 f, const void* p, size_t n, off_t pos)
{
	return pwrite(f, p, n, pos) == (ssize_t)n;
}

static bool ReadAll(INT32 f, void* p, size_t n, off_t pos)
{
	return pread(f, p, n, pos) == (ssize_t)n;
}

static void ScatterFlush(UINT32 r)
{
	UINT32 n = scCount[r];

	if (!n || scFailed)
		return;
	if (scChunks == scChunkCap) {
		ScChunk* c = (ScChunk*)realloc(scChunk, (scChunkCap * 2 + 256) * sizeof(*c));
		if (!c) {
			scFailed = true;
			return;
		}
		scChunk = c;
		scChunkCap = scChunkCap * 2 + 256;
	}
	if (!WriteAll(scFd, scData + (size_t)r * SC_BUF, n * 4, scPos) ||
		!WriteAll(scFd, scOff + (size_t)r * SC_BUF, n * 2, scPos + n * 4)) {
		scFailed = true;
		return;
	}
	scChunk[scChunks].region = r;
	scChunk[scChunks].count = n;
	scChunk[scChunks].pos = scPos;
	scChunks++;
	scPos += n * 6;
	scCount[r] = 0;
}

// NeoLoadSprites(): the CMC decryption of pDest (nSize bytes) is about to run
void NeoCacheScatterBegin(UINT8* pDest, UINT32 nSize)
{
	char tmp[1200];

	ScatterFree();
	if (nNeoCacheMode != NEO_CACHE_BUILD || pDest != NeoCacheSpriteROM())
		return;
	scWords = nSize >> 2;
	scRegions = (scWords + (1 << SC_SHIFT) - 1) >> SC_SHIFT;
	scData = (UINT32*)malloc((size_t)scRegions * SC_BUF * 4);
	scOff = (UINT16*)malloc((size_t)scRegions * SC_BUF * 2);
	scCount = (UINT32*)calloc(scRegions, 4);
	snprintf(tmp, sizeof(tmp), "%s.tmp", szPath);
	scFd = open(tmp, O_RDWR | O_CREAT | O_TRUNC, 0600);
	if (scFd >= 0)
		unlink(tmp);				// goes away with the descriptor
	if (!scData || !scOff || !scCount || scFd < 0) {
		fprintf(stderr, "[FBA cache] no sorting for %s: writing directly\n", szPath);
		ScatterFree();
		return;
	}
	scChunks = scChunkCap = 0;
	scPos = 0;
	scFailed = false;
	scBase = (UINT32*)pDest;
}

// NeoCMCDecrypt(): true if ((UINT32*)pDest)[nWord] = nData goes through here
bool NeoCacheScatterTarget(const UINT8* pDest)
{
	return scBase && (const UINT32*)pDest == scBase && !scFailed;
}

void NeoCacheScatterWord(UINT32 nWord, UINT32 nData)
{
	UINT32 r = nWord >> SC_SHIFT;

	if (nWord >= scWords || scFailed) {	// outside the sorted part
		scBase[nWord] = nData;
		return;
	}
	scData[(size_t)r * SC_BUF + scCount[r]] = nData;
	scOff[(size_t)r * SC_BUF + scCount[r]] = (UINT16)nWord;
	if (++scCount[r] == SC_BUF)
		ScatterFlush(r);
}

// NeoLoadSprites(): every word is decrypted; write them into the sprite ROM
void NeoCacheScatterEnd()
{
	static UINT32 data[SC_BUF];
	static UINT16 off[SC_BUF];
	UINT32* first;
	UINT32* next;

	if (!scBase)
		return;
	for (UINT32 r = 0; r < scRegions; r++)
		ScatterFlush(r);
	// chunks of each region, oldest first
	first = (UINT32*)malloc(scRegions * 4);
	next = (UINT32*)malloc((scChunks + 1) * 4);
	if (!first || !next)
		scFailed = true;
	if (!scFailed) {
		memset(first, 0xff, scRegions * 4);
		for (UINT32 c = scChunks; c-- > 0; ) {
			next[c] = first[scChunk[c].region];
			first[scChunk[c].region] = c;
		}
		for (UINT32 r = 0; r < scRegions && !scFailed; r++) {
			UINT32* dst = scBase + ((size_t)r << SC_SHIFT);

			for (UINT32 c = first[r]; c != 0xffffffff; c = next[c]) {
				UINT32 n = scChunk[c].count;

				if (!ReadAll(scFd, data, n * 4, scChunk[c].pos) ||
					!ReadAll(scFd, off, n * 2, scChunk[c].pos + n * 4)) {
					scFailed = true;
					break;
				}
				for (UINT32 k = 0; k < n; k++)
					dst[off[k]] = data[k];
			}
		}
	}
	if (scFailed) {
		// the sprite ROM is incomplete: never keep this cache
		fprintf(stderr, "[FBA cache] sorting the sprite ROM of %s failed\n", szPath);
		bBuildFailed = true;
	}
	free(first);
	free(next);
	ScatterFree();
}

// Called by the frontend once BurnDrvInit() has succeeded
void NeoCacheFinish()
{
	if (nNeoCacheMode != NEO_CACHE_BUILD)
		return;
	if (bBuildFailed || msync(pBase, nTotal, MS_SYNC)) {
		fprintf(stderr, "[FBA cache] %s not kept\n", szPath);
		mprotect(pBase, nTotal, PROT_READ);
		return;
	}
	hdr.complete = 1;
	if (pwrite(fd, &hdr, sizeof(hdr), 0) != (ssize_t)sizeof(hdr) || fsync(fd))
		fprintf(stderr, "[FBA cache] cannot finish %s: %s\n", szPath, strerror(errno));
	else
		fprintf(stderr, "[FBA cache] wrote %s\n", szPath);
	// from here on the game runs on the same read-only data as a later launch
	mprotect(pBase, nTotal, PROT_READ);
}

// NeoExit(): drop the mapping instead of freeing the ROMs it holds
void NeoCacheExit()
{
	if (!pBase)
		return;
	for (INT32 i = 0; i < MAX_SLOT; i++) {
		if (NeoSpriteROM[i] >= pBase && NeoSpriteROM[i] < pBase + nTotal)
			NeoSpriteROM[i] = NULL;
		if (YM2610ADPCMAROM[i] >= pBase && YM2610ADPCMAROM[i] < pBase + nTotal)
			YM2610ADPCMAROM[i] = NULL;
		if (YM2610ADPCMBROM[i] >= pBase && YM2610ADPCMBROM[i] < pBase + nTotal)
			YM2610ADPCMBROM[i] = NULL;
	}
	CacheClose();
	nNeoCacheMode = NEO_CACHE_OFF;
}

#else

// No mmap(): everything stays in memory
INT32 NeoCacheBegin(UINT32, UINT32, UINT32, UINT32, UINT32) { return nNeoCacheMode = NEO_CACHE_OFF; }
UINT8* NeoCacheSpriteROM() { return NULL; }
UINT8* NeoCacheADPCMAROM() { return NULL; }
UINT8* NeoCacheADPCMBROM() { return NULL; }
bool NeoCacheTextPlayback(UINT8*, INT32) { return false; }
void NeoCacheTextRecord(const UINT8*, INT32) { }
bool NeoCacheTileAttrib(INT32, UINT8*, UINT32, bool) { return false; }
void NeoCacheFinish() { }
void NeoCacheExit() { }
void NeoCacheScatterBegin(UINT8*, UINT32) { }
bool NeoCacheScatterTarget(const UINT8*) { return false; }
void NeoCacheScatterWord(UINT32, UINT32) { }
void NeoCacheScatterEnd() { }

#endif
