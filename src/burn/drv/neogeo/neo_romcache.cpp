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
// mapped writable. For official games the sprite and sample ROMs are then
// streamed into it: each piece is loaded (and decrypted) in memory, decoded,
// added to the tile transparency table and written to the file once, in
// file order, so a slow memory card writes each byte one time and reads
// nothing back (NeoCacheSpriteData(), NeoCacheLoadRom()). Bootlegs and hacks,
// whose drivers rework the sprite ROM after it is loaded, instead run the
// normal loading code (ROM loading, decryption, sprite decoding, the
// drivers' own fix-ups) unchanged on the mapping. After BurnDrvInit()
// returns, NeoCacheFinish() writes the rest out and marks the file complete.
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
#include <sys/statvfs.h>
#include <time.h>
#include <unistd.h>

#ifndef MAP_ANONYMOUS
#define MAP_ANONYMOUS MAP_ANON
#endif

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
static bool   bMapPending = false;	// streamed build: the file is not mapped yet

// build: what is written at the end, after the sprite and sample ROMs
static UINT8* pTileBuf = NULL;		// the tile table
static UINT8* pTextBuf = NULL;		// the text records

// build, streamed (official games): see NeoCacheSpriteData()
static bool   bStream = false;
static bool   bSpritesDone = false;	// sprite ROM decoded and in the tile table
static UINT32 nSpriteData = 0;		// bytes NeoDecodeSprites() would decode
static UINT8* pRawTail = NULL;		// undecoded end of them, for the text
static UINT32 nRawTail = 0;

// ---- build timing: FBA_CACHE_TIMES=1 prints wall and CPU time and the
// card traffic of each step of a build
static double tMark0, tMarkLast, cMarkLast;
static long long ioMark[4];

static double Now(clockid_t c)
{
	struct timespec ts;
	clock_gettime(c, &ts);
	return ts.tv_sec + ts.tv_nsec / 1e9;
}

// read_bytes, write_bytes of this process; pgpgin, pgpgout of the system, in KB
static void IoNow(long long* v)
{
	char line[128];
	FILE* f;

	v[0] = v[1] = v[2] = v[3] = 0;
	if ((f = fopen("/proc/self/io", "r"))) {
		while (fgets(line, sizeof(line), f)) {
			sscanf(line, "read_bytes: %lld", &v[0]);
			sscanf(line, "write_bytes: %lld", &v[1]);
		}
		fclose(f);
	}
	v[0] >>= 10; v[1] >>= 10;
	if ((f = fopen("/proc/vmstat", "r"))) {
		while (fgets(line, sizeof(line), f)) {
			sscanf(line, "pgpgin %lld", &v[2]);
			sscanf(line, "pgpgout %lld", &v[3]);
		}
		fclose(f);
	}
}

// MemAvailable from /proc/meminfo, in bytes; 0 if unknown
static UINT64 MemAvailable()
{
	char line[128];
	unsigned long long kb = 0;
	FILE* f = fopen("/proc/meminfo", "r");

	if (!f)
		return 0;
	while (fgets(line, sizeof(line), f))
		if (sscanf(line, "MemAvailable: %llu kB", &kb) == 1)
			break;
	fclose(f);
	return (UINT64)kb << 10;
}

static void MarkStart()
{
	tMark0 = tMarkLast = Now(CLOCK_MONOTONIC);
	cMarkLast = Now(CLOCK_PROCESS_CPUTIME_ID);
	IoNow(ioMark);
}

void NeoCacheMark(const char* szWhat)
{
	long long v[4];
	double t, c;

	if (nNeoCacheMode != NEO_CACHE_BUILD || !getenv("FBA_CACHE_TIMES"))
		return;
	t = Now(CLOCK_MONOTONIC);
	c = Now(CLOCK_PROCESS_CPUTIME_ID);
	IoNow(v);
	fprintf(stderr, "[FBA cache] %6.2f s  +%6.2f s wall %6.2f s cpu  read %6.1f MB (card %6.1f)  written %6.1f MB (card %6.1f)  free %3u MB  %s\n",
		t - tMark0, t - tMarkLast, c - cMarkLast, (v[0] - ioMark[0]) / 1024.0, (v[2] - ioMark[2]) / 1024.0,
		(v[1] - ioMark[1]) / 1024.0, (v[3] - ioMark[3]) / 1024.0, (UINT32)(MemAvailable() >> 20), szWhat);
	tMarkLast = t;
	cMarkLast = c;
	memcpy(ioMark, v, sizeof(v));
}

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

static void FreeBuildBuffers()
{
	free(pTileBuf); pTileBuf = NULL;
	free(pTextBuf); pTextBuf = NULL;
	free(pRawTail); pRawTail = NULL;
	nRawTail = 0;
	bStream = false;
	bSpritesDone = false;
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
	bMapPending = false;
	FreeBuildBuffers();
}

// Streamed build: map the file over the address range kept for it. On exFAT,
// mapping a file that is open for writing makes the kernel write zeros up to
// the end of the mapping first (it cannot leave the unwritten part as a hole),
// so this waits until the data is in the file.
static void MapNow()
{
	if (!bMapPending)
		return;
	bMapPending = false;
	if (mmap(pBase, nTotal, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED, fd, 0) == MAP_FAILED) {
		// keep this launch going on a private copy; never keep the file
		fprintf(stderr, "[FBA cache] cannot map %s: %s\n", szPath, strerror(errno));
		bBuildFailed = true;
		mmap(pBase, nTotal, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_FIXED, fd, 0);
	}
}

// LoadRoms(): the sprite and sample ROMs are in the file, or something is
// about to use the mapping directly
void NeoCacheMapNow()
{
	MapNow();
}

static INT32 DataSync(INT32 f)
{
#if defined(__APPLE__)
	return fsync(f);
#else
	return fdatasync(f);
#endif
}

// all of [p, p + n) to the file at pos
static bool PutAt(const void* p, size_t n, size_t pos)
{
	const UINT8* b = (const UINT8*)p;

	while (n) {
		ssize_t w = pwrite(fd, b, n, pos);

		if (w < 0 && errno == EINTR)
			continue;
		if (w <= 0)
			return false;
		b += w;
		n -= w;
		pos += w;
	}
	return true;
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

static bool CacheOpenBuild(size_t nScratch)
{
	static UINT8 zero[1 << 20];
	struct statvfs sv;

	MarkStart();
	mkdir(szNeoCacheDir, 0755);
	fd = open(szPath, O_RDWR | O_CREAT | O_TRUNC, 0644);
	if (fd < 0) {
		fprintf(stderr, "[FBA cache] cannot create %s: %s\n", szPath, strerror(errno));
		return false;
	}
	// the file, the sorting file of an encrypted game, and some room to spare
	if (fstatvfs(fd, &sv) == 0 && (UINT64)sv.f_bavail * sv.f_frsize < nTotal + nScratch + (16 << 20)) {
		fprintf(stderr, "[FBA cache] not enough room on the card for %s\n", szPath);
		CacheClose();
		unlink(szPath);
		return false;
	}
	hdr.complete = 0;
	if (bStream) {
		// Written in order from the start: the file only needs its size. FAT
		// and exFAT give it its clusters here without writing them, and read
		// zeros where nothing has been written yet.
		if (ftruncate(fd, nTotal)) {
			fprintf(stderr, "[FBA cache] cannot size %s: %s\n", szPath, strerror(errno));
			CacheClose();
			unlink(szPath);
			return false;
		}
	} else {
		// Written all over through the mapping: write the whole file out
		// first. Filesystems without sparse files (exFAT, FAT) would otherwise
		// fill the gaps in on the first write into the middle of the mapping,
		// and a full card shows up here, before any loading, instead of as a
		// fault in the middle of it.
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
	}
	if (bStream)	// only the addresses for now: MapNow()
		pBase = (UINT8*)mmap(NULL, nTotal, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
	else
		pBase = (UINT8*)mmap(NULL, nTotal, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
	if (pBase == MAP_FAILED) {
		pBase = NULL;
		CacheClose();
		unlink(szPath);
		return false;
	}
	bMapPending = bStream;
	nTextUsed = 0;
	bBuildFailed = false;
	return true;
}

// Official games load their sprite ROM in one piece the build can stream.
// Bootlegs and hacks are left out: their drivers decrypt or rearrange the
// sprite ROM after it is loaded (cthd2003, kof2002b, svcboot, lans2004 and
// more), or read it undecoded later on (matrimbl).
static bool CanStream(UINT32 nSprite, UINT32 nText)
{
	if (getenv("FBA_CACHE_NO_STREAM"))
		return false;
	if (BurnDrvGetFlags() & (BDF_BOOTLEG | BDF_HACK))
		return false;
	// rearranged after loading
	if (BurnDrvGetHardwareCode() & (HARDWARE_SNK_SWAPC | HARDWARE_SNK_SWAPV))
		return false;
	// kf2k3pcb: 96 MB, and its text comes from two places
	if (nSprite > 0x4000000 || nText > 0x80000)
		return false;
	// NeoDecodeSprites() decodes nSpriteData in 8 parts of whole tiles
	if (nSpriteData > nSprite || nSpriteData % 0x400)
		return false;
	return true;
}

INT32 NeoCacheBegin(UINT32 nSprite, UINT32 nSpriteBytes, UINT32 nADPCMA, UINT32 nADPCMB, UINT32 nAttrib, UINT32 nText)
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
		return nNeoCacheMode;
	}

	nTotal = next;
	nSpriteData = nSpriteBytes;
	bStream = CanStream(nSprite, nText);
	if (bStream) {
		pTileBuf = (UINT8*)malloc(nAttrib);
		nRawTail = nText;
		pRawTail = nRawTail ? (UINT8*)calloc(1, nRawTail) : NULL;
		if (!pTileBuf || (nRawTail && !pRawTail)) {
			FreeBuildBuffers();
		} else {
			memset(pTileBuf, 1, nAttrib);	// what is never written stays empty
		}
	}
	if (CacheOpenBuild(BurnDrvGetHardwareCode() & (HARDWARE_SNK_CMC42 | HARDWARE_SNK_CMC50) ? (size_t)nSprite / 2 * 3 : 0)) {
		nNeoCacheMode = NEO_CACHE_BUILD;
		fprintf(stderr, "[FBA cache] building %s (%u MB)%s\n", szPath, (UINT32)(nTotal >> 20),
			bStream ? "" : " through the mapping");
		NeoCacheMark("file created");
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

// ---- streamed build

bool NeoCacheStreaming(const UINT8* pDest)
{
	return nNeoCacheMode == NEO_CACHE_BUILD && bStream && nNeoActiveSlot == 0 &&
		pDest && pDest == NeoCacheSpriteROM() && !bSpritesDone;
}

// NeoLoadSprites(): the undecoded sprite data of [nOffset, nOffset + nSize),
// in order from the start; pData is used as scratch. It gets what the rest
// of the build would otherwise do to the sprite ROM in the file: the text
// extraction's copy of the end, NeoDecodeSprites(), the tile table of
// NeoInitSprites(), and the one write to the card.
void NeoCacheSpriteData(UINT8* pData, UINT32 nOffset, UINT32 nSize)
{
	UINT32 nTiles = hdr.size[NC_ATTRIB];
	UINT32 nDecode = 0;

	if (nRawTail) {
		UINT32 t0 = nSpriteData - nRawTail;
		UINT32 a = nOffset > t0 ? nOffset : t0;
		UINT32 b = nOffset + nSize < nSpriteData ? nOffset + nSize : nSpriteData;

		if (a < b)
			memcpy(pRawTail + (a - t0), pData + (a - nOffset), b - a);
	}
	if (nOffset < nSpriteData)
		nDecode = (nOffset + nSize < nSpriteData ? nOffset + nSize : nSpriteData) - nOffset;
	NeoDecodeSpriteTiles(pData, nDecode);
	for (UINT32 t = 0; t < nSize >> 7 && (nOffset >> 7) + t < nTiles; t++) {
		const UINT32* w = (const UINT32*)(pData + (t << 7));
		UINT32 any = 0;

		for (INT32 k = 0; k < 32; k++)
			any |= w[k];
		pTileBuf[(nOffset >> 7) + t] = any ? 0 : 1;
	}
	if (nOffset + nSize > hdr.size[NC_SPRITE])
		nSize = nOffset < hdr.size[NC_SPRITE] ? hdr.size[NC_SPRITE] - nOffset : 0;
	if (!PutAt(pData, nSize, hdr.offset[NC_SPRITE] + nOffset)) {
		// keep this launch going from the mapping; never keep the file
		fprintf(stderr, "[FBA cache] cannot write %s: %s\n", szPath, strerror(errno));
		bBuildFailed = true;
		MapNow();
		memcpy(pBase + hdr.offset[NC_SPRITE] + nOffset, pData, nSize);
	}
}

// NeoLoadSprites(): all of the sprite ROM went through NeoCacheSpriteData()
void NeoCacheSpritesStreamed()
{
	if (NeoCacheStreaming(NeoCacheSpriteROM()))
		bSpritesDone = true;
}

// the sprite ROM is decoded and the tile table made: no NeoDecodeSprites()
bool NeoCacheSpritesDone()
{
	return nNeoCacheMode == NEO_CACHE_BUILD && nNeoActiveSlot == 0 && bSpritesDone;
}

// NeoCMCExtractSData(): where the undecoded end of the sprite data is, if
// the sprite ROM in the file is decoded already; NULL: at its usual place
UINT8* NeoCacheRawSpriteTail(INT32 nRomSize, INT32 nTextSize)
{
	if (!NeoCacheSpritesDone())
		return NULL;
	if ((UINT32)nRomSize != nSpriteData || (UINT32)nTextSize != nRawTail || !pRawTail) {
		fprintf(stderr, "[FBA cache] %s: unexpected text extraction\n", szPath);
		bBuildFailed = true;
		MapNow();
		return NULL;
	}
	return pRawTail;
}

// NeoLoadADPCM(): BurnLoadRom(pDest, nIndex, 1), streamed into the file
INT32 NeoCacheLoadRom(UINT8* pDest, INT32 nIndex)
{
	struct BurnRomInfo ri;
	UINT8* pBuf;
	INT32 nRet;

	if (nNeoCacheMode != NEO_CACHE_BUILD || !bStream || nNeoActiveSlot != 0 ||
		pDest < pBase || pDest >= pBase + nTotal)
		return BurnLoadRom(pDest, nIndex, 1);
	ri.nType = 0;
	ri.nLen = 0;
	BurnDrvGetRomInfo(&ri, nIndex);
	if (ri.nType == 0 || ri.nLen <= 0 || (size_t)(pDest - pBase) + ri.nLen > nTotal ||
		!(pBuf = (UINT8*)calloc(1, ri.nLen))) {
		MapNow();
		return BurnLoadRom(pDest, nIndex, 1);
	}
	nRet = BurnLoadRom(pBuf, nIndex, 1);
	if (!PutAt(pBuf, ri.nLen, pDest - pBase)) {
		fprintf(stderr, "[FBA cache] cannot write %s: %s\n", szPath, strerror(errno));
		bBuildFailed = true;
		MapNow();
		memcpy(pDest, pBuf, ri.nLen);
	}
	free(pBuf);
	return nRet;
}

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

// kept until NeoCacheFinish(), which writes it after the sample ROMs
void NeoCacheTextRecord(const UINT8* pData, INT32 nSize)
{
	if (nNeoCacheMode != NEO_CACHE_BUILD || nNeoActiveSlot != 0)
		return;
	if (!pTextBuf)
		pTextBuf = (UINT8*)malloc(hdr.size[NC_TEXT]);
	if (!pTextBuf || hdr.nTexts >= NEO_CACHE_TEXTS || nTextUsed + nSize > hdr.size[NC_TEXT]) {
		fprintf(stderr, "[FBA cache] %s: no room to record text data\n", szPath);
		bBuildFailed = true;
		return;
	}
	memcpy(pTextBuf + nTextUsed, pData, nSize);
	hdr.textSize[hdr.nTexts++] = nSize;
	nTextUsed += nSize;
}

// NeoInitSprites(): true if the tile table was played back from the cache,
// or made while the sprite ROM was streamed; the final table is kept for the
// file (bStore). It runs after the loading, with nNeoActiveSlot past the
// last slot: nSlot says which one.
bool NeoCacheTileAttrib(INT32 nSlot, UINT8* pAttrib, UINT32 nSize, bool bStore)
{
	if (nSlot != 0 || nSize != hdr.size[NC_ATTRIB] || !pBase)
		return false;
	if (!bStore) {
		if (nNeoCacheMode == NEO_CACHE_HIT) {
			memcpy(pAttrib, pBase + hdr.offset[NC_ATTRIB], nSize);
			return true;
		}
		if (nNeoCacheMode == NEO_CACHE_BUILD && bSpritesDone && pTileBuf) {
			memcpy(pAttrib, pTileBuf, nSize);
			return true;
		}
		return false;
	}
	if (nNeoCacheMode == NEO_CACHE_BUILD) {
		if (!pTileBuf)
			pTileBuf = (UINT8*)malloc(nSize);
		if (pTileBuf)
			memcpy(pTileBuf, pAttrib, nSize);
		else
			bBuildFailed = true;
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
// ROM 256 KB at a time, in order, in the order the words were written. A
// streamed build keeps as many of the first 256 KB pieces in memory as there
// is room for; only the rest goes through the file.

#define SC_SHIFT	16			// a region: 64K words, 256 KB
#define SC_BUF		4096		// words kept in memory per region

struct ScChunk { UINT32 region, count; off_t pos; };

static UINT32*  scBase = NULL;	// the sprite ROM being filled
static UINT32   scWords, scRegions;
static UINT32*  scRam = NULL;	// streamed build: the first scRamRegions, in memory
static UINT32   scRamRegions;
static UINT32*  scData = NULL;	// the rest: scBuckets * SC_BUF words
static UINT16*  scOff = NULL;	// and their offsets in the region
static UINT32*  scCount = NULL;
static UINT32   scBuckets;		// regions sorted through the file
static ScChunk* scChunk = NULL;	// what the temporary file holds, in order
static UINT32   scChunks, scChunkCap;
static INT32    scFd = -1;
static off_t    scPos;
static bool     scFailed;

static void ScatterFree()
{
	free(scData); free(scOff); free(scCount); free(scChunk); free(scRam);
	scData = NULL; scOff = NULL; scCount = NULL; scChunk = NULL; scRam = NULL;
	scRamRegions = 0;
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

// one record per chunk: the words, then their offsets; b: bucket, region
// scRamRegions + b
static void ScatterFlush(UINT32 b)
{
	UINT32 n = scCount[b];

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
	if (!WriteAll(scFd, scData + (size_t)b * SC_BUF, n * 4, scPos) ||
		!WriteAll(scFd, scOff + (size_t)b * SC_BUF, n * 2, scPos + n * 4)) {
		scFailed = true;
		return;
	}
	scChunk[scChunks].region = scRamRegions + b;
	scChunk[scChunks].count = n;
	scChunk[scChunks].pos = scPos;
	scChunks++;
	scPos += n * 6;
	scCount[b] = 0;
}

// NeoLoadSprites(): the CMC decryption of pDest (nSize bytes) is about to run;
// loading each ROM makes a copy of nLoadCopy bytes
void NeoCacheScatterBegin(UINT8* pDest, UINT32 nSize, UINT32 nLoadCopy)
{
	char tmp[1200];

	ScatterFree();
	if (nNeoCacheMode != NEO_CACHE_BUILD || pDest != NeoCacheSpriteROM())
		return;
	scWords = nSize >> 2;
	scRegions = (scWords + (1 << SC_SHIFT) - 1) >> SC_SHIFT;
	if (NeoCacheStreaming(pDest)) {
		// Memory left after the ROM copies, the sort buffers, and 32 MB for the
		// card's reads and writes and the rest of the system: each 256 KB of it
		// keeps 256 KB of sprite ROM out of the file.
		UINT64 avail = MemAvailable();
		UINT64 keep = (UINT64)nLoadCopy + (UINT64)scRegions * SC_BUF * 6 + (32 << 20);
		UINT64 n = avail > keep ? (avail - keep) >> (SC_SHIFT + 2) : 0;
		const char* cap = getenv("FBA_CACHE_SORT_MB");	// for tests: at most this much

		if (cap && (UINT64)atoi(cap) * 4 < n)
			n = (UINT64)atoi(cap) * 4;

		scRamRegions = n < scRegions ? (UINT32)n : scRegions;
		if (scRamRegions && !(scRam = (UINT32*)calloc((size_t)scRamRegions << SC_SHIFT, 4)))
			scRamRegions = 0;
	}
	scBuckets = scRegions - scRamRegions;
	if (scBuckets) {
		scData = (UINT32*)malloc((size_t)scBuckets * SC_BUF * 4);
		scOff = (UINT16*)malloc((size_t)scBuckets * SC_BUF * 2);
		scCount = (UINT32*)calloc(scBuckets, 4);
		snprintf(tmp, sizeof(tmp), "%s.tmp", szPath);
		scFd = open(tmp, O_RDWR | O_CREAT | O_TRUNC, 0600);
		if (scFd >= 0)
			unlink(tmp);				// goes away with the descriptor
	}
	if (scBuckets && (!scData || !scOff || !scCount || scFd < 0)) {
		fprintf(stderr, "[FBA cache] no sorting for %s: writing directly\n", szPath);
		ScatterFree();
		MapNow();
		return;
	}
	scChunks = scChunkCap = 0;
	scPos = 0;
	scFailed = false;
	scBase = (UINT32*)pDest;
	if (scRamRegions && getenv("FBA_CACHE_TIMES"))
		fprintf(stderr, "[FBA cache] sorting %u of %u MB of sprite ROM in memory\n", scRamRegions >> 2, scRegions >> 2);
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
		MapNow();
		scBase[nWord] = nData;
		return;
	}
	if (r < scRamRegions) {
		scRam[nWord] = nData;
		return;
	}
	r -= scRamRegions;
	scData[(size_t)r * SC_BUF + scCount[r]] = nData;
	scOff[(size_t)r * SC_BUF + scCount[r]] = (UINT16)nWord;
	if (++scCount[r] == SC_BUF)
		ScatterFlush(r);
}

// NeoLoadSprites(): every word is decrypted; put them into the sprite ROM,
// or (streamed build) into each 256 KB of it in turn and on to
// NeoCacheSpriteData(). Returns true if the sprite ROM was streamed.
bool NeoCacheScatterEnd()
{
	static UINT32 data[SC_BUF];
	static UINT16 off[SC_BUF];
	UINT32* first;
	UINT32* next;
	UINT32* stage = NULL;
	bool bStreamed = false;

	if (!scBase)
		return false;
	NeoCacheMark("sprite ROMs loaded and decrypted");
	for (UINT32 b = 0; b < scBuckets; b++)
		ScatterFlush(b);
	// the chunks are read in a different order than they were written
#ifdef POSIX_FADV_RANDOM
	if (scFd >= 0)
		posix_fadvise(scFd, 0, 0, POSIX_FADV_RANDOM);
#endif
	if (NeoCacheStreaming((UINT8*)scBase))
		stage = (UINT32*)malloc(4 << SC_SHIFT);
	if (!stage)						// filled in place
		MapNow();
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
			UINT32 nWords = scWords - (r << SC_SHIFT) < (1u << SC_SHIFT) ? scWords - (r << SC_SHIFT) : (1u << SC_SHIFT);
			UINT32* dst = stage ? stage : scBase + ((size_t)r << SC_SHIFT);

			if (r < scRamRegions) {			// sorted in memory
				NeoCacheSpriteData((UINT8*)(scRam + ((size_t)r << SC_SHIFT)), r << (SC_SHIFT + 2), nWords * 4);
				continue;
			}
			if (scRam) {					// the memory back for the rest
				free(scRam);
				scRam = NULL;
			}
			if (stage)
				memset(stage, 0, nWords * 4);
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
			if (stage && !scFailed)
				NeoCacheSpriteData((UINT8*)stage, r << (SC_SHIFT + 2), nWords * 4);
		}
		bStreamed = stage && !scFailed;
	}
	if (scFailed) {
		// the sprite ROM is incomplete: never keep this cache
		fprintf(stderr, "[FBA cache] sorting the sprite ROM of %s failed\n", szPath);
		bBuildFailed = true;
	}
	free(stage);
	free(first);
	free(next);
	ScatterFree();
	return bStreamed;
}

// Called by the frontend once BurnDrvInit() has succeeded
void NeoCacheFinish()
{
	if (nNeoCacheMode != NEO_CACHE_BUILD)
		return;
	MapNow();
	NeoCacheMark("rest of the game loaded");
	if (!pTileBuf)
		bBuildFailed = true;
	if (!bBuildFailed && (!PutAt(pTileBuf, hdr.size[NC_ATTRIB], hdr.offset[NC_ATTRIB]) ||
		(nTextUsed && !PutAt(pTextBuf, nTextUsed, hdr.offset[NC_TEXT]))))
		bBuildFailed = true;
	// all of the data on the card before the header says it is complete
	if (bBuildFailed || msync(pBase, nTotal, MS_SYNC) || DataSync(fd)) {
		fprintf(stderr, "[FBA cache] %s not kept\n", szPath);
		mprotect(pBase, nTotal, PROT_READ);
		FreeBuildBuffers();
		return;
	}
	hdr.complete = 1;
	if (pwrite(fd, &hdr, sizeof(hdr), 0) != (ssize_t)sizeof(hdr) || fsync(fd))
		fprintf(stderr, "[FBA cache] cannot finish %s: %s\n", szPath, strerror(errno));
	else {
		NeoCacheMark("written back");
		fprintf(stderr, "[FBA cache] wrote %s\n", szPath);
	}
	// from here on the game runs on the same read-only data as a later launch
	mprotect(pBase, nTotal, PROT_READ);
	FreeBuildBuffers();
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
INT32 NeoCacheBegin(UINT32, UINT32, UINT32, UINT32, UINT32, UINT32) { return nNeoCacheMode = NEO_CACHE_OFF; }
UINT8* NeoCacheSpriteROM() { return NULL; }
UINT8* NeoCacheADPCMAROM() { return NULL; }
UINT8* NeoCacheADPCMBROM() { return NULL; }
bool NeoCacheStreaming(const UINT8*) { return false; }
void NeoCacheSpriteData(UINT8*, UINT32, UINT32) { }
void NeoCacheSpritesStreamed() { }
bool NeoCacheSpritesDone() { return false; }
UINT8* NeoCacheRawSpriteTail(INT32, INT32) { return NULL; }
INT32 NeoCacheLoadRom(UINT8* pDest, INT32 nIndex) { return BurnLoadRom(pDest, nIndex, 1); }
bool NeoCacheTextPlayback(UINT8*, INT32) { return false; }
void NeoCacheTextRecord(const UINT8*, INT32) { }
bool NeoCacheTileAttrib(INT32, UINT8*, UINT32, bool) { return false; }
void NeoCacheFinish() { }
void NeoCacheExit() { }
void NeoCacheScatterBegin(UINT8*, UINT32, UINT32) { }
void NeoCacheMapNow() { }
bool NeoCacheScatterTarget(const UINT8*) { return false; }
void NeoCacheScatterWord(UINT32, UINT32) { }
bool NeoCacheScatterEnd() { return false; }
void NeoCacheMark(const char*) { }

#endif
