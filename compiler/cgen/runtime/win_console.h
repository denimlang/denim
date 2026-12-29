/* Writing on Windows, for `print`, `eprint`, crash reports and `std.io`, so that text shows
   the same from all of them. A file or a pipe gets the bytes as they are. A console gets
   UTF-16, since it would read bytes in its code page, and its settings are left alone. */
#ifndef DENIM_WIN_CONSOLE
#define DENIM_WIN_CONSOLE
#include <stddef.h>
#include <stdint.h>

#if !defined(_WINDOWS_) && !defined(DENIM_FAKE_WINDOWS_H)
typedef void *HANDLE;
typedef unsigned long DWORD;
typedef int BOOL;
typedef unsigned short WCHAR;
#define STD_OUTPUT_HANDLE ((DWORD)-11)
#define STD_ERROR_HANDLE ((DWORD)-12)
#define ERROR_BROKEN_PIPE 109UL
#define ERROR_NO_DATA 232UL
extern HANDLE GetStdHandle(DWORD);
extern BOOL GetConsoleMode(HANDLE, DWORD *);
extern BOOL WriteConsoleW(HANDLE, const void *, DWORD, DWORD *, void *);
extern BOOL WriteFile(HANDLE, const void *, DWORD, DWORD *, void *);
extern DWORD GetLastError(void);
#endif
extern int atexit(void (*)(void));

/* The part of a UTF-8 character read so far: one write can end in the middle of it. */
typedef struct {
    uint32_t code;    /* the bits so far */
    uint32_t missing; /* how many bytes are still to come */
    uint8_t low;      /* what the next one may be */
    uint8_t high;
} denim_rt_utf8;

static denim_rt_utf8 denim_rt_console_text[2]; /* standard output, standard error */
static int denim_rt_console_ends = 0;          /* whether `denim_rt_console_end` is asked for */

__attribute__((unused)) static inline void denim_rt_utf8_first(denim_rt_utf8 *s, uint32_t code, uint32_t missing,
                                       unsigned low, unsigned high) {
    s->code = code;
    s->missing = missing;
    s->low = (uint8_t)low;
    s->high = (uint8_t)high;
}

/* Puts into `out` the UTF-16 units that byte `b` completes, at most 2, and returns how many.
   What is not UTF-8 becomes U+FFFD, one for each broken piece. */
__attribute__((unused)) static inline unsigned denim_rt_utf8_byte(denim_rt_utf8 *s, uint8_t b, WCHAR *out) {
    unsigned n = 0;
    if (s->missing != 0) {
        if (b >= s->low && b <= s->high) {
            denim_rt_utf8_first(s, (s->code << 6) | (uint32_t)(b & 0x3Fu), s->missing - 1u, 0x80u, 0xBFu);
            if (s->missing != 0) { return 0; }
            if (s->code < 0x10000u) {
                out[0] = (WCHAR)s->code;
                return 1;
            }
            out[0] = (WCHAR)(0xD800u + ((s->code - 0x10000u) >> 10));
            out[1] = (WCHAR)(0xDC00u + ((s->code - 0x10000u) & 0x3FFu));
            return 2;
        }
        /* The character broke off, and `b` starts the next one. */
        s->missing = 0;
        out[n++] = (WCHAR)0xFFFDu;
    }
    if (b < 0x80u) {
        out[n++] = (WCHAR)b;
    } else if (b >= 0xC2u && b <= 0xDFu) {
        denim_rt_utf8_first(s, b & 0x1Fu, 1, 0x80u, 0xBFu);
    } else if (b >= 0xE0u && b <= 0xEFu) {
        denim_rt_utf8_first(s, b & 0x0Fu, 2, b == 0xE0u ? 0xA0u : 0x80u, b == 0xEDu ? 0x9Fu : 0xBFu);
    } else if (b >= 0xF0u && b <= 0xF4u) {
        denim_rt_utf8_first(s, b & 0x07u, 3, b == 0xF0u ? 0x90u : 0x80u, b == 0xF4u ? 0x8Fu : 0xBFu);
    } else {
        out[n++] = (WCHAR)0xFFFDu;
    }
    return n;
}

__attribute__((unused)) static inline int denim_rt_console_units(HANDLE console, const WCHAR *units, DWORD n) {
    DWORD done = 0;
    while (done < n) {
        DWORD now = 0;
        if (!WriteConsoleW(console, units + done, n - done, &now, NULL) || now == 0) { return 0; }
        done += now;
    }
    return 1;
}

/* At exit: a character that never got its last bytes still shows. */
__attribute__((unused)) static inline void denim_rt_console_end(void) {
    const WCHAR broken = (WCHAR)0xFFFDu;
    for (int i = 0; i < 2; i++) {
        if (denim_rt_console_text[i].missing != 0) {
            denim_rt_console_text[i].missing = 0;
            (void)denim_rt_console_units(GetStdHandle(i == 0 ? STD_OUTPUT_HANDLE : STD_ERROR_HANDLE), &broken, 1);
        }
    }
}

/* Like `WriteFile`: 0 when it fails, and `GetLastError` says why. */
__attribute__((unused)) static inline int dwin_write(HANDLE file, const void *data, DWORD n, DWORD *wrote) {
    DWORD mode = 0;
    if (!GetConsoleMode(file, &mode)) { return WriteFile(file, data, n, wrote, NULL); }
    denim_rt_utf8 *text = &denim_rt_console_text[file == GetStdHandle(STD_ERROR_HANDLE) ? 1 : 0];
    const uint8_t *bytes = (const uint8_t *)data;
    WCHAR units[256];
    DWORD len = 0;
    *wrote = 0;
    for (DWORD i = 0; i < n; i++) {
        len += denim_rt_utf8_byte(text, bytes[i], units + len);
        /* One byte adds at most 2 units, so there is always room for the next. */
        if (len >= 254u) {
            if (!denim_rt_console_units(file, units, len)) { return 0; }
            len = 0;
        }
    }
    if (!denim_rt_console_units(file, units, len)) { return 0; }
    if (text->missing != 0 && !denim_rt_console_ends) {
        denim_rt_console_ends = 1;
        (void)atexit(denim_rt_console_end);
    }
    *wrote = n;
    return 1;
}
#endif
