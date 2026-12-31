/* Declarations in place of hosted headers, and the small helpers the rest builds on. */
#ifdef DENIM_USE_MEM_EXTERNS
extern void *(memcpy)(void *, const void *, size_t);
extern void *(memmove)(void *, const void *, size_t);
extern void *(memset)(void *, int, size_t);
extern int (memcmp)(const void *, const void *, size_t);
#endif
#ifdef DENIM_USE_HEAP_EXTERNS
extern void *malloc(size_t);
extern void *realloc(void *, size_t);
extern void *calloc(size_t, size_t);
extern void free(void *);
#endif
#ifdef DENIM_USE_LINUX_SYSCALLS

#if defined(DENIM_LINUX_SYSCALLS)
extern intptr_t denim_sys_write(int, const void *, size_t);
extern int denim_sys_open_trunc(const char *);
extern int denim_sys_close(int);
extern _Noreturn void denim_sys_exit(int);
extern void denim_sys_sigpipe_ignore(void);
extern _Noreturn void denim_sys_sigpipe_raise(void);
extern int denim_sys_backtrace(void **, int);
#endif
#endif
#ifdef DENIM_USE_STRLEN

static inline size_t denim_rt_strlen(const char *s) {
    size_t n = 0;
    while (s[n] != '\0') { n++; }
    return n;
}
#endif
#ifdef DENIM_USE_GETENV

__attribute__((unused)) static const char *denim_rt_getenv(const char *name) {
#if defined(DENIM_LINUX_SYSCALLS)
    extern char **environ;
    if (environ == NULL || name == NULL) { return NULL; }
    size_t nlen = denim_rt_strlen(name);
    for (char **ep = environ; *ep != NULL; ep++) {
        const char *e = *ep;
        size_t i = 0;
        while (i < nlen && e[i] == name[i]) { i++; }
        if (i == nlen && e[nlen] == '=') { return e + nlen + 1; }
    }
    return NULL;
#else
    extern char *getenv(const char *);
    return getenv(name);
#endif
}
#endif
#ifdef DENIM_USE_FMT_U64

__attribute__((unused)) static size_t denim_rt_fmt_u64_buf(char *out, uint64_t v) {
    char rev[24];
    size_t len = 0;
    do { rev[len++] = (char)('0' + (v % 10u)); v /= 10u; } while (v != 0u);
    for (size_t i = 0; i < len; i++) { out[i] = rev[len - 1u - i]; }
    return len;
}
#endif
#ifdef DENIM_USE_FMT_I64
__attribute__((unused)) static size_t denim_rt_fmt_i64_buf(char *out, int64_t v) {
    if (v < 0) {
        out[0] = '-';
        return 1u + denim_rt_fmt_u64_buf(out + 1, (uint64_t)0 - (uint64_t)v);
    }
    return denim_rt_fmt_u64_buf(out, (uint64_t)v);
}
#endif
#ifdef DENIM_USE_FMT_HEX
static size_t denim_rt_fmt_hex_buf(char *out, uintptr_t v) {
    static const char hex[] = "0123456789abcdef";
    char rev[24];
    size_t len = 0;
    do { rev[len++] = hex[v & 0xfu]; v >>= 4; } while (v != 0u);
    for (size_t i = 0; i < len; i++) { out[i] = rev[len - 1u - i]; }
    return len;
}
#endif
#ifdef DENIM_USE_STDERR

__attribute__((unused)) static void denim_rt_stderr_write(const char *s, size_t n) {
    if (n == 0) { return; }
#if defined(_WIN32)
    DWORD wrote = 0;
    (void)dwin_write(GetStdHandle(STD_ERROR_HANDLE), s, (DWORD)n, &wrote);
#elif defined(DENIM_LINUX_SYSCALLS)
    size_t done = 0;
    while (done < n) {
        intptr_t w = denim_sys_write(2, s + done, n - done);
        if (w > 0) { done += (size_t)w; } else if (w != -4) { break; }
    }
#else
    extern intptr_t write(int, const void *, size_t);
    size_t done = 0;
    while (done < n) {
        intptr_t w = write(2, s + done, n - done);
        if (w > 0) { done += (size_t)w; } else { break; }
    }
#endif
}
#endif
#ifdef DENIM_USE_VFMT
static void denim_rt_vfmt(void (*emit)(void *, const char *, size_t), void *ctx, const char *fmt, va_list ap) {
    char num[32];
    const char *p = fmt;
    while (*p != '\0') {
        const char *start = p;
        while (*p != '\0' && *p != '%') { p++; }
        if (p > start) { emit(ctx, start, (size_t)(p - start)); }
        if (*p == '\0') { break; }
        p++;
        if (*p == '%') {
            emit(ctx, "%", 1);
            p++;
        } else if (*p == 's') {
            const char *s = va_arg(ap, const char *);
            if (s == NULL) { s = "(null)"; }
            emit(ctx, s, denim_rt_strlen(s));
            p++;
        } else if (p[0] == '.' && p[1] == '*' && p[2] == 's') {
            int n = va_arg(ap, int);
            const char *s = va_arg(ap, const char *);
            if (n > 0 && s != NULL) { emit(ctx, s, (size_t)n); }
            p += 3;
        } else if (*p == 'd') {
            size_t n = denim_rt_fmt_i64_buf(num, (int64_t)va_arg(ap, int));
            emit(ctx, num, n);
            p++;
        } else if (*p == 'u') {
            size_t n = denim_rt_fmt_u64_buf(num, (uint64_t)va_arg(ap, unsigned int));
            emit(ctx, num, n);
            p++;
        } else if (p[0] == 'l' && p[1] == 'l' && p[2] == 'd') {
            size_t n = denim_rt_fmt_i64_buf(num, va_arg(ap, int64_t));
            emit(ctx, num, n);
            p += 3;
        } else if (p[0] == 'l' && p[1] == 'l' && p[2] == 'u') {
            size_t n = denim_rt_fmt_u64_buf(num, va_arg(ap, uint64_t));
            emit(ctx, num, n);
            p += 3;
        } else if (p[0] == 't' && p[1] == 'd') {
            size_t n = denim_rt_fmt_i64_buf(num, (int64_t)va_arg(ap, intptr_t));
            emit(ctx, num, n);
            p += 2;
        } else {
            emit(ctx, "%", 1);
        }
    }
}
#endif
#ifdef DENIM_USE_EPRINTF

static void denim_rt_eprintf_emit(void *ctx, const char *s, size_t n) {
    (void)ctx;
    denim_rt_stderr_write(s, n);
}
__attribute__((unused)) static void denim_rt_eprintf(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    denim_rt_vfmt(denim_rt_eprintf_emit, NULL, fmt, ap);
    va_end(ap);
}
#endif
#ifdef DENIM_USE_TEST_IDX

static int denim_rt_parse_test_idx(const char *s) {
    if (s == NULL || *s < '0' || *s > '9') { return -1; }
    int v = 0;
    while (*s >= '0' && *s <= '9') { v = v * 10 + (*s - '0'); s++; }
    return v;
}
#endif
