/* Crash reports. The exit status is `TRAP_EXIT_CODE`. */
#ifdef DENIM_USE_TRAP

typedef struct {
#if defined(_WIN32)
    HANDLE tf;
#else
    int tf;
#endif
} denim_rt_trap_sink;
static void denim_rt_trap_file_write(const denim_rt_trap_sink *sink, const char *s, size_t n) {
    if (n == 0) { return; }
#if defined(_WIN32)
    if (sink->tf == (HANDLE)(uintptr_t)-1) { return; }
    DWORD wrote = 0;
    (void)WriteFile(sink->tf, s, (DWORD)n, &wrote, NULL);
#elif defined(DENIM_LINUX_SYSCALLS)
    if (sink->tf < 0) { return; }
    size_t done = 0;
    while (done < n) {
        intptr_t w = denim_sys_write(sink->tf, s + done, n - done);
        if (w > 0) { done += (size_t)w; } else if (w != -4) { break; }
    }
#else
    if (sink->tf < 0) { return; }
    extern intptr_t write(int, const void *, size_t);
    size_t done = 0;
    while (done < n) {
        intptr_t w = write(sink->tf, s + done, n - done);
        if (w > 0) { done += (size_t)w; } else { break; }
    }
#endif
}
static void denim_rt_trap_both(const denim_rt_trap_sink *sink, const char *s, size_t n) {
    denim_rt_stderr_write(s, n);
    denim_rt_trap_file_write(sink, s, n);
}
static void denim_rt_trap_meta(const denim_rt_trap_sink *sink, bool to_stderr, const char *s, size_t n) {
    if (to_stderr) { denim_rt_stderr_write(s, n); }
    else { denim_rt_trap_file_write(sink, s, n); }
}
static void denim_rt_trap_emit_escaped(void *ctx, const char *s, size_t n) {
    const denim_rt_trap_sink *sink = (const denim_rt_trap_sink *)ctx;
    static const char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == '\n') { denim_rt_trap_both(sink, "\\n", 2); }
        else if (c == '\r') { denim_rt_trap_both(sink, "\\r", 2); }
        else if (c == '\t') { denim_rt_trap_both(sink, "\\t", 2); }
        else if (c == '\0') { denim_rt_trap_both(sink, "\\0", 2); }
        else if (c < 0x20 || c == 0x7f) {
            char esc[4];
            esc[0] = '\\'; esc[1] = 'x'; esc[2] = hex[c >> 4]; esc[3] = hex[c & 0xf];
            denim_rt_trap_both(sink, esc, 4);
        } else {
            denim_rt_trap_both(sink, s + i, 1);
        }
    }
}
#if defined(__GNUC__) || defined(__clang__)
#define DENIM_COLD _Noreturn __attribute__((noinline))
#define DENIM_UNLIKELY(x) __builtin_expect(!!(x), 0)
#define DENIM_UNREACHABLE() __builtin_unreachable()
#define DENIM_UNUSED __attribute__((unused))
#else
#define DENIM_COLD _Noreturn
#define DENIM_UNLIKELY(x) (x)
#define DENIM_UNREACHABLE() ((void)0)
#define DENIM_UNUSED
#endif
static DENIM_COLD void denim_rt_trap(const char *file, int32_t line, int32_t check_id, const char *fmt, ...) {
    denim_rt_trap_sink sink;
    bool has_tf = false;
    bool want_frames = false;
#if defined(_WIN32)
    extern DWORD GetEnvironmentVariableW(const WCHAR *, WCHAR *, DWORD);
    extern HANDLE CreateFileW(const WCHAR *, DWORD, DWORD, void *, DWORD, DWORD, HANDLE);
    extern BOOL CloseHandle(HANDLE);
    extern unsigned short RtlCaptureStackBackTrace(DWORD, DWORD, void **, DWORD *);
    extern HANDLE GetModuleHandleW(const WCHAR *);
    sink.tf = (HANDLE)(uintptr_t)-1;
    WCHAR tf_path[1024];
    DWORD tf_len = GetEnvironmentVariableW(L"DENIM_TRAP_FILE", tf_path, 1024);
    if (tf_len > 0 && tf_len < 1024) {
        sink.tf = CreateFileW(tf_path, 0x40000000UL, 3UL, NULL, 2UL, 0x80UL, NULL);
        has_tf = sink.tf != (HANDLE)(uintptr_t)-1;
    }
    WCHAR tf_flag[2];
    want_frames = has_tf || GetEnvironmentVariableW(L"DENIM_TRAP_FRAMES", tf_flag, 2) > 0;
#else
    sink.tf = -1;
    const char *tf_path = denim_rt_getenv("DENIM_TRAP_FILE");
    if (tf_path != NULL && tf_path[0] != '\0') {
#if defined(DENIM_LINUX_SYSCALLS)
        sink.tf = denim_sys_open_trunc(tf_path);
#elif defined(__APPLE__)
        extern int open(const char *, int, ...);
        sink.tf = open(tf_path, 0x0601, 0666);
#else
        extern int open(const char *, int, ...);
        sink.tf = open(tf_path, 0x0241, 0666);
#endif
        has_tf = sink.tf >= 0;
    }
    want_frames = has_tf || denim_rt_getenv("DENIM_TRAP_FRAMES") != NULL;
#endif
    char lbuf[24];
    size_t llen = denim_rt_fmt_i64_buf(lbuf, (int64_t)line);
    denim_rt_trap_both(&sink, file, denim_rt_strlen(file));
    denim_rt_trap_both(&sink, ":", 1);
    denim_rt_trap_both(&sink, lbuf, llen);
    denim_rt_trap_both(&sink, ": trap: ", 8);
    va_list ap;
    va_start(ap, fmt);
    denim_rt_vfmt(denim_rt_trap_emit_escaped, &sink, fmt, ap);
    va_end(ap);
    denim_rt_trap_both(&sink, "\n", 1);
    if (want_frames) {
        bool to_stderr = !has_tf;
        if (check_id > 0) {
            char cbuf[24];
            size_t clen = denim_rt_fmt_i64_buf(cbuf, (int64_t)check_id);
            denim_rt_trap_meta(&sink, to_stderr, "denim-trap-check: ", 18);
            denim_rt_trap_meta(&sink, to_stderr, cbuf, clen);
            denim_rt_trap_meta(&sink, to_stderr, "\n", 1);
        }
        void *frames[64];
        int n = 0;
        uintptr_t base = 0;
#if defined(_WIN32)
        n = (int)RtlCaptureStackBackTrace(0, 62, frames, NULL);
        base = (uintptr_t)GetModuleHandleW(NULL);
#elif defined(DENIM_LINUX_SYSCALLS)
        n = denim_sys_backtrace(frames, 64);
#elif defined(__APPLE__)
        extern int backtrace(void **, int);
        extern const void *_dyld_get_image_header(uint32_t);
        n = backtrace(frames, 64);
        base = (uintptr_t)_dyld_get_image_header(0);
#else
        extern int backtrace(void **, int);
        struct denim_dl_info { const char *f; void *b; const char *s; void *a; };
        extern int dladdr(const void *, struct denim_dl_info *);
        static const int denim_rt_anchor = 0;
        struct denim_dl_info info;
        n = backtrace(frames, 64);
        if (dladdr(&denim_rt_anchor, &info) != 0) { base = (uintptr_t)info.b; }
#endif
        char hbuf[24];
        denim_rt_trap_meta(&sink, to_stderr, "denim-trap-frames: 0x", 21);
        denim_rt_trap_meta(&sink, to_stderr, hbuf, denim_rt_fmt_hex_buf(hbuf, base));
        for (int i = 0; i < n; i++) {
            denim_rt_trap_meta(&sink, to_stderr, " 0x", 3);
            denim_rt_trap_meta(&sink, to_stderr, hbuf, denim_rt_fmt_hex_buf(hbuf, (uintptr_t)frames[i]));
        }
        denim_rt_trap_meta(&sink, to_stderr, "\n", 1);
    }
#if defined(_WIN32)
    if (has_tf) { (void)CloseHandle(sink.tf); }
#elif defined(DENIM_LINUX_SYSCALLS)
    if (has_tf) { (void)denim_sys_close(sink.tf); }
#else
    if (has_tf) { extern int close(int); (void)close(sink.tf); }
#endif
#if defined(DENIM_LINUX_SYSCALLS)
    denim_sys_exit(70);
#else
    extern _Noreturn void exit(int);
    exit(70);
#endif
}
#endif
