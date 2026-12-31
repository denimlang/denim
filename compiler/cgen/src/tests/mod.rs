//! Shared C11 compile/run test harness and C emission snapshots for `denim-cgen`.

mod atomics;
mod leaks;
mod llvm;
mod m1;
mod m2;
mod m3;
mod traps;
mod typed;
mod win_console;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

use denim_mir::lower;
use denim_sema::{check, render_errors};

use crate::emit_c;

static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn target_dir() -> PathBuf {
    if let Some(dir) = std::env::var_os("CARGO_TARGET_DIR").filter(|s| !s.is_empty()) {
        return PathBuf::from(dir);
    }
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("Denim workspace root")
        .join("target")
}

/// Per-test directory under `target/test-bins/cgen/`, removed on pass and kept on panic.
pub(super) struct CgenTestDir {
    path: PathBuf,
}

impl CgenTestDir {
    pub(super) fn new(tag: &str) -> Self {
        let pid = std::process::id();
        let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let safe: String = tag
            .chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                    c
                } else {
                    '_'
                }
            })
            .collect();
        let path = target_dir()
            .join("test-bins")
            .join("cgen")
            .join(format!("{safe}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create test-bins dir");
        Self { path }
    }
}

impl std::ops::Deref for CgenTestDir {
    type Target = Path;

    fn deref(&self) -> &Self::Target {
        &self.path
    }
}

impl Drop for CgenTestDir {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!("test failed; keeping test dir: {}", self.path.display());
        } else {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

pub(super) const M1_SUM_PROGRAM: &str = "\
fn main() {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    print(\"sum is {total}\")
}
";

pub(super) fn compile_to_c(file_name: &str, src: &str) -> String {
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors(file_name, src, &checked.errors)
    );
    let mir = lower(file_name, src, &checked.module);
    typed::assert_types(&mir, file_name);
    emit_c(&mir)
}

pub(super) fn compile_to_c_proved(
    file_name: &str,
    src: &str,
) -> (String, denim_prove::ProofSummary) {
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors(file_name, src, &checked.errors)
    );
    let mut mir = lower(file_name, src, &checked.module);
    let (mut summary, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "certify rejected checks in `{file_name}`: {:?}",
        report.rejections
    );
    summary.sync_certified(&mir);
    typed::assert_types(&mir, file_name);
    (emit_c(&mir), summary)
}

pub(super) fn compile_m3_to_c(file_name: &str, src: &str, is_test_build: bool) -> String {
    emit_c(&lower_m3(file_name, src, is_test_build))
}

/// The module both backends emit from: checked, proved and with drops.
pub(super) fn lower_m3(file_name: &str, src: &str, is_test_build: bool) -> denim_mir::MirModule {
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors in `{file_name}`:\n{}",
        render_errors(file_name, src, &checked.errors)
    );
    let mut mir = lower(file_name, src, &checked.module);
    denim_lower::insert_drops(&mut mir);
    let check_errs = denim_check::check_module(src, &mut mir);
    assert!(
        check_errs.is_empty(),
        "unexpected check errors in `{file_name}`:\n{check_errs:?}"
    );
    let (_, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "certify rejected checks in `{file_name}`: {:?}",
        report.rejections
    );
    denim_lower::lower_module(
        &mut mir,
        denim_lower::LowerOptions {
            is_test_build,
            ..denim_lower::LowerOptions::default()
        },
    );
    mir
}

/// The C without `runtime/win_console.h`, which is the same text in every program that
/// prints and is tested in `win_console.rs`.
pub(super) fn without_windows_console(c: &str) -> String {
    let start = "#if defined(_WIN32)\n/* Writing on Windows";
    let end = "#endif\n#endif\n";
    let Some(from) = c.find(start) else {
        return c.to_string();
    };
    let to = from + c[from..].find(end).expect("the block ends") + end.len();
    format!("{}{}", &c[..from], &c[to..])
}

pub(super) fn clang_available() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

pub(super) fn build_and_run_c(tag: &str, c_source: &str) -> Option<Output> {
    if !clang_available() {
        eprintln!("skipping `{tag}`: clang not found");
        return None;
    }

    let dir = CgenTestDir::new(tag);
    let c_path = dir.join("prog.c");
    let bin_path = dir.join("prog");
    fs::write(&c_path, c_source).expect("write C file");

    let compile = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-ffp-contract=off",
            "-fno-math-errno",
            "-fsanitize=undefined,address",
            "-fno-omit-frame-pointer",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("run clang");

    assert!(
        compile.status.success(),
        "clang failed on emitted C:\n{c_source}\nstderr:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path).output().expect("run binary");
    Some(run)
}

pub(super) fn build_and_run_c_mode(tag: &str, c_source: &str, check_leaks: bool) -> Option<Output> {
    if !clang_available() {
        eprintln!("skipping `{tag}`: clang not found");
        return None;
    }

    let dir = CgenTestDir::new(tag);
    let c_path = dir.join("prog.c");
    let bin_path = dir.join("prog");
    fs::write(&c_path, c_source).expect("write C file");

    let mut clang = Command::new("clang");
    clang.args([
        "-std=c11",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-pedantic",
        "-fno-strict-aliasing",
        "-ffp-contract=off",
        "-fno-math-errno",
        "-fsanitize=undefined,address",
        "-fno-omit-frame-pointer",
    ]);
    if check_leaks {
        clang.arg("-DDENIM_CHECK_LEAKS");
    }
    let compile = clang
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("run clang");

    assert!(
        compile.status.success(),
        "clang failed on emitted C ({tag}):\n{c_source}\nstderr:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let mut run_cmd = Command::new(&bin_path);
    if !cfg!(target_os = "macos") {
        run_cmd.env("ASAN_OPTIONS", "detect_leaks=1");
    }
    let run = run_cmd.output().expect("run binary");
    Some(run)
}

#[test]
#[allow(clippy::too_many_lines)]
fn snapshot_emitted_c_for_m1_sum_program() {
    let c = without_windows_console(&compile_to_c("sum.den", M1_SUM_PROGRAM));
    insta::assert_snapshot!(c, @r#"
    #include <stdarg.h>
    #include <stdbool.h>
    #include <stddef.h>
    #include <stdint.h>

    #if defined(__clang__)
    #define DENIM_ASSUME(x) __builtin_assume(x)
    #elif defined(__GNUC__) && __GNUC__ >= 13
    #define DENIM_ASSUME(x) __attribute__((assume(x)))
    #else
    #define DENIM_ASSUME(x) ((void)0)
    #endif

    _Static_assert(sizeof(intptr_t) == 4 || sizeof(intptr_t) == 8, "denim requires 32-bit or 64-bit int");

    extern void *(memcpy)(void *, const void *, size_t);
    extern void *(memmove)(void *, const void *, size_t);
    extern void *(memset)(void *, int, size_t);
    extern int (memcmp)(const void *, const void *, size_t);

    #if defined(DENIM_LINUX_SYSCALLS)
    extern intptr_t denim_sys_write(int, const void *, size_t);
    extern int denim_sys_open_trunc(const char *);
    extern int denim_sys_close(int);
    extern _Noreturn void denim_sys_exit(int);
    extern void denim_sys_sigpipe_ignore(void);
    extern _Noreturn void denim_sys_sigpipe_raise(void);
    extern int denim_sys_backtrace(void **, int);
    #endif


    static inline size_t denim_rt_strlen(const char *s) {
        size_t n = 0;
        while (s[n] != '\0') { n++; }
        return n;
    }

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

    __attribute__((unused)) static size_t denim_rt_fmt_u64_buf(char *out, uint64_t v) {
        char rev[24];
        size_t len = 0;
        do { rev[len++] = (char)('0' + (v % 10u)); v /= 10u; } while (v != 0u);
        for (size_t i = 0; i < len; i++) { out[i] = rev[len - 1u - i]; }
        return len;
    }
    __attribute__((unused)) static size_t denim_rt_fmt_i64_buf(char *out, int64_t v) {
        if (v < 0) {
            out[0] = '-';
            return 1u + denim_rt_fmt_u64_buf(out + 1, (uint64_t)0 - (uint64_t)v);
        }
        return denim_rt_fmt_u64_buf(out, (uint64_t)v);
    }
    static size_t denim_rt_fmt_hex_buf(char *out, uintptr_t v) {
        static const char hex[] = "0123456789abcdef";
        char rev[24];
        size_t len = 0;
        do { rev[len++] = hex[v & 0xfu]; v >>= 4; } while (v != 0u);
        for (size_t i = 0; i < len; i++) { out[i] = rev[len - 1u - i]; }
        return len;
    }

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

    #if !defined(DENIM_NO_OVERFLOW_BUILTINS) && defined(__has_builtin)
    #if __has_builtin(__builtin_add_overflow) && __has_builtin(__builtin_sub_overflow) && __has_builtin(__builtin_mul_overflow)
    #define DENIM_HAS_OVERFLOW_BUILTINS 1
    #endif
    #endif

    static DENIM_COLD void denim_rt_fail_add_int(intptr_t a, intptr_t b, const char *file, int32_t line, int32_t check_id) {
        denim_rt_trap(file, line, check_id, "%lld + %lld overflows int", (int64_t)a, (int64_t)b);
    }
    DENIM_UNUSED static inline intptr_t denim_rt_check_add_int(intptr_t a, intptr_t b, void (*fail)(intptr_t, intptr_t)) {
    #ifdef DENIM_HAS_OVERFLOW_BUILTINS
        intptr_t out = 0;
        if (DENIM_UNLIKELY(__builtin_add_overflow(a, b, &out))) { fail(a, b); DENIM_UNREACHABLE(); }
        return out;
    #else
        if ((b > 0 && a > INTPTR_MAX - b) || (b < 0 && a < INTPTR_MIN - b)) { fail(a, b); DENIM_UNREACHABLE(); }
        return (intptr_t)((uintptr_t)a + (uintptr_t)b);
    #endif
    }
    DENIM_UNUSED static inline intptr_t denim_rt_check_add_int_loc(intptr_t a, intptr_t b, const char *file, int32_t line, int32_t check_id) {
    #ifdef DENIM_HAS_OVERFLOW_BUILTINS
        intptr_t out = 0;
        if (DENIM_UNLIKELY(__builtin_add_overflow(a, b, &out))) { denim_rt_fail_add_int(a, b, file, line, check_id); }
        return out;
    #else
        if ((b > 0 && a > INTPTR_MAX - b) || (b < 0 && a < INTPTR_MIN - b)) { denim_rt_fail_add_int(a, b, file, line, check_id); }
        return (intptr_t)((uintptr_t)a + (uintptr_t)b);
    #endif
    }

    static inline void denim_rt_ignore_sigpipe(void) {
    #if defined(DENIM_LINUX_SYSCALLS)
        denim_sys_sigpipe_ignore();
    #elif !defined(_WIN32)
        extern void (*signal(int, void (*)(int)))(int);
        (void)signal(13, (void (*)(int))1);
    #endif
    }
    #if defined(_WIN32)
    static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {
        HANDLE file = GetStdHandle(fd == 2 ? STD_ERROR_HANDLE : STD_OUTPUT_HANDLE);
        const uint8_t *p = (const uint8_t *)buf;
        size_t total = 0;
        while (total < n) {
            size_t left = n - total;
            DWORD ask = left < 0x40000000u ? (DWORD)left : 0x40000000u;
            DWORD wrote = 0;
            int ok = dwin_write(file, p + total, ask, &wrote);
            if (!ok || wrote == 0) {
                DWORD why = ok ? 0 : GetLastError();
                if (out_n != NULL) { *out_n = (intptr_t)total; }
                return why == ERROR_BROKEN_PIPE || why == ERROR_NO_DATA ? 2 : 1;
            }
            total += wrote;
        }
        if (out_n != NULL) { *out_n = (intptr_t)total; }
        return 0;
    }
    #elif defined(DENIM_LINUX_SYSCALLS)
    static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {
        const uint8_t *p = (const uint8_t *)buf;
        size_t total = 0;
        while (total < n) {
            intptr_t w = denim_sys_write(fd, p + total, n - total);
            if (w > 0) {
                total += (size_t)w;
            } else if (w == -4) {
                continue;
            } else {
                if (out_n != NULL) { *out_n = (intptr_t)total; }
                return w == -32 ? 2 : 1;
            }
        }
        if (out_n != NULL) { *out_n = (intptr_t)total; }
        return 0;
    }
    #else
    static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {
        extern intptr_t write(int, const void *, size_t);
    #if defined(__APPLE__)
        extern int *__error(void);
    #define DENIM_RT_ERRNO (*__error())
    #else
        extern int *__errno_location(void);
    #define DENIM_RT_ERRNO (*__errno_location())
    #endif
        const uint8_t *p = (const uint8_t *)buf;
        size_t total = 0;
        while (total < n) {
            intptr_t w = write(fd, p + total, n - total);
            if (w > 0) {
                total += (size_t)w;
            } else if (w < 0 && DENIM_RT_ERRNO == 4) {
                continue;
            } else {
                int err = DENIM_RT_ERRNO;
                if (out_n != NULL) { *out_n = (intptr_t)total; }
                return err == 32 ? 2 : 1;
            }
        }
    #undef DENIM_RT_ERRNO
        if (out_n != NULL) { *out_n = (intptr_t)total; }
        return 0;
    }
    #endif

    typedef struct { char data[1024]; } denim_rt_io_buf;

    typedef struct {
        bool to_fd;
        bool is_print;
        int fd;
        char *sbuf;
        size_t slen;
        size_t scap;
        char *buf;
        size_t len;
        size_t cap;
        void *alloc;
        int err;
        intptr_t written;
        int col;
        bool measure_only;
        bool overflow;
        bool fallible;
        const char *trap_file;
        int32_t trap_line;
    } denim_rt_fmt_writer;
    static inline _Noreturn void denim_rt_die_sigpipe(void) {
    #if defined(DENIM_LINUX_SYSCALLS)
        denim_sys_sigpipe_raise();
    #elif defined(_WIN32)
        extern _Noreturn void _exit(int);
        _exit(141);
    #else
        extern void (*signal(int, void (*)(int)))(int);
        extern int raise(int);
        extern _Noreturn void _exit(int);
        (void)signal(13, (void (*)(int))0);
        (void)raise(13);
        _exit(141);
    #endif
    }
    static inline void denim_rt_fmt_flush(denim_rt_fmt_writer *w) {
        if (!w->to_fd || w->err != 0 || w->slen == 0) { return; }
        intptr_t wrote = 0;
        int rc = denim_rt_write_all(w->fd, w->sbuf, w->slen, &wrote);
        if (rc != 0) {
            if (w->is_print && rc == 2) { denim_rt_die_sigpipe(); }
            w->err = rc;
        }
        w->written += wrote;
        w->slen = 0;
    }
    static inline denim_rt_fmt_writer denim_rt_fmt_writer_stdout(char *sbuf, size_t scap) {
        denim_rt_fmt_writer w = {0};
        w.to_fd = true;
        w.is_print = true;
        w.fd = 1;
        w.sbuf = sbuf;
        w.scap = scap;
        return w;
    }
    static inline void denim_rt_fmt_write_bytes(denim_rt_fmt_writer *w, const char *s, size_t n) {
        if (n == 0 || w->err != 0 || w->overflow) { return; }
        for (size_t i = 0; i < n; i++) {
            if (s[i] == '\n') { w->col = 0; } else { w->col += 1; }
            if (w->measure_only && w->col > 80) { w->overflow = true; return; }
        }
        if (w->measure_only) { return; }
        if (w->to_fd) {
            if (w->sbuf != NULL && w->scap > 0) {
                if (n <= w->scap - w->slen) {
                    memcpy(w->sbuf + w->slen, s, n);
                    w->slen += n;
                    return;
                }
                denim_rt_fmt_flush(w);
                if (w->err != 0) { return; }
                if (n < w->scap) {
                    memcpy(w->sbuf, s, n);
                    w->slen = n;
                    return;
                }
            }
            intptr_t wrote = 0;
            int rc = denim_rt_write_all(w->fd, s, n, &wrote);
            if (rc != 0) {
                if (w->is_print && rc == 2) { denim_rt_die_sigpipe(); }
                w->err = rc;
            }
            w->written += wrote;
            return;
        }
    }
    static inline void denim_rt_fmt_i64(denim_rt_fmt_writer *w, int64_t v) {
        char tmp[32];
        size_t n = denim_rt_fmt_i64_buf(tmp, v);
        denim_rt_fmt_write_bytes(w, tmp, n);
    }

    static void denim_fn_main(void);

    static DENIM_COLD void denim_rt_ts_0(intptr_t a, intptr_t b) { denim_rt_fail_add_int(a, b, "sum.den", 4, 0); }
    static DENIM_COLD void denim_rt_ts_1(intptr_t a, intptr_t b) { denim_rt_fail_add_int(a, b, "sum.den", 3, 0); }

    #line 1 "sum.den"
    static void denim_fn_main(void) {
        intptr_t v_total_0 = 0;
        intptr_t v_i_1 = 0;
        intptr_t _t0 = 0;
        bool _t1 = false;
        denim_rt_fmt_writer denim_fmt_w_0 = {0};
        denim_rt_io_buf denim_io_buf = {0};
    #line 2 "sum.den"
        v_total_0 = 0;
    #line 3 "sum.den"
        v_i_1 = 0;
    #line 3 "sum.den"
        _t0 = 10;
    bb1:
    #line 3 "sum.den"
        _t1 = (v_i_1 < _t0);
    #line 3 "sum.den"
        if (_t1) { goto bb2; } else { goto bb4; }
    bb2:
    #line 4 "sum.den"
        v_total_0 = denim_rt_check_add_int(v_total_0, v_i_1, denim_rt_ts_0);
    #line 3 "sum.den"
        v_i_1 = denim_rt_check_add_int(v_i_1, 1, denim_rt_ts_1);
        goto bb1;
    bb4:
    #line 6 "sum.den"
        denim_fmt_w_0 = denim_rt_fmt_writer_stdout(denim_io_buf.data, 1024ULL);
    #line 6 "sum.den"
        denim_rt_fmt_write_bytes((&denim_fmt_w_0), "sum is ", 7ULL);
    #line 6 "sum.den"
        denim_rt_fmt_i64((&denim_fmt_w_0), (int64_t)(v_total_0));
    #line 6 "sum.den"
        denim_rt_fmt_write_bytes((&denim_fmt_w_0), "\n", 1ULL);
    #line 6 "sum.den"
        denim_rt_fmt_flush((&denim_fmt_w_0));
        return;
    }

    int main(void) {
        denim_rt_ignore_sigpipe();
        denim_fn_main();
        return 0;
    }

    const char denim_rt_c_hash[] = "da3d4013c7c34b204af926c991094c1b";
    "#);
}

#[test]
fn macos_libsystem_stub_covers_runtime_externs() {
    let tbd_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../lib/targets/macos/libSystem.tbd");
    let tbd = std::fs::read_to_string(&tbd_path)
        .unwrap_or_else(|e| panic!("cannot read {}: {e}", tbd_path.display()));
    let mut stub_symbols = std::collections::HashSet::new();
    if let Some(after) = tbd.split_once("symbols:").map(|(_, s)| s) {
        let trimmed = after.trim().trim_start_matches('[');
        let list = trimmed.split(']').next().unwrap_or("");
        for sym in list.split(',') {
            let sym = sym.trim();
            if !sym.is_empty() {
                stub_symbols.insert(sym.to_string());
            }
        }
    }
    assert!(
        !stub_symbols.is_empty(),
        "parsed zero symbols from {}",
        tbd_path.display()
    );

    let program = r#"
fn main() {
    mut xs := [..]int{1, 2, 3}
    xs.push(4)
    print("xs={xs=} f={1.5 / 3.0}")
    eprint("err")
    if xs.len > 10 {
        panic("boom")
    }
}
"#;
    let c = compile_to_c("macos_stub.den", program);
    // Track preprocessor conditionals for macOS (`__APPLE__` true; `_WIN32`, `__linux__`,
    // `DENIM_LINUX_SYSCALLS` false).
    let mut stack: Vec<bool> = Vec::new();
    let mut missing = Vec::new();
    for line in c.lines() {
        let t = line.trim();
        if let Some(cond) = t.strip_prefix("#if") {
            let active = if cond.contains("__APPLE__") {
                !cond.contains("!defined(__APPLE__)")
            } else {
                !(cond.contains("_WIN32")
                    || cond.contains("DENIM_LINUX_SYSCALLS")
                    || cond.contains("__linux__"))
            };
            stack.push(active);
            continue;
        }
        if let Some(cond) = t.strip_prefix("#elif") {
            if let Some(top) = stack.last_mut() {
                *top = if *top {
                    false
                } else if cond.contains("__APPLE__") {
                    !cond.contains("!defined(__APPLE__)")
                } else {
                    !(cond.contains("_WIN32")
                        || cond.contains("DENIM_LINUX_SYSCALLS")
                        || cond.contains("__linux__"))
                };
            }
            continue;
        }
        if t.starts_with("#else") {
            if let Some(top) = stack.last_mut() {
                *top = !*top;
            }
            continue;
        }
        if t.starts_with("#endif") {
            stack.pop();
            continue;
        }
        if stack.iter().any(|&a| !a) || !t.starts_with("extern ") {
            continue;
        }
        if let Some(name) = extract_c_extern_name(t) {
            let macho = format!("_{name}");
            if !stub_symbols.contains(&macho) {
                missing.push(macho);
            }
        }
    }
    assert!(
        missing.is_empty(),
        "lib/targets/macos/libSystem.tbd is missing runtime symbols: {missing:?}"
    );
}

fn extract_c_extern_name(decl: &str) -> Option<&str> {
    // Handle `extern void (*signal(int, ...))(int);`
    if let Some(rest) = decl.split_once("(*").map(|(_, r)| r) {
        return rest
            .split('(')
            .next()
            .map(str::trim)
            .filter(|s| !s.is_empty());
    }
    // Handle `extern void *(memcpy)(...);` and `extern int (memcmp)(...);`
    if let Some((before, after)) = decl.split_once('(')
        && let Some((inside, rest)) = after.split_once(')')
        && rest.trim_start().starts_with('(')
    {
        let _ = before;
        let name = inside.trim();
        if !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return Some(name);
        }
    }
    // Handle `extern void *malloc(...);`
    let before_paren = decl.split('(').next()?.trim_end();
    before_paren
        .rsplit(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()
        .filter(|s| !s.is_empty())
}

#[test]
fn pure_denim_emitted_c_uses_only_freestanding_headers() {
    let cases = [
        (
            "print_and_alloc.den",
            r#"
fn main() {
    mut xs := [..]int{1, 2, 3}
    xs.push(4)
    print("xs={xs=} f={1.5 / 3.0}")
}
"#,
        ),
        (
            "trap_and_err.den",
            r#"
fn main() -> Result[void, string] {
    xs := [10, 20]
    if xs.len == 0 {
        panic("empty")
    }
    return Err("failed")
}
"#,
        ),
    ];
    let allowed = [
        "#include <float.h>",
        "#include <iso646.h>",
        "#include <limits.h>",
        "#include <stdalign.h>",
        "#include <stdarg.h>",
        "#include <stdbool.h>",
        "#include <stddef.h>",
        "#include <stdint.h>",
        "#include <stdnoreturn.h>",
    ];
    for (name, src) in cases {
        let c = compile_to_c(name, src);
        for line in c.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("#include") {
                assert!(
                    allowed.contains(&trimmed),
                    "{name}: non-freestanding include in emitted C: {trimmed}"
                );
            }
        }
        // Must also compile cleanly with `-nostdlibinc` (only clang's own freestanding headers).
        if clang_available() {
            let dir = CgenTestDir::new("freestanding_check");
            let c_path = dir.path.join("prog.c");
            fs::write(&c_path, &c).expect("write C file");
            let out = Command::new("clang")
                .args([
                    "-std=c11",
                    "-nostdlibinc",
                    "-Wall",
                    "-Wextra",
                    "-Werror",
                    "-pedantic",
                    "-fno-strict-aliasing",
                    "-fsyntax-only",
                ])
                .arg(&c_path)
                .output()
                .expect("run clang");
            assert!(
                out.status.success(),
                "{name}: failed -nostdlibinc syntax check:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }
}
