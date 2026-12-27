//! Shared C11 compile/run test harness and C emission snapshots for `denim-cgen`.

mod leaks;
mod m1;
mod m2;
mod m3;
mod traps;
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
    (emit_c(&mir), summary)
}

pub(super) fn compile_m3_to_c(file_name: &str, src: &str, is_test_build: bool) -> String {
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
    emit_c(&mir)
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
    #if defined(_WIN32) && !defined(_CRT_SECURE_NO_WARNINGS)
    #define _CRT_SECURE_NO_WARNINGS
    #endif
    #if defined(__linux__) && !defined(_GNU_SOURCE)
    #define _GNU_SOURCE
    #endif
    #if !defined(_POSIX_C_SOURCE) && !defined(__APPLE__)
    #define _POSIX_C_SOURCE 200809L
    #endif
    #include <errno.h>
    #include <inttypes.h>
    #include <stdarg.h>
    #include <stdbool.h>
    #include <stddef.h>
    #include <stdint.h>
    #include <stdio.h>
    #include <stdlib.h>
    #include <string.h>
    #include <signal.h>
    #if !defined(_WIN32)
    #include <unistd.h>
    #endif
    #if !defined(_WIN32) && defined(__has_include)
    #if __has_include(<execinfo.h>)
    #include <execinfo.h>
    #if defined(__APPLE__)
    #include <mach-o/dyld.h>
    #elif __has_include(<dlfcn.h>)
    #include <dlfcn.h>
    #endif
    #endif
    #endif

    _Static_assert(sizeof(intptr_t) == 4 || sizeof(intptr_t) == 8, "denim requires 32-bit or 64-bit int");


    static void denim_rt_trap_out(FILE *f, const char *s, size_t n) {
    #if defined(_WIN32)
        if (f == stderr) {
            DWORD wrote = 0;
            (void)dwin_write(GetStdHandle(STD_ERROR_HANDLE), s, (DWORD)n, &wrote);
            return;
        }
    #endif
        (void)fwrite(s, 1, n, f);
    }
    static void denim_rt_trap_at(FILE *f, const char *file, int32_t line) {
        char at[32];
        size_t len = 0;
        while (file[len] != '\0') { len++; }
        int n = snprintf(at, sizeof(at), ":%d: trap: ", (int)line);
        denim_rt_trap_out(f, file, len);
        denim_rt_trap_out(f, at, (size_t)n);
    }
    static void denim_rt_fputs_escaped(FILE *f, const char *s, size_t n) {
        static const char hex[] = "0123456789abcdef";
        for (size_t i = 0; i < n; i++) {
            unsigned char c = (unsigned char)s[i];
            if (c == '\n') { denim_rt_trap_out(f, "\\n", 2); }
            else if (c == '\r') { denim_rt_trap_out(f, "\\r", 2); }
            else if (c == '\t') { denim_rt_trap_out(f, "\\t", 2); }
            else if (c == '\0') { denim_rt_trap_out(f, "\\0", 2); }
            else if (c < 0x20 || c == 0x7f) {
                char esc[4];
                esc[0] = '\\'; esc[1] = 'x'; esc[2] = hex[c >> 4]; esc[3] = hex[c & 0xf];
                denim_rt_trap_out(f, esc, 4);
            } else {
                denim_rt_trap_out(f, s + i, 1);
            }
        }
    }
    static _Noreturn void denim_rt_trap(const char *file, int32_t line, int32_t check_id, const char *fmt, ...) {
        va_list ap, ap2;
        (void)fflush(stdout);
    #if defined(_WIN32)
        /* The wide forms, for a temporary folder whose name is not in the code page. */
        const wchar_t *tf_path = _wgetenv(L"DENIM_TRAP_FILE");
        FILE *tf = (tf_path != NULL && tf_path[0] != L'\0') ? _wfopen(tf_path, L"w") : NULL;
    #else
        const char *tf_path = getenv("DENIM_TRAP_FILE");
        FILE *tf = (tf_path != NULL && tf_path[0] != '\0') ? fopen(tf_path, "w") : NULL;
    #endif
        denim_rt_trap_at(stderr, file, line);
        if (tf != NULL) { denim_rt_trap_at(tf, file, line); }
        char sbuf[512];
        va_start(ap, fmt);
        va_copy(ap2, ap);
        int need = vsnprintf(sbuf, sizeof(sbuf), fmt, ap);
        va_end(ap);
        if (need >= 0 && (size_t)need < sizeof(sbuf)) {
            denim_rt_fputs_escaped(stderr, sbuf, (size_t)need);
            if (tf != NULL) { denim_rt_fputs_escaped(tf, sbuf, (size_t)need); }
        } else if (need > 0) {
            char *hbuf = (char *)malloc((size_t)need + 1);
            if (hbuf != NULL) {
                (void)vsnprintf(hbuf, (size_t)need + 1, fmt, ap2);
                denim_rt_fputs_escaped(stderr, hbuf, (size_t)need);
                if (tf != NULL) { denim_rt_fputs_escaped(tf, hbuf, (size_t)need); }
                free(hbuf);
            } else {
                denim_rt_fputs_escaped(stderr, sbuf, sizeof(sbuf) - 1);
                if (tf != NULL) { denim_rt_fputs_escaped(tf, sbuf, sizeof(sbuf) - 1); }
            }
        }
        va_end(ap2);
        denim_rt_trap_out(stderr, "\n", 1);
        if (tf != NULL) { denim_rt_trap_out(tf, "\n", 1); }
        FILE *meta = (tf != NULL) ? tf : (getenv("DENIM_TRAP_FRAMES") != NULL ? stderr : NULL);
        if (meta != NULL) {
            if (check_id > 0) {
                fprintf(meta, "denim-trap-check: %d\n", (int)check_id);
            }
    #if defined(_WIN32)
            void *frames[62];
            int n = (int)RtlCaptureStackBackTrace(0, 62, frames, NULL);
            uintptr_t base = (uintptr_t)GetModuleHandleW(NULL);
            fprintf(meta, "denim-trap-frames: 0x%" PRIxPTR, base);
            for (int i = 0; i < n; i++) {
                fprintf(meta, " 0x%" PRIxPTR, (uintptr_t)frames[i]);
            }
            fputc('\n', meta);
    #elif defined(__has_include)
    #if __has_include(<execinfo.h>)
            void *frames[64];
            int n = backtrace(frames, 64);
            uintptr_t base = 0;
    #if defined(__APPLE__)
            base = (uintptr_t)_dyld_get_image_header(0);
    #elif __has_include(<dlfcn.h>)
            static const int denim_rt_anchor = 0;
            Dl_info info;
            if (dladdr(&denim_rt_anchor, &info) != 0) {
                base = (uintptr_t)info.dli_fbase;
            }
    #endif
            fprintf(meta, "denim-trap-frames: 0x%" PRIxPTR, base);
            for (int i = 0; i < n; i++) {
                fprintf(meta, " 0x%" PRIxPTR, (uintptr_t)frames[i]);
            }
            fputc('\n', meta);
    #endif
    #endif
        }
        if (tf != NULL) { (void)fclose(tf); }
        (void)fflush(stderr);
        exit(70);
    }

    #if !defined(DENIM_NO_OVERFLOW_BUILTINS) && defined(__has_builtin)
    #if __has_builtin(__builtin_add_overflow) && __has_builtin(__builtin_sub_overflow) && __has_builtin(__builtin_mul_overflow)
    #define DENIM_HAS_OVERFLOW_BUILTINS 1
    #endif
    #endif

    static inline intptr_t denim_rt_check_add_int(intptr_t a, intptr_t b, const char *file, int32_t line, int32_t check_id) {
    #ifdef DENIM_HAS_OVERFLOW_BUILTINS
        intptr_t out = 0;
        if (__builtin_add_overflow(a, b, &out)) { denim_rt_trap(file, line, check_id, "%" PRId64 " + %" PRId64 " overflows int", (int64_t)a, (int64_t)b); }
        return out;
    #else
        if ((b > 0 && a > INTPTR_MAX - b) || (b < 0 && a < INTPTR_MIN - b)) { denim_rt_trap(file, line, check_id, "%" PRId64 " + %" PRId64 " overflows int", (int64_t)a, (int64_t)b); }
        return (intptr_t)((uintptr_t)a + (uintptr_t)b);
    #endif
    }

    static inline void denim_rt_ignore_sigpipe(void) {
    #ifdef SIGPIPE
        (void)signal(SIGPIPE, SIG_IGN);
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
    #else
    static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {
        const uint8_t *p = (const uint8_t *)buf;
        size_t total = 0;
        while (total < n) {
            ssize_t w = write(fd, p + total, n - total);
            if (w > 0) {
                total += (size_t)w;
            } else if (w < 0 && errno == EINTR) {
                continue;
            } else {
                int err = errno;
                if (out_n != NULL) { *out_n = (intptr_t)total; }
                return err == EPIPE ? 2 : 1;
            }
        }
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
    #ifdef SIGPIPE
        (void)signal(SIGPIPE, SIG_DFL);
        (void)raise(SIGPIPE);
    #endif
        _exit(141);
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
        int n = snprintf(tmp, sizeof(tmp), "%" PRId64, v);
        if (n > 0) { denim_rt_fmt_write_bytes(w, tmp, (size_t)n); }
    }

    static void denim_fn_main(void);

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
        v_total_0 = denim_rt_check_add_int(v_total_0, v_i_1, "sum.den", 4, 0);
    #line 3 "sum.den"
        v_i_1 = denim_rt_check_add_int(v_i_1, 1, "sum.den", 3, 0);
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

    const char denim_rt_c_hash[] = "5c917e98bf8ca1629f26e290f6d2c355";
    "#);
}
