//! Shared C11 compile/run test harness and C emission snapshots for `proto-cgen`.

mod leaks;
mod m1;
mod m2;
mod m3;
mod traps;

use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

use proto_mir::lower;
use proto_sema::{check, render_errors};

use crate::emit_c;

pub(super) static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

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
) -> (String, proto_prove::ProofSummary) {
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors(file_name, src, &checked.errors)
    );
    let mut mir = lower(file_name, src, &checked.module);
    let (mut summary, cert) = proto_prove::prove_module_with_cert(&mut mir);
    let report = proto_certify::certify_module(&mut mir, &cert);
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
    let check_errs = proto_check::check_module(src, &mut mir);
    assert!(
        check_errs.is_empty(),
        "unexpected check errors in `{file_name}`:\n{check_errs:?}"
    );
    let (_, cert) = proto_prove::prove_module_with_cert(&mut mir);
    let report = proto_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "certify rejected checks in `{file_name}`: {:?}",
        report.rejections
    );
    proto_lower::lower_module(&mut mir, proto_lower::LowerOptions { is_test_build });
    emit_c(&mir)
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

    let pid = std::process::id();
    let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir: PathBuf = std::env::temp_dir().join(format!("proto-cgen-{tag}-{pid}-{seq}"));
    fs::create_dir_all(&dir).expect("create temp dir");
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
    let _ = fs::remove_dir_all(&dir);
    Some(run)
}

pub(super) fn build_and_run_c_mode(tag: &str, c_source: &str, check_leaks: bool) -> Option<Output> {
    if !clang_available() {
        eprintln!("skipping `{tag}`: clang not found");
        return None;
    }

    let pid = std::process::id();
    let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir: PathBuf = std::env::temp_dir().join(format!("proto-cgen-{tag}-{pid}-{seq}"));
    fs::create_dir_all(&dir).expect("create temp dir");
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
        "-fsanitize=undefined,address",
        "-fno-omit-frame-pointer",
    ]);
    if check_leaks {
        clang.arg("-DPROTO_CHECK_LEAKS");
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
    let _ = fs::remove_dir_all(&dir);
    Some(run)
}

#[test]
#[allow(clippy::too_many_lines)]
fn snapshot_emitted_c_for_m1_sum_program() {
    let c = compile_to_c("sum.pk", M1_SUM_PROGRAM);
    insta::assert_snapshot!(c, @r#"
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
    #include <unistd.h>
    #if defined(__has_include)
    #if __has_include(<execinfo.h>)
    #include <execinfo.h>
    #if defined(__APPLE__)
    #include <mach-o/dyld.h>
    #elif __has_include(<dlfcn.h>)
    #include <dlfcn.h>
    #endif
    #endif
    #endif

    static _Noreturn void proto_rt_trap(const char *file, int32_t line, const char *fmt, ...) {
        va_list ap;
        (void)fflush(stdout);
        fprintf(stderr, "%s:%d: trap: ", file, (int)line);
        va_start(ap, fmt);
        vfprintf(stderr, fmt, ap);
        va_end(ap);
        fputc('\n', stderr);
    #if defined(__has_include)
    #if __has_include(<execinfo.h>)
        if (getenv("PROTO_TRAP_FRAMES") != NULL) {
            void *frames[64];
            int n = backtrace(frames, 64);
            uintptr_t base = 0;
    #if defined(__APPLE__)
            base = (uintptr_t)_dyld_get_image_header(0);
    #elif __has_include(<dlfcn.h>)
            static const int proto_rt_anchor = 0;
            Dl_info info;
            if (dladdr(&proto_rt_anchor, &info) != 0) {
                base = (uintptr_t)info.dli_fbase;
            }
    #endif
            fprintf(stderr, "proto-trap-frames: 0x%" PRIxPTR, base);
            for (int i = 0; i < n; i++) {
                fprintf(stderr, " 0x%" PRIxPTR, (uintptr_t)frames[i]);
            }
            fputc('\n', stderr);
        }
    #endif
    #endif
        (void)fflush(stderr);
        exit(1);
    }

    #if !defined(PROTO_NO_OVERFLOW_BUILTINS) && defined(__has_builtin)
    #if __has_builtin(__builtin_add_overflow) && __has_builtin(__builtin_sub_overflow) && __has_builtin(__builtin_mul_overflow)
    #define PROTO_HAS_OVERFLOW_BUILTINS 1
    #endif
    #endif

    static inline intptr_t proto_rt_check_add_int(intptr_t a, intptr_t b, const char *file, int32_t line) {
    #ifdef PROTO_HAS_OVERFLOW_BUILTINS
        intptr_t out = 0;
        if (__builtin_add_overflow(a, b, &out)) { proto_rt_trap(file, line, "%" PRId64 " + %" PRId64 " overflows int", (int64_t)a, (int64_t)b); }
        return out;
    #else
        if ((b > 0 && a > INTPTR_MAX - b) || (b < 0 && a < INTPTR_MIN - b)) { proto_rt_trap(file, line, "%" PRId64 " + %" PRId64 " overflows int", (int64_t)a, (int64_t)b); }
        return (intptr_t)((uintptr_t)a + (uintptr_t)b);
    #endif
    }

    static inline bool proto_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {
        const uint8_t *p = (const uint8_t *)buf;
        size_t total = 0;
        while (total < n) {
            ssize_t w = write(fd, p + total, n - total);
            if (w > 0) {
                total += (size_t)w;
            } else if (w < 0 && errno == EINTR) {
                continue;
            } else {
                if (out_n != NULL) { *out_n = (intptr_t)total; }
                return false;
            }
        }
        if (out_n != NULL) { *out_n = (intptr_t)total; }
        return true;
    }

    typedef struct { char data[1024]; } proto_rt_io_buf;

    typedef struct {
        bool to_fd;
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
    } proto_rt_fmt_writer;
    static inline void proto_rt_fmt_flush(proto_rt_fmt_writer *w) {
        if (!w->to_fd || w->err != 0 || w->slen == 0) { return; }
        intptr_t wrote = 0;
        if (!proto_rt_write_all(w->fd, w->sbuf, w->slen, &wrote)) { w->err = 1; }
        w->written += wrote;
        w->slen = 0;
    }
    static inline proto_rt_fmt_writer proto_rt_fmt_writer_stdout(char *sbuf, size_t scap) {
        proto_rt_fmt_writer w = {0};
        w.to_fd = true;
        w.fd = 1;
        w.sbuf = sbuf;
        w.scap = scap;
        return w;
    }
    static inline void proto_rt_fmt_write_bytes(proto_rt_fmt_writer *w, const char *s, size_t n) {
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
                proto_rt_fmt_flush(w);
                if (w->err != 0) { return; }
                if (n < w->scap) {
                    memcpy(w->sbuf, s, n);
                    w->slen = n;
                    return;
                }
            }
            intptr_t wrote = 0;
            if (!proto_rt_write_all(w->fd, s, n, &wrote)) { w->err = 1; }
            w->written += wrote;
            return;
        }
    }
    static inline void proto_rt_fmt_i64(proto_rt_fmt_writer *w, int64_t v) {
        char tmp[32];
        int n = snprintf(tmp, sizeof(tmp), "%" PRId64, v);
        if (n > 0) { proto_rt_fmt_write_bytes(w, tmp, (size_t)n); }
    }

    static void proto_fn_main(void);

    static void proto_fn_main(void) {
        intptr_t v_total_0 = 0;
        intptr_t v_i_1 = 0;
        intptr_t _t0 = 0;
        bool _t1 = false;
        proto_rt_fmt_writer proto_fmt_w_0 = {0};
        proto_rt_io_buf proto_io_buf = {0};
    #line 2 "sum.pk"
        v_total_0 = 0;
    #line 3 "sum.pk"
        v_i_1 = 0;
    #line 3 "sum.pk"
        _t0 = 10;
    bb1:
    #line 3 "sum.pk"
        _t1 = (v_i_1 < _t0);
    #line 3 "sum.pk"
        if (_t1) { goto bb2; } else { goto bb4; }
    bb2:
    #line 4 "sum.pk"
        v_total_0 = proto_rt_check_add_int(v_total_0, v_i_1, "sum.pk", 4);
    #line 3 "sum.pk"
        v_i_1 = proto_rt_check_add_int(v_i_1, 1, "sum.pk", 3);
        goto bb1;
    bb4:
    #line 6 "sum.pk"
        proto_fmt_w_0 = proto_rt_fmt_writer_stdout(proto_io_buf.data, 1024ULL);
    #line 6 "sum.pk"
        proto_rt_fmt_write_bytes((&proto_fmt_w_0), "sum is ", 7ULL);
    #line 6 "sum.pk"
        proto_rt_fmt_i64((&proto_fmt_w_0), (int64_t)(v_total_0));
    #line 6 "sum.pk"
        proto_rt_fmt_write_bytes((&proto_fmt_w_0), "\n", 1ULL);
    #line 6 "sum.pk"
        proto_rt_fmt_flush((&proto_fmt_w_0));
        return;
    }

    int main(void) {
        proto_fn_main();
        return 0;
    }
    "#);
}
