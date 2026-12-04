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
fn main(env: Env) {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    env.out.print(\"sum is {total}\")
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
    let summary = proto_prove::prove_module(&mut mir);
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
    let _ = proto_prove::prove_module(&mut mir);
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

pub(super) fn build_and_run_c_mode(
    tag: &str,
    c_source: &str,
    check_leaks: bool,
) -> Option<Output> {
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
fn snapshot_emitted_c_for_m1_sum_program() {
    let c = compile_to_c("sum.pk", M1_SUM_PROGRAM);
    insta::assert_snapshot!(c, @r#"
    #include <inttypes.h>
    #include <stdbool.h>
    #include <stdint.h>
    #include <stdio.h>
    #include <stdlib.h>

    static _Noreturn void proto_rt_trap(const char *file, int32_t line, const char *msg) {
        fprintf(stderr, "%s:%d: trap: %s\n", file, (int)line, msg);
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
        if (__builtin_add_overflow(a, b, &out)) { proto_rt_trap(file, line, "integer overflow"); }
        return out;
    #else
        if ((b > 0 && a > INTPTR_MAX - b) || (b < 0 && a < INTPTR_MIN - b)) { proto_rt_trap(file, line, "integer overflow"); }
        return (intptr_t)((uintptr_t)a + (uintptr_t)b);
    #endif
    }

    typedef struct { uint8_t _unused; } proto_rt_Env;

    static void proto_fn_main(proto_rt_Env p_env);

    static void proto_fn_main(proto_rt_Env p_env) {
        (void)p_env;
        intptr_t v_total_1 = 0;
        intptr_t v_i_2 = 0;
        intptr_t _t0 = 0;
        bool _t1 = false;
        v_total_1 = 0;
        v_i_2 = 0;
        _t0 = 10;
    bb1:
        _t1 = (v_i_2 < _t0);
        if (_t1) { goto bb2; } else { goto bb4; }
    bb2:
        v_total_1 = proto_rt_check_add_int(v_total_1, v_i_2, "sum.pk", 4);
        v_i_2 = proto_rt_check_add_int(v_i_2, 1, "sum.pk", 3);
        goto bb1;
    bb4:
        printf("sum is %" PRIdPTR "\n", v_total_1);
        return;
    }

    int main(void) {
        proto_rt_Env env = {0};
        proto_fn_main(env);
        return 0;
    }
    "#);
}
