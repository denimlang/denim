use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

use proto_mir::lower;
use proto_sema::{check, render_errors};

use crate::emit_c;

static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

const M1_SUM_PROGRAM: &str = "\
fn main(env: Env) {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    env.out.print(\"sum is {total}\")
}
";

fn compile_to_c(file_name: &str, src: &str) -> String {
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors(file_name, src, &checked.errors)
    );
    let mir = lower(file_name, src, &checked.module);
    emit_c(&mir)
}

fn clang_available() -> bool {
    Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success())
}

fn build_and_run_c(tag: &str, c_source: &str) -> Option<Output> {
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

#[test]
fn snapshot_emitted_c_for_m1_sum_program() {
    let c = compile_to_c("sum.pk", M1_SUM_PROGRAM);
    insta::assert_snapshot!(c, @r#"
    #include <inttypes.h>
    #include <stdbool.h>
    #include <stdint.h>
    #include <stdio.h>
    #include <stdlib.h>

    static void proto_rt_trap(const char *file, int32_t line, const char *msg) {
        fprintf(stderr, "%s:%d: trap: %s\n", file, (int)line, msg);
        exit(1);
    }

    static inline void proto_rt_check_add_int(int32_t a, int32_t b, const char *file, int32_t line) {
        int32_t out = 0;
        if (__builtin_add_overflow(a, b, &out)) { proto_rt_trap(file, line, "integer overflow"); }
    }

    typedef struct { uint8_t _unused; } proto_rt_Env;

    static void proto_fn_main(proto_rt_Env p_env);

    static void proto_fn_main(proto_rt_Env p_env) {
        (void)p_env;
        int32_t v_total_1;
        int32_t v_i_2;
        int32_t _t0;
        bool _t1;
        v_total_1 = 0;
        v_i_2 = 0;
        _t0 = 10;
    bb1:
        _t1 = (v_i_2 < _t0);
        if (_t1) { goto bb2; } else { goto bb4; }
    bb2:
        proto_rt_check_add_int(v_total_1, v_i_2, "sum.pk", 4);
        v_total_1 = (int32_t)((uint32_t)v_total_1 + (uint32_t)v_i_2);
        proto_rt_check_add_int(v_i_2, 1, "sum.pk", 3);
        v_i_2 = (int32_t)((uint32_t)v_i_2 + (uint32_t)1);
        goto bb1;
    bb4:
        printf("sum is %" PRId32 "\n", v_total_1);
        return;
    }

    int main(void) {
        proto_rt_Env env = {0};
        proto_fn_main(env);
        return 0;
    }
    "#);
}

#[test]
fn end_to_end_m1_sum_program_outputs_sum_is_45() {
    let c = compile_to_c("sum.pk", M1_SUM_PROGRAM);
    let Some(out) = build_and_run_c("sum", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program exited with {:?}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "sum is 45\n");
}

#[test]
fn end_to_end_m1_features_structs_views_wrapping_widening_and_loops() {
    let src = "\
const BASE = 10

struct Reader {
    hold: u32
    pos: int
}

impl Reader {
    fn new() -> Reader {
        return Reader{}
    }

    fn feed(mut self, input: []u8, count: int) {
        self.hold |= input[self.pos] << count
        self.pos += 1
    }

    fn get(self) -> u32 {
        return self.hold
    }
}

fn double_all(mut xs: []int) {
    for mut x in xs {
        x *= 2
    }
}

fn sum_view(xs: []int) -> int {
    mut s := 0
    for x in xs {
        s += x
    }
    return s
}

fn inc(mut n: int) {
    n += 1
}

fn fnv1a(bytes: []u8) -> u32 {
    mut h := w32(2166136261)
    for b in bytes {
        h = (h ^ b) * 16777619
    }
    return u32(h)
}

fn main(env: Env) {
    mut r := Reader.new()
    bytes := [u8(0x34), u8(0x12)]
    r.feed(bytes, 0)
    r.feed(bytes, 8)

    mut arr := [1, 2, 3, 4]
    double_all(mut arr)
    mid := sum_view(arr[1..3])

    mut n := BASE
    inc(mut n)

    mut w := w16(65535)
    w = w * w16(65535)

    mut inc_sum := 0
    for i in 1..=5 {
        inc_sum += i
    }

    h := fnv1a([u8(97), u8(98)])
    ok := (r.get() == u32(0x1234)) && (mid == 10)
    env.out.print(\"hold={r.get()} mid={mid} n={n} w={w} inc={inc_sum} hash={h} ok={ok} 100%\")
}
";
    let c = compile_to_c("features.pk", src);
    let Some(out) = build_and_run_c("features", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    // 0x1234 = 4660; arr doubled = [2, 4, 6, 8], arr[1..3] sum = 10; n = 11;
    // (65535 * 65535) mod 65536 = 1; 1+2+3+4+5 = 15; fnv1a("ab") = 1294271946
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "hold=4660 mid=10 n=11 w=1 inc=15 hash=1294271946 ok=true 100%\n"
    );
}

#[test]
fn end_to_end_runtime_trap_overflow_reports_file_and_line() {
    let src = "\
fn add(a: int, b: int) -> int {
    return a + b
}

fn main(env: Env) {
    res := add(2147483647, 1)
    env.out.print(\"{res}\")
}
";
    let c = compile_to_c("overflow.pk", src);
    let Some(out) = build_and_run_c("trap-overflow", &c) else {
        return;
    };
    assert!(!out.status.success(), "expected runtime overflow trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("overflow.pk:2: trap: integer overflow"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn end_to_end_runtime_trap_bounds_reports_file_and_line() {
    let src = "\
fn at(xs: []int, idx: int) -> int {
    return xs[idx]
}

fn main(env: Env) {
    arr := [10, 20, 30]
    res := at(arr, 3)
    env.out.print(\"{res}\")
}
";
    let c = compile_to_c("bounds.pk", src);
    let Some(out) = build_and_run_c("trap-bounds", &c) else {
        return;
    };
    assert!(!out.status.success(), "expected runtime bounds trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("bounds.pk:2: trap: array index out of bounds"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn end_to_end_runtime_trap_div_zero_reports_file_and_line() {
    let src = "\
fn divide(a: int, b: int) -> int {
    return a / b
}

fn main(env: Env) {
    res := divide(10, 0)
    env.out.print(\"{res}\")
}
";
    let c = compile_to_c("divzero.pk", src);
    let Some(out) = build_and_run_c("trap-divzero", &c) else {
        return;
    };
    assert!(!out.status.success(), "expected runtime div-by-zero trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("divzero.pk:2: trap: division by zero"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn end_to_end_runtime_trap_shl_unsigned_overflow() {
    let src = "\
fn shift_u8(a: u8, n: int) -> u8 {
    return a << n
}

fn main(env: Env) {
    res := shift_u8(u8(200), 1)
    env.out.print(\"{res}\")
}
";
    let c = compile_to_c("shl_u8.pk", src);
    let Some(out) = build_and_run_c("trap-shl-u8", &c) else {
        return;
    };
    assert!(!out.status.success(), "expected runtime u8 shift overflow trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("shl_u8.pk:2: trap: integer overflow"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn end_to_end_runtime_trap_shl_signed_overflow() {
    let src = "\
fn shift_int(a: int, n: int) -> int {
    return a << n
}

fn main(env: Env) {
    res := shift_int(1, 31)
    env.out.print(\"{res}\")
}
";
    let c = compile_to_c("shl_int.pk", src);
    let Some(out) = build_and_run_c("trap-shl-int", &c) else {
        return;
    };
    assert!(!out.status.success(), "expected runtime int shift overflow trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("shl_int.pk:2: trap: integer overflow"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn end_to_end_runtime_shl_wrapping_and_valid_boundaries() {
    let src = "\
fn shift_w8(a: w8, n: int) -> w8 {
    return a << n
}

fn shift_w32(a: w32, n: int) -> w32 {
    return a << n
}

fn shift_u8(a: u8, n: int) -> u8 {
    return a << n
}

fn shift_int(a: int, n: int) -> int {
    return a << n
}

fn main(env: Env) {
    a := shift_w8(w8(200), 1)
    b := shift_w32(w32(1), 31)
    c := shift_u8(u8(127), 1)
    d := shift_int(-1, 31)
    e := shift_int(1, 30)
    env.out.print(\"a={a} b={b} c={c} d={d} e={e}\")
}
";
    let c = compile_to_c("shl_ok.pk", src);
    let Some(out) = build_and_run_c("shl-ok", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "a=144 b=2147483648 c=254 d=-2147483648 e=1073741824\n"
    );
}

#[test]
fn end_to_end_user_functions_do_not_collide_with_runtime_helpers() {
    let src = "\
fn add_int(a: int, b: int) -> int {
    return a + b
}

fn shl_int(a: int, n: int) -> int {
    return a << n
}

fn trap(x: int) -> int {
    return x + 1
}

fn main(env: Env) {
    a := add_int(20, 22)
    b := shl_int(3, 4)
    c := trap(99)
    env.out.print(\"a={a} b={b} c={c}\")
}
";
    let c = compile_to_c("no_collision.pk", src);
    let Some(out) = build_and_run_c("no-collision", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "a=42 b=48 c=100\n");
}
