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

    static inline void proto_rt_check_add_int(intptr_t a, intptr_t b, const char *file, int32_t line) {
        intptr_t out = 0;
        if (__builtin_add_overflow(a, b, &out)) { proto_rt_trap(file, line, "integer overflow"); }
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
        proto_rt_check_add_int(v_total_1, v_i_2, "sum.pk", 4);
        v_total_1 = (intptr_t)((uintptr_t)v_total_1 + (uintptr_t)v_i_2);
        proto_rt_check_add_int(v_i_2, 1, "sum.pk", 3);
        v_i_2 = (intptr_t)((uintptr_t)v_i_2 + (uintptr_t)1);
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
    // Fixed-width i32 overflows at 32 bits on every target.
    let src_i32 = "\
fn add(a: i32, b: i32) -> i32 {
    return a + b
}

fn main(env: Env) {
    res := add(i32(2147483647), i32(1))
    env.out.print(\"{res}\")
}
";
    let c_i32 = compile_to_c("overflow_i32.pk", src_i32);
    if let Some(out) = build_and_run_c("trap-overflow-i32", &c_i32) {
        assert!(!out.status.success(), "expected runtime i32 overflow trap");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("overflow_i32.pk:2: trap: integer overflow"),
            "unexpected stderr: {stderr}"
        );
    }

    // Pointer-sized `int` overflows at the real target `intptr_t` width.
    let src_int = "\
fn double(x: int) -> int {
    return x + x
}

fn main(env: Env) {
    mut v := 1
    for _ in 0..70 {
        v = double(v)
    }
    env.out.print(\"{v}\")
}
";
    let c_int = compile_to_c("overflow_int.pk", src_int);
    if let Some(out) = build_and_run_c("trap-overflow-int", &c_int) {
        assert!(!out.status.success(), "expected runtime int overflow trap");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("overflow_int.pk:2: trap: integer overflow"),
            "unexpected stderr: {stderr}"
        );
    }

    if cfg!(target_pointer_width = "64") {
        // On 64-bit targets, `int` is 64-bit `intptr_t` so 2147483647 + 1 succeeds.
        let src_64 = "\
fn add(a: int, b: int) -> int {
    return a + b
}

fn main(env: Env) {
    res := add(2147483647, 1)
    env.out.print(\"{res}\")
}
";
        let c_64 = compile_to_c("int_64bit.pk", src_64);
        if let Some(out) = build_and_run_c("int-64bit", &c_64) {
            assert!(
                out.status.success(),
                "expected 64-bit int add to succeed, stderr: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert_eq!(String::from_utf8_lossy(&out.stdout), "2147483648\n");
        }
    }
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
    let src_i32 = "\
fn shift_i32(a: i32, n: int) -> i32 {
    return a << n
}

fn main(env: Env) {
    res := shift_i32(i32(1), 31)
    env.out.print(\"{res}\")
}
";
    let c_i32 = compile_to_c("shl_i32.pk", src_i32);
    if let Some(out) = build_and_run_c("trap-shl-i32", &c_i32) {
        assert!(!out.status.success(), "expected runtime i32 shift overflow trap");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("shl_i32.pk:2: trap: integer overflow"),
            "unexpected stderr: {stderr}"
        );
    }

    // Pointer-sized `int` traps `<<` overflow at the real `intptr_t` width.
    let src_int = "\
fn shift_int(a: int, n: int) -> int {
    return a << n
}

fn main(env: Env) {
    mut last := 0
    for n in 0..70 {
        last = shift_int(1, n)
    }
    env.out.print(\"{last}\")
}
";
    let c_int = compile_to_c("shl_int.pk", src_int);
    if let Some(out) = build_and_run_c("trap-shl-int", &c_int) {
        assert!(!out.status.success(), "expected runtime int shift overflow trap");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("shl_int.pk:2: trap: integer overflow"),
            "unexpected stderr: {stderr}"
        );
    }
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

#[test]
fn end_to_end_m2_enums_and_match() {
    let src = "\
enum Color {
    Red
    Green
    Blue
}

enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

impl Shape {
    fn area(self) -> int {
        return switch self {
        case Shape.Point: 0
        case Shape.Circle(r): r * r * 3
        case Shape.Rect(w, h): w * h
        }
    }
}

fn color_code(c: Color) -> int {
    switch c {
    case Color.Red:
        return 1
    case Color.Green:
        return 2
    default:
        return 3
    }
}

fn main(env: Env) {
    p := Shape.Point
    c := Shape.Circle(4)
    r := Shape.Rect(3, 5)
    same := Color.Green == Color.Green
    diff := Color.Red != Color.Blue
    eq_shape := r == Shape.Rect(3, 5)
    neq_shape := r != Shape.Rect(3, 6)
    env.out.print(\"p={p.area()} c={c.area()} r={r.area()} col={color_code(Color.Blue)} flags={same},{diff},{eq_shape},{neq_shape}\")
}
";
    let c = compile_to_c("enums.pk", src);
    let Some(out) = build_and_run_c("m2-enums", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "p=0 c=48 r=15 col=3 flags=true,true,true,true\n"
    );
}

#[test]
fn end_to_end_m2_option_result_try_and_void_ok() {
    let src = "\
enum MathErr {
    DivZero
    Negative(v: int)
}

fn find(xs: []int, target: int) -> Option[int] {
    for i in 0..xs.len {
        if xs[i] == target {
            return Some(i)
        }
    }
    return None
}

fn find_plus_ten(xs: []int, target: int) -> Option[int] {
    idx := find(xs, target)?
    return Some(idx + 10)
}

fn check_non_neg(x: int) -> Result[void, MathErr] {
    if x < 0 {
        return Err(MathErr.Negative(x))
    }
    return Ok()
}

fn safe_div(a: int, b: int) -> Result[int, MathErr] {
    check_non_neg(a)?
    if b == 0 {
        return Err(MathErr.DivZero)
    }
    return Ok(a / b)
}

fn describe_res(r: Result[int, MathErr]) -> int {
    return switch r {
    case Ok(v): v
    case Err(e): switch e {
        case MathErr.DivZero: -1
        case MathErr.Negative(v): v
    }
    }
}

fn main(env: Env) {
    arr := [5, 15, 25]
    a := switch find_plus_ten(arr, 15) {
    case Some(v): v
    case None: -1
    }
    b := switch find_plus_ten(arr, 99) {
    case Some(v): v
    case None: -1
    }
    r1 := describe_res(safe_div(20, 4))
    r2 := describe_res(safe_div(20, 0))
    r3 := describe_res(safe_div(-7, 2))
    _ := check_non_neg(-9)
    env.out.print(\"a={a} b={b} r1={r1} r2={r2} r3={r3}\")
}
";
    let c = compile_to_c("try_opt_res.pk", src);
    let Some(out) = build_and_run_c("m2-try", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "a=11 b=-1 r1=5 r2=-1 r3=-7\n"
    );
}

#[test]
fn end_to_end_m2_or_default_and_or_blocks() {
    let src = "\
enum InnerErr {
    Bad(n: int)
}

enum OuterErr {
    Wrapped(code: int)
}

fn maybe(flag: bool) -> Option[int] {
    if flag {
        return Some(7)
    }
    return None
}

fn parse_pos(x: int) -> Result[int, InnerErr] {
    if x <= 0 {
        return Err(InnerErr.Bad(x))
    }
    return Ok(x * 10)
}

fn convert_err(x: int) -> Result[int, OuterErr] {
    v := parse_pos(x) or e {
        switch e {
        case InnerErr.Bad(n):
            return Err(OuterErr.Wrapped(n - 100))
        }
    }
    return Ok(v)
}

fn early_opt(flag: bool) -> int {
    v := maybe(flag) or {
        return -42
    }
    return v + 1
}

fn main(env: Env) {
    d1 := maybe(true) or 99
    d2 := maybe(false) or 99
    e1 := early_opt(true)
    e2 := early_opt(false)

    mut sum := 0
    mut errs := 0
    for i in -1..=2 {
        val := parse_pos(i) or _ {
            errs += 1
            continue
        }
        sum += val
    }

    conv := switch convert_err(-3) {
    case Ok(v): v
    case Err(e): switch e {
        case OuterErr.Wrapped(c): c
    }
    }

    env.out.print(\"d={d1},{d2} e={e1},{e2} sum={sum} errs={errs} conv={conv}\")
}
";
    let c = compile_to_c("or_forms.pk", src);
    let Some(out) = build_and_run_c("m2-or", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "d=7,99 e=8,-42 sum=30 errs=2 conv=-103\n"
    );
}

#[test]
fn end_to_end_m2_panic_traps_with_file_and_line() {
    let src = "\
fn check(x: int) -> int {
    if x < 0 {
        panic(\"bad value: {x}\")
    }
    return x
}

fn main(env: Env) {
    v := check(-5)
    env.out.print(\"{v}\")
}
";
    let c = compile_to_c("panic_test.pk", src);
    let Some(out) = build_and_run_c("m2-panic", &c) else {
        return;
    };
    assert!(!out.status.success(), "expected runtime panic trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("panic_test.pk:3: trap: bad value: -5"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn end_to_end_m2_or_panic_ok_and_trap() {
    let ok_src = "\
fn parse_pos(x: int) -> Result[int, int] {
    if x < 0 {
        return Err(x)
    }
    return Ok(x)
}

fn unwrap_or_panic(x: int) -> int {
    v := parse_pos(x) or e {
        panic(\"bad: {e}\")
    }
    return v
}

fn unwrap_or_static_panic(x: int) -> int {
    v := parse_pos(x) or _ {
        panic(\"negative\")
    }
    return v
}

fn main(env: Env) {
    a := unwrap_or_panic(42)
    b := unwrap_or_static_panic(7)
    env.out.print(\"a={a} b={b}\")
}
";
    let c_ok = compile_to_c("or_panic_ok.pk", ok_src);
    if let Some(out) = build_and_run_c("m2-or-panic-ok", &c_ok) {
        assert!(
            out.status.success(),
            "program failed:\nstderr: {}\nC:\n{c_ok}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "a=42 b=7\n");
    }

    let trap_src = "\
fn parse_pos(x: int) -> Result[int, int] {
    if x < 0 {
        return Err(x)
    }
    return Ok(x)
}

fn main(env: Env) {
    v := parse_pos(-7) or e {
        panic(\"bad: {e}\")
    }
    env.out.print(\"{v}\")
}
";
    let c_trap = compile_to_c("or_panic_trap.pk", trap_src);
    if let Some(out) = build_and_run_c("m2-or-panic-trap", &c_trap) {
        assert!(!out.status.success(), "expected runtime panic trap");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("or_panic_trap.pk:10: trap: bad: -7"),
            "unexpected stderr: {stderr}"
        );
    }
}

#[test]
fn end_to_end_m2_unused_match_binding_and_try_followed_by_print() {
    let src = "\
enum Shape {
    Point
    Rect(w: int, h: int)
}

fn f(ok: bool) -> Result[int, string] {
    if ok {
        return Ok(42)
    }
    return Err(\"nope\")
}

fn run(env: Env, ok: bool) -> Result[void, string] {
    x := f(ok)?
    env.out.print(\"x={x}\")
    return Ok()
}

fn width_only(s: Shape) -> int {
    return switch s {
    case Shape.Point: 0
    case Shape.Rect(w, _): w
    }
}

fn is_some(o: Option[int]) -> bool {
    return switch o {
    case Some(_): true
    case None: false
    }
}

fn main(env: Env) {
    _ := run(env, true)
    _ := run(env, false)
    w := width_only(Shape.Rect(9, 99))
    has := is_some(Some(123))
    mut ticks := 0
    for _ in 0..3 {
        ticks += 1
    }
    env.out.print(\"w={w} has={has} ticks={ticks}\")
}
";
    let c = compile_to_c("try_print_wildcard.pk", src);
    let Some(out) = build_and_run_c("m2-try-print-wildcard", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "x=42\nw=9 has=true ticks=3\n"
    );
}

#[test]
fn end_to_end_m2_nested_patterns() {
    let src = "\
enum E {
    Empty
    Bad(code: int)
}

enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

fn score_result(r: Result[int, E]) -> int {
    return switch r {
    case Ok(v): v
    case Err(E.Empty): -1
    case Err(E.Bad(c)): -c
    }
}

fn shape_area(o: Option[Shape]) -> int {
    switch o {
    case Some(Shape.Rect(w, h)):
        return w * h
    case Some(Shape.Circle(r)):
        return r * r * 3
    case Some(Shape.Point):
        return 1
    case None:
        return 0
    }
}

fn main(env: Env) {
    r1 := score_result(Ok(10))
    r2 := score_result(Err(E.Empty))
    r3 := score_result(Err(E.Bad(7)))
    s1 := shape_area(Some(Shape.Rect(4, 6)))
    s2 := shape_area(Some(Shape.Circle(3)))
    s3 := shape_area(Some(Shape.Point))
    s4 := shape_area(None)
    env.out.print(\"r={r1},{r2},{r3} s={s1},{s2},{s3},{s4}\")
}
";
    let c = compile_to_c("nested_patterns.pk", src);
    let Some(out) = build_and_run_c("m2-nested-patterns", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "r=10,-1,-7 s=24,27,1,0\n"
    );
}

#[test]
fn end_to_end_unused_functions_and_consts_are_omitted_from_c() {
    let src = "\
const UNUSED_CONST = 999
const USED_CONST = 40

struct Boxed {
    v: int
}

impl Boxed {
    fn unused_method(self) -> int {
        return self.v + UNUSED_CONST
    }

    fn value(self) -> int {
        return self.v
    }
}

fn never_called(x: int) -> int {
    return x + UNUSED_CONST
}

fn helper(x: int) -> int {
    return x + USED_CONST
}

fn main(env: Env) {
    b := Boxed{ v: 2 }
    res := helper(b.value())
    env.out.print(\"res={res}\")
}
";
    let c = compile_to_c("unused_fn.pk", src);
    assert!(
        !c.contains("proto_fn_never_called"),
        "unused function should not be emitted:\n{c}"
    );
    assert!(
        !c.contains("unused_method"),
        "unused method should not be emitted:\n{c}"
    );
    assert!(
        !c.contains("proto_c_UNUSED_CONST"),
        "unused const should not be emitted:\n{c}"
    );
    let Some(out) = build_and_run_c("unused-fn", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "res=42\n");
}

#[test]
fn end_to_end_int_conversions_check_real_intptr_size() {
    let src = "\
fn roundtrip(a: int, b: i64, c: u32) -> int {
    x := i32(a)
    y := u32(a)
    z := int(b) + int(c)
    return int(x) + int(y) + z
}

fn main(env: Env) {
    r := roundtrip(10, i64(20), u32(30))
    env.out.print(\"r={r}\")
}
";
    let c = compile_to_c("int_conv.pk", src);
    if let Some(out) = build_and_run_c("int-conv-ok", &c) {
        assert!(
            out.status.success(),
            "program failed:\nstderr: {}\nC:\n{c}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "r=70\n");
    }

    if cfg!(target_pointer_width = "64") {
        // On 64-bit targets, `int` can exceed `i32::MAX` and `i32(x)` must trap.
        let trap_src = "\
fn narrow(x: int) -> i32 {
    return i32(x)
}

fn add(a: int, b: int) -> int {
    return a + b
}

fn main(env: Env) {
    big := add(2147483647, 10)
    v := narrow(big)
    env.out.print(\"{v}\")
}
";
        let c_trap = compile_to_c("int_to_i32_trap.pk", trap_src);
        if let Some(out) = build_and_run_c("int-to-i32-trap", &c_trap) {
            assert!(!out.status.success(), "expected int->i32 conversion trap");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains("int_to_i32_trap.pk:2: trap: integer conversion out of range"),
                "unexpected stderr: {stderr}"
            );
        }
    }
}

fn compile_to_c_proved(file_name: &str, src: &str) -> (String, proto_prove::ProofSummary) {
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

#[test]
fn end_to_end_proved_checks_disappear_from_emitted_c_and_run_cleanly() {
    let src = "\
fn bsearch(a: []int, target: int) -> int {
    mut lo := 0
    mut hi := a.len
    for lo < hi {
        mid := lo + (hi - lo) / 2
        v := a[mid]
        if v == target {
            return mid
        } else if v < target {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return -1
}

fn sum_bytes(xs: []u8) -> w64 {
    mut total := w64(0)
    for i in 0..xs.len {
        total += xs[i]
    }
    return total
}

fn main(env: Env) {
    arr := [10, 20, 30, 40, 50]
    idx := bsearch(arr, 40)
    miss := bsearch(arr, 25)
    bytes := [u8(5), u8(10), u8(15)]
    tot := sum_bytes(bytes)
    env.out.print(\"idx={idx} miss={miss} tot={tot}\")
}
";
    let unproved_c = compile_to_c("proved_clean.pk", src);
    let (proved_c, summary) = compile_to_c_proved("proved_clean.pk", src);

    assert!(summary.total_checks >= 6);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected every check proved: {:#?}",
        summary.entries
    );
    // Unproved C has trap and check helpers; proved C has NONE of them!
    assert!(unproved_c.contains("proto_rt_check_bounds"));
    assert!(unproved_c.contains("proto_rt_trap"));
    assert!(
        !proved_c.contains("proto_rt_check_"),
        "proved C should contain no runtime check helpers:\n{proved_c}"
    );
    assert!(
        !proved_c.contains("proto_rt_trap"),
        "proved C with 0 runtime checks should omit proto_rt_trap:\n{proved_c}"
    );
    assert!(
        !proved_c.contains("#include <stdlib.h>"),
        "proved C with no traps should omit <stdlib.h>:\n{proved_c}"
    );

    if let (Some(out_u), Some(out_p)) = (
        build_and_run_c("proved-clean-off", &unproved_c),
        build_and_run_c("proved-clean-on", &proved_c),
    ) {
        assert!(out_u.status.success());
        assert!(out_p.status.success());
        assert_eq!(out_u.stdout, out_p.stdout);
        assert_eq!(
            String::from_utf8_lossy(&out_p.stdout),
            "idx=3 miss=-1 tot=30\n"
        );
    }
}

#[test]
fn end_to_end_prover_on_vs_off_differential_soundness_and_traps() {
    // 1. Successful program mixing proved checks, unproved checks, and unreachable panic.
    let ok_src = "\
fn dead_panic_demo(x: int) -> int {
    if x >= 0 {
        if x < 0 {
            panic(\"impossible: {x}\")
        }
        return x
    }
    return 0
}

fn countdown_sum(a: []int) -> int {
    mut i := a.len
    mut acc := 0
    for i > 0 {
        i -= 1
        acc += a[i]
    }
    return acc
}

fn main(env: Env) {
    arr := [1, 2, 3, 4]
    s := countdown_sum(arr)
    d := dead_panic_demo(s)
    env.out.print(\"s={s} d={d}\")
}
";
    let c_off = compile_to_c("diff_ok.pk", ok_src);
    let (c_on, summary) = compile_to_c_proved("diff_ok.pk", ok_src);
    assert!(summary.proved_checks >= 3);
    assert!(
        !c_on.contains("impossible:"),
        "proved unreachable panic format string should not be emitted:\n{c_on}"
    );
    if let (Some(out_off), Some(out_on)) = (
        build_and_run_c("diff-ok-off", &c_off),
        build_and_run_c("diff-ok-on", &c_on),
    ) {
        assert!(out_off.status.success());
        assert!(out_on.status.success());
        assert_eq!(out_off.stdout, out_on.stdout);
        assert_eq!(String::from_utf8_lossy(&out_on.stdout), "s=10 d=10\n");
    }

    // 2. Adversarial trap cases: prover ON must trap identically to prover OFF!
    let trap_cases: &[(&str, &str, &str)] = &[
        (
            "wrap_panic.pk",
            "\
fn main(env: Env) {
    mut x := w8(250)
    for _ in 0..10 {
        x += w8(1)
    }
    if x < w8(200) {
        panic(\"wrapped\")
    }
    env.out.print(\"{x}\")
}
",
            "trap: wrapped",
        ),
        (
            "alias_div0.pk",
            "\
fn main(env: Env) {
    mut arr := [1, 2, 3]
    mut out := 0
    for mut x in arr {
        if x > 0 {
            arr[0] = 0
            out = 10 / x
        }
    }
    env.out.print(\"{out}\")
}
",
            "trap: division by zero",
        ),
        (
            "inc_slice_oob.pk",
            "\
fn bad(a: []int, n: int) -> int {
    if n >= 0 && n <= a.len {
        sub := a[0..=n]
        return sub.len
    }
    return 0
}

fn main(env: Env) {
    arr := [1, 2, 3]
    env.out.print(\"{bad(arr, 3)}\")
}
",
            "trap: slice bounds out of range",
        ),
    ];

    for (idx, (fname, src, expected_trap)) in trap_cases.iter().enumerate() {
        let c_off = compile_to_c(fname, src);
        let (c_on, _) = compile_to_c_proved(fname, src);
        if let (Some(out_off), Some(out_on)) = (
            build_and_run_c(&format!("diff-trap-{idx}-off"), &c_off),
            build_and_run_c(&format!("diff-trap-{idx}-on"), &c_on),
        ) {
            assert!(!out_off.status.success(), "{fname} off should trap");
            assert!(!out_on.status.success(), "{fname} on should trap");
            assert_eq!(out_off.stderr, out_on.stderr, "trap mismatch for {fname}");
            let stderr = String::from_utf8_lossy(&out_on.stderr);
            assert!(
                stderr.contains(expected_trap),
                "{fname}: expected `{expected_trap}` in `{stderr}`"
            );
        }
    }

    if cfg!(target_pointer_width = "64") {
        // 64-bit `int` -> `i32` trap MUST remain under prover ON!
        let trap_64 = "\
fn narrow(x: int) -> i32 {
    return i32(x)
}

fn add(a: int, b: int) -> int {
    return a + b
}

fn main(env: Env) {
    big := add(2147483647, 10)
    v := narrow(big)
    env.out.print(\"{v}\")
}
";
        let c_off = compile_to_c("diff_int64.pk", trap_64);
        let (c_on, _) = compile_to_c_proved("diff_int64.pk", trap_64);
        if let (Some(out_off), Some(out_on)) = (
            build_and_run_c("diff-int64-off", &c_off),
            build_and_run_c("diff-int64-on", &c_on),
        ) {
            assert!(!out_off.status.success());
            assert!(!out_on.status.success());
            assert_eq!(out_off.stderr, out_on.stderr);
        }
    }
}

#[test]
fn end_to_end_length_prefixed_method_names_coexist_without_collision() {
    let src = "\
struct A {
    v: int
}

struct A_B {
    v: int
}

impl A {
    fn b(self) -> int {
        return self.v + 1
    }

    fn B_c(self) -> int {
        return self.v + 3
    }
}

impl A_B {
    fn c(self) -> int {
        return self.v + 2
    }
}

fn A_b(x: int) -> int {
    return x + 10
}

fn main(env: Env) {
    a := A{ v: 100 }
    ab := A_B{ v: 200 }
    r1 := a.b()
    r2 := A_b(20)
    r3 := ab.c()
    r4 := a.B_c()
    env.out.print(\"{r1} {r2} {r3} {r4}\")
}
";
    let c = compile_to_c("method_names.pk", src);
    assert!(c.contains("proto_fn_1A_1b("), "expected length-prefixed A.b:\n{c}");
    assert!(c.contains("proto_fn_A_b("), "expected plain fn A_b:\n{c}");
    assert!(c.contains("proto_fn_3A_B_1c("), "expected length-prefixed A_B.c:\n{c}");
    assert!(c.contains("proto_fn_1A_3B_c("), "expected length-prefixed A.B_c:\n{c}");
    assert!(!c.contains("proto_m_"), "legacy proto_m_ prefix must be removed:\n{c}");

    let Some(out) = build_and_run_c("method-names-coexist", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "101 30 202 103\n"
    );
}

fn compile_m3_to_c(file_name: &str, src: &str, is_test_build: bool) -> String {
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

fn build_and_run_c_mode(tag: &str, c_source: &str, check_leaks: bool) -> Option<Output> {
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
fn leak_counter_intentional_leak_self_test_catches_unfreed_alloc() {
    if !clang_available() {
        return;
    }
    let src = "\
fn main() {
    mut xs := [..]int{}
    xs.push(1)
    r := ref 42
    _ := r.get()
}
";
    let c = compile_m3_to_c("leak_base.pk", src, false);
    // Sanity check: unmodified generated C exits 0 with zero leaks under -DPROTO_CHECK_LEAKS.
    let ok_out = build_and_run_c_mode("leak-clean", &c, true).expect("clang");
    assert!(
        ok_out.status.success(),
        "clean program failed leak check:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&ok_out.stderr)
    );

    // Inject ONE intentional unfreed allocation into `proto_fn_main` and verify `-DPROTO_CHECK_LEAKS`
    // catches it and exits with status 99 + `"proto leak check failed"`.
    let leaked_c = c.replacen(
        "proto_fn_main();",
        "proto_fn_main();\n    { void *leaked = proto_rt_alloc(32); (void)leaked; }",
        1,
    );
    assert_ne!(leaked_c, c, "failed to inject intentional leak into main wrapper");

    let pid = std::process::id();
    let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("proto-cgen-leak-selftest-{pid}-{seq}"));
    fs::create_dir_all(&dir).expect("create temp dir");
    let c_path = dir.join("leaked.c");
    let bin_path = dir.join("leaked");
    fs::write(&c_path, &leaked_c).expect("write C");

    // Compile without ASan leak-abort on exit so our own PROTO_CHECK_LEAKS check runs and reports.
    let compile = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-DPROTO_CHECK_LEAKS",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("run clang");
    assert!(
        compile.status.success(),
        "clang failed on leak self-test:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path).output().expect("run leak self-test");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        !run.status.success(),
        "expected leak self-test to exit non-zero"
    );
    assert_eq!(run.status.code(), Some(99));
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        stderr.contains("proto leak check failed: 1 allocation(s) not freed"),
        "expected leak check diagnostic, got stderr:\n{stderr}"
    );
}

#[test]
fn release_c_without_proto_check_leaks_has_zero_leak_counter_code() {
    if !clang_available() {
        return;
    }
    let src = "\
fn main(env: Env) {
    mut xs := [..]int{}
    xs.push(10)
    r := ref 20
    env.out.print(\"{xs[0]} {r.get()}\")
}
";
    let c = compile_m3_to_c("release_no_leaks.pk", src, false);

    // Preprocess WITHOUT `-DPROTO_CHECK_LEAKS` and assert ZERO leak counter symbols/strings remain.
    let pid = std::process::id();
    let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("proto-cgen-release-pp-{pid}-{seq}"));
    fs::create_dir_all(&dir).expect("create temp dir");
    let c_path = dir.join("prog.c");
    fs::write(&c_path, &c).expect("write C");

    let pp = Command::new("clang")
        .args(["-std=c11", "-E", "-P"])
        .arg(&c_path)
        .output()
        .expect("run clang -E");
    let _ = fs::remove_dir_all(&dir);
    assert!(
        pp.status.success(),
        "clang -E failed:\n{}",
        String::from_utf8_lossy(&pp.stderr)
    );
    let preprocessed = String::from_utf8_lossy(&pp.stdout);
    assert!(
        !preprocessed.contains("proto_rt_live_allocs"),
        "release C must not contain `proto_rt_live_allocs`"
    );
    assert!(
        !preprocessed.contains("proto leak check failed"),
        "release C must not contain leak exit check"
    );

    // Also compile & run in release mode (without `-DPROTO_CHECK_LEAKS`).
    let out = build_and_run_c_mode("release-no-leaks", &c, false).expect("clang");
    assert!(
        out.status.success(),
        "release binary failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "10 20\n");
}

#[test]
fn end_to_end_test_assert_erased_in_release_and_traps_in_test_build() {
    let src = "\
fn check_it(x: int) -> int {
    snap := x
    test assert(snap > 0)
    return x
}

fn main(env: Env) {
    v := check_it(-5)
    env.out.print(\"{v}\")
}
";
    // Non-test build: `test assert` and ghost `snap` are erased, so it runs and prints `-5`.
    let c_release = compile_m3_to_c("test_assert_mode.pk", src, false);
    if let Some(out) = build_and_run_c_mode("test-assert-release", &c_release, true) {
        assert!(
            out.status.success(),
            "non-test build should erase test assert:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "-5\n");
    }

    // Test build: `test assert` and ghost `snap` remain active, so `-5` traps!
    let c_test = compile_m3_to_c("test_assert_mode.pk", src, true);
    if let Some(out) = build_and_run_c_mode("test-assert-testbuild", &c_test, true) {
        assert!(!out.status.success(), "test build should trap on failing test assert");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("test_assert_mode.pk:3: trap: assertion failed"),
            "unexpected stderr:\n{stderr}"
        );
    }
}

#[test]
fn end_to_end_m3_corpus_130_to_159_pass_with_asan_ubsan_and_leak_checks() {
    if !clang_available() {
        return;
    }
    let run_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run");
    let mut entries: Vec<PathBuf> = fs::read_dir(&run_dir)
        .expect("read tests/run")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| {
            p.extension().and_then(|s| s.to_str()) == Some("pk")
                && p.file_name()
                    .and_then(|s| s.to_str())
                    .and_then(|s| s.split('_').next())
                    .and_then(|n| n.parse::<u32>().ok())
                    .is_some_and(|n| (130..=159).contains(&n))
        })
        .collect();
    entries.sort();
    assert!(
        !entries.is_empty(),
        "expected M3 corpus tests 130_*.pk..159_*.pk in {}",
        run_dir.display()
    );

    for path in entries {
        let file_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .expect("file name")
            .to_string();
        let src = fs::read_to_string(&path).expect("read .pk file");

        let mut expected_lines: Vec<String> = Vec::new();
        let mut trap_loc: Option<String> = None;
        let mut trap_contains: Vec<String> = Vec::new();
        for line in src.lines() {
            let trimmed = line.trim();
            if let Some(rest) = trimmed.strip_prefix("// expect: ") {
                expected_lines.push(rest.to_string());
            } else if let Some(rest) = trimmed.strip_prefix("// trap: ") {
                trap_loc = Some(rest.trim().to_string());
            } else if let Some(rest) = trimmed.strip_prefix("// trap-contains: ") {
                trap_contains.push(rest.trim().to_string());
            }
        }

        let c = compile_m3_to_c(&file_name, &src, false);
        let tag = file_name.trim_end_matches(".pk");
        let out = build_and_run_c_mode(tag, &c, true).expect("clang");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);

        for marker in ["AddressSanitizer", "UndefinedBehaviorSanitizer", "runtime error:"] {
            assert!(
                !stderr.contains(marker),
                "sanitizer error `{marker}` in `{file_name}`:\nstderr:\n{stderr}\nC:\n{c}"
            );
        }

        if let Some(loc) = trap_loc {
            assert!(
                !out.status.success(),
                "expected trap in `{file_name}`, but exited 0\nstdout:\n{stdout}\nC:\n{c}"
            );
            assert!(
                stderr.contains(&loc),
                "trap stderr for `{file_name}` did not contain `{loc}`:\n{stderr}"
            );
            for sub in &trap_contains {
                assert!(
                    stderr.contains(sub),
                    "trap stderr for `{file_name}` did not contain `{sub}`:\n{stderr}"
                );
            }
        } else {
            assert!(
                out.status.success(),
                "`{file_name}` failed with {:?}\nstderr:\n{stderr}\nC:\n{c}",
                out.status.code()
            );
            let mut expected = expected_lines.join("\n");
            if !expected.is_empty() {
                expected.push('\n');
            }
            assert_eq!(
                stdout, expected,
                "stdout mismatch in `{file_name}`\nC:\n{c}"
            );
        }
    }
}

#[test]
fn end_to_end_m3_for_mut_with_mut_and_mutating_closure_codegen_zero_leaks() {
    // Exercises `for mut` on `[..]int`, `with mut` on `[..]int`, and mutating-capture borrowing
    // closures directly through `sema -> mir -> prove -> lower -> cgen` with `-DPROTO_CHECK_LEAKS`.
    let src = "\
fn run_each(xs: []int, f: mut fn(int)) {
    for x in xs {
        f(x)
    }
}

fn main(env: Env) {
    mut xs := [..]int{}
    xs.push(1)
    xs.push(2)
    xs.push(3)

    for mut v in xs {
        v *= 10
    }

    with mut m := xs {
        m[0] += 5
    }

    mut total := 0
    run_each(xs, mut x => {
        total += x
    })

    env.out.print(\"xs={xs[0]},{xs[1]},{xs[2]} total={total}\")
}
";
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors("mut_loans.pk", src, &checked.errors)
    );
    let mut mir = lower("mut_loans.pk", src, &checked.module);
    let _ = proto_prove::prove_module(&mut mir);
    proto_lower::lower_module(&mut mir, proto_lower::LowerOptions { is_test_build: false });
    let c = emit_c(&mir);
    let Some(out) = build_and_run_c_mode("m3-mut-loans", &c, true) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "xs=15,20,30 total=65\n"
    );
}
