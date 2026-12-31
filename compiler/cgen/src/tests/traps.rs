//! End-to-end runtime trap tests for overflow, bounds, division by zero, shifts, `panic`, and conversions.

use super::{
    build_and_run_c, compile_m3_to_c, compile_to_c, compile_to_c_proved, without_windows_console,
};

#[test]
fn end_to_end_runtime_trap_overflow_reports_file_and_line() {
    // Fixed-width i32 overflows at 32 bits on every target.
    let src_i32 = "\
fn add(a: i32, b: i32) -> i32 {
    return a + b
}

fn main() {
    res := add(i32(2147483647), i32(1))
    print(\"{res}\")
}
";
    let c_i32 = compile_to_c("overflow_i32.den", src_i32);
    if let Some(out) = build_and_run_c("trap-overflow-i32", &c_i32) {
        assert!(!out.status.success(), "expected runtime i32 overflow trap");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("overflow_i32.den:2: trap: 2147483647 + 1 overflows i32"),
            "unexpected stderr: {stderr}"
        );
    }

    // Pointer-sized `int` overflows at the real target `intptr_t` width.
    let src_int = "\
fn double(x: int) -> int {
    return x + x
}

fn main() {
    mut v := 1
    for _ in 0..70 {
        v = double(v)
    }
    print(\"{v}\")
}
";
    let c_int = compile_to_c("overflow_int.den", src_int);
    if let Some(out) = build_and_run_c("trap-overflow-int", &c_int) {
        assert!(!out.status.success(), "expected runtime int overflow trap");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("overflow_int.den:2: trap:") && stderr.contains("overflows int"),
            "unexpected stderr: {stderr}"
        );
    }

    if cfg!(target_pointer_width = "64") {
        // On 64-bit targets, `int` is 64-bit `intptr_t` so 2147483647 + 1 succeeds.
        let src_64 = "\
fn add(a: int, b: int) -> int {
    return a + b
}

fn main() {
    res := add(2147483647, 1)
    print(\"{res}\")
}
";
        let c_64 = compile_to_c("int_64bit.den", src_64);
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

fn main() {
    arr := [10, 20, 30]
    res := at(arr, 3)
    print(\"{res}\")
}
";
    let c = compile_to_c("bounds.den", src);
    let Some(out) = build_and_run_c("trap-bounds", &c) else {
        return;
    };
    assert!(!out.status.success(), "expected runtime bounds trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("bounds.den:2: trap: index 3 is out of bounds for length 3"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn end_to_end_runtime_trap_div_zero_reports_file_and_line() {
    let src = "\
fn divide(a: int, b: int) -> int {
    return a / b
}

fn main() {
    res := divide(10, 0)
    print(\"{res}\")
}
";
    let c = compile_to_c("divzero.den", src);
    let Some(out) = build_and_run_c("trap-divzero", &c) else {
        return;
    };
    assert!(!out.status.success(), "expected runtime div-by-zero trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("divzero.den:2: trap: division by zero"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn end_to_end_runtime_trap_shl_unsigned_overflow() {
    let src = "\
fn shift_u8(a: u8, n: int) -> u8 {
    return a << n
}

fn main() {
    res := shift_u8(u8(200), 1)
    print(\"{res}\")
}
";
    let c = compile_to_c("shl_u8.den", src);
    let Some(out) = build_and_run_c("trap-shl-u8", &c) else {
        return;
    };
    assert!(
        !out.status.success(),
        "expected runtime u8 shift overflow trap"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("shl_u8.den:2: trap: 200 << 1 overflows u8"),
        "unexpected stderr: {stderr}"
    );
}

#[test]
fn end_to_end_runtime_trap_shl_signed_overflow() {
    let src_i32 = "\
fn shift_i32(a: i32, n: int) -> i32 {
    return a << n
}

fn main() {
    res := shift_i32(i32(1), 31)
    print(\"{res}\")
}
";
    let c_i32 = compile_to_c("shl_i32.den", src_i32);
    if let Some(out) = build_and_run_c("trap-shl-i32", &c_i32) {
        assert!(
            !out.status.success(),
            "expected runtime i32 shift overflow trap"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("shl_i32.den:2: trap: 1 << 31 overflows i32"),
            "unexpected stderr: {stderr}"
        );
    }

    // Pointer-sized `int` traps `<<` overflow at the real `intptr_t` width.
    let src_int = "\
fn shift_int(a: int, n: int) -> int {
    return a << n
}

fn main() {
    mut last := 0
    for n in 0..70 {
        last = shift_int(1, n)
    }
    print(\"{last}\")
}
";
    let c_int = compile_to_c("shl_int.den", src_int);
    if let Some(out) = build_and_run_c("trap-shl-int", &c_int) {
        assert!(
            !out.status.success(),
            "expected runtime int shift overflow trap"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("shl_int.den:2: trap: 1 << ") && stderr.contains("overflows int"),
            "unexpected stderr: {stderr}"
        );
    }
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

fn main() {
    v := check(-5)
    print(\"{v}\")
}
";
    let c = compile_to_c("panic_test.den", src);
    let Some(out) = build_and_run_c("m2-panic", &c) else {
        return;
    };
    assert!(!out.status.success(), "expected runtime panic trap");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("panic_test.den:3: trap: bad value: -5"),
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

fn main() {
    a := unwrap_or_panic(42)
    b := unwrap_or_static_panic(7)
    print(\"a={a} b={b}\")
}
";
    let c_ok = compile_to_c("or_panic_ok.den", ok_src);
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

fn main() {
    v := parse_pos(-7) or e {
        panic(\"bad: {e}\")
    }
    print(\"{v}\")
}
";
    let c_trap = compile_to_c("or_panic_trap.den", trap_src);
    if let Some(out) = build_and_run_c("m2-or-panic-trap", &c_trap) {
        assert!(!out.status.success(), "expected runtime panic trap");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("or_panic_trap.den:10: trap: bad: -7"),
            "unexpected stderr: {stderr}"
        );
    }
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

fn main() {
    r := roundtrip(10, i64(20), u32(30))
    print(\"r={r}\")
}
";
    let c = compile_to_c("int_conv.den", src);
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

fn main() {
    big := add(2147483647, 10)
    v := narrow(big)
    print(\"{v}\")
}
";
        let c_trap = compile_to_c("int_to_i32_trap.den", trap_src);
        if let Some(out) = build_and_run_c("int-to-i32-trap", &c_trap) {
            assert!(!out.status.success(), "expected int->i32 conversion trap");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains(
                    "int_to_i32_trap.den:2: trap: integer conversion 2147483657 is out of range for i32"
                ),
                "unexpected stderr: {stderr}"
            );
        }
    }
}

#[test]
fn end_to_end_proved_checks_disappear_from_emitted_c_and_run_cleanly() {
    let src = "\
fn bsearch(a: []int, needle: int) -> int {
    mut lo := 0
    mut hi := a.len
    for lo < hi {
        mid := lo + (hi - lo) / 2
        v := a[mid]
        if v == needle {
            return mid
        } else if v < needle {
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

fn main() {
    arr := [10, 20, 30, 40, 50]
    idx := bsearch(arr, 40)
    miss := bsearch(arr, 25)
    bytes := [u8(5), u8(10), u8(15)]
    tot := sum_bytes(bytes)
    print(\"idx={idx} miss={miss} tot={tot}\")
}
";
    let unproved_c = compile_to_c("proved_clean.den", src);
    let (proved_c, summary) = compile_to_c_proved("proved_clean.den", src);

    assert!(summary.total_checks >= 6);
    assert_eq!(
        summary.runtime_checks, 0,
        "expected every check proved: {:#?}",
        summary.entries
    );
    // Unproved C has trap and check helpers; proved C has NONE of them!
    assert!(unproved_c.contains("denim_rt_check_bounds"));
    assert!(unproved_c.contains("denim_rt_trap"));
    assert!(
        !proved_c.contains("denim_rt_check_"),
        "proved C should contain no runtime check helpers:\n{proved_c}"
    );
    assert!(
        !proved_c.contains("denim_rt_trap"),
        "proved C with 0 runtime checks should omit denim_rt_trap:\n{proved_c}"
    );
    assert!(
        !without_windows_console(&proved_c).contains("#include <stdlib.h>"),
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

fn assert_prover_differential_trap_cases() {
    // Adversarial trap cases: prover ON must trap identically to prover OFF!
    let trap_cases: &[(&str, &str, &str)] = &[
        (
            "wrap_panic.den",
            "\
fn main() {
    mut x := w8(250)
    for _ in 0..10 {
        x += w8(1)
    }
    if x < w8(200) {
        panic(\"wrapped\")
    }
    print(\"{x}\")
}
",
            "trap: wrapped",
        ),
        (
            "alias_div0.den",
            "\
fn main() {
    mut arr := [1, 2, 3]
    mut out := 0
    for mut x in arr {
        if x > 0 {
            arr[0] = 0
            out = 10 / x
        }
    }
    print(\"{out}\")
}
",
            "trap: division by zero",
        ),
        (
            "inc_slice_oob.den",
            "\
fn bad(a: []int, n: int) -> int {
    if n >= 0 && n <= a.len {
        sub := a[0..=n]
        return sub.len
    }
    return 0
}

fn main() {
    arr := [1, 2, 3]
    print(\"{bad(arr, 3)}\")
}
",
            "trap: slice bounds 0..=3 out of range for length 3",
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
}

fn assert_prover_64bit_narrow_trap() {
    if !cfg!(target_pointer_width = "64") {
        return;
    }
    // 64-bit `int` -> `i32` trap MUST remain under prover ON!
    let trap_64 = "\
fn narrow(x: int) -> i32 {
    return i32(x)
}

fn add(a: int, b: int) -> int {
    return a + b
}

fn main() {
    big := add(2147483647, 10)
    v := narrow(big)
    print(\"{v}\")
}
";
    let c_off = compile_to_c("diff_int64.den", trap_64);
    let (c_on, _) = compile_to_c_proved("diff_int64.den", trap_64);
    if let (Some(out_off), Some(out_on)) = (
        build_and_run_c("diff-int64-off", &c_off),
        build_and_run_c("diff-int64-on", &c_on),
    ) {
        assert!(!out_off.status.success());
        assert!(!out_on.status.success());
        assert_eq!(out_off.stderr, out_on.stderr);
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

fn main() {
    arr := [1, 2, 3, 4]
    s := countdown_sum(arr)
    d := dead_panic_demo(s)
    print(\"s={s} d={d}\")
}
";
    let c_off = compile_to_c("diff_ok.den", ok_src);
    let (c_on, summary) = compile_to_c_proved("diff_ok.den", ok_src);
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

    // 2. Adversarial trap cases & 64-bit narrowing trap.
    assert_prover_differential_trap_cases();
    assert_prover_64bit_narrow_trap();
}

#[test]
fn checked_arith_portable_c11_fallback_passes_ubsan_and_traps() {
    if !super::clang_available() {
        return;
    }
    let ok_src = "\
fn ops(a: int, b: int, c: i8, d: u8, e: i32, f: u64) -> int {
    x := a + b - a * 2 + (-b)
    y := c + i8(1) - i8(2) * i8(3) + (-c)
    z := d + u8(1) - u8(1) * u8(2)
    w := e + i32(1) - i32(2) * i32(3) + (-e)
    u := f + u64(1) - u64(1) * u64(2)
    return x + int(y) + int(z) + int(w) + int(u)
}

fn main() {
    r := ops(10, 4, i8(5), u8(10), i32(7), u64(9))
    print(\"{r}\")
}
";
    let c = compile_to_c("fallback_ok.den", ok_src);
    // Verify no arithmetic is computed twice after checked calls in `ops`.
    assert!(c.contains("denim_rt_check_add_int("));
    assert!(c.contains("denim_rt_check_mul_int("));
    assert!(c.contains("denim_rt_check_neg_int("));
    assert!(
        !c.contains("((uintptr_t)p_a *"),
        "checked mul should not recompute product:\n{c}"
    );
    // Compile forcing the portable C11 fallback path (`-DDENIM_NO_OVERFLOW_BUILTINS`).
    let forced = format!("#define DENIM_NO_OVERFLOW_BUILTINS 1\n{c}");
    let out = build_and_run_c("fallback-ok", &forced).expect("clang");
    assert!(
        out.status.success(),
        "portable fallback failed:\nstderr: {}\nC:\n{forced}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "-3\n");

    let trap_src = "\
fn boom(a: i32, b: i32) -> i32 {
    return a * b
}

fn main() {
    v := boom(i32(100000), i32(100000))
    print(\"{v}\")
}
";
    let trap_c = format!(
        "#define DENIM_NO_OVERFLOW_BUILTINS 1\n{}",
        compile_to_c("fallback_trap.den", trap_src)
    );
    let trap_out = build_and_run_c("fallback-trap", &trap_c).expect("clang");
    assert!(!trap_out.status.success(), "expected overflow trap");
    let stderr = String::from_utf8_lossy(&trap_out.stderr);
    assert!(
        stderr.contains("fallback_trap.den:2: trap: 100000 * 100000 overflows i32"),
        "unexpected trap stderr:\n{stderr}"
    );
}

/// A sanitizer makes every frame bigger, and the stack test must still come first.
#[test]
fn end_to_end_running_out_of_stack_traps_under_the_sanitizers() {
    let src = "\
fn even(n: int) -> bool {
    if n <= 0 {
        return true
    }
    return !odd(n - 1)
}

fn odd(n: int) -> bool {
    if n <= 0 {
        return false
    }
    return !even(n - 1)
}

fn main() {
    print(\"{even(5000)}\")
    print(\"{even(100000000)}\")
}
";
    let c = compile_m3_to_c("stack.den", src, false);
    if let Some(out) = build_and_run_c("trap-stack", &c) {
        assert_eq!(out.status.code(), Some(70));
        assert_eq!(String::from_utf8_lossy(&out.stdout), "true\n");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("trap: stack overflow: `") && stderr.contains("` recursed too deeply"),
            "unexpected stderr: {stderr}"
        );
    }
}

#[test]
fn end_to_end_large_frames_trap_under_the_sanitizers() {
    let src = "\
fn work(n: int) -> int {
    mut a := [60000]int{}
    a[n % 60000] = n
    return a[n % 60000] % 7
}

fn down(n: int) -> int {
    mut a := [30000]int{}
    a[n % 30000] = n
    if n == 0 {
        return a[0]
    }
    return (down(n - 1) + work(n) + a[n % 30000]) % 1000
}

fn main() {
    print(\"{down(100000000)}\")
}
";
    let c = compile_m3_to_c("large_frames.den", src, false);
    if let Some(out) = build_and_run_c("trap-stack-large", &c) {
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(70), "{stderr}");
        assert!(
            stderr.contains("trap: stack overflow: `down` recursed too deeply"),
            "unexpected stderr: {stderr}"
        );
    }
}

#[test]
fn only_recursive_functions_test_the_stack() {
    let flat = "fn f(n: int) -> int {\n    return n\n}\nfn main() {\n    print(\"{f(1)}\")\n}\n";
    assert!(!compile_m3_to_c("flat.den", flat, false).contains("denim_rt_stack"));
}
