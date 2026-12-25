//! End-to-end tests for f32/f64 literals, conversions, methods, printing, parse_f64, and cross-arch bit parity.

use crate::common::{build_emit_and_run_san, denim_cmd, temp_dir};
use std::fs;
use std::path::Path;
use std::process::Command;

fn assert_check_fails(dir: &Path, name: &str, src: &str, needle: &str, require_fix: bool) {
    let path = dir.join(format!("{name}.den"));
    fs::write(&path, src).expect("write reject src");
    let out = denim_cmd()
        .args(["check", path.to_str().unwrap()])
        .output()
        .expect("denim check");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "expected `{name}` to fail check, got ok"
    );
    assert!(
        stderr.contains(needle),
        "case `{name}` missing `{needle}` in stderr:\n{stderr}"
    );
    if require_fix {
        assert!(
            stderr.contains("fix │") || stderr.contains("hint:"),
            "case `{name}` expected a fix hint in stderr:\n{stderr}"
        );
    }
}

const FLOAT_ERROR_CASES: &[(&str, &str, &str, bool)] = &[
    (
        "leading_dot",
        "fn main() {\n    x := .5\n    print(\"{x}\")\n}\n",
        "0.5",
        true,
    ),
    (
        "trailing_dot",
        "fn main() {\n    x := 5.\n    print(\"{x}\")\n}\n",
        "5.0",
        true,
    ),
    (
        "f64_overflow_lit",
        "fn main() {\n    x := 1e400\n    print(\"{x}\")\n}\n",
        "overflows",
        true,
    ),
    (
        "f32_overflow_lit",
        "const X: f32 = 1e50\nfn main() {\n    print(\"{X}\")\n}\n",
        "overflows",
        true,
    ),
    (
        "mix_int_float",
        "fn main() {\n    n := 1\n    x := n + 2.0\n    print(\"{x}\")\n}\n",
        "mix",
        true,
    ),
    (
        "mix_f32_f64",
        "fn main() {\n    a := f32(1.0)\n    b := f64(2.0)\n    c := a + b\n    print(\"{c}\")\n}\n",
        "f32",
        false,
    ),
    (
        "float_rem",
        "fn main() {\n    x := 1.5 % 0.5\n    print(\"{x}\")\n}\n",
        "`%`",
        true,
    ),
    (
        "float_switch",
        "fn main() {\n    x := 1.0\n    switch x {\n        case 1.0:\n            print(\"one\")\n        default:\n            print(\"other\")\n    }\n}\n",
        "switch",
        true,
    ),
    (
        "float_switch_sema",
        "fn main() {\n    x := 1.0\n    switch x {\n        default:\n            print(\"other\")\n    }\n}\n",
        "switch",
        true,
    ),
    (
        "float_rule_type",
        "type Unit = f64 in 0.0..1.0\nfn main() {}\n",
        "float",
        true,
    ),
    (
        "float_rule_field",
        "struct S {\n    x: f64 in 0.0..1.0\n}\nfn main() {}\n",
        "float",
        true,
    ),
    (
        "hex_lo",
        "fn main() {\n    v := 1.5\n    print(\"{v:x}\")\n}\n",
        "format",
        true,
    ),
    (
        "hex_hi",
        "fn main() {\n    v := 1.5\n    print(\"{v:X}\")\n}\n",
        "format",
        true,
    ),
    (
        "bin",
        "fn main() {\n    v := 1.5\n    print(\"{v:b}\")\n}\n",
        "format",
        true,
    ),
    (
        "prec_over_20",
        "fn main() {\n    v := 1.5\n    print(\"{v:.21}\")\n}\n",
        "20",
        true,
    ),
    (
        "no_f64_max",
        "fn main() {\n    v := f64.MAX\n    print(\"{v}\")\n}\n",
        "MAX",
        false,
    ),
    (
        "const_int_from_inf",
        "const BAD: int = int(f64.INF)\nfn main() {\n    print(\"{BAD}\")\n}\n",
        "out of range",
        true,
    ),
];

#[test]
fn floats_errors_with_fixes() {
    let dir = temp_dir("floats-errors");
    for &(name, src, needle, require_fix) in FLOAT_ERROR_CASES {
        assert_check_fails(&dir, name, src, needle, require_fix);
    }
}

const FLOAT_OPS_PROG: &str = r#"
const NEG_INF: f64 = -f64.INF
const POS_INF32: f32 = f32.INF
const TENTH: f64 = 0.1
const TENTH32: f32 = 0.1

struct Pair {
    a: f64
    b: f32
}

fn check_int_convs() {
    a_i8 := i8(-42)
    a_i16 := i16(-1000)
    a_i32 := i32(-100000)
    a_i64 := i64(-9007199254740992)
    a_u8 := u8(200)
    a_u16 := u16(50000)
    a_u32 := u32(3000000)
    a_u64 := u64(9007199254740992)
    a_w8 := w8(123)
    a_w16 := w16(4567)
    a_w32 := w32(89012)
    a_w64 := w64(123456789)
    a_int := -77

    assert(i8(f64(a_i8)) == a_i8 && i8(f32(a_i8)) == a_i8)
    assert(i16(f64(a_i16)) == a_i16 && i16(f32(a_i16)) == a_i16)
    assert(i32(f64(a_i32)) == a_i32 && i32(f32(a_i32)) == a_i32)
    assert(i64(f64(a_i64)) == a_i64)
    assert(i64(f32(i64(-1024))) == i64(-1024))
    assert(u8(f64(a_u8)) == a_u8 && u8(f32(a_u8)) == a_u8)
    assert(u16(f64(a_u16)) == a_u16 && u16(f32(a_u16)) == a_u16)
    assert(u32(f64(a_u32)) == a_u32 && u32(f32(a_u32)) == a_u32)
    assert(u64(f64(a_u64)) == a_u64)
    assert(u64(f32(u64(2048))) == u64(2048))
    assert(w8(f64(a_w8)) == a_w8 && w8(f32(a_w8)) == a_w8)
    assert(w16(f64(a_w16)) == a_w16 && w16(f32(a_w16)) == a_w16)
    assert(w32(f64(a_w32)) == a_w32 && w32(f32(a_w32)) == a_w32)
    assert(w64(f64(a_w64)) == a_w64)
    assert(w64(f32(w64(4096))) == w64(4096))
    assert(int(f64(a_int)) == a_int && int(f32(a_int)) == a_int)
    assert(int(3.9) == 3 && int(-3.9) == -3)
    assert(int(f32(3.9)) == 3 && int(f32(-3.9)) == -3)
}

fn check_f64_f32_ubsan_guard() {
    big := 1e300
    assert(f32(big) == f32.INF)
    assert(f32(-big) == -f32.INF)
    thresh := f64.from_bits(0x47effffff0000000)
    assert(f32(thresh) == f32.INF)
    assert(f32(-thresh) == -f32.INF)
    below := f64.from_bits(0x47efffffefffffff)
    assert(f32(below).to_bits() == u32(0x7f7fffff))
    assert(f32(-below).to_bits() == u32(0xff7fffff))
    assert(f32(f64.NAN).is_nan())
    assert(f32(f64.INF) == f32.INF)
    assert(f32(NEG_INF) == -f32.INF)
    assert(f64(POS_INF32) == f64.INF)
}

fn check_methods_and_checked_int() {
    assert(f64(9.0).sqrt() == 3.0 && f32(9.0).sqrt() == f32(3.0))
    assert(f64(-2.5).abs() == 2.5 && f32(-2.5).abs() == f32(2.5))
    assert(f64(-0.0).abs().to_bits() == u64(0))
    assert(f64(2.7).floor() == 2.0 && f64(-2.1).floor() == -3.0)
    assert(f32(2.7).floor() == f32(2.0) && f32(-2.1).floor() == f32(-3.0))
    assert(f64(2.1).ceil() == 3.0 && f64(-2.7).ceil() == -2.0)
    assert(f32(2.1).ceil() == f32(3.0) && f32(-2.7).ceil() == f32(-2.0))
    assert(f64(2.9).trunc() == 2.0 && f64(-2.9).trunc() == -2.0)
    assert(f32(2.9).trunc() == f32(2.0) && f32(-2.9).trunc() == f32(-2.0))
    assert(f64(2.5).round() == 3.0 && f64(-2.5).round() == -3.0)
    assert(f64(0.5).round() == 1.0 && f64(-0.5).round() == -1.0)
    assert(f64(-0.25).round().to_bits() == u64(0x8000000000000000))
    assert(f32(2.5).round() == f32(3.0) && f32(-2.5).round() == f32(-3.0))
    assert(f64.NAN.is_nan() && !f64.NAN.is_finite())
    assert(!f64.INF.is_nan() && !f64.INF.is_finite())
    assert(f64(1.5).is_finite() && !f64(1.5).is_nan())
    assert(f32.NAN.is_nan() && !f32.INF.is_finite() && f32(1.5).is_finite())

    assert(f64(42.9).checked_int() == Some(42))
    assert(f64(-42.9).checked_int() == Some(-42))
    assert(f64.NAN.checked_int() == None)
    assert(f64.INF.checked_int() == None)
    assert(NEG_INF.checked_int() == None)
    assert(f64(1e30).checked_int() == None)
    assert(f32(7.8).checked_int() == Some(7))
    assert(f32.NAN.checked_int() == None)
    assert(f32.INF.checked_int() == None)
    assert(f32(1e30).checked_int() == None)
}

fn main() {
    zp := Pair{}
    za := [2]f64{}
    assert(zp.a == 0.0 && zp.b == f32(0.0) && za[0] == 0.0)
    assert(TENTH == 0.1 && TENTH32 == f32(0.1))
    assert(1e-9 > 0.0 && 2.5e3 == 2500.0)
    assert(f64.NAN != f64.NAN && !(f64.NAN == f64.NAN))
    assert(-0.0 == 0.0)
    p1 := Pair{a: 1.5, b: f32(2.5)}
    p2 := Pair{a: 1.5, b: f32(2.5)}
    p3 := Pair{a: f64.NAN, b: f32(2.5)}
    assert(p1 == p2 && p3 != p3)
    mut acc := 1.0
    acc += 2.5
    acc -= 0.5
    acc *= 2.0
    acc /= 3.0
    assert(acc == 2.0)

    check_int_convs()
    check_f64_f32_ubsan_guard()
    check_methods_and_checked_int()
    print("ok")
}
"#;

#[test]
fn floats_ops_conversions_and_traps_under_san() {
    let dir = temp_dir("floats-ops");
    let src = dir.join("ops.den");
    fs::write(&src, FLOAT_OPS_PROG).expect("write ops.den");
    let (c_text, run, san_run) = build_emit_and_run_san(&src, &dir, "ops");
    assert!(
        run.status.success(),
        "ops failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        san_run.status.success(),
        "ops san failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "ok\n");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "ok\n");
    assert!(
        c_text.contains("0x1.999999999999ap-4") && c_text.contains("0x1.99999ap-4f"),
        "expected hex float literals in emitted C"
    );

    // Float-to-int range traps (including exact power-of-two boundaries like 0x1p63 for i64).
    let trap_cases = [
        ("nan_to_int", "x := int(f64.NAN)\nprint(\"{x}\")"),
        ("inf_to_int", "x := int(f64.INF)\nprint(\"{x}\")"),
        (
            "p63_to_i64",
            "f := f64.from_bits(0x43e0000000000000)\nx := i64(f)\nprint(\"{x}\")",
        ),
        (
            "p64_to_u64",
            "f := f64.from_bits(0x43f0000000000000)\nx := u64(f)\nprint(\"{x}\")",
        ),
        ("neg_to_u64", "x := u64(-1.0)\nprint(\"{x}\")"),
        ("f32_oob_i8", "x := i8(f32(128.0))\nprint(\"{x}\")"),
    ];
    for (name, body) in trap_cases {
        let p = dir.join(format!("{name}.den"));
        fs::write(&p, format!("fn main() {{\n    {body}\n}}\n")).expect("write trap");
        let (_, r, sr) = build_emit_and_run_san(&p, &dir, name);
        assert_eq!(r.status.code(), Some(70), "{name} should trap");
        assert_eq!(sr.status.code(), Some(70), "{name} san should trap");
    }
}

const FLOAT_PRINT_PROG: &str = r#"
use std.mem

fn print_fixed_no_alloc() {
    with Alloc = mem.none {
        big := 1e308
        print("{big:.20}")
    }
}

fn take_f32(a: f32, b: f32, c: f32, d: f32) {
    print("{a}|{b}|{c}|{d:.2}")
}

fn main() {
    edge := 9.999999999999999e-5
    print("{0.1}|{1.0}|{0.0}|{-0.0}|{0.0001}|{edge}|{1.5e-5}|{1e15}|{1e16}")
    take_f32(0.1, 1e-5, -0.0, 0.125)
    print("{0.125:.2}|{2.5:.0}|{-0.125:.2}|{-0.0:.2}|{0.995:.2}|{0.99609375:.2}")
    print("[{f64.NAN:06}][{f64.INF:06}][{-f64.INF:06}][{-1.5:06}][{1.5:-6}][{1.5:6}]")
    print_fixed_no_alloc()
}
"#;

#[test]
fn floats_printing_ryu_fixed_and_on_demand() {
    let dir = temp_dir("floats-print");
    let src = dir.join("print.den");
    fs::write(&src, FLOAT_PRINT_PROG).expect("write print.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "print");
    assert!(run.status.success());
    assert!(
        san_run.status.success(),
        "san stderr:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    let out = String::from_utf8_lossy(&run.stdout);
    assert_eq!(out, String::from_utf8_lossy(&san_run.stdout));
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 5, "output:\n{out}");
    assert_eq!(
        lines[0],
        "0.1|1|0|-0|0.0001|9.999999999999999e-5|1.5e-5|1000000000000000|1e16"
    );
    assert_eq!(lines[1], "0.1|1e-5|-0|0.13");
    assert_eq!(lines[2], "0.13|3|-0.13|-0.00|0.99|1.00");
    assert_eq!(lines[3], "[   nan][   inf][  -inf][-001.5][1.5   ][   1.5]");
    assert!(lines[4].len() > 320 && lines[4].ends_with(".00000000000000000000"));

    // Integer-only program must not emit any float runtime tables.
    let int_src = dir.join("int_only.den");
    let int_c = dir.join("int_only.c");
    let int_bin = dir.join("int_only");
    fs::write(
        &int_src,
        "fn main() {\n    x := 42\n    print(\"{x}\")\n}\n",
    )
    .expect("write int");
    let b = denim_cmd()
        .args([
            "build",
            int_src.to_str().unwrap(),
            "--emit-c",
            int_c.to_str().unwrap(),
            "-o",
            int_bin.to_str().unwrap(),
        ])
        .output()
        .expect("build int_only");
    assert!(b.status.success());
    let c_text = fs::read_to_string(&int_c).expect("read int_only.c");
    for forbidden in [
        "denim_rt_ryu_",
        "denim_rt_wuffs_",
        "denim_rt_hpd",
        "denim_rt_f64_",
    ] {
        assert!(
            !c_text.contains(forbidden),
            "integer-only C should not emit `{forbidden}`"
        );
    }
}

const PARSE_F64_TEST_HEAD: &str = r#"
use std.mem
use std.strings

fn check_vec(s: string, want_bits: u64) {
    res := strings.parse_f64(s)
    switch res {
        case Ok(v):
            if v.to_bits() != want_bits {
                panic("mismatch for {s}: got {v.to_bits():016x} want {want_bits:016x}")
            }
        case Err(e):
            panic("unexpected err for {s}: {e}")
    }
}

fn check_err(s: string, want: strings.ParseError) {
    res := strings.parse_f64(s)
    switch res {
        case Ok(v):
            panic("expected err for {s}, got {v}")
        case Err(e):
            if e != want {
                panic("wrong err for {s}: got {e} want {want}")
            }
    }
}

fn check_roundtrip(bits: u64) {
    f := f64.from_bits(bits)
    s := "{f}"
    res := strings.parse_f64(s)
    switch res {
        case Ok(v):
            if f.is_nan() {
                assert(v.is_nan())
            } else {
                assert(v.to_bits() == bits)
            }
        case Err(e):
            panic("roundtrip failed for {bits:016x} ({s}): {e}")
    }
}

fn check_no_alloc() {
    with Alloc = mem.none {
        switch strings.parse_f64("3.141592653589793") {
            case Ok(v):
                assert(v == 3.141592653589793)
            case Err(e):
                panic("no-alloc err: {e}")
        }
        switch strings.parse_f64("-1e-500") {
            case Ok(v):
                assert(v.to_bits() == u64(0x8000000000000000))
            case Err(e):
                panic("underflow err: {e}")
        }
    }
}

fn check_grammar() {
    check_err("", strings.ParseError.Empty)
    check_err(" 1.0", strings.ParseError.Invalid(0))
    check_err("1.0 ", strings.ParseError.Invalid(3))
    check_err("1_0.0", strings.ParseError.Invalid(1))
    check_err("0x1p0", strings.ParseError.Invalid(1))
    check_err(".5", strings.ParseError.Invalid(0))
    check_err("5.", strings.ParseError.Invalid(2))
    check_err("+nan", strings.ParseError.Invalid(1))
    check_err("-nan", strings.ParseError.Invalid(1))
    check_err("INF", strings.ParseError.Invalid(0))
    check_err("NaN", strings.ParseError.Invalid(0))
    check_err("1e", strings.ParseError.Invalid(2))
    check_err("1e-", strings.ParseError.Invalid(3))

    check_vec("inf", u64(0x7ff0000000000000))
    check_vec("+inf", u64(0x7ff0000000000000))
    check_vec("-inf", u64(0xfff0000000000000))
    switch strings.parse_f64("nan") {
        case Ok(v):
            assert(v.is_nan())
        case Err(e):
            panic("nan failed: {e}")
    }
    check_vec("1.7976931348623158e308", u64(0x7fefffffffffffff))
    check_err("1.7976931348623159e308", strings.ParseError.Overflow)
    check_err("1e500", strings.ParseError.Overflow)
}

fn main() {
    check_no_alloc()
    check_grammar()
    check_roundtrip(u64(0x0000000000000000))
    check_roundtrip(u64(0x8000000000000000))
    check_roundtrip(u64(0x0000000000000001))
    check_roundtrip(u64(0x000fffffffffffff))
    check_roundtrip(u64(0x0010000000000000))
    check_roundtrip(u64(0x3fb999999999999a))
    check_roundtrip(u64(0x7fefffffffffffff))
    check_roundtrip(u64(0xffefffffffffffff))
    check_roundtrip(u64(0x7ff0000000000000))
    check_roundtrip(u64(0xfff0000000000000))
    check_roundtrip(u64(0x7ff8000000000000))
"#;

fn build_parse_f64_test_prog() -> String {
    let sample_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/data/parse_f64_sample.txt");
    let sample_text = fs::read_to_string(&sample_path).expect("read parse_f64_sample.txt");
    let mut out = String::from(PARSE_F64_TEST_HEAD);
    let mut count = 0usize;
    for raw in sample_text.lines() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts.len(), 4, "bad sample line: {line}");
        let f64_hex = parts[2];
        let dec = parts[3];
        if f64_hex.eq_ignore_ascii_case("7ff0000000000000") {
            out.push_str(&format!(
                "    check_err(\"{dec}\", strings.ParseError.Overflow)\n"
            ));
        } else {
            out.push_str(&format!("    check_vec(\"{dec}\", u64(0x{f64_hex}))\n"));
        }
        count += 1;
    }
    assert!(count >= 350, "expected ~400 sample vectors, got {count}");
    out.push_str("    print(\"ok\")\n}\n");
    out
}

#[test]
fn floats_parse_f64_grammar_roundtrip_and_corpus() {
    let dir = temp_dir("floats-parse");
    let src = dir.join("parse.den");
    fs::write(&src, build_parse_f64_test_prog()).expect("write parse.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "parse");
    assert!(
        run.status.success(),
        "parse failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        san_run.status.success(),
        "parse san failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), "ok\n");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "ok\n");
}

fn assert_no_libm_symbols(bin: &Path, label: &str) {
    let out = Command::new("nm")
        .args(["-u", bin.to_str().unwrap()])
        .output()
        .expect("nm -u");
    assert!(
        out.status.success(),
        "nm -u failed for {label}: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let syms = String::from_utf8_lossy(&out.stdout);
    let forbidden = [
        "sqrt", "sqrtf", "floor", "floorf", "ceil", "ceilf", "trunc", "truncf", "round", "roundf",
        "fmod", "fmodf",
    ];
    for line in syms.lines() {
        let sym = line
            .split_whitespace()
            .last()
            .unwrap_or("")
            .trim_start_matches('_');
        let base = sym.split('@').next().unwrap_or(sym);
        assert!(
            !forbidden.contains(&base),
            "{label} links libm symbol `{sym}`:\n{syms}"
        );
    }
}

fn find_real_gnu_gcc() -> Option<String> {
    for cand in ["gcc", "gcc-15", "gcc-14", "gcc-13", "gcc-12"] {
        if let Ok(out) = Command::new(cand).arg("--version").output()
            && out.status.success()
        {
            let text = String::from_utf8_lossy(&out.stdout).to_lowercase();
            let err = String::from_utf8_lossy(&out.stderr).to_lowercase();
            if !text.contains("clang") && !err.contains("clang") {
                return Some(cand.to_string());
            }
        }
    }
    None
}

const SAME_BITS_PROG: &str = r#"
use std.strings

fn run_one(s: string) {
    x := strings.parse_f64(s) or { panic("bad input") }
    x32 := f32(x)
    y := x + 0.1
    z := x * 1.3 - 0.7 / (x.abs() + 1.0)
    if !x.is_nan() {
        print("d {s} {x.to_bits():016x} {x.abs().to_bits():016x} {x.floor().to_bits():016x} {x.ceil().to_bits():016x} {x.trunc().to_bits():016x} {x.round().to_bits():016x} {y.to_bits():016x} {z.to_bits():016x} {x.is_finite()}")
        if x >= 0.0 {
            print("ds {x.sqrt().to_bits():016x}")
        }
    } else {
        print("dnan {x.is_nan()} {x.is_finite()} {x.sqrt().is_nan()}")
    }
    if !x32.is_nan() {
        y32 := x32 + f32(0.1)
        print("f {s} {x32.to_bits():08x} {x32.abs().to_bits():08x} {x32.floor().to_bits():08x} {x32.ceil().to_bits():08x} {x32.trunc().to_bits():08x} {x32.round().to_bits():08x} {y32.to_bits():08x} {x32.is_finite()}")
        if x32 >= f32(0.0) {
            print("fs {x32.sqrt().to_bits():08x}")
        }
    } else {
        print("fnan {x32.is_nan()} {x32.is_finite()} {x32.sqrt().is_nan()}")
    }
}

fn main() {
    inputs := [
        "0.0", "-0.0", "0.1", "-0.1", "0.25", "-0.25", "0.5", "-0.5",
        "1.5", "-1.5", "2.5", "-2.5", "3.141592653589793", "-123456.789",
        "5e-324", "2.2250738585072014e-308", "1.7976931348623157e308",
        "inf", "-inf", "nan"
    ]
    mut i := 0
    for i < inputs.len {
        run_one(inputs[i])
        i += 1
    }
}
"#;

fn compile_and_compare_same_bits(
    cc: &str,
    extra_flags: &[&str],
    c_out: &Path,
    bin_path: &Path,
    label: &str,
    rosetta: bool,
    ref_out: &str,
) {
    let compile = Command::new(cc)
        .args(extra_flags)
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-fno-strict-aliasing",
            "-ffp-contract=off",
            "-fno-math-errno",
        ])
        .arg(c_out)
        .arg("-o")
        .arg(bin_path)
        .output()
        .expect("run C compiler");
    assert!(
        compile.status.success(),
        "{label} failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );
    assert_no_libm_symbols(bin_path, label);
    let run = if rosetta {
        Command::new("arch")
            .args(["-x86_64", bin_path.to_str().unwrap()])
            .output()
            .expect("run x86_64")
    } else {
        Command::new(bin_path).output().expect("run binary")
    };
    assert!(run.status.success(), "{label} run failed");
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        ref_out,
        "{label} float bit mismatch"
    );
}

#[test]
fn floats_same_bits_no_libm_and_cross_arch() {
    let dir = temp_dir("floats-same-bits");
    let src = dir.join("same_bits.den");
    let c_out = dir.join("same_bits.c");
    let bin_o2 = dir.join("same_bits_o2");
    fs::write(&src, SAME_BITS_PROG).expect("write same_bits.den");

    let build = denim_cmd()
        .args([
            "build",
            src.to_str().unwrap(),
            "--emit-c",
            c_out.to_str().unwrap(),
            "-o",
            bin_o2.to_str().unwrap(),
        ])
        .output()
        .expect("denim build");
    assert!(
        build.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert_no_libm_symbols(&bin_o2, "clang -O2");
    let run_o2 = Command::new(&bin_o2).output().expect("run o2");
    assert!(run_o2.status.success());
    let ref_out = String::from_utf8_lossy(&run_o2.stdout).into_owned();
    assert!(!ref_out.is_empty());

    compile_and_compare_same_bits(
        "clang",
        &["-O0"],
        &c_out,
        &dir.join("same_bits_o0"),
        "clang -O0",
        false,
        &ref_out,
    );

    if let Some(gcc) = find_real_gnu_gcc() {
        compile_and_compare_same_bits(
            &gcc,
            &["-O2"],
            &c_out,
            &dir.join("same_bits_gcc"),
            &gcc,
            false,
            &ref_out,
        );
    } else {
        eprintln!("skipping GNU GCC parity check: no real GNU gcc installed on this host");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64"))
        && Command::new("arch")
            .args(["-x86_64", "/usr/bin/true"])
            .status()
            .is_ok_and(|s| s.success())
    {
        compile_and_compare_same_bits(
            "clang",
            &["-arch", "x86_64", "-O2"],
            &c_out,
            &dir.join("same_bits_x86_64"),
            "clang x86_64 -O2",
            true,
            &ref_out,
        );
    }
}

const FULL_CORPUS_RUNNER: &str = r#"
use std.fs
use std.os
use std.strings

fn parse_hex_u64(s: string) -> u64 {
    b := []u8(s)
    mut v := u64(0)
    mut i := 0
    for i < b.len {
        ch := b[i]
        mut d := u64(0)
        if ch >= 48 && ch <= 57 {
            d = u64(ch - 48)
        } else if ch >= 97 && ch <= 102 {
            d = u64(ch - 87)
        } else if ch >= 65 && ch <= 70 {
            d = u64(ch - 55)
        }
        v = (v << 4) | d
        i += 1
    }
    return v
}

fn is_valid_denim_float_grammar(s: string) -> bool {
    b := []u8(s)
    if b.len == 0 {
        return false
    }
    mut i := 0
    if b[i] == 43 || b[i] == 45 {
        i += 1
    }
    if i >= b.len || b[i] < 48 || b[i] > 57 {
        return false
    }
    for i < b.len && b[i] >= 48 && b[i] <= 57 {
        i += 1
    }
    if i < b.len && b[i] == 46 {
        i += 1
        if i >= b.len || b[i] < 48 || b[i] > 57 {
            return false
        }
        for i < b.len && b[i] >= 48 && b[i] <= 57 {
            i += 1
        }
    }
    if i < b.len && (b[i] == 101 || b[i] == 69) {
        i += 1
        if i < b.len && (b[i] == 43 || b[i] == 45) {
            i += 1
        }
        if i >= b.len || b[i] < 48 || b[i] > 57 {
            return false
        }
        for i < b.len && b[i] >= 48 && b[i] <= 57 {
            i += 1
        }
    }
    return i == b.len
}

fn check_file(path: string) -> int {
    content := fs.read(path) or { panic("read failed") }
    b := []u8(content)
    mut pos := 0
    mut checked := 0
    for pos < b.len {
        mut end := pos
        for end < b.len && b[end] != 10 {
            end += 1
        }
        mut line_end := end
        if line_end > pos && b[line_end - 1] == 13 {
            line_end -= 1
        }
        if line_end > pos {
            line := content[pos..line_end]
            // Format: <f16:4> <f32:8> <f64:16> <decimal>
            if line.len > 31 && b[pos + 4] == 32 && b[pos + 13] == 32 && b[pos + 30] == 32 {
                hex64 := line[14..30]
                dec := line[31..line.len]
                if is_valid_denim_float_grammar(dec) {
                    want := parse_hex_u64(hex64)
                    res := strings.parse_f64(dec)
                    if want == u64(0x7ff0000000000000) {
                        switch res {
                            case Ok(v):
                                panic("expected overflow for {dec}, got {v}")
                            case Err(e):
                                assert(e == strings.ParseError.Overflow)
                        }
                    } else {
                        switch res {
                            case Ok(v):
                                if v.to_bits() != want {
                                    panic("mismatch {dec}: got {v.to_bits():016x} want {want:016x}")
                                }
                            case Err(e):
                                panic("err on {dec}: {e}")
                        }
                    }
                    checked += 1
                }
            }
        }
        pos = end + 1
    }
    return checked
}

fn main() {
    args := os.args()
    mut total := 0
    mut i := 1
    for i < args.len {
        total += check_file(args[i])
        i += 1
    }
    print("checked={total}")
}
"#;

#[test]
#[ignore = "set DENIM_PARSE_FXX_DIR to a downloaded copy of parse-number-fxx-test-data/data"]
fn floats_parse_f64_full_corpus_env() {
    let corpus_dir = std::env::var("DENIM_PARSE_FXX_DIR")
        .expect("set DENIM_PARSE_FXX_DIR to parse-number-fxx-test-data/data directory");
    let mut files: Vec<String> = fs::read_dir(&corpus_dir)
        .expect("read DENIM_PARSE_FXX_DIR")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "txt"))
        .map(|p| p.to_str().unwrap().to_string())
        .collect();
    files.sort();
    assert!(!files.is_empty(), "no .txt files in {corpus_dir}");

    let dir = temp_dir("floats-full-corpus");
    let src = dir.join("runner.den");
    let bin = dir.join("runner");
    fs::write(&src, FULL_CORPUS_RUNNER).expect("write runner.den");
    let build = denim_cmd()
        .args(["build", src.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .expect("build runner");
    assert!(
        build.status.success(),
        "build runner failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&bin).args(&files).output().expect("run");
    assert!(
        run.status.success(),
        "full corpus run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let out = String::from_utf8_lossy(&run.stdout);
    let count: usize = out
        .trim()
        .strip_prefix("checked=")
        .and_then(|n| n.parse().ok())
        .unwrap_or(0);
    assert!(count > 0, "expected vectors checked > 0, got: {out}");
}
