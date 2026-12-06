//! Constant-evaluation and compile-time bounds, overflow, shift, and division-by-zero tests for `proto-sema`.

use super::{check_ok, check_single_error};

// spec: CHK-10, CHK-01, TYP-01
#[test]
fn rejects_constant_overflow_and_int_above_32_bits() {
    // Literal above 2^31 - 1 as `int` -> suggests `i64`
    let rendered = check_single_error("fn main() {\n    x := 2147483648\n}\n");
    assert_eq!(
        rendered,
        "\
test.pk:2:10: `2147483648` does not fit in `int` (-2147483648..=2147483647)
    2 │ x := 2147483648
      │      ──────────

  hint: `int` is only guaranteed to be 32 bits; write `i64(2147483648)`
"
    );

    // Constant expression overflowing 32-bit `int`
    let sum_overflow = check_single_error("const BIG = 2000000000 + 2000000000\n");
    assert_eq!(
        sum_overflow,
        "\
test.pk:1:13: constant overflows `int` (-2147483648..=2147483647)
    1 │ const BIG = 2000000000 + 2000000000
      │             ───────────────────────

  hint: `int` is only guaranteed to be 32 bits; use `i64`
"
    );

    // Constant overflow on fixed-width `u8`, unary `-` on `i8::MIN`, constant conversion, and `1 << 31` on `int`
    assert!(check_single_error("const BAD: u8 = 200 + 100\n").contains("constant overflows `u8`"));
    assert!(
        check_single_error("const MIN: i8 = -128\nfn f() -> i8 {\n    return -MIN\n}\n")
            .contains("constant overflows `i8`")
    );
    assert!(
        check_single_error("const BIG = 300\nfn f() -> u8 {\n    return u8(BIG)\n}\n")
            .contains("`300` does not fit in `u8`")
    );
    assert!(check_single_error("fn f() -> int {\n    return 1 << 31\n}\n").contains("use `i64`"));

    // Positive boundaries: 32-bit int extremes, i64 above 2^31 - 1, wrapping w8 constant rollover, u32(1) << 31
    let ok_src = "\
const MAX_I32 = 2147483647
const MIN_I32 = -2147483648
const BIG: i64 = 2000000000 + 2000000000
const WRAP: w8 = 200 + 100

fn main() {
    _ := i64(2147483648)
    _ := u32(1) << 31
    _ := MAX_I32
    _ := MIN_I32
    _ := BIG
    _ := WRAP
}
";
    let _ = check_ok(ok_src);
}

// spec: CHK-10, CHK-03
#[test]
fn rejects_constant_shift_counts_out_of_range() {
    let rendered = check_single_error("fn f(x: int) -> int {\n    return x << 32\n}\n");
    assert_eq!(
        rendered,
        "\
test.pk:2:17: shift count `32` is too large for `int` (32 bits)
    2 │ return x << 32
      │             ──

  hint: `int` is only guaranteed to be 32 bits; use a shift count in `0..32`, or use `i64`
"
    );

    assert!(
        check_single_error("fn f(b: u8) -> u8 {\n    return b << 8\n}\n")
            .contains("shift count `8` is too large for `u8` (8 bits)")
    );
    assert!(
        check_single_error("fn f(x: i64) -> i64 {\n    return x >> 64\n}\n")
            .contains("shift count `64` is too large for `i64` (64 bits)")
    );
    assert!(
        check_single_error("fn f(x: int) -> int {\n    return x << -1\n}\n")
            .contains("shift count `-1` cannot be negative")
    );
    assert!(
        check_single_error("fn f(mut x: u16) {\n    x <<= 16\n}\n")
            .contains("shift count `16` is too large for `u16` (16 bits)")
    );

    // Valid shifts at `width - 1`
    let _ = check_ok(
        "\
fn ok(b: u8, x: int, y: i64) {
    _ := b << 7
    _ := x >> 31
    _ := y >> 63
}
",
    );
}

// spec: CHK-10, CHK-02
#[test]
fn rejects_division_or_remainder_by_constant_zero() {
    let rendered = check_single_error("fn f(x: int) -> int {\n    return x / 0\n}\n");
    assert_eq!(
        rendered,
        "\
test.pk:2:16: division by zero
    2 │ return x / 0
      │            ─

  hint: use a non-zero divisor
"
    );

    assert!(
        check_single_error("fn f(x: int) -> int {\n    return x % 0\n}\n")
            .contains("remainder by zero")
    );
    assert!(
        check_single_error("fn f(x: int) -> int {\n    return x / (2 - 2)\n}\n")
            .contains("division by zero")
    );
    assert!(
        check_single_error("const Z = 0\nfn f(x: int) -> int {\n    return x % Z\n}\n")
            .contains("remainder by zero")
    );
    assert!(check_single_error("fn f(mut x: int) {\n    x /= 0\n}\n").contains("division by zero"));
    assert!(
        check_single_error("fn f(mut x: int) {\n    x %= 0\n}\n").contains("remainder by zero")
    );
}

// spec: CHK-10, CHK-04, CHK-05
#[test]
fn rejects_constant_index_and_slice_out_of_fixed_array_bounds() {
    let rendered =
        check_single_error("fn f() -> int {\n    a := [10, 20, 30]\n    return a[3]\n}\n");
    assert_eq!(
        rendered,
        "\
test.pk:3:14: index `3` is past the end of this array (length 3)
    3 │ return a[3]
      │          ─

  hint: use an index in `0..3`
"
    );

    assert!(
        check_single_error("fn f() -> int {\n    a := [10, 20, 30]\n    return a[-1]\n}\n")
            .contains("index `-1` cannot be negative")
    );
    assert!(
        check_single_error(
            "const IDX = 4\nfn f() -> int {\n    a := [4]int{}\n    return a[IDX]\n}\n"
        )
        .contains("index `4` is past the end of this array (length 4)")
    );
    assert!(
        check_single_error("fn f() {\n    a := [10, 20, 30]\n    _ := a[0..4]\n}\n")
            .contains("slice end `4` is past the end of this array (length 3)")
    );
    assert!(
        check_single_error("fn f() {\n    a := [10, 20, 30]\n    _ := a[0..=3]\n}\n")
            .contains("slice end `3` is past the end of this array (length 3)")
    );
    assert!(
        check_single_error("fn f() {\n    a := [10, 20, 30]\n    _ := a[2..1]\n}\n")
            .contains("slice start `2` is after slice end `1`")
    );

    // Valid edge indices & slices
    let _ = check_ok(
        "\
fn ok() {
    a := [10, 20, 30]
    _ := a[0]
    _ := a[2]
    _ := a[0..3]
    _ := a[0..=2]
    _ := a[3..3]
}
",
    );
}

#[test]
fn rejects_unused_expression_statements() {
    let rendered = check_single_error("fn main() {\n    1 + 2\n}\n");
    assert_eq!(
        rendered,
        "\
test.pk:2:5: this value is computed and never used
    2 │ 1 + 2

  hint: bind it with `_ := 1 + 2` or remove it
"
    );

    assert!(
        check_single_error("fn main() {\n    x := 1\n    x\n}\n")
            .contains("this value is computed and never used")
    );
    assert!(
        check_single_error("fn main() {\n    x := 1\n    u16(x)\n}\n")
            .contains("this value is computed and never used")
    );
    assert!(
        check_single_error("struct P { x: int }\nfn main() {\n    P{}\n}\n")
            .contains("this value is computed and never used")
    );
    assert!(
        check_single_error("fn main() {\n    a := [1, 2]\n    a[0]\n}\n")
            .contains("this value is computed and never used")
    );

    // Calls (free & method) and assignments may stand alone.
    let _ = check_ok(
        "\
fn compute() -> int {
    return 42
}
fn main() {
    mut x := 0
    x += 1
    compute()
    print(\"ok\")
}
",
    );
}
