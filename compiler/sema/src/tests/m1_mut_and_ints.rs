//! Mutability, call-site `mut`, closure capture, and integer conversion rejection tests for `denim-sema`.

use super::check_single_error;

#[test]
fn rejects_mutating_immutable_variable_with_exact_rendered_error() {
    let src = "\
fn main() {
    x := 1
    x = 2
}
";
    let rendered = check_single_error(src);
    assert_eq!(
        rendered,
        "\
test.den:3:5: `x` is fixed and cannot be changed
    3 │ x = 2
      │ ─ declared without `mut` on line 2
fix 2 │ mut x := 1
"
    );
}

#[test]
fn rejects_mutating_through_immutable_self() {
    let src = "\
struct Counter { n: int }

impl Counter {
    fn bad(self) {
        self.n += 1
    }
}
";
    let rendered = check_single_error(src);
    assert_eq!(
        rendered,
        "\
test.den:5:9: `self` is fixed and cannot be changed
    5 │ self.n += 1
      │ ──── declared as `self` without `mut` on line 4

  hint: change the parameter to `mut self`
"
    );
}

#[test]
fn rejects_calling_mut_self_method_on_immutable_value() {
    let src = "\
struct Counter { n: int }
impl Counter {
    fn inc(mut self) {
        self.n += 1
    }
}
fn main() {
    c := Counter{}
    c.inc()
}
";
    let rendered = check_single_error(src);
    assert!(rendered.contains("`c` is fixed and cannot be changed"));
    assert!(rendered.contains("method `inc` changes `self` and needs `mut self`"));
    assert!(rendered.contains("fix 8 │ mut c := Counter{}"));
}

#[test]
fn rejects_call_site_mut_mismatches() {
    // Missing `mut` at call site
    let missing_mut = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    mut n := 0
    inc(n)
}
";
    let rendered = check_single_error(missing_mut);
    assert_eq!(
        rendered,
        "\
test.den:6:9: `inc` changes its argument `x`, so mark it `mut` here
    6 │ inc(n)
      │     ─ parameter declared `mut` on line 1
  fix │ inc(mut n)
"
    );

    // Extra `mut` at call site
    let extra_mut = "\
fn read(x: int) -> int {
    return x
}
fn main() {
    mut n := 0
    _ := read(mut n)
}
";
    let rendered_extra = check_single_error(extra_mut);
    assert!(rendered_extra.contains("`read` does not change `x`, so remove `mut` here"));
    assert!(rendered_extra.contains("fix │ _ := read(n)"));

    // Passing immutable variable as `mut`
    let imm_mut = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    n := 0
    inc(mut n)
}
";
    let rendered_imm = check_single_error(imm_mut);
    assert!(rendered_imm.contains("`n` is fixed and cannot be changed"));

    // Passing temporary as `mut`
    let temp_mut = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    inc(mut 1)
}
";
    let rendered_temp = check_single_error(temp_mut);
    assert!(rendered_temp.contains(
        "cannot assign to this expression; only a `mut` variable, field, or array element can be changed"
    ));

    // Widening rejected for `mut` argument
    let widen_mut = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    mut b := u8(0)
    inc(mut b)
}
";
    let rendered_widen = check_single_error(widen_mut);
    assert!(rendered_widen.contains("`mut` argument expects exact type `int`, got `u8`"));
}

#[test]
fn rejects_mutating_const_len_or_immutable_view() {
    assert!(
        check_single_error("const N = 1\nfn main() {\n    N = 2\n}\n")
            .contains("constant `N` cannot be changed")
    );
    assert!(
        check_single_error("fn f(xs: []int) {\n    xs.len = 0\n}\n")
            .contains("`.len` is read-only and cannot be changed")
    );
    let param_err = check_single_error("fn f(xs: []u8) {\n    xs[0] = 1\n}\n");
    assert!(param_err.contains("`xs` is fixed and cannot be changed"));
    assert!(param_err.contains("  hint: mark the parameter `mut xs: []u8`"));
}

#[test]
fn rejects_narrowing_and_lossy_integer_conversions() {
    // i64 -> i32 requires explicit conversion
    let narrow = "\
fn f(x: i64) -> i32 {
    return x
}
";
    let rendered = check_single_error(narrow);
    assert_eq!(
        rendered,
        "\
test.den:2:12: expected `i32`, got `i64`
    2 │ return x
      │        ─ expected `i32` here

  hint: write `i32(x)` for a checked conversion
"
    );

    // u32 -> int is not lossless on 32-bit targets
    assert!(
        check_single_error("fn f(x: u32) -> int {\n    return x\n}\n")
            .contains("  hint: write `int(x)`")
    );

    // signed -> unsigned is never automatic
    assert!(
        check_single_error("fn f(x: i32) -> u32 {\n    return x\n}\n")
            .contains("  hint: write `u32(x)`")
    );

    // wrapping -> plain unsigned is explicit (`u32(h)`)
    assert!(
        check_single_error("fn f(h: w32) -> u32 {\n    return h\n}\n")
            .contains("  hint: write `u32(h)`")
    );

    // Incompatible mixed integers without a wider destination
    assert!(
        check_single_error("fn f(a: u32, b: i32) {\n    _ := a + b\n}\n")
            .contains("cannot mix `u32` and `i32`")
    );

    // Literal out of range
    assert!(
        check_single_error("fn main() {\n    _ := u8(256)\n}\n")
            .contains("`256` does not fit in `u8`")
    );
    assert!(
        check_single_error("fn main() {\n    _ := i8(-129)\n}\n")
            .contains("`-129` does not fit in `i8`")
    );
    assert!(
        check_single_error("fn main() {\n    _ := u32(-1)\n}\n")
            .contains("negative number `-1` cannot be `u32`")
    );

    // Negating unsigned variable
    assert!(
        check_single_error("fn f(x: u32) -> u32 {\n    return -x\n}\n")
            .contains("cannot negate unsigned `u32`")
    );

    // Converting non-integer
    assert!(
        check_single_error("fn main() {\n    _ := u16(true)\n}\n")
            .contains("cannot convert `bool` to `u16`")
    );

    // Type mismatch between unrelated types drops the redundant `provide a ... value` hint.
    let mismatch = check_single_error("fn f() -> int {\n    return true\n}\n");
    assert_eq!(
        mismatch,
        "\
test.den:2:12: expected `int`, got `bool`
    2 │ return true
      │        ──── expected `int` here
"
    );
}

#[test]
fn mutating_captured_local_inside_closure_suggests_decl_line_not_param() {
    let src = "\
fn run(f: mut fn()) {
    f()
}
fn main() {
    n := 3
    run(mut () => { n = 4 })
    _ := n
}
";
    let rendered = check_single_error(src);
    assert_eq!(
        rendered,
        "\
test.den:6:21: `n` is fixed and cannot be changed
    6 │ run(mut () => { n = 4 })
      │                 ─ declared without `mut` on line 5
fix 5 │ mut n := 3
"
    );
    assert!(!rendered.contains("mark the parameter"));

    let checked = crate::check(src);
    let short = crate::render_errors_short("test.den", src, &checked.errors);
    assert_eq!(
        short,
        "\
test.den:6:21: `n` is fixed and cannot be changed (declared without `mut` on line 5)
  - n := 3
  + mut n := 3
"
    );
}
