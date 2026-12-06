//! Semantic checks for M2 enums, `switch` exhaustiveness, `?`/`or`, and unused `Result` diagnostics.

use super::{check_ok, check_single_error};

#[test]
fn accepts_all_m2_constructs() {
    let src = "\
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

enum ParseErr {
    Empty
    Bad(code: int)
}

fn find(xs: []int, target: int) -> Option[int] {
    for i in 0..xs.len {
        if xs[i] == target {
            return Some(i)
        }
    }
    return None
}

fn find_doubled(xs: []int, target: int) -> Option[int] {
    idx := find(xs, target)?
    return Some(idx * 2)
}

fn check_positive(x: int) -> Result[void, ParseErr] {
    if x <= 0 {
        return Err(ParseErr.Bad(x))
    }
    return Ok()
}

fn parse_and_check(x: int) -> Result[int, ParseErr] {
    check_positive(x)?
    return Ok(x + 1)
}

fn main() {
    s := Shape.Rect(3, 4)
    a := s.area()
    arr := [10, 20, 30]
    p := find_doubled(arr, 20) or 99
    q := find(arr, 99) or {
        print(\"not found\")
        return
    }
    mut count := 0
    for i in -1..2 {
        v := parse_and_check(i) or e {
            switch e {
            case ParseErr.Empty:
                break
            case ParseErr.Bad(_):
                continue
            }
        }
        count += v
    }
    _ := check_positive(-5)
    check_positive(1) or {
        panic(\"unreachable\")
    }
    print(\"a={a} p={p} q={q} count={count}\")
}
";
    let module = check_ok(src);
    assert_eq!(module.enums.len(), 2);
}

#[test]
fn rejects_non_exhaustive_switch_naming_missing_cases() {
    let err_enum = check_single_error(
        "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}
fn f(s: Shape) -> int {
    return switch s {
    case Shape.Circle(r): r
    }
}
",
    );
    assert!(
        err_enum.contains(
            "`switch` does not cover all cases: missing `Shape.Point`, `Shape.Rect(_, _)`"
        ),
        "unexpected error:\n{err_enum}"
    );
    assert!(
        err_enum
            .contains("  hint: add `case Shape.Point:`, `case Shape.Rect(_, _):`, or `default:`"),
        "missing concrete case stubs:\n{err_enum}"
    );

    let err_opt = check_single_error(
        "\
fn f(x: Option[int]) -> int {
    return switch x {
    case Some(v): v
    }
}
",
    );
    assert!(
        err_opt.contains("`switch` does not cover all cases: missing `None`"),
        "unexpected error:\n{err_opt}"
    );

    let err_res = check_single_error(
        "\
fn f(r: Result[int, string]) -> int {
    return switch r {
    case Ok(v): v
    }
}
",
    );
    assert!(
        err_res.contains("`switch` does not cover all cases: missing `Err(_)`"),
        "unexpected error:\n{err_res}"
    );
    assert!(
        err_res.contains("  hint: add `case Err(_):`, or `default:`"),
        "missing concrete case stub:\n{err_res}"
    );
}

#[test]
fn rejects_invalid_try_operator_and_suggests_or_conversion() {
    let err_diff_e = check_single_error(
        "\
enum ErrA { A }
enum ErrB { B }

fn inner() -> Result[int, ErrA] {
    return Err(ErrA.A)
}

fn outer() -> Result[int, ErrB] {
    x := inner()?
    return Ok(x)
}
",
    );
    assert!(
        err_diff_e.contains("`?` cannot return error `ErrA` from a function returning `ErrB`"),
        "unexpected error:\n{err_diff_e}"
    );
    assert!(
        err_diff_e.contains("inner() or e { return Err(...) }"),
        "missing conversion fix:\n{err_diff_e}"
    );

    let err_opt_in_res = check_single_error(
        "\
fn maybe() -> Option[int] {
    return None
}

fn caller() -> Result[int, string] {
    x := maybe()?
    return Ok(x)
}
",
    );
    assert!(
        err_opt_in_res.contains("`?` on `Option` requires this function to return `Option[...]`"),
        "unexpected error:\n{err_opt_in_res}"
    );

    let err_non_try = check_single_error(
        "\
fn caller() -> Option[int] {
    x := 42?
    return Some(x)
}
",
    );
    assert!(
        err_non_try.contains("`?` only works on `Option` or `Result`, got `int`"),
        "unexpected error:\n{err_non_try}"
    );
}

#[test]
fn rejects_invalid_or_blocks_and_or_misuses() {
    let err_no_leave = check_single_error(
        "\
fn f(opt: Option[int]) -> int {
    mut y := 0
    x := opt or {
        y = 1
    }
    return x + y
}
",
    );
    assert!(
        err_no_leave
            .contains("`or` block must leave with `return`, `break`, `continue`, or `panic`"),
        "unexpected error:\n{err_no_leave}"
    );

    let err_no_leave_e = check_single_error(
        "\
fn f(res: Result[int, string]) -> int {
    mut y := 0
    x := res or e {
        _ := e
        y = 1
    }
    return x + y
}
",
    );
    assert!(
        err_no_leave_e.contains("`or` block must leave"),
        "unexpected error:\n{err_no_leave_e}"
    );

    let err_opt_binding = check_single_error(
        "\
fn f(opt: Option[int]) -> int {
    x := opt or e {
        return 0
    }
    return x
}
",
    );
    assert!(
        err_opt_binding.contains("`Option` has no error value to bind to `e`"),
        "unexpected error:\n{err_opt_binding}"
    );

    let err_bool_or = check_single_error(
        "\
fn f(a: bool, b: bool) -> bool {
    return a or b
}
",
    );
    assert!(
        err_bool_or.contains("for booleans write `||`"),
        "unexpected error:\n{err_bool_or}"
    );

    let err_void_default = check_single_error(
        "\
fn step() -> Result[void, string] {
    return Ok()
}
fn main() {
    step() or 0
}
",
    );
    assert!(
        err_void_default.contains("`Result[void, E]` has no success value for a default"),
        "unexpected error:\n{err_void_default}"
    );
}

#[test]
fn rejects_unused_result_and_allows_discard_with_underscore() {
    let err_unused_val = check_single_error(
        "\
fn parse() -> Result[int, string] {
    return Ok(1)
}
fn main() {
    parse()
}
",
    );
    assert!(
        err_unused_val.contains("this `Result` is ignored and its error would be lost"),
        "unexpected error:\n{err_unused_val}"
    );
    assert!(
        err_unused_val.contains("_ := parse()"),
        "missing `_ :=` fix:\n{err_unused_val}"
    );

    let err_unused_void = check_single_error(
        "\
fn step() -> Result[void, string] {
    return Ok()
}
fn main() {
    step()
}
",
    );
    assert!(
        err_unused_void.contains("this `Result` is ignored and its error would be lost"),
        "unexpected error:\n{err_unused_void}"
    );

    let err_mut_discard = check_single_error(
        "\
fn step() -> Result[void, string] {
    return Ok()
}
fn main() {
    mut _ := step()
}
",
    );
    assert!(
        err_mut_discard.contains("cannot mark `_` as `mut`"),
        "unexpected error:\n{err_mut_discard}"
    );

    // `_ :=` discards both `Result[int, E]` and `Result[void, E]`.
    let _ = check_ok(
        "\
fn parse() -> Result[int, string] {
    return Ok(1)
}
fn step() -> Result[void, string] {
    return Ok()
}
fn main() {
    _ := parse()
    _ := step()
}
",
    );
}

#[test]
fn rejects_enum_and_prelude_type_errors() {
    assert!(
        check_single_error(
            "\
fn step() -> Result[void, string] {
    return Ok(1)
}
"
        )
        .contains("`Ok()` takes no arguments for `Result[void, string]`, but got 1")
    );
    assert!(
        check_single_error("fn main() {\n    _ := None\n}\n")
            .contains("cannot tell what `Option` type `None` has here")
    );
    assert!(
        check_single_error("fn main() {\n    _ := Ok(1)\n}\n")
            .contains("cannot tell the error type for `Ok` here")
    );
    assert!(
        check_single_error("fn main() {\n    _ := Err(\"x\")\n}\n")
            .contains("cannot tell the success type for `Err` here")
    );
    assert!(
        check_single_error("enum E {\n    SelfRef(next: E)\n}\n")
            .contains("enum `E` contains itself directly and would have infinite size")
    );
    let err_enum_zero =
        check_single_error("enum Color {\n    Red\n}\nfn main() {\n    _ := Color{}\n}\n");
    assert!(err_enum_zero.contains("cannot create enum `Color` with `Color{}`"));
    assert!(err_enum_zero.contains("  hint: pick a variant, e.g. `Color.Red`"));
}
