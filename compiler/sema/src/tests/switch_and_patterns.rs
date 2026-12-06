//! Semantic tests for `switch`/`case` nested patterns, duplicate/unreachable arms, unused bindings, and `STM-14` ranges.

use super::{check_ok, check_single_error};

#[test]
fn accepts_and_checks_nested_patterns() {
    let _ = check_ok(
        "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

enum E {
    Empty
    Bad(code: int)
}

fn describe_opt(x: Option[Shape]) -> int {
    return switch x {
    case Some(Shape.Point): 0
    case Some(Shape.Circle(r)): r
    case Some(Shape.Rect(w, h)): w * h
    case None: -1
    }
}

fn describe_res(r: Result[int, E]) -> int {
    return switch r {
    case Ok(v): v
    case Err(E.Empty): 0
    case Err(E.Bad(c)): c
    }
}
",
    );

    // Non-exhaustive nested switch names the exact missing nested cases.
    let err_nested_res = check_single_error(
        "\
enum E {
    Empty
    Bad(code: int)
}
fn f(r: Result[int, E]) -> int {
    return switch r {
    case Ok(v): v
    case Err(E.Bad(c)): c
    }
}
",
    );
    assert!(
        err_nested_res.contains("`switch` does not cover all cases: missing `Err(E.Empty)`"),
        "unexpected error:\n{err_nested_res}"
    );

    let err_nested_opt = check_single_error(
        "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}
fn f(x: Option[Shape]) -> int {
    return switch x {
    case Some(Shape.Circle(r)): r
    case None: 0
    }
}
",
    );
    assert!(
        err_nested_opt.contains("Some(Shape.Point)")
            && err_nested_opt.contains("Some(Shape.Rect(_, _))"),
        "unexpected error:\n{err_nested_opt}"
    );
}

#[test]
fn rejects_duplicate_cases_and_cases_after_default() {
    let err_after_default = check_single_error(
        "\
fn f(x: Option[int]) -> int {
    return switch x {
    default: 0
    case None: 1
    }
}
",
    );
    assert!(
        err_after_default.contains("unreachable switch case"),
        "unexpected error:\n{err_after_default}"
    );
    assert!(
        err_after_default.contains("`default:`"),
        "missing default note:\n{err_after_default}"
    );

    let err_dup = check_single_error(
        "\
enum Color {
    Red
    Blue
}
fn f(c: Color) -> int {
    return switch c {
    case Color.Red: 1
    case Color.Red: 2
    case Color.Blue: 3
    }
}
",
    );
    assert!(
        err_dup.contains("unreachable switch case"),
        "unexpected error:\n{err_dup}"
    );

    let err_nested_dup = check_single_error(
        "\
enum E {
    Empty
    Bad(c: int)
}
fn f(r: Result[int, E]) -> int {
    return switch r {
    case Ok(v): v
    case Err(_): 0
    case Err(E.Bad(c)): c
    }
}
",
    );
    assert!(
        err_nested_dup.contains("unreachable switch case"),
        "unexpected error:\n{err_nested_dup}"
    );
}

#[test]
fn rejects_unused_locals_match_bindings_and_or_bindings() {
    let err_local = check_single_error(
        "\
fn main() {
    x := 42
}
",
    );
    assert!(
        err_local.contains("unused local variable `x`"),
        "unexpected error:\n{err_local}"
    );
    assert!(
        err_local.contains("fix │ _ := 42"),
        "missing fix:\n{err_local}"
    );

    let err_write_only = check_single_error(
        "\
fn main() {
    mut x := 1
    x = 2
}
",
    );
    assert!(
        err_write_only.contains("unused local variable `x`"),
        "unexpected error:\n{err_write_only}"
    );

    let err_switch_bind = check_single_error(
        "\
fn f(x: Option[int]) -> int {
    return switch x {
    case Some(h): 1
    case None: 0
    }
}
",
    );
    assert!(
        err_switch_bind.contains("unused local variable `h`"),
        "unexpected error:\n{err_switch_bind}"
    );
    assert!(
        err_switch_bind.contains("fix │ case Some(_): 1"),
        "missing fix:\n{err_switch_bind}"
    );

    let err_or_bind = check_single_error(
        "\
fn f(r: Result[int, string]) -> int {
    v := r or e {
        return 0
    }
    return v
}
",
    );
    assert!(
        err_or_bind.contains("unused local variable `e`"),
        "unexpected error:\n{err_or_bind}"
    );
    assert!(
        err_or_bind.contains("fix │ v := r or _ {"),
        "missing fix:\n{err_or_bind}"
    );
}

#[test]
fn skips_match_exhaustiveness_when_arm_pattern_has_error() {
    let err_arity = check_single_error(
        "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

fn area(s: Shape) -> int {
    return switch s {
    case Shape.Point: 0
    case Shape.Circle(r): r
    case Shape.Rect(w): w
    }
}
",
    );
    assert!(
        err_arity.contains("`Shape.Rect` has 2 field(s), but got 1"),
        "unexpected error:\n{err_arity}"
    );
    assert!(
        err_arity.contains("  hint: write `Shape.Rect(_, _)`"),
        "missing real-code fix:\n{err_arity}"
    );
    assert!(
        !err_arity.contains("does not cover all cases"),
        "should not cascade missing-case error:\n{err_arity}"
    );

    // Unused functions are still checked by sema.
    let err_unused_fn = check_single_error(
        "\
fn dead_helper() -> int {
    return true
}

fn main() {
    print(\"ok\")
}
",
    );
    assert!(
        err_unused_fn.contains("expected `int`, got `bool`"),
        "expected sema to check unused functions:\n{err_unused_fn}"
    );
}

// spec: STM-14
#[test]
fn checks_stm14_switch_constants_ranges_and_strings() {
    // Exhaustive u8 without default
    let _ = check_ok(
        "\
const MID: u8 = 128
fn f(c: u8) -> int {
    return switch c {
    case 0..128: 1
    case MID..=255: 2
    }
}
",
    );

    // Exhaustive i8 without default
    let _ = check_ok(
        "\
fn sign(x: i8) -> int {
    return switch x {
    case -128..0: -1
    case 0: 0
    case 1..=127: 1
    }
}
",
    );

    // Character literals and ranges on u8 with default
    let _ = check_ok(
        "\
fn kind(c: u8) -> int {
    return switch c {
    case '0'..='9': 1
    case 'a'..='z', 'A'..='Z': 2
    case '\\n', '\\r', '\\t', ' ': 3
    default: 0
    }
}
",
    );

    // String switch with const and default
    let _ = check_ok(
        "\
const QUIT = \"quit\"
fn cmd(s: string) -> int {
    return switch s {
    case \"help\", \"h\": 1
    case QUIT: 2
    default: 0
    }
}
",
    );

    // Overlapping range error
    let ov = check_single_error(
        "\
fn f(c: u8) -> int {
    return switch c {
    case 0..=10: 1
    case 5..=20: 2
    default: 0
    }
}
",
    );
    assert!(ov.contains("overlapping switch case"), "{ov}");

    // Non-exhaustive u8 names missing range
    let miss_u8 = check_single_error(
        "\
fn f(c: u8) -> int {
    return switch c {
    case 0..=100: 1
    }
}
",
    );
    assert!(miss_u8.contains("missing `101..=255`"), "{miss_u8}");

    // Switch on int requires default
    let miss_int = check_single_error(
        "\
fn f(x: int) -> int {
    return switch x {
    case 0: 1
    }
}
",
    );
    assert!(miss_int.contains("add `default:`"), "{miss_int}");

    // Switch on string requires default
    let miss_str = check_single_error(
        "\
fn f(s: string) -> int {
    return switch s {
    case \"a\": 1
    }
}
",
    );
    assert!(miss_str.contains("add `default:`"), "{miss_str}");

    // Duplicate string case is unreachable
    let dup_str = check_single_error(
        "\
fn f(s: string) -> int {
    return switch s {
    case \"a\": 1
    case \"a\": 2
    default: 0
    }
}
",
    );
    assert!(dup_str.contains("unreachable switch case"), "{dup_str}");
}
