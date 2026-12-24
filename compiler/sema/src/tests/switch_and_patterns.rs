//! Semantic tests for `switch`/`case` nested patterns, duplicate/unreachable arms, unused bindings, and range patterns.

use super::{check, check_ok, check_single_error, check_single_hint};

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
fn hints_unused_locals_for_switch_and_or_bindings_with_no_false_err_unused() {
    let hint_local = check_single_hint(
        "\
fn main() {
    x := 42
}
",
    );
    assert_eq!(
        hint_local,
        "\
test.den:2:5: hint: unused local variable `x`
    2 │ x := 42
      │ ─
  fix │ _ := 42
"
    );

    let hint_write_only = check_single_hint(
        "\
fn main() {
    mut x := 1
    x = 2
}
",
    );
    assert_eq!(
        hint_write_only,
        "\
test.den:2:9: hint: unused local variable `x`
    2 │ mut x := 1
      │     ─

  hint: name it `_`
"
    );

    let hint_for_bind = check_single_hint(
        "\
fn main() {
    for i in 0..5 {
    }
}
",
    );
    assert_eq!(
        hint_for_bind,
        "\
test.den:2:9: hint: unused local variable `i`
    2 │ for i in 0..5 {
      │     ─
  fix │ for _ in 0..5 {
"
    );

    let hint_switch_bind = check_single_hint(
        "\
fn f(x: Option[int]) -> int {
    return switch x {
    case Some(h): 1
    case None: 0
    }
}
",
    );
    assert_eq!(
        hint_switch_bind,
        "\
test.den:3:15: hint: unused local variable `h`
    3 │ case Some(h): 1
      │           ─
  fix │ case Some(_): 1
"
    );

    let hint_or_bind = check_single_hint(
        "\
fn f(r: Result[int, string]) -> int {
    v := r or e {
        return 0
    }
    return v
}
",
    );
    assert_eq!(
        hint_or_bind,
        "\
test.den:2:15: hint: unused local variable `e`
    2 │ v := r or e {
      │           ─
  fix │ v := r or _ {
"
    );

    // Regression guard for R12(2): broken `Err(e).clone_in(mem.heap)` must NOT emit unused `e`.
}

#[test]
fn err_clone_in_bad_fix_does_not_mark_err_local_unused() {
    let res = check(
        "\
use std.mem
enum E { Msg(s: string) }
fn f(r: Result[int, E]) -> Result[int, E] {
    arena := mem.Arena.new(64)
    with Alloc = arena.alloc() {
        n := r or e { return Err(e).clone_in(mem.heap) }
        return n
    }
}
",
    );
    assert_eq!(res.errors.len(), 1, "{:?}", res.errors);
    assert!(
        res.errors[0]
            .message
            .contains("cannot tell the success type for `Err` here"),
        "{:?}",
        res.errors
    );
    assert!(res.hints.is_empty(), "false hint: {:?}", res.hints);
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

#[test]
fn lifted_option_patterns_and_switch_to_if_hint() {
    check_ok(
        "\
fn classify(ch: Option[u8]) -> int {
    return switch ch {
    case ':': 1
    case '0'..='9': 2
    case None: 0
    default: 3
    }
}
",
    );

    let bare_err = check_single_error(
        "\
fn f(x: Option[int]) -> int {
    return switch x {
    case v: 1
    case None: 0
    }
}
",
    );
    assert!(
        bare_err.contains("is not a valid `Option` pattern"),
        "got:\n{bare_err}"
    );

    let hint = check_single_hint(
        "\
fn f(x: Option[int]) {
    switch x {
        case Some(v):
            print(\"{v}\")
        case None:
    }
}
",
    );
    assert!(
        hint.contains("if v := x"),
        "expected switch-to-if hint, got:\n{hint}"
    );
}

#[test]
fn bare_enum_variant_in_switch_pattern_is_rejected_with_dot_fix() {
    let unit_err = check_single_error(
        "\
enum Action {
    Help
    Switch
}

fn f(a: Action) -> int {
    return switch a {
    case Help: 1
    case .Switch: 2
    }
}
",
    );
    assert!(
        unit_err.contains("enum variant `Help` in a pattern needs a leading `.`")
            && unit_err.contains("case .Help: 1"),
        "got:\n{unit_err}"
    );

    let payload_err = check_single_error(
        "\
enum ErrKind {
    Invalid(off: int)
}

fn f(e: ErrKind) -> int {
    return switch e {
    case Invalid(off): off
    }
}
",
    );
    assert!(
        payload_err.contains("enum variant `Invalid` in a pattern needs a leading `.`")
            && payload_err.contains("case .Invalid(off): off"),
        "got:\n{payload_err}"
    );

    let sub_err = check_single_error(
        "\
enum Action {
    Help
    Switch
}

fn f(a: Option[Action]) -> int {
    return switch a {
    case Some(Help): 1
    case Some(.Switch): 2
    case None: 0
    }
}
",
    );
    assert!(
        sub_err.contains("enum variant `Help` in a pattern needs a leading `.`")
            && sub_err.contains("case Some(.Help): 1"),
        "got:\n{sub_err}"
    );

    let err_set_err = check_single_error(
        "\
enum E1 { Bad(n: int) }
enum E2 { Oops }

fn g(b: bool) -> Result[int, _] {
    if b { return Err(E1.Bad(1)) }
    return Err(E2.Oops)
}

fn f(b: bool) -> int {
    return switch g(b) {
    case Ok(v): v
    case Err(Bad(n)): n
    case Err(.Oops): 0
    }
}
",
    );
    assert!(
        err_set_err.contains("enum variant `Bad` in a pattern needs a leading `.`")
            && err_set_err.contains("case Err(.Bad(n)): n"),
        "got:\n{err_set_err}"
    );

    // Non-variant bare identifiers in sub-patterns still bind normally.
    check_ok(
        "\
enum Action {
    Help
    Switch
}

fn f(a: Option[Action]) -> int {
    return switch a {
    case Some(act):
        switch act {
        case .Help: 1
        case .Switch: 2
        }
    case None: 0
    }
}
",
    );
}
