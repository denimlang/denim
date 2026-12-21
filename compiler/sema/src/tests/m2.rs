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

fn find(xs: []int, needle: int) -> Option[int] {
    for i in 0..xs.len {
        if xs[i] == needle {
            return Some(i)
        }
    }
    return None
}

fn find_doubled(xs: []int, needle: int) -> Option[int] {
    idx := find(xs, needle)?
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

#[test]
fn option_result_lifting_and_void_result_rules() {
    check_ok(
        "\
enum E {
    Bad
}
struct BoxOpt {
    val: Option[u8]
}
fn deep_ret(c: bool) -> Result[Option[u8], E] {
    if c {
        return 7
    }
    return None
}
fn outer_none() -> Option[Option[int]] {
    return None
}
fn take_opt(x: Option[u8]) -> u8 {
    return x or 0
}
fn void_ok(flag: bool) -> Result[void, E] {
    if flag {
        return
    }
    if !flag {
        return Err(E.Bad)
    }
}
fn main() {
    _ := deep_ret(true)
    _ := outer_none()
    _ := take_opt(9)
    b := BoxOpt { val: 4 }
    _ := b.val
    mut m := Option[int](None)
    m = 42
    _ := m
    a := if true then 1 else None
    c := if false then None else 2
    d := if true then 3 else Err(E.Bad)
    e := if false then Err(E.Bad) else 4
    s := switch 1 {
        case 1: 10
        default: None
    }
    r := switch 1 {
        case 1: 20
        default: Err(E.Bad)
    }
    _ := a
    _ := c
    _ := d
    _ := e
    _ := s
    _ := r
    _ := void_ok(true)
}
",
    );
}

#[test]
fn option_result_lifting_rejects_err_try_and_void_return() {
    assert!(
        check_single_error(
            "\
enum E {
    Bad
}
fn bad() -> Option[Result[int, E]] {
    return Err(E.Bad)
}
"
        )
        .contains("`Err` does not lift into `Option`")
    );
    assert!(
        check_single_error(
            "\
enum E1 { A }
enum E2 { B }
fn bad() -> Result[Result[int, E2], E1] {
    return Err(E2.B)
}
"
        )
        .contains("expected `E1`, got `E2`")
    );
    assert!(
        check_single_error(
            "\
enum E { Bad }
fn opt_try(x: Option[int]) -> Result[Option[int], E] {
    v := x?
    return v
}
"
        )
        .contains("`?` on `Option` requires this function to return `Option[...]`")
    );
    assert!(
        check_single_error(
            "\
enum E { Bad }
fn noop() {}
fn bad() -> Result[void, E] {
    return noop()
}
"
        )
        .contains("cannot return a `void` value from `Result[void, E]`")
    );
}

#[test]
fn option_equality_and_removed_is_some_is_none() {
    check_ok(
        "\
fn peek(c: bool) -> Option[u8] {
    if c {
        return ':'
    }
    return None
}
fn main() {
    a := peek(true) == ':'
    b := ':' == peek(false)
    c := peek(true) != None
    d := None == peek(false)
    mut cb := Option[fn() -> int](None)
    e := cb == None
    f := cb != None
    _ := a
    _ := b
    _ := c
    _ := d
    _ := e
    _ := f
}
",
    );

    let err_some = check_single_error(
        "\
fn f(x: Option[int]) -> bool {
    return x.is_some()
}
",
    );
    assert!(
        err_some.contains("`Option` has no `.is_some()` method")
            && err_some.contains("fix │ return x != None"),
        "got:\n{err_some}"
    );

    let err_none = check_single_error(
        "\
fn f(x: Option[int]) -> bool {
    return x.is_none()
}
",
    );
    assert!(
        err_none.contains("`Option` has no `.is_none()` method")
            && err_none.contains("fix │ return x == None"),
        "got:\n{err_none}"
    );

    let err_fn_eq = check_single_error(
        "\
fn g() -> int { return 1 }
fn f(x: Option[fn() -> int]) -> bool {
    return x == g
}
",
    );
    assert!(
        err_fn_eq.contains("values of function or closure type cannot be compared"),
        "got:\n{err_fn_eq}"
    );
}

#[test]
fn if_bind_and_for_bind_option_checks() {
    check_ok(
        "\
fn step(mut n: int) -> Option[int] {
    if n > 0 {
        n -= 1
        return n
    }
    return None
}
fn main() {
    mut n := 3
    if x := step(mut n) {
        _ := x
    } else if y := step(mut n) {
        _ := y
    } else {
        n = 0
    }
    for v := step(mut n) {
        _ := v
    }
}
",
    );

    let err_if_bool = check_single_error(
        "\
fn main() {
    if x := true {
        _ := x
    }
}
",
    );
    assert!(
        err_if_bool.contains("takes an `Option`, got `bool`")
            && err_if_bool.contains("without `:=`"),
        "got:\n{err_if_bool}"
    );

    let err_if_res = check_single_error(
        "\
enum E { Bad }
fn f() -> Result[int, E] { return 1 }
fn main() {
    if x := f() {
        _ := x
    }
}
",
    );
    assert!(
        err_if_res.contains("takes an `Option`, got `Result[int, E]`")
            && err_if_res.contains("or e"),
        "got:\n{err_if_res}"
    );

    let err_for_bool = check_single_error(
        "\
fn main() {
    for x := true {
        _ := x
    }
}
",
    );
    assert!(
        err_for_bool.contains("takes an `Option`, got `bool`")
            && err_for_bool.contains("without `:=`"),
        "got:\n{err_for_bool}"
    );

    let err_for_res = check_single_error(
        "\
enum E { Bad }
fn f() -> Result[int, E] { return 1 }
fn main() {
    for x := f() {
        _ := x
    }
}
",
    );
    assert!(
        err_for_res.contains("takes an `Option`, got `Result[int, E]`"),
        "got:\n{err_for_res}"
    );
}

#[test]
fn if_bind_then_else_and_option_if_and_try_fixes() {
    check_ok(
        "\
fn pick(a: Option[int], b: Option[int]) -> int {
    return if x := a then x + 1 else if y := b then y * 2 else 0
}
",
    );

    let err_if_opt = check_single_error(
        "\
fn f(my_opt: Option[int]) -> int {
    return if my_opt then 1 else 0
}
",
    );
    assert!(
        err_if_opt.contains("my_opt or default") && err_if_opt.contains("if x := my_opt then"),
        "got:\n{err_if_opt}"
    );

    let err_opt_try = check_single_error(
        "\
fn maybe() -> Option[int] { return None }
fn f() -> Result[int, string] {
    v := maybe()?
    return v
}
",
    );
    assert!(
        err_opt_try.contains("fix │ v := maybe() or { return Err(...) }"),
        "got:\n{err_opt_try}"
    );
}
