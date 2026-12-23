//! Rejection and diagnostic-ordering tests for M1 type, condition, control-flow, and capability errors.

use crate::{check, render_errors};

use super::check_single_error;

#[test]
fn rejects_non_bool_conditions_and_wrong_not_operators() {
    let rendered = check_single_error("fn f(x: int) {\n    if x {\n    }\n}\n");
    assert_eq!(
        rendered,
        "\
test.den:2:8: `if` condition must be `bool`, got `int`
    2 │ if x {
      │    ─

  hint: write `if x != 0`
"
    );

    assert!(
        check_single_error("fn f(x: int) {\n    for x {\n    }\n}\n")
            .contains("  hint: write `for x != 0`")
    );
    assert!(
        check_single_error("fn f(x: int) {\n    _ := !x\n}\n")
            .contains("`!` expects `bool`, got `int`")
    );
    assert!(
        check_single_error("fn f(b: bool) {\n    _ := ~b\n}\n")
            .contains("  hint: write `!b` for boolean NOT")
    );
    assert!(
        check_single_error("fn main() {\n    _ := 1 == true\n}\n")
            .contains("cannot compare `int` and `bool`")
    );
}

#[test]
fn rejects_ufcs_and_suggests_free_function_call() {
    let src = "\
struct Point { x: int }
fn double(p: Point) -> int {
    return p.x * 2
}
fn main() {
    p := Point{x: 3}
    _ := p.double()
}
";
    let rendered = check_single_error(src);
    assert_eq!(
        rendered,
        "\
test.den:7:12: `Point` has no method `double`, but a function `double(...)` exists
    7 │ _ := p.double()
      │        ──────

  hint: write `double(p)`
"
    );
}

#[test]
fn rejects_forged_capabilities_and_invalid_main() {
    let forged_fs = "\
fn main() {
    f := Fs{}
    _ := f
}
";
    let rendered = check_single_error(forged_fs);
    assert_eq!(
        rendered,
        "\
test.den:2:10: cannot create capability `Fs` directly
    2 │ f := Fs{}
      │      ────

  hint: use the runtime context or a test stand-in such as `sim.Disk.new().fs()`
"
    );

    // Struct with omitted capability field cannot zero-init
    assert!(
        check_single_error("struct Holder { c: Clock }\nfn main() {\n    _ := Holder{}\n}\n")
            .contains("holds a capability and must be set explicitly")
    );

    // Invalid `main` signature
    assert!(check_single_error("fn main(x: int) {}\n").contains("`main` takes no parameters"));
    assert!(
        check_single_error("fn main() -> string {\n    return \"hi\"\n}\n")
            .contains("`main` cannot return `string`")
    );

    // `Env` and `Out` are removed in M4a
    assert!(check_single_error("fn f(x: Env) { _ := x }\n").contains("unknown type `Env`"));
    assert!(check_single_error("fn f(x: Out) { _ := x }\n").contains("unknown type `Out`"));
}

#[test]
fn rejects_control_flow_and_return_errors() {
    assert!(
        check_single_error("fn main() {\n    break\n}\n")
            .contains("`break` can only be used inside a `for` loop")
    );
    assert!(
        check_single_error("fn main() {\n    continue\n}\n")
            .contains("`continue` can only be used inside a `for` loop")
    );
    assert!(
        check_single_error("fn f(x: int) -> int {\n    if x > 0 {\n        return 1\n    }\n}\n")
            .contains("`f` can reach the end without returning an `int`")
    );
    assert!(
        check_single_error("fn f() {\n    return 1\n}\n")
            .contains("this function does not return a value")
    );
    assert!(
        check_single_error("fn f() -> int {\n    return\n}\n")
            .contains("`return` needs an `int` value")
    );
    assert!(
        check_single_error("fn main() {\n    for mut i in 0..10 {\n    }\n}\n")
            .contains("cannot mark range loop variable `i` as `mut`")
    );
    assert!(
        check_single_error("fn main() {\n    for i in 0.. {\n    }\n}\n")
            .contains("`for` range needs both a start and an end")
    );
    assert!(
        check_single_error("fn main() {\n    for x in 42 {\n    }\n}\n")
            .contains("cannot loop over `int`")
    );
}

#[test]
fn rejects_struct_array_const_and_interpolation_errors() {
    // Recursive infinite-size struct
    assert!(
        check_single_error("struct Node {\n    next: Node\n}\n")
            .contains("struct `Node` contains itself directly and would have infinite size")
    );

    // Duplicate declarations
    assert!(
        check_single_error("struct A { x: int }\nstruct A { y: int }\n")
            .contains("`A` is already defined as a struct")
    );
    assert!(
        check_single_error("struct A {\n    x: int\n    x: int\n}\n")
            .contains("field `x` is already defined on struct `A`")
    );
    assert!(
        check_single_error("fn f() {\n    x := 1\n    x := 2\n}\n").contains(
            "`x` is already declared on line 2; assign with `x = ...` or pick a new name"
        )
    );

    // Field/method collision
    assert!(
        check_single_error("struct S {\n    x: int\n\n    fn x(self) {}\n}\n")
            .contains("method `x` has the same name as field `x` on `S`")
    );

    // Array & const errors
    assert!(
        check_single_error("const A = B\nconst B = A\n").contains("refers to itself in a cycle")
    );
    assert!(
        check_single_error("fn f(x: [-1]int) {}\n").contains("array length cannot be negative")
    );
    assert!(
        check_single_error("const A: [3]int = [1, 2]\n").contains("expected 3 elements, got 2")
    );
    assert!(
        check_single_error("fn main() {\n    _ := []\n}\n")
            .contains("cannot tell the element type of empty array `[]`")
    );
    assert!(
        check_single_error("fn main() {\n    _ := [4]int{x: 1}\n}\n")
            .contains("array zero-value literal cannot have fields")
    );
    assert!(
        check_single_error("fn main() {\n    a := [1, 2]\n    _ := a[true]\n}\n")
            .contains("expected `int`, got `bool`")
    );

    // Non-printable type in string interpolation
    assert!(
        check_single_error(
            "struct P { x: int }\nfn main() {\n    p := P{}\n    print(\"{p}\")\n}\n"
        )
        .contains("cannot format `P` inside a string")
    );

    // Undefined variable inside interpolation produces 1 error, no cascade
    assert!(
        check_single_error("fn main() {\n    print(\"val={missing}\")\n}\n")
            .contains("unknown variable `missing`")
    );
}

#[test]
fn errors_are_sorted_in_line_order() {
    let src = "\
fn main() {
    a := unknown_first
    b := unknown_second
}
";
    let res = check(src);
    assert_eq!(res.errors.len(), 2);
    assert!(res.errors[0].span.start < res.errors[1].span.start);
    let rendered = render_errors("test.den", src, &res.errors);
    let first_idx = rendered.find("unknown_first").expect("first");
    let second_idx = rendered.find("unknown_second").expect("second");
    assert!(first_idx < second_idx);
}

#[test]
fn trailing_binary_op_before_void_or_never_call_points_at_operator() {
    let void_src = "\
fn main() {
    mut y := 1
    y = y +
    print(\"{y}\")
}
";
    let void_err = check_single_error(void_src);
    assert_eq!(
        void_err,
        "\
test.den:3:11: `+` has no right side on this line
    3 │ y = y +
      │       ─ continues onto line 4, which gives no value
"
    );

    let never_src = "\
fn main() {
    mut y := 1
    y = y +
    panic(\"stop\")
}
";
    let never_err = check_single_error(never_src);
    assert_eq!(
        never_err,
        "\
test.den:3:11: `+` has no right side on this line
    3 │ y = y +
      │       ─ continues onto line 4, which gives no value
"
    );

    // Same-line void call keeps the regular type error.
    let same_line =
        check_single_error("fn main() {\n    mut y := 1\n    y = y + print(\"{y}\")\n}\n");
    assert!(
        same_line.contains("`+` expects integers, got `void`"),
        "expected regular type error on same line:\n{same_line}"
    );

    // Trailing operator followed by a non-void/non-never call keeps the regular type error.
    let other_type = check_single_error(
        "fn word() -> string { return \"hi\" }\nfn main() {\n    mut y := 1\n    y = y +\n    word()\n}\n",
    );
    assert!(
        other_type.contains("`+` expects integers, got `string`"),
        "expected regular type error for non-void call:\n{other_type}"
    );
}

#[test]
fn brackets_on_wrong_side_of_value_name_suggest_postfix_form() {
    let list_err =
        check_single_error("fn test() -> []int {\n    data := [..]int{}\n    return [..]data\n}\n");
    assert!(
        list_err
            .contains("test.den:3:12: `[..]data` is a list type; a view of `data` is `data[..]`")
            && list_err.contains("  fix │ return data[..]"),
        "unexpected `[..]data` error:\n{list_err}"
    );

    let view_err =
        check_single_error("fn test() -> []int {\n    data := [..]int{}\n    return []data\n}\n");
    assert!(
        view_err.contains("test.den:3:12: `[]data` is a view type; a view of `data` is `data[..]`")
            && view_err.contains("  fix │ return data[..]"),
        "unexpected `[]data` error:\n{view_err}"
    );

    let arr_err =
        check_single_error("fn test() -> int {\n    data := [1, 2, 3]\n    return [0]data\n}\n");
    assert!(
        arr_err.contains(
            "test.den:3:12: `[0]data` is an array type; an element of `data` is `data[0]`"
        ) && arr_err.contains("  fix │ return data[0]"),
        "unexpected `[0]data` error:\n{arr_err}"
    );

    // When the name is a type, not a value in scope, do not suggest `int[..]`.
    let type_err = check_single_error("fn test() -> [..]int {\n    return [..]int\n}\n");
    assert!(
        type_err.contains("expected `{` after `[..]int`")
            && type_err.contains("  fix │ return [..]int{}"),
        "unexpected `[..]int` error:\n{type_err}"
    );
}

#[test]
fn package_types_used_as_values_are_not_reported_missing() {
    let err = check_single_error("use std.mem\n\nfn main() {\n    x := mem.Arena\n}\n");
    assert!(
        err.contains("`mem.Arena` is a type, not a value") && err.contains("mem.Arena.new(cap)"),
        "unexpected `mem.Arena` error:\n{err}"
    );
}
