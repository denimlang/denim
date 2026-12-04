use crate::{check, render_errors};

use super::check_single_error;

#[test]
fn rejects_non_bool_conditions_and_wrong_not_operators() {
    let rendered = check_single_error("fn f(x: int) {\n    if x {\n    }\n}\n");
    assert_eq!(
        rendered,
        "\
error: `if` condition must be `bool`, got `int`
  ┌─ test.nk:2:8
  │
2 │     if x {
  │        ^
  │
  = fix: write `if x != 0`
"
    );

    assert!(
        check_single_error("fn f(x: int) {\n    for x {\n    }\n}\n")
            .contains("fix: write `for x != 0`")
    );
    assert!(
        check_single_error("fn f(x: int) {\n    _ := !x\n}\n")
            .contains("`!` expects `bool`, got `int`")
    );
    assert!(
        check_single_error("fn f(b: bool) {\n    _ := ~b\n}\n")
            .contains("fix: write `!b` for boolean NOT")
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
error: `Point` has no method `double`, but a function `double(...)` exists
  ┌─ test.nk:7:12
  │
7 │     _ := p.double()
  │            ^^^^^^
  │
  = fix: write `double(p)`
"
    );
}

#[test]
fn rejects_forged_capabilities_and_invalid_main() {
    let forged_env = "\
fn main() {
    e := Env{}
    e.out.print(\"hi\")
}
";
    let rendered = check_single_error(forged_env);
    assert_eq!(
        rendered,
        "\
error: cannot create `Env` directly
  ┌─ test.nk:2:10
  │
2 │     e := Env{}
  │          ^^^^^
  │
  = code can only use capabilities it was handed
  = fix: pass capabilities down from `main(env: Env)`
"
    );

    // Struct with omitted capability field cannot zero-init
    assert!(
        check_single_error("struct Holder { o: Out }\nfn main() {\n    _ := Holder{}\n}\n")
            .contains("holds a capability and must be set explicitly")
    );

    // Invalid `main` signature
    assert!(
        check_single_error("fn main(x: int) {}\n")
            .contains("fix: write `fn main(env: Env)` or `fn main()`")
    );
    assert!(
        check_single_error("fn main() -> string {\n    return \"hi\"\n}\n")
            .contains("`main` cannot return `string`")
    );

    // Unknown field on Env / unknown method on Out
    assert!(
        check_single_error("fn main(env: Env) {\n    _ := env.fs\n}\n")
            .contains("`Env` has no field `fs`")
    );
    assert!(
        check_single_error("fn main(env: Env) {\n    env.out.write(\"hi\")\n}\n")
            .contains("fix: write `env.out.print(...)`")
    );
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
            .contains("`f` can reach the end without returning a `int`")
    );
    assert!(
        check_single_error("fn f() {\n    return 1\n}\n")
            .contains("this function does not return a value")
    );
    assert!(
        check_single_error("fn f() -> int {\n    return\n}\n")
            .contains("`return` needs a `int` value")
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
        check_single_error("fn f() {\n    x := 1\n    x := 2\n}\n")
            .contains("`x` is already declared in this scope")
    );

    // Unknown impl target & field/method collision
    assert!(
        check_single_error("impl Missing {}\n")
            .contains("cannot add methods to unknown type `Missing`")
    );
    assert!(
        check_single_error("struct S { x: int }\nimpl S {\n    fn x(self) {}\n}\n")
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
            "struct P { x: int }\nfn main(env: Env) {\n    p := P{}\n    env.out.print(\"{p}\")\n}\n"
        )
        .contains("cannot format `P` inside a string")
    );

    // Undefined variable inside interpolation produces 1 error, no cascade
    assert!(
        check_single_error("fn main(env: Env) {\n    env.out.print(\"val={missing}\")\n}\n")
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
    let rendered = render_errors("test.nk", src, &res.errors);
    let first_idx = rendered.find("unknown_first").expect("first");
    let second_idx = rendered.find("unknown_second").expect("second");
    assert!(first_idx < second_idx);
}
