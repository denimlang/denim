//! Unit tests for no-shadowing rules, unwrap-under-same-name exception, and reserved built-in names.

use super::{check_ok, check_single_error};
use crate::{check, render_errors};

const RESERVED_NAMES: &[&str] = &[
    "print", "eprint", "panic", "assert", "Some", "None", "Ok", "Err", "target",
];

#[test]
fn reserved_builtin_names_rejected_in_all_declaration_positions_with_fix() {
    for &name in RESERVED_NAMES {
        let local_src = format!("fn main() {{\n    {name} := 1\n    _ := {name}\n}}\n");
        let param_src =
            format!("fn f({name}: int) -> int {{\n    return {name}\n}}\nfn main() {{}}\n");
        let fn_src = format!("fn {name}() {{}}\nfn main() {{}}\n");
        let struct_src = format!("struct {name} {{\n    x: int\n}}\nfn main() {{}}\n");
        let enum_src = format!("enum {name} {{\n    A\n}}\nfn main() {{}}\n");
        let alias_src = format!("type {name} = int\nfn main() {{}}\n");
        let distinct_src = format!("type {name} = distinct int\nfn main() {{}}\n");
        let concept_src = format!("concept {name} {{\n    fn m(self) -> int\n}}\nfn main() {{}}\n");

        let const_src = format!("const {name} = 3\nfn main() {{}}\n");
        let global_src = format!("mut {name} := Atomic.new(1)\nfn main() {{}}\n");
        let type_param_src = format!("struct P[{name}] {{\n    x: {name}\n}}\nfn main() {{}}\n");

        let cases = [
            ("const", &const_src, "a constant"),
            ("global", &global_src, "a global"),
            ("type param", &type_param_src, "a type parameter"),
            ("local", &local_src, "a local"),
            ("param", &param_src, "a parameter"),
            ("fn", &fn_src, "a function"),
            ("struct", &struct_src, "a struct"),
            ("enum", &enum_src, "an enum"),
            ("alias", &alias_src, "a type"),
            ("distinct", &distinct_src, "a type"),
            ("concept", &concept_src, "a concept"),
        ];

        for (label, src, kind) in cases {
            let res = check(src);
            let rendered = render_errors("test.den", src, &res.errors);
            let want_msg =
                format!("`{name}` is a reserved built-in name and cannot be declared as {kind}");
            assert!(
                rendered.contains(&want_msg),
                "{name} ({label}): expected `{want_msg}` in:\n{rendered}"
            );
            assert!(
                rendered.contains("fix │"),
                "{name} ({label}): expected rename `fix │` line in:\n{rendered}"
            );
        }
    }
}

#[test]
fn shadowing_rejected_across_scopes_and_binding_forms() {
    let cases = [
        (
            "same_scope",
            "fn main() {\n    x := 1\n    x := 2\n    _ := x\n}\n",
            "`x` is already declared on line 2; assign with `x = ...` or pick a new name",
        ),
        (
            "inner_block_local",
            "fn main() {\n    x := 1\n    if true {\n        x := 2\n        _ := x\n    }\n    _ := x\n}\n",
            "`x` is already declared on line 2; assign with `x = ...` or pick a new name",
        ),
        (
            "inner_block_param",
            "fn f(x: int) -> int {\n    if x > 0 {\n        x := 2\n        return x\n    }\n    return x\n}\nfn main() { _ := f(1) }\n",
            "`x` is already declared on line 1; assign with `x = ...` or pick a new name",
        ),
        (
            "for_range_shadows_outer",
            "fn main() {\n    i := 0\n    for i in 0..3 {\n        _ := i\n    }\n    _ := i\n}\n",
            "`i` is already declared on line 2; assign with `i = ...` or pick a new name",
        ),
        (
            "with_shadows_outer",
            "fn main() {\n    mut xs := [1, 2]\n    s := 0\n    with mut s := xs {\n        s[0] = 3\n    }\n    _ := s\n}\n",
            "`s` is already declared on line 3; assign with `s = ...` or pick a new name",
        ),
        (
            "or_err_binding_shadows_outer",
            "fn fail() -> Result[int, string] { return Err(\"x\") }\nfn main() {\n    e := 1\n    _ := fail() or e {\n        _ := e\n        return\n    }\n    _ := e\n}\n",
            "`e` is already declared on line 3; assign with `e = ...` or pick a new name",
        ),
        (
            "closure_param_shadows_outer",
            "fn apply(f: fn(int) -> int, n: int) -> int { return f(n) }\nfn main() {\n    x := 1\n    _ := x + apply(x => x + 1, 2)\n}\n",
            "`x` is already declared on line 3; assign with `x = ...` or pick a new name",
        ),
        (
            "closure_body_shadows_outer",
            "fn apply(f: fn(int) -> int, n: int) -> int { return f(n) }\nfn main() {\n    x := 1\n    _ := x + apply(y => {\n        x := y\n        return x\n    }, 2)\n}\n",
            "`x` is already declared on line 3; assign with `x = ...` or pick a new name",
        ),
        (
            "or_other_not_same_name_unwrap",
            "fn main() {\n    v := 1\n    other := Option[int](Some(2))\n    v := other or { return }\n    _ := v\n}\n",
            "`v` is already declared on line 2; assign with `v = ...` or pick a new name",
        ),
        (
            "narrow_other_not_same_name_unwrap",
            "fn main() {\n    v := 1\n    other := 2\n    v := u8(other) else { return }\n    _ := v\n}\n",
            "`v` is already declared on line 2; assign with `v = ...` or pick a new name",
        ),
        (
            "switch_err_not_allowed_unwrap",
            "fn main() {\n    v := Result[int, int](Err(1))\n    switch v {\n        case Ok(x): _ := x\n        case Err(v): _ := v\n    }\n}\n",
            "`v` is already declared on line 2; assign with `v = ...` or pick a new name",
        ),
        (
            "switch_nested_some_not_allowed_unwrap",
            "fn main() {\n    v := Option[Option[int]](Some(Some(1)))\n    switch v {\n        case Some(Some(v)): _ := v\n        default:\n    }\n}\n",
            "`v` is already declared on line 2; assign with `v = ...` or pick a new name",
        ),
        (
            "switch_other_scrutinee_not_allowed",
            "fn main() {\n    v := 1\n    other := Option[int](Some(2))\n    switch other {\n        case Some(v): _ := v\n        case None:\n    }\n    _ := v\n}\n",
            "`v` is already declared on line 2; assign with `v = ...` or pick a new name",
        ),
    ];

    for (name, src, want) in cases {
        let err = check_single_error(src);
        assert!(err.contains(want), "{name}: expected `{want}` in:\n{err}");
    }
}

#[test]
fn sibling_reuse_five_unwraps_and_reserved_members_accepted() {
    check_ok(
        "\
struct S {
    target: int
    list: int
}
struct R {
    base: int

    fn target(self) -> int { return self.base }
    fn list(self) -> int { return self.base + 1 }
}
enum E {
    Some
    None
    Ok
    Err
    target
    list
}
fn unwraps(a: Option[int], b: Option[int], c: Option[int], d: int, e: Result[int, string]) -> int {
    mut sum := 0
    for i in 0..2 { sum += i }
    for i in 0..2 { sum += i }
    if a := a { sum += a }
    sum += if b := b then b else 0
    c := c or 0
    sum += c
    d := u8(d) else { return sum }
    sum += int(d)
    switch e {
        case Ok(e): sum += e
        case Err(_):
    }
    return sum
}
fn main() {
    s := S{ target: 1, list: 2 }
    r := R{ base: s.target + s.list }
    _ := r.target() + r.list()
    _ := E.target
    _ := unwraps(Some(1), Some(2), Some(3), 4, Ok(5))
}
",
    );
}
