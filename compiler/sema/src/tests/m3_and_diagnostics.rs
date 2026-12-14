//! Semantic tests for M3 constructs, hints, non-cascading diagnostics, `defer`, and enum zero-value rules.

use crate::{DiagnosticKind, SemaError, Span, render_error};

use super::{check_ok, check_single_error, check_single_hint};

#[test]
fn sema_hints_render_as_hint_and_never_warning() {
    let src = "fn count_lines(t: []u8) -> int {\n    return t.len\n}\n";
    let hint = SemaError::hint(
        "`count_lines` always returns a value in `0..=t.len` (proved)",
        Span::new(0, 30),
    )
    .with_fix("write `-> int in 0..=t.len` so callers can use it");
    assert_eq!(hint.kind, DiagnosticKind::Hint);
    assert!(hint.is_hint());
    assert!(!hint.is_error());
    assert!(hint.to_string().starts_with("hint: "));

    let rendered = render_error("test.pk", src, &hint);
    assert!(
        rendered
            .starts_with("test.pk:1:1: hint: `count_lines` always returns a value in `0..=t.len`"),
        "expected `hint:` prefix:\n{rendered}"
    );
    assert!(
        !rendered.contains("warning:") && !rendered.contains("help:"),
        "must never emit `warning:` or `help:`:\n{rendered}"
    );
    assert!(rendered.contains("  hint: write `-> int in 0..=t.len` so callers can use it"));
}

#[test]
fn std_hints_suppressed_and_std_spans_name_std_file() {
    let user_src = "\
use std.io

fn main() -> Result[void, io.Error] {
    mut buf := [8]u8{}
    _ := io.stdin().read(mut buf)?
    return
}
";
    let mut sm = proto_syntax::SourceMap::single("echo.pk", user_src);
    let io_offset = sm.push_file(crate::StdPkg::Io.file_name(), crate::StdPkg::Io.source());
    let parsed = proto_syntax::parse_with_offset(user_src, 0);
    assert!(parsed.errors.is_empty());
    let pkg = crate::PackageInput {
        name: None,
        is_root: true,
        allowed: crate::AllowedCaps::all(),
        dep_alias: None,
        dep_path: None,
        manifest_path: None,
        dep_line: None,
        deps: std::collections::HashMap::new(),
        test_deps: std::collections::HashMap::new(),
        int_width: crate::IntWidth::Portable32Or64,
        files: vec![parsed.file],
    };
    let res = crate::check_workspace_with_options(
        sm.combined(),
        &[pkg],
        crate::WorkspaceOptions {
            oom_error: false,
            is_test_build: false,
            std_offsets: vec![(crate::StdPkg::Io, io_offset)],
            std_sources: Vec::new(),
        },
    );
    assert!(res.errors.is_empty(), "errors: {:?}", res.errors);
    assert!(
        res.hints.is_empty(),
        "hints from std code must never be emitted: {:?}",
        res.hints
    );

    let read_fn = res
        .module
        .functions
        .iter()
        .find(|f| f.pkg.as_deref() == Some("std_io") && f.name.ends_with("read"))
        .expect("Stream.read lowered in HIR");
    let if_stmt = read_fn
        .body
        .stmts
        .iter()
        .find(|s| matches!(s.kind, crate::hir::HirStmtKind::If { .. }))
        .expect("range check in Stream.read");
    assert!(
        if_stmt.span.start >= io_offset,
        "std span {:?} must start at or after io_offset {io_offset}",
        if_stmt.span
    );

    let diag = proto_syntax::SyntaxError::new("std diagnostic", if_stmt.span);
    let rendered = sm.render_errors(std::slice::from_ref(&diag), false);
    assert!(
        rendered.contains("std/io/io.pk:43:9:")
            && rendered.contains("if n < 0 || n > len || n > buf.len {")
            && !rendered.contains("echo.pk"),
        "expected std file name and source line:\n{rendered}"
    );
    let rendered_override =
        sm.render_errors_with_override(std::slice::from_ref(&diag), Some("echo.pk"), false);
    assert!(
        rendered_override.contains("std/io/io.pk:43:9:") && !rendered_override.contains("echo.pk"),
        "first-entry override must not relabel std files:\n{rendered_override}"
    );
}

#[test]
fn single_sema_mistakes_do_not_cascade() {
    // Returning an unknown name from a void function -> 1 error (no `<error>` return fix cascade)
    let err_ret = check_single_error("fn f() {\n    return missing\n}\n");
    assert!(err_ret.contains("unknown variable `missing`"));
    assert!(!err_ret.contains("<error>"));

    // Calling a Result-returning function with wrong args as a statement -> 1 error (no ignored Result cascade)
    let err_res_call = check_single_error(
        "fn parse() -> Result[int, string] {\n    return Ok(1)\n}\nfn main() {\n    parse(1, 2)\n}\n",
    );
    assert!(err_res_call.contains("`parse` takes 0 arguments, but got 2"));

    // Errored boolean expression as a statement -> 1 error (no unused expression cascade)
    let err_bool_stmt = check_single_error("fn main() {\n    true && missing\n}\n");
    assert!(err_bool_stmt.contains("unknown variable `missing`"));

    // `Option` with `or e` that reads `e` -> 1 error (no unknown `e` cascade)
    let err_opt_or_e = check_single_error(
        "fn f(opt: Option[int]) -> int {\n    x := opt or e {\n        _ := e\n        return 0\n    }\n    return x\n}\n",
    );
    assert!(err_opt_or_e.contains("`Option` has no error value to bind to `e`"));

    // Switching on an unswitchable type (struct) with bound pattern vars -> 1 error (no unknown `v` cascade)
    let err_switch_struct = check_single_error(
        "struct S { a: int }\nfn f(x: S) -> int {\n    switch x {\n    case Some(v):\n        return v\n    }\n}\n",
    );
    assert!(err_switch_struct.contains("cannot `switch` on `S`"));

    // `for mut` over non-iterable -> 1 error (no secondary mutability cascade)
    let err_for_mut = check_single_error("fn main() {\n    for mut x in 42 {\n    }\n}\n");
    assert!(err_for_mut.contains("cannot loop over `int`"));

    // `switch` expression on unknown scrutinee assigned to local -> 1 error (no unused local / unknown binding cascade)
    let err_switch_unknown = check_single_error(
        "fn main() {\n    x := switch missing {\n    case Some(v): v\n    case None: 0\n    }\n}\n",
    );
    assert!(err_switch_unknown.contains("unknown variable `missing`"));

    // Unknown parameter type used in return -> 1 error (no type mismatch cascade)
    let err_unknown_param_ty = check_single_error("fn f(x: Missing) -> int {\n    return x\n}\n");
    assert!(err_unknown_param_ty.contains("unknown type `Missing`"));
}

#[test]
fn string_interp_everywhere_and_struct_debug_fix() {
    // Interpolation works everywhere outside `with Alloc = mem.none`.
    let _ = check_ok("fn main() {\n    x := 42\n    s := \"val={x}\"\n    _ := s\n}\n");

    // Interpolation allocating a string inside `with Alloc = mem.none` is rejected.
    let err_none = check_single_error(
        "use std.mem\nfn main() {\n    x := 42\n    with Alloc = mem.none {\n        s := \"val={x}\"\n        _ := s\n    }\n}\n",
    );
    assert!(
        err_none.contains("string interpolation is not allowed inside `with Alloc = mem.none`"),
        "{err_none}"
    );

    // Formatting a struct with `{p}` suggests the code fix `{p=}`.
    let err_struct = check_single_error(
        "struct Point {\n    x: int\n}\nfn main() {\n    p := Point{ x: 1 }\n    print(\"{p}\")\n}\n",
    );
    assert!(
        err_struct.contains("cannot format `Point` inside a string")
            && err_struct.contains("print(\"{p=}\")"),
        "{err_struct}"
    );
}

#[test]
fn rejects_omitted_enum_fields_in_struct_and_array_literals() {
    // 1. Direct S{} omitting enum field renders with the standard diagnostic frame.
    let rendered = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct S {
    mode: Mode
}
fn main() {
    s := S{}
    _ := s
}
",
    );
    assert_eq!(
        rendered,
        "\
test.pk:9:10: `mode` has no value
    9 │ s := S{}
      │      ─── `mode` is a `Mode`, and a `Mode` has no empty value

  hint: give it one of:
          S{ mode: Mode.Fast }
          S{ mode: Mode.Slow }
"
    );

    // 2. Partial struct literal keeps already-specified fields in fix suggestions.
    let partial = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct S {
    n: int
    mode: Mode
}
fn main() {
    s := S{ n: 3 }
    _ := s
}
",
    );
    assert!(partial.contains("S{ n: 3, mode: Mode.Fast }"), "{partial}");
    assert!(partial.contains("S{ n: 3, mode: Mode.Slow }"), "{partial}");

    // 3. Array zero-init `[N]S{}` rejects structs with enum fields.
    let arr = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct S {
    mode: Mode
}
fn main() {
    xs := [2]S{}
    _ := xs
}
",
    );
    assert!(
        arr.contains("test.pk:9:11: `[2]S{}` has no empty value"),
        "{arr}"
    );
    assert!(
        arr.contains("[S{ mode: Mode.Fast }, S{ mode: Mode.Fast }]"),
        "{arr}"
    );
    assert!(
        arr.contains("[S{ mode: Mode.Slow }, S{ mode: Mode.Slow }]"),
        "{arr}"
    );
}

#[test]
fn rejects_omitted_nested_enum_and_result_fields_and_keeps_plain_zero_values() {
    // 4. Nested struct and Option/Result payloads.
    let nested = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct Inner {
    mode: Mode
}
struct Outer {
    inner: Inner
}
fn main() {
    o := Outer{}
    _ := o
}
",
    );
    assert!(
        nested.contains("Outer{ inner: Inner{ mode: Mode.Fast } }"),
        "{nested}"
    );
    assert!(
        nested.contains("Outer{ inner: Inner{ mode: Mode.Slow } }"),
        "{nested}"
    );

    // Option fields (even Option[Enum]) default to None and zero-initialize cleanly.
    let _ = check_ok(
        "\
enum Mode {
    Fast
    Slow
}
struct W {
    m: Option[Mode]
}
fn main() {
    w := W{}
    o := Option[Mode]{}
    arr := [2]Option[Mode]{}
    _ := w
    _ := o
    _ := arr
}
",
    );

    let res_payload = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct W {
    r: Result[Mode, int]
}
fn main() {
    w := W{}
    _ := w
}
",
    );
    assert!(
        res_payload.contains("W{ r: Ok(Mode.Fast) }"),
        "{res_payload}"
    );
    assert!(
        res_payload.contains("W{ r: Ok(Mode.Slow) }"),
        "{res_payload}"
    );
    assert!(res_payload.contains("W{ r: Err(_) }"), "{res_payload}");

    // 5. Structs and arrays made of ints, bools, strings zero-initialize; view structs zero-init in `with`.
    let _ = check_ok(
        "\
struct Plain {
    n: int
    ok: bool
    name: string
}
struct ViewPlain {
    view: []int
}
struct Holder {
    p: Plain
    arr: [2]Plain
}
fn main() {
    h := Holder{}
    xs := [3]Plain{}
    with vp := ViewPlain{} {
        _ := vp.view.len
    }
    _ := h
    _ := xs
}
",
    );
}

#[test]
fn checks_stm15_defer_control_flow_rules() {
    // Valid defer with inner loop break/continue
    let _ = check_ok(
        "\
fn f() {
    defer {
        for i in 0..5 {
            if i == 3 { break }
        }
    }
}
",
    );

    let err_ret = check_single_error("fn f() {\n    defer { return }\n}\n");
    assert!(
        err_ret.contains("`return` is not allowed inside `defer`"),
        "{err_ret}"
    );

    let err_brk = check_single_error(
        "fn f() {\n    for i in 0..3 {\n        _ := i\n        defer break\n    }\n}\n",
    );
    assert!(
        err_brk.contains("`break` is not allowed inside `defer`"),
        "{err_brk}"
    );

    let err_cnt = check_single_error(
        "fn f() {\n    for i in 0..3 {\n        _ := i\n        defer continue\n    }\n}\n",
    );
    assert!(
        err_cnt.contains("`continue` is not allowed inside `defer`"),
        "{err_cnt}"
    );

    let err_try = check_single_error(
        "fn g() -> Option[int] { return None }\nfn f() -> Option[int] {\n    defer { _ := g()? }\n    return Some(1)\n}\n",
    );
    assert!(
        err_try.contains("`?` is not allowed inside `defer`"),
        "{err_try}"
    );
}

#[test]
fn one_mistake_one_message_m3_wrapup() {
    let missing_ret = check_single_error(
        "\
enum Shape {
    Rect(w: int, h: int)
    Circle(r: int)
    Point
}

fn shape_area(o: Option[Shape]) -> int {
    switch o {
        case Some(e):
            switch e {
                case Shape.Rect(w, h):
                    w*h
                case Shape.Circle(r):
                    r * r * 3
            }
        case None:
            0
    }
}
",
    );
    assert!(
        missing_ret.contains("`w*h` is computed but not returned")
            && missing_ret.contains("return w*h"),
        "{missing_ret}"
    );

    let leading_under = check_single_hint("fn main() {\n    x := 1\n    _test := x\n}\n");
    assert!(
        leading_under.contains("hint: unused local variable `_test`")
            && leading_under.contains("fix │ _ := x")
            && leading_under.contains("only `_` discards; a leading `_` is part of the name"),
        "{leading_under}"
    );

    let view_lit =
        check_single_error("fn main() {\n    mut list := []int{}\n    _ := list.len\n}\n");
    assert!(
        view_lit.contains("`[]int` is a view and can't hold its own numbers")
            && view_lit.contains("[..]int{}"),
        "{view_lit}"
    );

    let tuple_err = check_single_error("fn main() {\n    values := (2, 4)\n    _ := values\n}\n");
    assert!(
        tuple_err.contains("there are no tuples; use a struct"),
        "{tuple_err}"
    );

    let closure_fix = check_single_error(
        "fn run(f: mut fn()) { f() }\nfn main() {\n    mut x := 0\n    run(() => { x = 9 })\n    _ := x\n}\n",
    );
    assert!(
        closure_fix.contains("fix │ run(mut () => { x = 9 })")
            && !closure_fix.contains("mut (...) => ..."),
        "{closure_fix}"
    );
}

#[test]
fn free_print_and_with_context_and_std_imports_work() {
    let ok = crate::check("fn main() {\n    x := 1\n    print(\"x={x}\")\n}\n");
    assert!(ok.errors.is_empty(), "{:?}", ok.errors);

    // Unimported std.fs reports missing import.
    let unimported = check_single_error("fn main() {\n    _ := fs.read(\"a\")\n}\n");
    assert!(
        unimported.contains("package `std.fs` is not imported")
            && unimported.contains("add `use std.fs`"),
        "{unimported}"
    );

    // Wrong capability kind in `with` reports clear mismatch.
    let wrong_swap = check_single_error(
        "use std.sim\nfn main() {\n    disk := sim.Disk.new()\n    with Clock = disk.fs() {}\n}\n",
    );
    assert!(
        wrong_swap.contains("`with Clock = ...` expects `Clock`, got `Fs`"),
        "{wrong_swap}"
    );
}

#[test]
fn if_then_else_in_stmt_position_reports_missing_return() {
    let res_err = check_single_error(
        "\
fn test_fn(x: int, y: int) -> Result[string, _] {
    if x == y then Err(\"SAME!\") else Ok(\"DIFF!\")
}
",
    );
    assert_eq!(
        res_err,
        "test.pk:2:5: `if x == y then Err(\"SAME!\") else Ok(\"DIFF!\")` is computed but not returned\n\
         \x20   2 │ if x == y then Err(\"SAME!\") else Ok(\"DIFF!\")\n\
         \x20 fix │ return if x == y then Err(\"SAME!\") else Ok(\"DIFF!\")\n"
    );

    let int_err = check_single_error(
        "\
fn choose(x: int, y: int) -> int {
    if x == y then 1 else 2
}
",
    );
    assert_eq!(
        int_err,
        "test.pk:2:5: `if x == y then 1 else 2` is computed but not returned\n\
         \x20   2 │ if x == y then 1 else 2\n\
         \x20 fix │ return if x == y then 1 else 2\n"
    );

    let void_err = check_single_error(
        "\
fn a() {}
fn b() {}
fn main() {
    if true then a() else b()
}
",
    );
    assert_eq!(
        void_err,
        "test.pk:4:5: `if ... then` is a value expression, not a statement\n\
         \x20   4 │ if true then a() else b()\n\
         \x20 fix │ if true { a() } else { b() }\n"
    );

    // R1(a): void `if ... then` inside a value-returning function reports the void message,
    // not two `expected int, got void` errors.
    let void_in_int_fn = check_single_error(
        "\
fn g() {}
fn h() {}
fn f(c: bool) -> int {
    if c then g() else h()
    return 0
}
",
    );
    assert_eq!(
        void_in_int_fn,
        "test.pk:4:5: `if ... then` is a value expression, not a statement\n\
         \x20   4 │ if c then g() else h()\n\
         \x20 fix │ if c { g() } else { h() }\n"
    );

    // R1(b): non-last `if ... then` in a value-returning function is unused, with no `return` fix.
    let earlier_if_err = check_single_error(
        "\
fn f(x: int) -> int {
    if x > 0 then 1 else 2
    return 3
}
",
    );
    assert_eq!(
        earlier_if_err,
        "test.pk:2:5: this value is computed and never used\n\
         \x20   2 │ if x > 0 then 1 else 2\n"
    );
}

#[test]
fn failed_call_still_marks_arguments_used() {
    let err = check_single_error(
        "\
fn main() {
    x := 7
    d := nope(x)
    _ := d
}
",
    );
    assert_eq!(
        err,
        "test.pk:3:10: unknown function `nope`\n\
         \x20   3 │ d := nope(x)\n\
         \x20     │      ────\n\
         \n\
         \x20 hint: define `fn nope(...) { ... }` or check the spelling\n"
    );

    // Even when `d` itself is not referenced afterward, only the unknown function error is reported.
    let err_no_discard = check_single_error(
        "\
fn main() {
    x := 7
    d := nope(x)
}
",
    );
    assert_eq!(err_no_discard, err);
}

#[test]
fn unused_pure_call_hint_fires_only_for_pure_non_void_calls() {
    let hint = check_single_hint(
        "\
fn test() -> [..]int {
    data := [..]int{}
    return data
}

fn main() {
    test()
}
",
    );
    assert_eq!(
        hint,
        "\
test.pk:7:5: hint: the result of `test()` is never used
    7 │ test()
"
    );

    // Pure calls that can trap still emit the hint without claiming they have no effect.
    let trap_hint = check_single_hint(
        "\
fn checked(x: int) -> int {
    return 10 / x
}

fn main() {
    checked(0)
}
",
    );
    assert_eq!(
        trap_hint,
        "\
test.pk:6:5: hint: the result of `checked(0)` is never used
    6 │ checked(0)
"
    );

    // Calls with effects (`xs.pop()`, `mut` params, `print`, globals) and `void` calls stay quiet.
    let quiet = crate::check(
        "\
mut g: Atomic[int] = Atomic.new(0)

fn bump(mut x: int) -> int {
    x = x + 1
    return x
}

fn noisy() -> int {
    print(\"hi\")
    return 1
}

fn touch_global() -> int {
    return g.add(1)
}

fn noop() {}

fn main() {
    mut xs := [..]int{}
    xs.push(1)
    xs.pop()
    mut n := 0
    bump(mut n)
    noisy()
    touch_global()
    noop()
    _ := n
}
",
    );
    assert!(quiet.errors.is_empty(), "errors: {:?}", quiet.errors);
    assert!(
        quiet.hints.is_empty(),
        "expected no hints for effectful or void calls: {:?}",
        quiet.hints
    );
}

#[test]
fn same_type_conversion_emits_hint_with_fix_and_skips_aliases_and_distinct() {
    let hint = check_single_hint(
        "\
fn f(x: int) -> int {
    return int(x)
}
",
    );
    assert_eq!(
        hint,
        "\
test.pk:2:12: hint: `x` already has type `int`
    2 │ return int(x)
      │        ──────
  fix │ return x
"
    );

    let bin_hint = check_single_hint(
        "\
fn f(x: int) -> int {
    return int(x + 1) * 2
}
",
    );
    assert_eq!(
        bin_hint,
        "\
test.pk:2:12: hint: `x + 1` already has type `int`
    2 │ return int(x + 1) * 2
      │        ──────────
  fix │ return (x + 1) * 2
"
    );

    let str_hint = check_single_hint(
        "\
fn f(s: string) -> string {
    return string(s)
}
",
    );
    assert_eq!(
        str_hint,
        "\
test.pk:2:12: hint: `s` already has type `string`
    2 │ return string(s)
      │        ─────────
  fix │ return s
"
    );

    // Aliases, distinct types, and untyped integer literals must not trigger the hint.
    let quiet = crate::check(
        "\
type Count = int
type UserId = distinct int

fn f(x: int, c: Count, u: UserId) -> int {
    a := int(42)
    b := Count(x)
    d := int(c)
    e := UserId(x)
    g := int(u)
    return a + b + d + int(e) + g
}
",
    );
    assert!(quiet.errors.is_empty(), "errors: {:?}", quiet.errors);
    assert!(
        quiet.hints.is_empty(),
        "expected no hints for aliases/distinct/literals: {:?}",
        quiet.hints
    );
}

#[test]
fn redundant_some_ok_hint_and_exclusions() {
    let some_hint = check_single_hint(
        "\
fn f(x: int) -> Option[int] {
    return Some(x)
}
",
    );
    assert!(
        some_hint.contains("`Some` is not needed here; `Option[int]` is already expected")
            && some_hint.contains("fix │ return x"),
        "got:\n{some_hint}"
    );

    let ok_hint = check_single_hint(
        "\
enum E { Bad }
fn f(x: int) -> Result[int, E] {
    return Ok(x)
}
",
    );
    assert!(
        ok_hint.contains("`Ok` is not needed here; `Result[int, E]` is already expected")
            && ok_hint.contains("fix │ return x"),
        "got:\n{ok_hint}"
    );

    let quiet = crate::check(
        "\
enum E { Bad }
fn keep_nested() -> Option[Option[int]] {
    return Some(None)
}
fn keep_ok_err() -> Result[Result[int, E], E] {
    return Ok(Err(E.Bad))
}
fn main() {
    mut best := Some(0)
    best = 1
    _ := best
    _ := keep_nested()
    _ := keep_ok_err()
}
",
    );
    assert!(quiet.errors.is_empty(), "errors: {:?}", quiet.errors);
    assert!(
        quiet.hints.is_empty(),
        "unexpected hints: {:?}",
        quiet.hints
    );
}

#[test]
fn print_and_eprint_accept_any_printable_value_and_reuse_fmt_error() {
    check_ok(
        "\
enum Color { Red }
fn main() {
    print(42)
    print(true)
    print(3.5)
    print(Color.Red)
    eprint(99)
}
",
    );

    let err_struct = check_single_error(
        "\
struct P { x: int }
fn main() {
    p := P{x: 1}
    print(p)
}
",
    );
    assert!(
        err_struct.contains("cannot format `P` in `print`")
            && !err_struct.contains("inside a string")
            && err_struct.contains("fix │ print(\"{p=}\")"),
        "got:\n{err_struct}"
    );

    let err_eprint = check_single_error(
        "\
struct P { x: int }
fn main() {
    p := P{x: 1}
    eprint(p)
}
",
    );
    assert!(
        err_eprint.contains("cannot format `P` in `eprint`")
            && !err_eprint.contains("inside a string")
            && err_eprint.contains("fix │ eprint(\"{p=}\")"),
        "got:\n{err_eprint}"
    );

    let err_void = check_single_error(
        "\
fn noop() {}
fn main() {
    print(noop())
}
",
    );
    assert!(
        err_void.contains("cannot format `void` in `print`")
            && !err_void.contains("inside a string"),
        "got:\n{err_void}"
    );
}

#[test]
fn unused_imports_and_private_items_are_hints_not_errors() {
    let res = crate::check(
        "\
use std.fs

const DEAD_C = 1
const USED_LEN = 2
mut DEAD_G: Atomic[int] = Atomic.new(0)
struct DeadS { x: int }
impl DeadS {
    fn dead_m(self) -> int { return self.x }
}
enum DeadE { A, B }
type DeadT = distinct int
fn dead_fn(n: int) -> int {
    if n <= 0 { return 0 }
    return dead_fn(n - 1)
}
fn test_helper() -> int { return 7 }

fn main() {
    a := [USED_LEN]int{}
    _ := a
}

test \"uses helper\" {
    test assert(test_helper() == 7)
}
",
    );
    assert!(res.errors.is_empty(), "errors: {:?}", res.errors);
    let msgs: Vec<&str> = res.hints.iter().map(|h| h.message.as_str()).collect();
    for expected in [
        "unused import `std.fs`",
        "unused function `dead_fn`",
        "unused method `DeadS.dead_m`",
        "unused constant `DEAD_C`",
        "unused global `DEAD_G`",
        "unused struct `DeadS`",
        "unused enum `DeadE`",
        "unused type `DeadT`",
    ] {
        assert!(
            msgs.contains(&expected),
            "missing expected hint `{expected}` in {msgs:?}"
        );
    }
    assert!(
        !msgs
            .iter()
            .any(|m| m.contains("USED_LEN") || m.contains("test_helper")),
        "false unused hint for array-len const or test-only helper: {msgs:?}"
    );

    // `strings.Builder` has one `write` / `try_write` taking `[]u8` (old `write_byte`/`write_bytes` removed).
    let err_old = check_single_error(
        "\
use std.strings
fn main() {
    mut b := strings.Builder{}
    b.write_byte(65)
}
",
    );
    assert!(
        err_old.contains("write_byte"),
        "unexpected error:\n{err_old}"
    );

    // `std.fake` was renamed to `std.sim`.
    let err_fake = check_single_error("use std.fake\nfn main() {}\n");
    assert!(
        err_fake.contains("unknown standard library package `std.fake`")
            && err_fake.contains("`std.sim`"),
        "unexpected error:\n{err_fake}"
    );
}

#[test]
fn format_spec_type_checks_and_alloc_none() {
    let err_zero_str =
        check_single_error("fn main() {\n    name := \"hi\"\n    print(\"{name:04}\")\n}\n");
    assert!(
        err_zero_str.contains("zero padding needs a number")
            && err_zero_str.contains("fix │ print(\"{name:4}\")"),
        "{err_zero_str}"
    );

    let err_zero_bool =
        check_single_error("fn main() {\n    flag := true\n    print(\"{flag:04}\")\n}\n");
    assert!(
        err_zero_bool.contains("zero padding needs a number")
            && err_zero_bool.contains("fix │ print(\"{flag:4}\")"),
        "{err_zero_bool}"
    );

    let err_prec_str =
        check_single_error("fn main() {\n    s := \"hello\"\n    print(\"{s:.3}\")\n}\n");
    assert!(
        err_prec_str.contains("precision needs a float")
            && err_prec_str.contains("fix │ print(\"{s[..3]}\")"),
        "{err_prec_str}"
    );

    let err_prec_int = check_single_error("fn main() {\n    n := 42\n    print(\"{n:.3}\")\n}\n");
    assert!(
        err_prec_int.contains("precision needs a float")
            && err_prec_int.contains("fix │ print(\"{n}\")"),
        "{err_prec_int}"
    );

    let err_prec_int_width =
        check_single_error("fn main() {\n    n := 42\n    print(\"{n:7.3}\")\n}\n");
    assert!(
        err_prec_int_width.contains("precision needs a float")
            && err_prec_int_width.contains("fix │ print(\"{n:7}\")"),
        "{err_prec_int_width}"
    );

    let err_radix_str =
        check_single_error("fn main() {\n    s := \"hi\"\n    print(\"{s:x}\")\n}\n");
    assert!(
        err_radix_str.contains("`x` formatting needs an integer")
            && err_radix_str.contains("fix │ print(\"{s}\")"),
        "{err_radix_str}"
    );

    let err_radix_bool =
        check_single_error("fn main() {\n    flag := true\n    print(\"{flag:8b}\")\n}\n");
    assert!(
        err_radix_bool.contains("`b` formatting needs an integer")
            && err_radix_bool.contains("fix │ print(\"{flag:8}\")"),
        "{err_radix_bool}"
    );

    // `print` with a format spec is allowed inside `with Alloc = mem.none`.
    let _ = check_ok(
        "\
use std.mem
fn main() {
    n := 42
    with Alloc = mem.none {
        print(\"{n:7}\")
    }
}
",
    );

    // Building an interpolated string with a spec still requires allocation.
    let err_alloc = check_single_error(
        "\
use std.mem
fn main() {
    n := 42
    with Alloc = mem.none {
        s := \"{n:7}\"
        _ := s
    }
}
",
    );
    assert!(err_alloc.contains("mem.none"), "{err_alloc}");
}
