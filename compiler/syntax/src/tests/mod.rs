//! Shared lexer/parser test helpers and diagnostic rendering snapshots for `denim-syntax`.

mod errors;
mod expr;
mod fmt;
mod impl_fix;
mod lexer;
mod parser;

use crate::ast::{Expr, Item, SourceFile, Stmt, StmtKind};
use crate::{TokenKind, lex, parse, render_errors};

pub(super) fn lex_kinds(src: &str) -> Vec<TokenKind> {
    let res = lex(src);
    assert!(
        res.errors.is_empty(),
        "unexpected lex errors for `{src}`: {:?}",
        res.errors
    );
    res.tokens.into_iter().map(|t| t.kind).collect()
}

pub(super) fn parse_ok(src: &str) -> SourceFile {
    let res = parse(src);
    assert!(
        res.errors.is_empty(),
        "unexpected parse errors for:\n{src}\n{}",
        render_errors("test.den", src, &res.errors)
    );
    res.file
}

pub(super) fn parse_single_error_rendered(src: &str) -> String {
    let res = parse(src);
    let rendered = render_errors("test.den", src, &res.errors);
    assert_eq!(
        res.errors.len(),
        1,
        "expected exactly 1 error, got {}:\n{rendered}",
        res.errors.len()
    );
    rendered
}

pub(super) fn parse_single_expr(expr_src: &str) -> Expr {
    let src = format!("fn f() {{\n    {expr_src}\n}}\n");
    let file = parse_ok(&src);
    assert_eq!(file.items.len(), 1);
    let Item::Fn(f) = &file.items[0] else {
        panic!("expected fn item");
    };
    assert_eq!(f.body.stmts.len(), 1);
    let StmtKind::Expr(e) = &f.body.stmts[0].kind else {
        panic!("expected expr stmt, got {:?}", f.body.stmts[0].kind);
    };
    e.clone()
}

pub(super) fn parse_stmts(body_src: &str) -> Vec<Stmt> {
    let src = format!("fn f() {{\n{body_src}\n}}\n");
    let file = parse_ok(&src);
    let Item::Fn(f) = &file.items[0] else {
        panic!("expected fn item");
    };
    f.body.stmts.clone()
}

// ===========================================================================
// Snapshot tests of full rendered error messages
// (kept directly in `tests/mod.rs` so `module_path!()` stays `denim_syntax::tests`)
// ===========================================================================

#[test]
fn errors_from_lexer_and_parser_are_sorted_in_line_order() {
    let src = "\
fn main() {
    let x = 1
    mode := 0755
    mut y = 2
    z := 3;
}
";
    let res = parse(src);
    assert_eq!(res.errors.len(), 4);
    for pair in res.errors.windows(2) {
        assert!(
            pair[0].span.start < pair[1].span.start,
            "errors not sorted: {:?} vs {:?}",
            pair[0].span,
            pair[1].span
        );
    }

    let rendered = render_errors("test.den", src, &res.errors);
    insta::assert_snapshot!(rendered, @"
    test.den:2:5: `let` is not a keyword
        2 │ let x = 1
          │ ───
      fix │ x := 1


    test.den:3:13: leading zero in number
        3 │ mode := 0755
          │         ────

      hint: C reads a leading zero as octal; write `0o755` for octal, or `755`


    test.den:4:11: use `:=` to declare a new variable
        4 │ mut y = 2
          │       ─
      fix │ mut y := 2


    test.den:5:11: semicolons are not used; statements end at the end of the line
        5 │ z := 3;
          │       ─
      fix │ z := 3
    ");
}

#[test]
fn snapshot_error_leading_zero_0755() {
    let src = "\
fn main() {
    mode := 0755
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:13: leading zero in number
        2 │ mode := 0755
          │         ────

      hint: C reads a leading zero as octal; write `0o755` for octal, or `755`
    ");
}

#[test]
fn snapshot_error_bit_op_flags_and_mask_neq_zero() {
    let src = "\
fn check(flags: u32) -> bool {
    return flags & MASK != 0
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:12: parentheses required when combining `&` and `!=`
        2 │ return flags & MASK != 0
          │        ─────────────────

      hint: C reads this as `flags & (MASK != 0)`; write `(flags & MASK) != 0`
    ");
}

#[test]
fn snapshot_error_bit_op_shift_plus() {
    let src = "\
fn size(n: int) -> int {
    return 1 << n + 1
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:12: parentheses required when combining `<<` and `+`
        2 │ return 1 << n + 1
          │        ──────────

      hint: C reads this as `1 << (n + 1)`; write `(1 << n) + 1`
    ");
}

#[test]
fn snapshot_error_bit_op_or_and() {
    let src = "\
fn mix(a: u32, b: u32, c: u32) -> u32 {
    return a | b & c
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:12: parentheses required when combining `|` and `&`
        2 │ return a | b & c
          │        ─────────

      hint: C reads this as `a | (b & c)`; write `a | (b & c)` or `(a | b) & c`
    ");
}

#[test]
fn snapshot_error_struct_literal_missing_comma() {
    let src = "\
fn make() -> Point {
    return Point{
        x: 1
        y: 2
    }
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:4:9: struct literal fields must be separated by `,`
        4 │ y: 2
          │ ─ expected `,` before this field
    fix 3 │ x: 1,
    ");
}

#[test]
fn snapshot_error_unclosed_paren() {
    let src = "\
fn main() {
    x := (1 + 2
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:3:1: unclosed `(`
        3 │ }
          │ expected `)` here, found `}`; opening `(` on line 2

      hint: add a closing `)`
    ");
}

#[test]
fn snapshot_error_unclosed_bracket() {
    let src = "\
fn main() {
    xs := [1, 2
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:3:1: unclosed `[`
        3 │ }
          │ expected `]` here, found `}`; array literal opened on line 2

      hint: add a closing `]`
    ");
}

#[test]
fn snapshot_error_unclosed_brace() {
    let src = "\
fn main() {
    if ok {
        x := 1
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:5:1: unclosed `{`
        5 │ 
          │ ─ file ended before `}` was found; block opened on line 1

      hint: add a closing `}`
    ");
}

#[test]
fn snapshot_error_else_on_new_line() {
    let src = "\
fn main() {
    if ok {
        a()
    }
    else {
        b()
    }
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:5:5: `else` goes on the same line as `}`
        5 │ else {
          │ ────

      hint: write `} else {` on one line
    ");
}

#[test]
fn snapshot_error_struct_lit_in_if_condition() {
    let src = "\
fn main() {
    if Point{x: 1} == p {
        a()
    }
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:8: struct literal cannot be used directly in an `if` or `for` condition
        2 │ if Point{x: 1} == p {
          │    ───────────

      hint: put the struct literal in parentheses: `(Point{x: 1})`
    ");
}

#[test]
fn snapshot_error_struct_lit_in_for_condition() {
    let src = "\
fn main() {
    for Counter{} != c {
        step()
    }
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:9: struct literal cannot be used directly in an `if` or `for` condition
        2 │ for Counter{} != c {
          │     ─────────

      hint: put the struct literal in parentheses: `(Counter{})`
    ");
}

#[test]
fn snapshot_error_foreign_let() {
    let src = "\
fn main() {
    let x = 1
    y := 2
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:5: `let` is not a keyword
        2 │ let x = 1
          │ ───
      fix │ x := 1
    ");
}

#[test]
fn snapshot_error_foreign_var() {
    let src = "\
fn main() {
    var x = 1
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:5: `var` is not a keyword
        2 │ var x = 1
          │ ───
      fix │ x := 1
    ");
}

#[test]
fn snapshot_error_foreign_auto() {
    let src = "\
fn main() {
    auto x = 1
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:5: `auto` is not a keyword
        2 │ auto x = 1
          │ ────
      fix │ x := 1
    ");
}

#[test]
fn snapshot_error_while_loop() {
    let src = "\
fn main() {
    while x < 10 {
        x += 1
    }
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:5: `while` is not a keyword
        2 │ while x < 10 {
          │ ─────
      fix │ for x < 10 {
    ");
}

#[test]
fn snapshot_error_increment_plus_plus() {
    let src = "\
fn main() {
    i++
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:5: there is no `++` operator
        2 │ i++

      hint: write `i += 1`
    ");
}

#[test]
fn snapshot_error_ternary() {
    let src = "\
fn main() {
    x := a ? b : c
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:10: there is no ternary `? :` operator
        2 │ x := a ? b : c
          │      ─────────

      hint: write `if cond then a else b`
    ");
}

#[test]
fn snapshot_error_missing_arrow_return_type() {
    let src = "\
fn f() int {
    return 1
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:1:8: missing `->` before return type
        1 │ fn f() int {
          │        ───

      hint: write `-> int`
    ");
}

#[test]
fn snapshot_error_mut_equals() {
    let src = "\
fn main() {
    mut x = 1
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:11: use `:=` to declare a new variable
        2 │ mut x = 1
          │       ─
      fix │ mut x := 1
    ");
}

#[test]
fn snapshot_error_keyword_defer_as_var_name() {
    let src = "\
fn main() {
    defer := 1
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:5: `defer` is a keyword and cannot be used as a variable name
        2 │ defer := 1
          │ ─────

      hint: choose a different variable name
    ");
}

#[test]
fn snapshot_error_match_replaced_by_switch() {
    let src = "\
fn main() {
    match x {
        Some(v) { v }
    }
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:5: `match` was replaced by `switch`
        2 │ match x {
          │ ─────

      hint: write `switch x { case ...: ... }`
    ");
}

#[test]
fn snapshot_error_case_wildcard_suggests_default() {
    let src = "\
fn main() {
    switch x {
    case _:
        return
    }
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:3:5: `_` is only allowed inside a pattern; use `default:` for the catch-all
        3 │ case _:
          │ ──────

      hint: write `default:`
    ");
}

#[test]
fn snapshot_error_braced_if_as_value() {
    let src = "\
fn main() {
    x := if a > 0 { 1 } else { 2 }
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:10: `if` with `{ ... }` cannot be used as a value
        2 │ x := if a > 0 { 1 } else { 2 }
          │      ─────────────────────────

      hint: write `if a > 0 then 1 else 2`
    ");
}

#[test]
fn snapshot_error_semicolon() {
    let src = "\
fn main() {
    x := 1;
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:11: semicolons are not used; statements end at the end of the line
        2 │ x := 1;
          │       ─
      fix │ x := 1
    ");
}

#[test]
fn snapshot_error_unclosed_call_followed_by_next_fn() {
    let src = "\
fn f() {
    g(1
}

fn h() {
    x := 1
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:3:1: unclosed `(`
        3 │ }
          │ expected `)` here, found `}`; call opened on line 2

      hint: add a closing `)`
    ");
}

#[test]
fn snapshot_error_unclosed_brace_followed_by_next_fn() {
    let src = "\
fn f() {
    x := 1

fn h() {
    y := 2
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:4:1: unclosed `{`
        4 │ fn h() {
          │ ── expected `}` here, found `fn`; block opened on line 1

      hint: add a closing `}`
    ");
}

#[test]
fn snapshot_error_nesting_too_deep() {
    let mut src = String::from("fn main() {\n");
    for _ in 0..256 {
        src.push_str("if true {\n");
    }
    src.push_str("x := 1\n");
    for _ in 0..256 {
        src.push_str("}\n");
    }
    src.push_str("}\n");
    let rendered = parse_single_error_rendered(&src);
    insta::assert_snapshot!(rendered, @"
    test.den:257:9: nesting is too deep (maximum 256)
      257 │ if true {
          │         ─

      hint: simplify or split this expression or block
    ");
}

#[test]
fn snapshot_error_g8_unit_type_in_result() {
    let src = "\
fn f() -> Result[(), _] {
    return Ok()
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:1:18: the empty type is written `void`, not `()`
        1 │ fn f() -> Result[(), _] {
          │                  ──
      fix │ fn f() -> Result[void, _] {
    ");
}

#[test]
fn snapshot_error_g8_ok_unit_value() {
    let src = "\
fn f() -> Result[void, string] {
    return Ok(())
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:15: `Ok()` takes no value
        2 │ return Ok(())
          │           ──
      fix │ return Ok()
    ");

    let pat_src = "\
fn g(r: Result[void, string]) {
    switch r {
        case Ok(()): return
        case Err(_): return
    }
}
";
    let pat_rendered = parse_single_error_rendered(pat_src);
    insta::assert_snapshot!(pat_rendered, @"
    test.den:3:17: `Ok()` takes no value
        3 │ case Ok(()): return
          │         ──
      fix │ case Ok(): return
    ");
}

#[test]
fn snapshot_error_g8_fn_arrow_unit() {
    let src = "\
fn f() -> () {
    return
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:1:8: functions that return nothing omit `-> ()`
        1 │ fn f() -> () {
          │        ─────
      fix │ fn f() {
    ");

    let fn_ty_src = "\
fn run(f: fn(int) -> ()) {
    f(1)
}
";
    let fn_ty_rendered = parse_single_error_rendered(fn_ty_src);
    insta::assert_snapshot!(fn_ty_rendered, @"
    test.den:1:19: functions that return nothing omit `-> ()`
        1 │ fn run(f: fn(int) -> ()) {
          │                   ─────
      fix │ fn run(f: fn(int)) {
    ");
}

#[test]
fn snapshot_error_g8_let_unit_var() {
    let src_with_val = "\
fn main() {
    let x: () = work()
}
";
    let rendered_val = parse_single_error_rendered(src_with_val);
    insta::assert_snapshot!(rendered_val, @"
    test.den:2:12: there is no `()` type; `void` cannot be stored in a variable
        2 │ let x: () = work()
          │        ──
      fix │ work()
    ");

    let src_bare = "\
fn main() {
    let x: ()
}
";
    let rendered_bare = parse_single_error_rendered(src_bare);
    insta::assert_snapshot!(rendered_bare, @"
    test.den:2:12: there is no `()` type; `void` cannot be stored in a variable
        2 │ let x: ()
          │        ──

      hint: remove this binding
    ");
}

#[test]
fn snapshot_error_g8_return_unit() {
    let src = "\
fn f() {
    return ()
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:2:12: there is no `()` value; use bare `return`
        2 │ return ()
          │        ──
      fix │ return
    ");
}

#[test]
fn snapshot_error_g8_real_tuple_type_kept() {
    let src = "\
fn f() -> (int, int) {
    return 0
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @"
    test.den:1:11: there are no tuples; use a struct
        1 │ fn f() -> (int, int) {
          │           ──────────

      hint: define a struct with named fields
    ");
}

#[test]
fn snapshot_error_r2_option_unit() {
    let src = "\
fn f() -> Option[()] {
    return false
}
";
    let rendered = parse_single_error_rendered(src);
    insta::assert_snapshot!(rendered, @r#"
    test.den:1:11: `Option[()]` can only say "present or not"; use `bool`
        1 │ fn f() -> Option[()] {
          │           ──────────
      fix │ fn f() -> bool {
    "#);
}

#[test]
fn snapshot_error_r2_typed_unit_non_call_and_call() {
    let non_call = parse_single_error_rendered("fn main() {\n    x: () = 1\n}\n");
    insta::assert_snapshot!(non_call, @"
    test.den:2:5: local variables do not take a type; the type comes from the value
        2 │ x: () = 1
          │ this declaration form does not exist

      hint: write `x := 1`
    ");

    let let_non_call = parse_single_error_rendered("fn main() {\n    let x: () = 1\n}\n");
    insta::assert_snapshot!(let_non_call, @"
    test.den:2:5: `let` is not a keyword
        2 │ let x: () = 1
          │ ───
      fix │ x := 1
    ");

    let call = parse_single_error_rendered("fn main() {\n    x: () = f()\n}\n");
    insta::assert_snapshot!(call, @"
    test.den:2:8: there is no `()` type; `void` cannot be stored in a variable
        2 │ x: () = f()
          │    ──
      fix │ f()
    ");
}

#[test]
fn snapshot_error_r2_unit_value_in_binding() {
    let rendered = parse_single_error_rendered("fn main() {\n    x := ()\n}\n");
    insta::assert_snapshot!(rendered, @"
    test.den:2:10: `()` is not a value here
        2 │ x := ()
          │      ──
    ");
}

#[test]
fn snapshot_error_r3_option_unit_with_none_or_some() {
    let none_rendered = parse_single_error_rendered("fn f() -> Option[()] { return None }\n");
    insta::assert_snapshot!(none_rendered, @r#"
    test.den:1:11: `Option[()]` can only say "present or not"; use `bool`
        1 │ fn f() -> Option[()] { return None }
          │           ──────────

      hint: change the return type to `bool` and return `true` or `false`
    "#);

    let some_rendered =
        parse_single_error_rendered("fn g() -> Option[()] {\n    return Some(())\n}\n");
    insta::assert_snapshot!(some_rendered, @r#"
    test.den:1:11: `Option[()]` can only say "present or not"; use `bool`
        1 │ fn g() -> Option[()] {
          │           ──────────

      hint: change the return type to `bool` and return `true` or `false`
    "#);
}
