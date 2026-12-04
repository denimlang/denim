mod errors;
mod expr;
mod fmt;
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
        render_errors("test.nk", src, &res.errors)
    );
    res.file
}

pub(super) fn parse_single_error_rendered(src: &str) -> String {
    let res = parse(src);
    let rendered = render_errors("test.nk", src, &res.errors);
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
// Snapshot tests of full codespan-reporting rendered error messages
// (kept directly in `tests/mod.rs` so `module_path!()` stays `proto_syntax::tests`)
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

    let rendered = render_errors("test.nk", src, &res.errors);
    insta::assert_snapshot!(rendered, @"
    error: `let` is not a keyword
      ┌─ test.nk:2:5
      │
    2 │     let x = 1
      │     ^^^
      │
      = fix: write `x := 1`

    error: leading zero in number
      ┌─ test.nk:3:13
      │
    3 │     mode := 0755
      │             ^^^^
      │
      = C reads a leading zero as octal, so it is not allowed here
      = fix: write `0o755` for octal, or `755`

    error: use `:=` to declare a new variable
      ┌─ test.nk:4:11
      │
    4 │     mut y = 2
      │           ^
      │
      = fix: write `mut y := 2`

    error: semicolons are not used; statements end at the end of the line
      ┌─ test.nk:5:11
      │
    5 │     z := 3;
      │           ^
      │
      = fix: remove `;`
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
    error: leading zero in number
      ┌─ test.nk:2:13
      │
    2 │     mode := 0755
      │             ^^^^
      │
      = C reads a leading zero as octal, so it is not allowed here
      = fix: write `0o755` for octal, or `755`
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
    error: parentheses required when combining `&` and `!=`
      ┌─ test.nk:2:12
      │
    2 │     return flags & MASK != 0
      │            ^^^^^^^^^^^^^^^^^
      │
      = C reads this as `flags & (MASK != 0)`
      = fix: write `(flags & MASK) != 0`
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
    error: parentheses required when combining `<<` and `+`
      ┌─ test.nk:2:12
      │
    2 │     return 1 << n + 1
      │            ^^^^^^^^^^
      │
      = C reads this as `1 << (n + 1)`
      = fix: write `(1 << n) + 1`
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
    error: parentheses required when combining `|` and `&`
      ┌─ test.nk:2:12
      │
    2 │     return a | b & c
      │            ^^^^^^^^^
      │
      = C reads this as `a | (b & c)`
      = fix: write `a | (b & c)` or `(a | b) & c`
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
    error: struct literal fields must be separated by `,`
      ┌─ test.nk:4:9
      │
    4 │         y: 2
      │         ^ expected `,` before this field
      │
      = fix: add `,` after `x: 1`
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
    error: unclosed `(`
      ┌─ test.nk:3:1
      │
    2 │     x := (1 + 2
      │          - opening `(` here
    3 │ }
      │ ^ expected `)` here, found `}`
      │
      = fix: add a closing `)`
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
    error: unclosed `[`
      ┌─ test.nk:3:1
      │
    2 │     xs := [1, 2
      │           - array literal opened here
    3 │ }
      │ ^ expected `]` here, found `}`
      │
      = fix: add a closing `]`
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
    error: unclosed `{`
      ┌─ test.nk:5:1
      │
    1 │ fn main() {
      │           - block opened here
      ·
    5 │ 
      │ ^ file ended before `}` was found
      │
      = fix: add a closing `}`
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
    error: `else` goes on the same line as `}`
      ┌─ test.nk:5:5
      │
    5 │     else {
      │     ^^^^
      │
      = fix: write `} else {` on one line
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
    error: struct literal cannot be used directly in an `if` or `for` condition
      ┌─ test.nk:2:8
      │
    2 │     if Point{x: 1} == p {
      │        ^^^^^^^^^^^
      │
      = fix: put the struct literal in parentheses: `(Point{x: 1})`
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
    error: struct literal cannot be used directly in an `if` or `for` condition
      ┌─ test.nk:2:9
      │
    2 │     for Counter{} != c {
      │         ^^^^^^^^^
      │
      = fix: put the struct literal in parentheses: `(Counter{})`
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
    error: `let` is not a keyword
      ┌─ test.nk:2:5
      │
    2 │     let x = 1
      │     ^^^
      │
      = fix: write `x := 1`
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
    error: `var` is not a keyword
      ┌─ test.nk:2:5
      │
    2 │     var x = 1
      │     ^^^
      │
      = fix: write `x := 1`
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
    error: `auto` is not a keyword
      ┌─ test.nk:2:5
      │
    2 │     auto x = 1
      │     ^^^^
      │
      = fix: write `x := 1`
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
    error: `while` is not a keyword
      ┌─ test.nk:2:5
      │
    2 │     while x < 10 {
      │     ^^^^^
      │
      = fix: write `for x < 10 { ... }`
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
    error: there is no `++` operator
      ┌─ test.nk:2:5
      │
    2 │     i++
      │     ^^^
      │
      = fix: write `i += 1`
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
    error: there is no ternary `? :` operator
      ┌─ test.nk:2:10
      │
    2 │     x := a ? b : c
      │          ^^^^^^^^^
      │
      = fix: write `if cond then a else b`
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
    error: missing `->` before return type
      ┌─ test.nk:1:8
      │
    1 │ fn f() int {
      │        ^^^
      │
      = fix: write `-> int`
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
    error: use `:=` to declare a new variable
      ┌─ test.nk:2:11
      │
    2 │     mut x = 1
      │           ^
      │
      = fix: write `mut x := 1`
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
    error: `defer` is a keyword and cannot be used as a variable name
      ┌─ test.nk:2:5
      │
    2 │     defer := 1
      │     ^^^^^
      │
      = fix: choose a different variable name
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
    error: `match` was replaced by `switch`
      ┌─ test.nk:2:5
      │
    2 │     match x {
      │     ^^^^^
      │
      = fix: write `switch x { case ...: ... }`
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
    error: `_` is only allowed inside a pattern; use `default:` for the catch-all
      ┌─ test.nk:3:5
      │
    3 │     case _:
      │     ^^^^^^
      │
      = fix: write `default:`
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
    error: `if` with `{ ... }` cannot be used as a value
      ┌─ test.nk:2:10
      │
    2 │     x := if a > 0 { 1 } else { 2 }
      │          ^^^^^^^^^^^^^^^^^^^^^^^^^
      │
      = fix: write `if a > 0 then 1 else 2`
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
    error: semicolons are not used; statements end at the end of the line
      ┌─ test.nk:2:11
      │
    2 │     x := 1;
      │           ^
      │
      = fix: remove `;`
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
    error: unclosed `(`
      ┌─ test.nk:3:1
      │
    2 │     g(1
      │      - call opened here
    3 │ }
      │ ^ expected `)` here, found `}`
      │
      = fix: add a closing `)`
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
    error: unclosed `{`
      ┌─ test.nk:4:1
      │
    1 │ fn f() {
      │        - block opened here
      ·
    4 │ fn h() {
      │ ^^ expected `}` here, found `fn`
      │
      = fix: add a closing `}`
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
    error: nesting is too deep
        ┌─ test.nk:257:9
        │
    257 │ if true {
        │         ^
        │
        = maximum nesting depth of 256 exceeded
        = fix: simplify or split this expression or block
    ");
}
