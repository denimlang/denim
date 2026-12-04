use crate::ast::Item;
use crate::{DiagnosticKind, Span, SyntaxError, parse, render_error, render_errors};

use super::{parse_ok, parse_single_error_rendered};

#[test]
fn nesting_limit_allows_256_and_rejects_deeper_in_debug_build() {
    // 256 nested parentheses succeed in a debug build without stack overflow.
    let ok_parens = format!("const X = {}1{}\n", "(".repeat(256), ")".repeat(256));
    let _ = parse_ok(&ok_parens);

    // 256 nested blocks (fn body + 255 nested `if` blocks) succeed in a debug build.
    let mut ok_blocks = String::from("fn f() {\n");
    for _ in 0..255 {
        ok_blocks.push_str("if true {\n");
    }
    ok_blocks.push_str("x := 1\n");
    for _ in 0..255 {
        ok_blocks.push_str("}\n");
    }
    ok_blocks.push_str("}\n");
    let _ = parse_ok(&ok_blocks);

    // 256 nested type levels (255 `[]` + `int`) succeed in a debug build.
    let ok_types = format!("fn f(x: {}int) {{}}\n", "[]".repeat(255));
    let _ = parse_ok(&ok_types);

    // 257 and 1,000 nested parentheses fail cleanly with 1 error.
    let parens_257 = format!("const X = {}1{}\n", "(".repeat(257), ")".repeat(257));
    assert!(parse_single_error_rendered(&parens_257).contains("nesting is too deep"));

    let deep_parens = format!(
        "fn f() {{\n    x := {}1{}\n}}\n",
        "(".repeat(1000),
        ")".repeat(1000)
    );
    let rendered = parse_single_error_rendered(&deep_parens);
    assert!(rendered.contains("nesting is too deep"));
    assert!(rendered.contains("maximum nesting depth of 256 exceeded"));

    // 500 nested if blocks fail cleanly with 1 error.
    let mut deep_blocks = String::from("fn f() {\n");
    for _ in 0..500 {
        deep_blocks.push_str("if true {\n");
    }
    deep_blocks.push_str("x := 1\n");
    for _ in 0..500 {
        deep_blocks.push_str("}\n");
    }
    deep_blocks.push_str("}\n");
    assert!(parse_single_error_rendered(&deep_blocks).contains("nesting is too deep"));

    // 500 nested array/view types fail cleanly with 1 error.
    let deep_type = format!("fn f(x: {}int) {{}}\n", "[]".repeat(500));
    assert!(parse_single_error_rendered(&deep_type).contains("nesting is too deep"));
}

#[test]
fn unclosed_delimiters_give_one_error_and_recover_for_next_fn() {
    let cases = [
        // Unclosed `(` inside block with closing `}`, followed by next fn
        "fn f() {\n    g(1\n}\n\nfn h() {\n    x := 1\n}\n",
        // Unclosed `(` without closing `}`, followed directly by next fn
        "fn f() {\n    g(1\n\nfn h() {\n    x := 1\n}\n",
        // Unclosed `[` inside block with closing `}`, followed by next fn
        "fn f() {\n    xs := [1, 2\n}\n\nfn h() {\n    x := 1\n}\n",
        // Unclosed `[` without closing `}`, followed directly by next fn
        "fn f() {\n    xs := [1, 2\n\nfn h() {\n    x := 1\n}\n",
        // Unclosed `{` followed directly by next fn
        "fn f() {\n    x := 1\n\nfn h() {\n    y := 2\n}\n",
        // Unclosed `(` in fn parameter list followed by next fn
        "fn f(a: int\n\nfn h() {\n    x := 1\n}\n",
    ];

    for src in cases {
        let res = parse(src);
        let rendered = render_errors("test.nk", src, &res.errors);
        assert_eq!(
            res.errors.len(),
            1,
            "expected exactly 1 error for:\n{src}\ngot {}:\n{rendered}",
            res.errors.len()
        );
        assert!(
            res.file
                .items
                .iter()
                .any(|item| matches!(item, Item::Fn(f) if f.name.name == "h")),
            "expected next function `h` to parse cleanly for:\n{src}\nitems: {:?}",
            res.file.items
        );
    }
}

#[test]
fn rejects_all_reserved_keywords_as_variable_names() {
    for kw in ["or", "own", "use", "with", "unsafe", "enum", "type"] {
        let src = format!("fn f() {{\n    {kw} := 1\n}}\n");
        let rendered = parse_single_error_rendered(&src);
        assert!(
            rendered.contains("reserved keyword"),
            "expected reserved keyword error for `{kw}`:\n{rendered}"
        );
    }
}

#[test]
fn rejects_other_invalid_constructs() {
    assert_eq!(parse("fn main() {\n    x := 1 y := 2\n}\n").errors.len(), 1);
    assert_eq!(parse("fn f(self) {}\n").errors.len(), 1);
    assert_eq!(parse("pub impl Foo {}\n").errors.len(), 1);
    assert_eq!(parse("fn f() {\n    x := 0..1..2\n}\n").errors.len(), 1);
    assert_eq!(parse("fn f() {\n    x := a[0..=]\n}\n").errors.len(), 1);
    assert_eq!(parse("fn f() {\n    s := \"{}\"\n}\n").errors.len(), 1);
}

#[test]
fn diagnostic_kinds_render_only_error_and_hint_never_warning() {
    let src = "fn count_lines(t: []u8) -> int {\n    return t.len\n}\n";
    let hint = SyntaxError::hint(
        "`count_lines` always returns a value in `0..=t.len` (proved)",
        Span::new(0, 30),
    )
    .with_fix("write `-> int in 0..=t.len` so callers can use it");
    assert_eq!(hint.kind, DiagnosticKind::Hint);
    assert!(hint.is_hint());
    assert!(!hint.is_error());
    assert!(hint.to_string().starts_with("hint: "));

    let rendered_hint = render_error("test.pk", src, &hint);
    assert!(
        rendered_hint.starts_with("hint: `count_lines` always returns a value in `0..=t.len`"),
        "expected `hint:` prefix:\n{rendered_hint}"
    );
    assert!(
        !rendered_hint.contains("warning:") && !rendered_hint.contains("help:"),
        "must never emit `warning:` or `help:`:\n{rendered_hint}"
    );
    assert!(rendered_hint.contains("fix: write `-> int in 0..=t.len` so callers can use it"));

    let err = SyntaxError::new("`read` may read past the end of `buf`", Span::new(0, 14))
        .with_known("pos < buf.len (line 9)")
        .with_missing("pos + n < buf.len")
        .with_fix("if pos + n >= buf.len { return Err(ParseError.Short) }");
    assert!(err.is_error());
    assert!(!err.is_hint());
    let rendered_err = render_error("test.pk", src, &err);
    assert!(rendered_err.starts_with("error: "));
    assert!(rendered_err.contains("= known: pos < buf.len (line 9)"));
    assert!(rendered_err.contains("= missing: pos + n < buf.len"));
    assert!(
        rendered_err.contains("= fix: if pos + n >= buf.len { return Err(ParseError.Short) }")
    );
}

#[test]
fn single_syntax_mistakes_do_not_cascade() {
    // Missing `:` in parameter list
    let err_param = parse_single_error_rendered("fn f(x int) {\n    _ := x\n}\n");
    assert!(
        err_param.contains("expected `:` before parameter type, found `int`"),
        "unexpected:\n{err_param}"
    );

    // Invalid type inside generic brackets
    let err_generic = parse_single_error_rendered("fn f(x: Option[123]) {}\n");
    assert!(
        err_generic.contains("expected a type, found `123`"),
        "unexpected:\n{err_generic}"
    );

    // Missing `:` in enum variant payload
    let err_enum_field = parse_single_error_rendered("enum E {\n    Bad(code int)\n}\n");
    assert!(
        err_enum_field.contains("expected `:` before field type, found `int`"),
        "unexpected:\n{err_enum_field}"
    );

    // Bad pattern in switch case
    let err_switch_pat = parse_single_error_rendered(
        "fn f(x: Option[int]) {\n    switch x {\n    case +1:\n        return\n    }\n}\n",
    );
    assert!(
        err_switch_pat.contains("expected a pattern, found `+`"),
        "unexpected:\n{err_switch_pat}"
    );

    // Unclosed character literal gives a plain helpful fix
    let err_sq = parse_single_error_rendered("fn f() {\n    x := 'a\n}\n");
    assert!(
        err_sq.contains("unclosed character literal"),
        "unexpected:\n{err_sq}"
    );
    assert!(err_sq.contains("add a closing `'`"), "missing fix:\n{err_sq}");
}

#[test]
fn parses_typed_local_error_with_clear_fix() {
    let err = parse_single_error_rendered("fn f() {\n    o: Option[int] = Some(9)\n}\n");
    assert!(
        err.contains("local variables do not take a type"),
        "{err}"
    );
    assert!(err.contains("fix: write `o := Some(9)`"), "{err}");

    let err_mut = parse_single_error_rendered("fn f() {\n    mut n: int = 1\n}\n");
    assert!(err_mut.contains("fix: write `mut n := 1`"), "{err_mut}");
}
