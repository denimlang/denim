//! Syntax error recovery, recursion-limit, reserved-keyword, and diagnostic rendering tests.

use crate::ast::Item;
use crate::{
    DiagnosticKind, Span, SyntaxError, parse, render_error, render_error_short, render_errors,
};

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
    assert!(rendered.contains("nesting is too deep (maximum 256)"));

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
        let rendered = render_errors("test.den", src, &res.errors);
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

    let rendered_hint = render_error("test.den", src, &hint);
    assert!(
        rendered_hint
            .starts_with("test.den:1:1: hint: `count_lines` always returns a value in `0..=t.len`"),
        "expected `hint:` prefix:\n{rendered_hint}"
    );
    assert!(
        !rendered_hint.contains("warning:") && !rendered_hint.contains("help:"),
        "must never emit `warning:` or `help:`:\n{rendered_hint}"
    );
    assert!(rendered_hint.contains("  hint: write `-> int in 0..=t.len` so callers can use it"));

    let err = SyntaxError::new("`read` may read past the end of `buf`", Span::new(0, 14))
        .with_known("pos < buf.len (line 9)")
        .with_missing("pos + n < buf.len")
        .with_fix("if pos + n >= buf.len { return Err(ParseError.Short) }");
    assert!(err.is_error());
    assert!(!err.is_hint());
    let rendered_err = render_error("test.den", src, &err);
    assert!(
        rendered_err.starts_with("test.den:1:1: `read` may read past the end of `buf`"),
        "location must come first with no `error:` prefix:\n{rendered_err}"
    );
    assert!(!rendered_err.contains("error:"));
    assert!(!rendered_err.contains("┌─"));
    assert!(rendered_err.contains("      known    pos < buf.len (line 9)"));
    assert!(rendered_err.contains("      missing  pos + n < buf.len"));
    assert!(
        rendered_err.contains("\n  hint: if pos + n >= buf.len { return Err(ParseError.Short) }")
    );
}

#[test]
fn colored_diagnostics_follow_palette_and_highlight_only_new_fix_part() {
    use crate::{ansi, diff_fix_parts, render_error_colored};

    assert_eq!(
        diff_fix_parts("best: top,", "best: top.clone_in(mem.heap),"),
        ("best: top", ".clone_in(mem.heap)", ",")
    );
    assert_eq!(
        diff_fix_parts("x := a", "mut x := a"),
        ("", "mut ", "x := a")
    );
    assert_eq!(diff_fix_parts("z := 3;", "z := 3"), ("z := 3", "", ""));

    let src = "fn main() {\n    best: top,\n}\n";
    let start = src.find("top").unwrap();
    let err = SyntaxError::new(
        "`top` cannot leave the arena block",
        Span::new(start, start + 3),
    )
    .with_label("allocated in the arena on line 6")
    .with_code_fix(Span::new(start, start + 3), "top.clone_in(mem.heap)")
    .with_known("top is in arena (line 6)")
    .with_missing("value outlives arena")
    .with_hint("clone into heap to keep it");

    let out = render_error_colored("app.den", src, &err, true);
    assert!(
        !out.contains("\x1b[31m") && !out.contains("\x1b[91m"),
        "must never emit red:\n{out}"
    );
    assert!(
        !out.contains("\x1b[38;5;"),
        "must only use basic ANSI colour codes:\n{out}"
    );
    assert!(
        out.contains("app.den:2:11: ") && !out.contains(&format!("{}app.den:2:11", ansi::YELLOW)),
        "location must get no colour:\n{out}"
    );
    assert!(out.contains(&format!(
        "{}`top` cannot leave the arena block{}",
        ansi::BOLD,
        ansi::RESET
    )));
    assert!(out.contains(&format!("{}    2 │{}", ansi::GREY, ansi::RESET)));
    assert!(out.contains(&format!(
        "{}─── allocated in the arena on line 6{}",
        ansi::YELLOW,
        ansi::RESET
    )));
    assert!(out.contains(&format!(
        "{}  fix{} {}│{} best: top{}.clone_in(mem.heap){},",
        ansi::GREEN,
        ansi::RESET,
        ansi::GREY,
        ansi::RESET,
        ansi::GREEN,
        ansi::RESET
    )));
    assert!(out.contains(&format!(
        "{}known    top is in arena (line 6){}",
        ansi::GREY,
        ansi::RESET
    )));
    assert!(out.contains(&format!(
        "{}missing{}  value outlives arena",
        ansi::YELLOW,
        ansi::RESET
    )));
    assert!(out.contains(&format!(
        "  {}hint:{} clone into heap to keep it",
        ansi::BLUE,
        ansi::RESET
    )));
}

#[test]
fn colored_or_fix_label_matches_fix_and_highlights_only_new_part() {
    use crate::{ansi, render_error_colored};

    let src = "fn main() {\n    best: top,\n}\n";
    let start = src.find("top").unwrap();
    let err = SyntaxError::new("choose how to keep `top`", Span::new(start, start + 3))
        .with_fix_note("best: top.clone_in(mem.heap),")
        .with_or_note("best: top.clone(),");

    let out = render_error_colored("app.den", src, &err, true);
    assert!(
        !out.contains("\x1b[31m") && !out.contains("\x1b[91m"),
        "must never emit red:\n{out}"
    );
    assert!(
        out.contains(&format!(
            "{}  fix{} {}│{} best: top{}.clone_in(mem.heap){},",
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET
        )),
        "expected fix label green and only new part green:\n{out}"
    );
    assert!(
        out.contains(&format!(
            "{}   or{} {}│{} best: top{}.clone(){},",
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET,
            ansi::GREEN,
            ansi::RESET
        )),
        "expected or label green and only new part green:\n{out}"
    );
}

#[test]
fn source_map_renders_cross_file_secondary_as_labelled_excerpt() {
    use crate::{SourceMap, ansi};

    let sm = SourceMap::from_files(vec![
        ("src/a.den".to_string(), "fn dup() {}\n".to_string()),
        ("src/sub/b.den".to_string(), "fn dup() {}\n".to_string()),
    ]);
    let first_start = sm.entries()[0].start + 3;
    let second_start = sm.entries()[1].start + 3;
    let err = SyntaxError::new(
        "`dup` is already defined as a function",
        Span::new(second_start, second_start + 3),
    )
    .with_secondary(
        Span::new(first_start, first_start + 3),
        "first defined here",
    )
    .with_hint("rename or remove one of the definitions");

    let rendered = sm.render_one(&err, false);
    assert_eq!(
        rendered,
        "\
src/sub/b.den:1:4: `dup` is already defined as a function
    1 │ fn dup() {}
      │    ───
src/a.den:1:4  first defined here
    1 │ fn dup() {}
      │    ───

  hint: rename or remove one of the definitions
"
    );

    let short = sm.render_one(&err, true);
    assert!(
        short.contains(
            "src/sub/b.den:1:4: `dup` is already defined as a function (first defined at src/a.den:1:4)"
        ),
        "unexpected short rendering:\n{short}"
    );

    let colored = sm.render_errors_colored(&[err], false, true);
    assert!(
        colored.contains("\nsrc/a.den:1:4  first defined here\n")
            && !colored.contains(&format!("{}src/a.den:1:4", ansi::YELLOW))
            && colored.contains(&format!("{}───{}", ansi::YELLOW, ansi::RESET)),
        "expected uncoloured cross-file location and yellow underline:\n{colored}"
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
    assert!(
        err_sq.contains("add a closing `'`"),
        "missing fix:\n{err_sq}"
    );
}

#[test]
fn parses_typed_local_error_with_clear_fix() {
    let err = parse_single_error_rendered("fn f() {\n    o: Option[int] = Some(9)\n}\n");
    assert!(err.contains("local variables do not take a type"), "{err}");
    assert!(err.contains("  hint: write `o := Some(9)`"), "{err}");

    let err_mut = parse_single_error_rendered("fn f() {\n    mut n: int = 1\n}\n");
    assert!(err_mut.contains("  hint: write `mut n := 1`"), "{err_mut}");
}

#[test]
fn cnt10_full_and_short_diff_layout_with_secondary_and_code_fix() {
    let mut lines: Vec<&str> = vec!["// pad"; 12];
    lines[5] = "    top := alloc_item()";
    lines[11] = "    best: top,";
    let src = format!("{}\n", lines.join("\n"));
    let line6_off = src.find("top := alloc_item()").expect("line 6");
    let line12_top = src.rfind("top").expect("line 12 top");

    let err = SyntaxError::new(
        "`top` cannot leave the arena block",
        Span::new(line12_top, line12_top + 3),
    )
    .with_secondary(
        Span::new(line6_off, line6_off + 3),
        "allocated in the arena",
    )
    .with_code_fix(
        Span::new(line12_top, line12_top + 3),
        "top.clone_in(mem.heap)",
    );

    let full = render_error("app.den", &src, &err);
    assert_eq!(
        full,
        "\
app.den:12:11: `top` cannot leave the arena block
   12 │ best: top,
      │       ─── allocated in the arena on line 6
  fix │ best: top.clone_in(mem.heap),
"
    );

    let short = render_error_short("app.den", &src, &err);
    assert_eq!(
        short,
        "\
app.den:12:11: `top` cannot leave the arena block (allocated in the arena on line 6)
  - best: top,
  + best: top.clone_in(mem.heap),
"
    );
}

#[test]
fn cross_line_fix_shows_target_line_number_and_widens_gutter() {
    let mut lines: Vec<&str> = vec!["// pad"; 12];
    lines[10] = "    n := 3";
    lines[11] = "    n = 4";
    let src = format!("{}\n", lines.join("\n"));
    let line11_n = src.find("n := 3").expect("line 11");
    let line12_n = src.rfind("n = 4").expect("line 12");

    let err = SyntaxError::new(
        "`n` is fixed and cannot be changed",
        Span::new(line12_n, line12_n + 1),
    )
    .with_secondary(Span::new(line11_n, line11_n + 1), "declared without `mut`")
    .with_code_fix(Span::new(line11_n, line11_n), "mut ");

    assert_eq!(
        render_error("app.den", &src, &err),
        "\
app.den:12:5: `n` is fixed and cannot be changed
    12 │ n = 4
       │ ─ declared without `mut` on line 11
fix 11 │ mut n := 3
"
    );

    let mut long_lines: Vec<&str> = vec!["// pad"; 101];
    long_lines[99] = "    n := 3";
    long_lines[100] = "    n = 4";
    let long_src = format!("{}\n", long_lines.join("\n"));
    let line100_n = long_src.find("n := 3").expect("line 100");
    let line101_n = long_src.rfind("n = 4").expect("line 101");

    let long_err = SyntaxError::new(
        "`n` is fixed and cannot be changed",
        Span::new(line101_n, line101_n + 1),
    )
    .with_secondary(
        Span::new(line100_n, line100_n + 1),
        "declared without `mut`",
    )
    .with_code_fix(Span::new(line100_n, line100_n), "mut ");

    assert_eq!(
        render_error("app.den", &long_src, &long_err),
        "\
app.den:101:5: `n` is fixed and cannot be changed
    101 │ n = 4
        │ ─ declared without `mut` on line 100
fix 100 │ mut n := 3
"
    );
}

#[test]
fn decided_but_unbuilt_syntax_reports_clear_milestone_messages() {
    let alloc_none = parse_ok("use std.mem\nfn f() {\n    with Alloc = mem.none { x := 1 }\n}\n");
    assert_eq!(alloc_none.items.len(), 2);

    let with_kind = parse_ok(
        "use std.fs\nfn f(c: Clock) -> Result[void, fs.Error] {\n    with Clock = c { _ := fs.read(\"x\")? }\n    return Ok()\n}\n",
    );
    assert_eq!(with_kind.items.len(), 2);

    let _ = parse_ok(
        "type Percent = int in 0..=100\nfn f(x: int in 0..10) -> int {\n    return x\n}\n",
    );
    let _ = parse_ok("fn f(lo: int, hi: int >= lo) -> int in lo..=hi {\n    return hi\n}\n");
    let _ = parse_ok(
        "fn parse(tokens: []int) -> Result[int in 0..=tokens.len, int] {\n    return Ok(0)\n}\n",
    );
    let _ = parse_ok("struct S {\n    x: int\n    assert(x >= 0)\n    test assert(x < 100)\n}\n");

    let _ = parse_ok("fn f() -> Result[int, _] {\n    return Ok(1)\n}\n");

    for lit in ["1.5", "1e-3", "1e3", "2.5e3", "1_000.25"] {
        let src = format!("fn f() {{\n    x := {lit}\n}}\n");
        let _ = parse_ok(&src);
    }
    for lit in ["0x1.8p4", "0x1p-2"] {
        let src = format!("fn f() {{\n    x := {lit}\n}}\n");
        let err = parse_single_error_rendered(&src);
        assert!(
            err.contains("hex float literals are not supported"),
            "expected hex float error for `{lit}`:\n{err}"
        );
    }
    let err_lead = parse_single_error_rendered("fn f() {\n    x := .5\n}\n");
    assert!(
        err_lead.contains("float literal needs a digit before '.'")
            && err_lead.contains("fix │ x := 0.5"),
        "{err_lead}"
    );
    let err_trail = parse_single_error_rendered("fn f() {\n    x := 5.\n}\n");
    assert!(
        err_trail.contains("float literal needs digits after '.'")
            && err_trail.contains("fix │ x := 5.0"),
        "{err_trail}"
    );

    // Ranges like `0..10` and `0..=10` must NOT be misread as floats.
    let _ = parse_ok(
        "fn f() {\n    for i in 0..10 {\n        _ := i\n    }\n    for j in 0..=5 {\n        _ := j\n    }\n}\n",
    );
}
