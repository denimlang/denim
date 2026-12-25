//! Formatter round-trip and comma/newline preservation tests for `denim-syntax`.

use crate::parse;

#[test]
fn parses_exp15_newlines_in_decls_and_commas_in_values_with_fmt() {
    let src = "\
struct Point {
    x: int,
    y: int, // comment
}
enum Shape {
    Point,
    Rect(
        w: int,
        h: int,
    ),
}
fn parse(
    a: int,
    b: int,
) -> Point {
    xs := [
        1,
        2
    ]
    _ := xs
    return Point{
        x: a,
        y: b
    }
}
";
    let formatted = crate::format_source(src).expect("valid source formats");
    let expected = "\
struct Point {
    x: int
    y: int // comment
}
enum Shape {
    Point
    Rect(
        w: int
        h: int
    )
}
fn parse(
    a: int
    b: int
) -> Point {
    xs := [
        1,
        2,
    ]
    _ := xs
    return Point{
        x: a,
        y: b,
    }
}
";
    assert_eq!(formatted, expected);
    // Idempotent: formatting a second time changes nothing.
    let second = crate::format_source(&formatted).expect("formatted source parses");
    assert_eq!(second, formatted);

    // Missing comma between values attaches a safe_fix.
    let bad = "fn f() {\n    xs := [\n        1\n        2\n    ]\n}\n";
    let res = parse(bad);
    assert_eq!(res.errors.len(), 1);
    let sf = res.errors[0]
        .fix
        .as_ref()
        .filter(|f| f.safe)
        .expect("safe fix");
    assert_eq!(sf.code, ",");
    assert_eq!(sf.description.as_deref(), Some("added \",\""));
}

#[test]
fn fmt_keeps_indented_multiline_raw_string_unchanged() {
    let src = "\
struct Doc {
    body: string
}

fn make() -> Doc {
    raw := `first line
        indented {second} \"line\"
    third\\line`
    return Doc{
        body: raw,
    }
}
";
    let formatted = crate::format_source(src).expect("raw string source formats");
    assert_eq!(formatted, src);
    insta::assert_snapshot!(formatted);
}

#[test]
fn fmt_normalizes_tabs_indent_and_token_spacing() {
    let messy = "\tfn  main(){\n        x:=1+2\n\t\tprint(  \"x\"  )\n}\n";
    let expected = "fn main() {\n    x := 1 + 2\n    print(\"x\")\n}\n";
    let formatted = crate::format_source(messy).expect("messy source formats");
    assert_eq!(formatted, expected);
    let second = crate::format_source(&formatted).expect("idempotent format");
    assert_eq!(second, expected);
}

#[test]
fn fmt_golden_multi_opener_indent_distinct_and_struct_lit_braces() {
    let messy = "\
type MyBytes = distinct[..]u8

struct Pair {
    first: int
    second: int
}

struct Runner {
    cb: mut fn(mut int)
}

fn demo() {
    out := proc.run(proc.Cmd{
            bin: \"denim\",
            args: list(\"check\")
        }) or e {
        return
    }
    mut n := 0
    mut r := Runner{ cb: mut own (mut v: int) => {
            n += 1
            v = n
        }}
    p := Pair{ first: 1, second: 2 }
    empty := [..]int{}
    distinct := [1, 2]
    _ := distinct[0]
    _ := out
    _ := r
    _ := p
    _ := empty
}
";
    let expected = "\
type MyBytes = distinct [..]u8

struct Pair {
    first: int
    second: int
}

struct Runner {
    cb: mut fn(mut int)
}

fn demo() {
    out := proc.run(proc.Cmd{
        bin: \"denim\",
        args: list(\"check\"),
    }) or e {
        return
    }
    mut n := 0
    mut r := Runner{cb: mut own (mut v: int) => {
        n += 1
        v = n
    }}
    p := Pair{first: 1, second: 2}
    empty := [..]int{}
    distinct := [1, 2]
    _ := distinct[0]
    _ := out
    _ := r
    _ := p
    _ := empty
}
";
    let formatted = crate::format_source(messy).expect("messy source formats");
    assert_eq!(formatted, expected);
    let second = crate::format_source(&formatted).expect("idempotent second pass");
    assert_eq!(second, expected);
}

#[test]
fn fmt_preserves_format_specs_verbatim() {
    let src = "fn demo(n: int, name: string) {\n    print(\"{n:7} {name:-16} 0x{n:08x} {n:X} {n:b} {Point{x: 1}.x:04}\")\n}\n";
    let formatted = crate::format_source(src).expect("format specs format cleanly");
    assert_eq!(formatted, src);
}

#[test]
fn fmt_puts_a_blank_line_before_the_first_method() {
    let src = "\
struct A {
    n: int, // count
    // Reads it.
    fn get(self) -> int {
        return self.n
    }
}

enum B {
    X
    fn f(self) {}
}

struct C {
    fn only() {}
}
";
    let want = "\
struct A {
    n: int // count

    // Reads it.
    fn get(self) -> int {
        return self.n
    }
}

enum B {
    X

    fn f(self) {}
}

struct C {
    fn only() {}
}
";
    let once = crate::format_source(src).expect("formats");
    assert_eq!(once, want);
    assert_eq!(crate::format_source(&once).expect("formats again"), want);
}

#[test]
fn fmt_keeps_the_space_in_a_builtin_view_declaration() {
    let src = "builtin []u8 {\n    fn f(self) {}\n}\n";
    assert_eq!(crate::format_source(src).expect("formats"), src);
}

#[test]
fn fmt_puts_no_space_before_a_dot_after_a_literal() {
    let src = r#"fn main() {
    n := 1
    a := "x" .clone()
    b := "v{n}" .clone()
    c := "abc" .len
    d := 5 .max(n)
    e := ("x").clone()
    if a == .None { f(1, .Two) }
}
"#;
    let want = r#"fn main() {
    n := 1
    a := "x".clone()
    b := "v{n}".clone()
    c := "abc".len
    d := 5.max(n)
    e := ("x").clone()
    if a == .None { f(1, .Two) }
}
"#;
    let once = crate::format_source(src).expect("formats");
    assert_eq!(once, want);
    assert_eq!(crate::format_source(&once).expect("formats again"), want);
}

#[test]
fn formats_unsafe_concept_methods() {
    let src = "concept Peek {\nunsafe fn peek(self) -> int\n  fn size(self) -> int\n}\n";
    let want = "concept Peek {\n    unsafe fn peek(self) -> int\n    fn size(self) -> int\n}\n";
    let once = crate::format_source(src).expect("formats");
    assert_eq!(once, want);
    assert_eq!(crate::format_source(&once).expect("formats again"), want);
}

#[test]
fn spaces_rows_of_a_nested_list() {
    let src = "\
fn main() {
    a := [..][..]f64{{12.0,23.0},{  2.0 }, { }}
    b := [..][..][..]int{{{1},{}},{}}
    c := [..][..]int{ own row , {1} }
    d := [..][..]int{
      {1, 2},
        {
        3
        }
    }
}
";
    let expected = "\
fn main() {
    a := [..][..]f64{ {12.0, 23.0}, {2.0}, {} }
    b := [..][..][..]int{ { {1}, {} }, {} }
    c := [..][..]int{own row, {1}}
    d := [..][..]int{
        {1, 2},
        {
            3,
        },
    }
}
";
    let formatted = crate::format_source(src).expect("rows format");
    assert_eq!(formatted, expected);
    assert_eq!(
        crate::format_source(&formatted).expect("formats again"),
        expected
    );
}

#[test]
fn keeps_the_space_between_ref_and_a_variant() {
    let src =
        "fn main() {\n    e := Expr.Add(ref .Num(2), ref .Num(3))\n    same := ref.same(a, b)\n}\n";
    assert_eq!(crate::format_source(src).expect("formats"), src);
}
