//! Formatter round-trip and `EXP-15` comma/newline preservation tests for `proto-syntax`.

use crate::parse;

// spec: EXP-15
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
