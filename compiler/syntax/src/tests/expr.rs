//! Expression parsing tests: operator precedence, bit-op parentheses, ranges, literals, and string interpolation.

use crate::ast::{
    BinaryOp, Expr, ExprKind, FormatAlign, FormatRadix, StmtKind, StringPart, TypeExpr, TypeKind,
    UnaryOp,
};

use super::{parse_single_error_rendered, parse_single_expr, parse_stmts};

#[test]
fn enforces_c_operator_precedence_and_allows_repeated_same_bit_ops() {
    // `1 + 2 * 3` => `1 + (2 * 3)`
    let e1 = parse_single_expr("1 + 2 * 3");
    assert!(matches!(
        &e1.kind,
        ExprKind::Binary {
            op: BinaryOp::Add,
            lhs,
            rhs,
        } if matches!(lhs.kind, ExprKind::IntLit(1))
            && matches!(rhs.kind, ExprKind::Binary { op: BinaryOp::Mul, .. })
    ));

    // `a < b == c > d` (C: relational binds tighter than equality)
    let e2 = parse_single_expr("a < b == c > d");
    assert!(matches!(
        &e2.kind,
        ExprKind::Binary {
            op: BinaryOp::Eq,
            lhs,
            rhs,
        } if matches!(lhs.kind, ExprKind::Binary { op: BinaryOp::Lt, .. })
            && matches!(rhs.kind, ExprKind::Binary { op: BinaryOp::Gt, .. })
    ));

    // `a + b == c + d && e != f || g`
    let e3 = parse_single_expr("a + b == c + d && e != f || g");
    assert!(matches!(
        &e3.kind,
        ExprKind::Binary {
            op: BinaryOp::Or,
            lhs,
            rhs,
        } if matches!(
            &lhs.kind,
            ExprKind::Binary {
                op: BinaryOp::And,
                lhs: eq_lhs,
                rhs: neq_rhs,
            } if matches!(eq_lhs.kind, ExprKind::Binary { op: BinaryOp::Eq, .. })
                && matches!(neq_rhs.kind, ExprKind::Binary { op: BinaryOp::NotEq, .. })
        ) && matches!(&rhs.kind, ExprKind::Ident(id) if id.name == "g")
    ));

    // Same bit operator repeats freely: `a | b | c`, `a & b & c`, `a ^ b ^ c`, `a << 1 << 2`
    let e4 = parse_single_expr("a | b | c");
    assert!(matches!(
        &e4.kind,
        ExprKind::Binary {
            op: BinaryOp::BitOr,
            lhs,
            ..
        } if matches!(lhs.kind, ExprKind::Binary { op: BinaryOp::BitOr, .. })
    ));
    let _ = parse_single_expr("a & b & c");
    let _ = parse_single_expr("a ^ b ^ c");
    let _ = parse_single_expr("a << 1 << 2");
    let _ = parse_single_expr("a >> 1 >> 2");

    // Properly parenthesized mixed bit operators are accepted
    let e5 = parse_single_expr("(flags & MASK) != 0");
    assert!(matches!(
        &e5.kind,
        ExprKind::Binary {
            op: BinaryOp::NotEq,
            lhs,
            ..
        } if matches!(lhs.kind, ExprKind::Group(_))
    ));
    let _ = parse_single_expr("(1 << n) + 1");
    let _ = parse_single_expr("a | (b & c)");
    let _ = parse_single_expr("(u16(buf[pos]) << 8) | u16(buf[pos + 1])");

    // Unary binds tighter than binary, looser than postfix: `(-a.b) + (~d & mask)` -> `~d & mask` is fine (unary + bit)
    let e6 = parse_single_expr("~a.b & c");
    assert!(matches!(
        &e6.kind,
        ExprKind::Binary {
            op: BinaryOp::BitAnd,
            lhs,
            ..
        } if matches!(
            &lhs.kind,
            ExprKind::Unary {
                op: UnaryOp::BitNot,
                expr,
            } if matches!(expr.kind, ExprKind::Field { .. })
        )
    ));
}

#[test]
fn rejects_unparenthesized_mixed_bit_operators() {
    for expr in [
        "flags & MASK != 0",
        "1 << n + 1",
        "a | b & c",
        "a & b | c",
        "a << 1 >> 2",
        "a & b && c",
        "u16(buf[pos]) << 8 | u16(buf[pos + 1])",
    ] {
        let src = format!("fn f() {{\n    _ := {expr}\n}}\n");
        let rendered = parse_single_error_rendered(&src);
        assert!(
            rendered.contains("C reads this as"),
            "missing C reading for `{expr}`:\n{rendered}"
        );
        assert!(
            rendered.contains("  hint:"),
            "missing fix for `{expr}`:\n{rendered}"
        );
    }
}

#[test]
fn parses_ranges_and_slices() {
    let e1 = parse_single_expr("0..n - 1");
    assert!(matches!(
        &e1.kind,
        ExprKind::Range {
            start: Some(s),
            end: Some(e),
            inclusive: false,
        } if matches!(s.kind, ExprKind::IntLit(0))
            && matches!(e.kind, ExprKind::Binary { op: BinaryOp::Sub, .. })
    ));

    let e2 = parse_single_expr("-1..=10");
    assert!(matches!(
        &e2.kind,
        ExprKind::Range {
            start: Some(s),
            end: Some(e),
            inclusive: true,
        } if matches!(s.kind, ExprKind::Unary { op: UnaryOp::Neg, .. })
            && matches!(e.kind, ExprKind::IntLit(10))
    ));

    for (src, has_start, has_end, inclusive) in [
        ("arr[..5]", false, true, false),
        ("arr[2..]", true, false, false),
        ("arr[..]", false, false, false),
        ("arr[0..=5]", true, true, true),
    ] {
        let e = parse_single_expr(src);
        match e.kind {
            ExprKind::Index { index, .. } => match index.kind {
                ExprKind::Range {
                    start,
                    end,
                    inclusive: inc,
                } => {
                    assert_eq!(start.is_some(), has_start, "for {src}");
                    assert_eq!(end.is_some(), has_end, "for {src}");
                    assert_eq!(inc, inclusive, "for {src}");
                }
                other => panic!("expected Range in {src}, got {other:?}"),
            },
            other => panic!("expected Index in {src}, got {other:?}"),
        }
    }
}

#[test]
fn parses_array_struct_and_zero_value_literals() {
    assert!(matches!(
        parse_single_expr("[]").kind,
        ExprKind::ArrayLit(v) if v.is_empty()
    ));
    assert!(matches!(
        parse_single_expr("[1]").kind,
        ExprKind::ArrayLit(v) if v.len() == 1
    ));
    assert!(matches!(
        parse_single_expr("[1,]").kind,
        ExprKind::ArrayLit(v) if v.len() == 1
    ));
    assert!(matches!(
        parse_single_expr("[1, 2, 3]").kind,
        ExprKind::ArrayLit(v) if v.len() == 3
    ));
    assert!(matches!(
        parse_single_expr("[16][0]").kind,
        ExprKind::Index { object, index }
            if matches!(object.kind, ExprKind::ArrayLit(ref v) if v.len() == 1)
            && matches!(index.kind, ExprKind::IntLit(0))
    ));

    assert!(matches!(
        parse_single_expr("Counter{}").kind,
        ExprKind::StructLit {
            ty: TypeExpr { kind: TypeKind::Named(id), .. },
            fields,
        } if id.name == "Counter" && fields.is_empty()
    ));

    assert!(matches!(
        parse_single_expr("Reader{pos: 2}").kind,
        ExprKind::StructLit {
            ty: TypeExpr { kind: TypeKind::Named(id), .. },
            fields,
        } if id.name == "Reader" && fields.len() == 1 && fields[0].name.name == "pos"
    ));

    // Multi-line struct literal WITH commas (trailing comma optional)
    let ml1 = parse_single_expr("Point{\n    x: 1,\n    y: 2,\n}");
    assert!(matches!(
        ml1.kind,
        ExprKind::StructLit { fields, .. } if fields.len() == 2
    ));
    let ml2 = parse_single_expr("Point{\n    x: 1,\n    y: 2\n}");
    assert!(matches!(
        ml2.kind,
        ExprKind::StructLit { fields, .. } if fields.len() == 2
    ));

    // `[16]u16{}`, `[MAX_BITS + 1]u16{}`, `[4][4]int{}`
    assert!(matches!(
        parse_single_expr("[16]u16{}").kind,
        ExprKind::StructLit {
            ty: TypeExpr { kind: TypeKind::Array { .. }, .. },
            fields,
        } if fields.is_empty()
    ));
    assert!(matches!(
        parse_single_expr("[MAX_BITS + 1]u16{}").kind,
        ExprKind::StructLit {
            ty: TypeExpr { kind: TypeKind::Array { len, .. }, .. },
            fields,
        } if matches!(len.kind, ExprKind::Binary { op: BinaryOp::Add, .. }) && fields.is_empty()
    ));
    assert!(matches!(
        parse_single_expr("[4][4]int{}").kind,
        ExprKind::StructLit {
            ty: TypeExpr { kind: TypeKind::Array { elem, .. }, .. },
            fields,
        } if matches!(elem.kind, TypeKind::Array { .. }) && fields.is_empty()
    ));
}

#[test]
fn parses_string_interpolation_edge_cases() {
    assert!(matches!(
        parse_single_expr(r#""\{not interp\}""#).kind,
        ExprKind::StringLit(s) if s == "{not interp}"
    ));

    let e = parse_single_expr(r#""\{k\}={a + b}, ok={flag}""#);
    match e.kind {
        ExprKind::StringInterp(parts) => {
            assert_eq!(parts.len(), 4);
            assert_eq!(parts[0], StringPart::Literal("{k}=".into()));
            assert!(matches!(
                parts[1],
                StringPart::Expr {
                    expr: Expr {
                        kind: ExprKind::Binary {
                            op: BinaryOp::Add,
                            ..
                        },
                        ..
                    },
                    spec: None,
                }
            ));
            assert_eq!(parts[2], StringPart::Literal(", ok=".into()));
            assert!(matches!(
                &parts[3],
                StringPart::Expr {
                    expr: Expr { kind: ExprKind::Ident(id), .. },
                    spec: None,
                } if id.name == "flag"
            ));
        }
        other => panic!("expected StringInterp, got {other:?}"),
    }

    let nested_brace = parse_single_expr(r#""x={Point{x: 1}.x}""#);
    match nested_brace.kind {
        ExprKind::StringInterp(parts) => {
            assert_eq!(parts.len(), 2);
            assert!(matches!(
                &parts[1],
                StringPart::Expr {
                    expr: Expr {
                        kind: ExprKind::Field { object, field },
                        ..
                    },
                    spec: None,
                } if matches!(object.kind, ExprKind::StructLit { .. }) && field.name == "x"
            ));
        }
        other => panic!("expected StringInterp, got {other:?}"),
    }

    let nested_str = parse_single_expr(r#""outer={"inner={x}"}""#);
    match nested_str.kind {
        ExprKind::StringInterp(parts) => {
            assert_eq!(parts.len(), 2);
            assert!(matches!(
                parts[1],
                StringPart::Expr {
                    expr: Expr {
                        kind: ExprKind::StringInterp(_),
                        ..
                    },
                    spec: None,
                }
            ));
        }
        other => panic!("expected StringInterp, got {other:?}"),
    }

    let nested_with_spec = parse_single_expr(r#""x={Point{x: 1}.x:08x}""#);
    match nested_with_spec.kind {
        ExprKind::StringInterp(parts) => {
            assert_eq!(parts.len(), 2);
            match &parts[1] {
                StringPart::Expr { expr, spec } => {
                    assert!(matches!(
                        &expr.kind,
                        ExprKind::Field { object, field }
                            if matches!(object.kind, ExprKind::StructLit { .. }) && field.name == "x"
                    ));
                    let spec = spec.expect("expected format spec");
                    assert_eq!(spec.align, FormatAlign::Right);
                    assert!(spec.zero_pad);
                    assert_eq!(spec.width, Some(8));
                    assert_eq!(spec.precision, None);
                    assert_eq!(spec.radix, FormatRadix::HexLower);
                }
                other => panic!("expected Expr part, got {other:?}"),
            }
        }
        other => panic!("expected StringInterp, got {other:?}"),
    }
}

#[test]
fn parses_calls_with_mut_args_and_multiline_expressions() {
    let stmts = parse_stmts(
        "\
    apply(
        hdr,
        mut cfg,
    )
    x := 1 +
        2
    f()
    (g)
",
    );
    assert_eq!(stmts.len(), 4);

    match &stmts[0].kind {
        StmtKind::Expr(Expr {
            kind: ExprKind::Call { args, .. },
            ..
        }) => {
            assert_eq!(args.len(), 2);
            assert!(!args[0].mutable);
            assert!(args[1].mutable);
        }
        other => panic!("expected Call, got {other:?}"),
    }

    assert!(matches!(
        stmts[2].kind,
        StmtKind::Expr(Expr {
            kind: ExprKind::Call { .. },
            ..
        })
    ));
    assert!(matches!(
        stmts[3].kind,
        StmtKind::Expr(Expr {
            kind: ExprKind::Group(_),
            ..
        })
    ));
}

#[test]
fn format_spec_syntax_errors_and_fixes() {
    let dbg_err = parse_single_error_rendered("fn main() {\n    print(\"{x=:7}\")\n}\n");
    assert!(dbg_err.contains("`{x=}` takes no spec"), "{dbg_err}");
    assert!(dbg_err.contains("fix │ print(\"{x=}\")"), "{dbg_err}");

    let gt_err = parse_single_error_rendered("fn main() {\n    print(\"{n:>7}\")\n}\n");
    assert!(gt_err.contains("fix │ print(\"{n:7}\")"), "{gt_err}");

    let lt_err = parse_single_error_rendered("fn main() {\n    print(\"{n:<7}\")\n}\n");
    assert!(lt_err.contains("fix │ print(\"{n:-7}\")"), "{lt_err}");

    let hash_err = parse_single_error_rendered("fn main() {\n    print(\"{n:#x}\")\n}\n");
    assert!(hash_err.contains("fix │ print(\"0x{n:x}\")"), "{hash_err}");

    let hash_octal = parse_single_error_rendered("fn main() {\n    print(\"{n:#o}\")\n}\n");
    assert!(
        hash_octal.contains("fix │ print(\"0o{n:o}\")"),
        "{hash_octal}"
    );

    let upper_octal = parse_single_error_rendered("fn main() {\n    print(\"{n:06O}\")\n}\n");
    assert!(
        upper_octal.contains("fix │ print(\"{n:06o}\")"),
        "{upper_octal}"
    );

    let caret_err = parse_single_error_rendered("fn main() {\n    print(\"{n:^7}\")\n}\n");
    assert!(caret_err.contains("centring"), "{caret_err}");
    assert!(!caret_err.contains("fix │"), "{caret_err}");

    let both_err = parse_single_error_rendered("fn main() {\n    print(\"{n:-07}\")\n}\n");
    assert!(
        both_err.contains("[-|0][width][.prec][x|X|o|b]"),
        "{both_err}"
    );

    let bad_letter = parse_single_error_rendered("fn main() {\n    print(\"{n:z}\")\n}\n");
    assert!(
        bad_letter.contains("[-|0][width][.prec][x|X|o|b]"),
        "{bad_letter}"
    );
}
