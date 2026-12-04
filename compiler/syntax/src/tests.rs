use crate::ast::{
    AssignOp, BinaryOp, Expr, ExprKind, ForKind, Item, Stmt, StmtKind, StringPart, TypeExpr,
    TypeKind, UnaryOp, Visibility,
};
use crate::{DiagnosticKind, Span, SyntaxError, TokenKind, lex, parse, render_error, render_errors};

fn lex_kinds(src: &str) -> Vec<TokenKind> {
    let res = lex(src);
    assert!(
        res.errors.is_empty(),
        "unexpected lex errors for `{src}`: {:?}",
        res.errors
    );
    res.tokens.into_iter().map(|t| t.kind).collect()
}

fn parse_ok(src: &str) -> crate::ast::SourceFile {
    let res = parse(src);
    assert!(
        res.errors.is_empty(),
        "unexpected parse errors for:\n{src}\n{}",
        render_errors("test.nk", src, &res.errors)
    );
    res.file
}

fn parse_single_error_rendered(src: &str) -> String {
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

fn parse_single_expr(expr_src: &str) -> Expr {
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

fn parse_stmts(body_src: &str) -> Vec<Stmt> {
    let src = format!("fn f() {{\n{body_src}\n}}\n");
    let file = parse_ok(&src);
    let Item::Fn(f) = &file.items[0] else {
        panic!("expected fn item");
    };
    f.body.stmts.clone()
}

// ===========================================================================
// Target M1 program test
// ===========================================================================

#[test]
fn parses_m1_target_main_program() {
    let src = "\
fn main(env: Env) {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    env.out.print(\"sum is {total}\")
}
";
    let file = parse_ok(src);
    assert_eq!(file.items.len(), 1);

    let Item::Fn(main_fn) = &file.items[0] else {
        panic!("expected Fn item");
    };
    assert_eq!(main_fn.vis, Visibility::Private);
    assert_eq!(main_fn.name.name, "main");
    assert!(main_fn.receiver.is_none());
    assert!(main_fn.return_type.is_none());

    assert_eq!(main_fn.params.len(), 1);
    assert!(!main_fn.params[0].mutable);
    assert_eq!(main_fn.params[0].name.name, "env");
    assert!(matches!(
        &main_fn.params[0].ty.kind,
        TypeKind::Named(id) if id.name == "Env"
    ));

    assert_eq!(main_fn.body.stmts.len(), 3);

    match &main_fn.body.stmts[0].kind {
        StmtKind::LocalDecl {
            mutable,
            name,
            value,
        } => {
            assert!(*mutable);
            assert_eq!(name.name, "total");
            assert!(matches!(value.kind, ExprKind::IntLit(0)));
        }
        other => panic!("expected LocalDecl, got {other:?}"),
    }

    match &main_fn.body.stmts[1].kind {
        StmtKind::For(for_stmt) => {
            match &for_stmt.kind {
                ForKind::ForIn {
                    mutable,
                    binding,
                    iter,
                } => {
                    assert!(!*mutable);
                    assert_eq!(binding.name, "i");
                    match &iter.kind {
                        ExprKind::Range {
                            start: Some(start),
                            end: Some(end),
                            inclusive: false,
                        } => {
                            assert!(matches!(start.kind, ExprKind::IntLit(0)));
                            assert!(matches!(end.kind, ExprKind::IntLit(10)));
                        }
                        other => panic!("expected 0..10 range, got {other:?}"),
                    }
                }
                other => panic!("expected ForIn, got {other:?}"),
            }
            assert_eq!(for_stmt.body.stmts.len(), 1);
            match &for_stmt.body.stmts[0].kind {
                StmtKind::Assign { target, op, value } => {
                    assert!(matches!(&target.kind, ExprKind::Ident(id) if id.name == "total"));
                    assert_eq!(*op, AssignOp::AddAssign);
                    assert!(matches!(&value.kind, ExprKind::Ident(id) if id.name == "i"));
                }
                other => panic!("expected Assign, got {other:?}"),
            }
        }
        other => panic!("expected For stmt, got {other:?}"),
    }

    match &main_fn.body.stmts[2].kind {
        StmtKind::Expr(expr) => match &expr.kind {
            ExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                match &receiver.kind {
                    ExprKind::Field { object, field } => {
                        assert!(matches!(&object.kind, ExprKind::Ident(id) if id.name == "env"));
                        assert_eq!(field.name, "out");
                    }
                    other => panic!("expected env.out field, got {other:?}"),
                }
                assert_eq!(method.name, "print");
                assert_eq!(args.len(), 1);
                assert!(!args[0].mutable);
                match &args[0].value.kind {
                    ExprKind::StringInterp(parts) => {
                        assert_eq!(parts.len(), 2);
                        assert_eq!(parts[0], StringPart::Literal("sum is ".to_string()));
                        match &parts[1] {
                            StringPart::Expr(e) => {
                                assert!(
                                    matches!(&e.kind, ExprKind::Ident(id) if id.name == "total")
                                );
                            }
                            other => panic!("expected Expr part, got {other:?}"),
                        }
                    }
                    other => panic!("expected StringInterp, got {other:?}"),
                }
            }
            other => panic!("expected MethodCall, got {other:?}"),
        },
        other => panic!("expected Expr stmt, got {other:?}"),
    }
}

// ===========================================================================
// Lexer tests: every token kind
// ===========================================================================

#[test]
fn lexes_all_keywords_including_reserved() {
    let src = "fn struct impl const pub mut if then else for in return break continue true false self switch case default or own use with defer unsafe enum type";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Fn,
            TokenKind::Struct,
            TokenKind::Impl,
            TokenKind::Const,
            TokenKind::Pub,
            TokenKind::Mut,
            TokenKind::If,
            TokenKind::Then,
            TokenKind::Else,
            TokenKind::For,
            TokenKind::In,
            TokenKind::Return,
            TokenKind::Break,
            TokenKind::Continue,
            TokenKind::True,
            TokenKind::False,
            TokenKind::SelfKw,
            TokenKind::Switch,
            TokenKind::Case,
            TokenKind::Default,
            TokenKind::Or,
            TokenKind::Own,
            TokenKind::Use,
            TokenKind::With,
            TokenKind::Defer,
            TokenKind::Unsafe,
            TokenKind::Enum,
            TokenKind::Type,
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_identifiers_case_sensitive() {
    let src = "foo Foo FOO _bar int i8 u64 w32 bool string Env a1_2";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Ident("foo".into()),
            TokenKind::Ident("Foo".into()),
            TokenKind::Ident("FOO".into()),
            TokenKind::Ident("_bar".into()),
            TokenKind::Ident("int".into()),
            TokenKind::Ident("i8".into()),
            TokenKind::Ident("u64".into()),
            TokenKind::Ident("w32".into()),
            TokenKind::Ident("bool".into()),
            TokenKind::Ident("string".into()),
            TokenKind::Ident("Env".into()),
            TokenKind::Ident("a1_2".into()),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_integer_literals() {
    let src = "0 42 1_000_000 0xFF 0X1a_2B 0b1010_0101 0B11 0o755 0O10 18446744073709551615";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::IntLit(0),
            TokenKind::IntLit(42),
            TokenKind::IntLit(1_000_000),
            TokenKind::IntLit(0xFF),
            TokenKind::IntLit(0x1a2b),
            TokenKind::IntLit(0b1010_0101),
            TokenKind::IntLit(0b11),
            TokenKind::IntLit(0o755),
            TokenKind::IntLit(0o10),
            TokenKind::IntLit(u128::from(u64::MAX)),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_strings_and_escapes() {
    let src = r#""hello" "" "a\nb\rc\td\\e\"f\0g" "\{literal\}""#;
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::StringLit("hello".into()),
            TokenKind::StringLit(String::new()),
            TokenKind::StringLit("a\nb\rc\td\\e\"f\0g".into()),
            TokenKind::StringLit("{literal}".into()),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_interpolated_string_tokens() {
    let src = r#""sum is {total}" "{a} + {b} = {a + b}""#;
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::InterpStart("sum is ".into()),
            TokenKind::Ident("total".into()),
            TokenKind::InterpEnd(String::new()),
            TokenKind::InterpStart(String::new()),
            TokenKind::Ident("a".into()),
            TokenKind::InterpMid(" + ".into()),
            TokenKind::Ident("b".into()),
            TokenKind::InterpMid(" = ".into()),
            TokenKind::Ident("a".into()),
            TokenKind::Plus,
            TokenKind::Ident("b".into()),
            TokenKind::InterpEnd(String::new()),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_all_operators_and_delimiters() {
    let src = "+ - * / % ++ & | ^ ~ << >> && || ! == != < <= > >= := = += -= *= /= %= &= |= ^= <<= >>= .. ..= -> . , : ? ( ) [ ] { }";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Plus,
            TokenKind::Minus,
            TokenKind::Star,
            TokenKind::Slash,
            TokenKind::Percent,
            TokenKind::PlusPlus,
            TokenKind::Amp,
            TokenKind::Pipe,
            TokenKind::Caret,
            TokenKind::Tilde,
            TokenKind::Shl,
            TokenKind::Shr,
            TokenKind::AmpAmp,
            TokenKind::PipePipe,
            TokenKind::Bang,
            TokenKind::EqEq,
            TokenKind::BangEq,
            TokenKind::Lt,
            TokenKind::LtEq,
            TokenKind::Gt,
            TokenKind::GtEq,
            TokenKind::ColonEq,
            TokenKind::Eq,
            TokenKind::PlusEq,
            TokenKind::MinusEq,
            TokenKind::StarEq,
            TokenKind::SlashEq,
            TokenKind::PercentEq,
            TokenKind::AmpEq,
            TokenKind::PipeEq,
            TokenKind::CaretEq,
            TokenKind::ShlEq,
            TokenKind::ShrEq,
            TokenKind::DotDot,
            TokenKind::DotDotEq,
            TokenKind::Arrow,
            TokenKind::Dot,
            TokenKind::Comma,
            TokenKind::Colon,
            TokenKind::Question,
            TokenKind::LParen,
            TokenKind::RParen,
            TokenKind::LBracket,
            TokenKind::RBracket,
            TokenKind::LBrace,
            TokenKind::RBrace,
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_comments_and_go_newline_rule() {
    let src = "\
// leading comment
a +
b /* inline */
return // ends statement
/* nested /* block */
   with newline */
x
";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Ident("a".into()),
            TokenKind::Plus,
            TokenKind::Ident("b".into()),
            TokenKind::Newline,
            TokenKind::Return,
            TokenKind::Newline,
            TokenKind::Ident("x".into()),
            TokenKind::Newline,
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_block_comment_newline_as_statement_terminator() {
    let src = "a /*\n*/ b";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Ident("a".into()),
            TokenKind::Newline,
            TokenKind::Ident("b".into()),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lex_reports_invalid_literals_and_escapes() {
    assert!(!lex("0x").errors.is_empty());
    assert!(!lex("0b102").errors.is_empty());
    assert!(!lex("0o89").errors.is_empty());
    assert!(!lex("123abc").errors.is_empty());
    assert!(!lex("9999999999999999999999999999999999999999").errors.is_empty());
    assert!(!lex(r#""unterminated"#).errors.is_empty());
    assert!(!lex("\"line\nbreak\"").errors.is_empty());
    assert!(!lex(r#""bad \q escape""#).errors.is_empty());
    assert!(!lex(r#""unescaped }""#).errors.is_empty());
    assert!(!lex("/* unterminated").errors.is_empty());
    assert!(!lex("@").errors.is_empty());
    // Leading zeros rejected, plain `0` accepted.
    assert!(lex("0").errors.is_empty());
    assert_eq!(lex("0755").errors.len(), 1);
    assert_eq!(lex("089").errors.len(), 1);
    assert_eq!(lex("00").errors.len(), 1);
}

// ===========================================================================
// Parser tests: items (struct, impl, fn, const, pub)
// ===========================================================================

#[test]
fn parses_struct_decl_variants() {
    let src = "\
pub struct Point {
    pub x: int
    y: int
}

struct Inline { a: u8, b: [4]w32, c: []u8 }

struct Nested {
    grid: [4][4]int
    buf: [MAX_BITS + 1]u16,
}
";
    let file = parse_ok(src);
    assert_eq!(file.items.len(), 3);

    let Item::Struct(p) = &file.items[0] else {
        panic!("expected struct");
    };
    assert_eq!(p.vis, Visibility::Pub);
    assert_eq!(p.name.name, "Point");
    assert_eq!(p.fields.len(), 2);
    assert_eq!(p.fields[0].vis, Visibility::Pub);
    assert_eq!(p.fields[0].name.name, "x");
    assert_eq!(p.fields[1].vis, Visibility::Private);
    assert_eq!(p.fields[1].name.name, "y");

    let Item::Struct(inline) = &file.items[1] else {
        panic!("expected struct");
    };
    assert_eq!(inline.fields.len(), 3);
    assert!(matches!(&inline.fields[0].ty.kind, TypeKind::Named(id) if id.name == "u8"));
    assert!(matches!(
        &inline.fields[1].ty.kind,
        TypeKind::Array { len, elem }
            if matches!(len.kind, ExprKind::IntLit(4))
            && matches!(&elem.kind, TypeKind::Named(id) if id.name == "w32")
    ));
    assert!(matches!(
        &inline.fields[2].ty.kind,
        TypeKind::View { elem } if matches!(&elem.kind, TypeKind::Named(id) if id.name == "u8")
    ));

    let Item::Struct(nested) = &file.items[2] else {
        panic!("expected struct");
    };
    assert_eq!(nested.fields.len(), 2);
    assert!(matches!(
        &nested.fields[0].ty.kind,
        TypeKind::Array { elem, .. } if matches!(elem.kind, TypeKind::Array { .. })
    ));
    assert!(matches!(
        &nested.fields[1].ty.kind,
        TypeKind::Array { len, .. } if matches!(len.kind, ExprKind::Binary { op: BinaryOp::Add, .. })
    ));
}

#[test]
fn parses_impl_block_and_receivers() {
    let src = "\
impl Counter {
    pub fn value(self) -> int {
        return self.n
    }

    fn add(mut self, delta: int) {
        self.n += delta
    }

    fn zero() -> Counter {
        return Counter{}
    }
}
";
    let file = parse_ok(src);
    assert_eq!(file.items.len(), 1);
    let Item::Impl(imp) = &file.items[0] else {
        panic!("expected impl");
    };
    assert_eq!(imp.target.name, "Counter");
    assert_eq!(imp.methods.len(), 3);

    assert_eq!(imp.methods[0].vis, Visibility::Pub);
    assert_eq!(imp.methods[0].name.name, "value");
    assert!(!imp.methods[0].receiver.expect("receiver").mutable);
    assert!(imp.methods[0].params.is_empty());
    assert!(imp.methods[0].return_type.is_some());

    assert_eq!(imp.methods[1].vis, Visibility::Private);
    assert_eq!(imp.methods[1].name.name, "add");
    assert!(imp.methods[1].receiver.expect("receiver").mutable);
    assert_eq!(imp.methods[1].params.len(), 1);
    assert_eq!(imp.methods[1].params[0].name.name, "delta");

    assert!(imp.methods[2].receiver.is_none());
    assert_eq!(imp.methods[2].name.name, "zero");
}

#[test]
fn parses_const_and_pub_fn_declarations() {
    let src = "\
pub const MAX_BITS = 15
const TABLE: [3]u8 = [1, 2, 3]

pub fn swap(mut a: int, mut b: int) -> bool {
    return true
}
";
    let file = parse_ok(src);
    assert_eq!(file.items.len(), 3);

    let Item::Const(c1) = &file.items[0] else {
        panic!("expected const");
    };
    assert_eq!(c1.vis, Visibility::Pub);
    assert_eq!(c1.name.name, "MAX_BITS");
    assert!(c1.ty.is_none());
    assert!(matches!(c1.value.kind, ExprKind::IntLit(15)));

    let Item::Const(c2) = &file.items[1] else {
        panic!("expected const");
    };
    assert_eq!(c2.vis, Visibility::Private);
    assert_eq!(c2.name.name, "TABLE");
    assert!(matches!(
        c2.ty.as_ref().map(|t| &t.kind),
        Some(TypeKind::Array { .. })
    ));
    assert!(matches!(c2.value.kind, ExprKind::ArrayLit(ref v) if v.len() == 3));

    let Item::Fn(f) = &file.items[2] else {
        panic!("expected fn");
    };
    assert_eq!(f.vis, Visibility::Pub);
    assert_eq!(f.params.len(), 2);
    assert!(f.params[0].mutable);
    assert!(f.params[1].mutable);
}

// ===========================================================================
// Parser tests: statements, loops, nesting limits, iterative else-if
// ===========================================================================

#[test]
fn parses_locals_and_all_assignment_ops() {
    let stmts = parse_stmts(
        "\
    x := 1
    mut y := 2
    y = 3
    y += 1
    y -= 1
    y *= 2
    y /= 2
    y %= 2
    y &= 3
    y |= 4
    y ^= 5
    y <<= 1
    y >>= 1
    a.b[0].c += 1
",
    );
    assert_eq!(stmts.len(), 14);
    assert!(matches!(
        &stmts[0].kind,
        StmtKind::LocalDecl { mutable: false, name, .. } if name.name == "x"
    ));
    assert!(matches!(
        &stmts[1].kind,
        StmtKind::LocalDecl { mutable: true, name, .. } if name.name == "y"
    ));

    let expected_ops = [
        AssignOp::Assign,
        AssignOp::AddAssign,
        AssignOp::SubAssign,
        AssignOp::MulAssign,
        AssignOp::DivAssign,
        AssignOp::RemAssign,
        AssignOp::BitAndAssign,
        AssignOp::BitOrAssign,
        AssignOp::BitXorAssign,
        AssignOp::ShlAssign,
        AssignOp::ShrAssign,
        AssignOp::AddAssign,
    ];
    for (idx, expected) in expected_ops.iter().enumerate() {
        match &stmts[idx + 2].kind {
            StmtKind::Assign { op, .. } => assert_eq!(op, expected),
            other => panic!("stmt {} expected Assign, got {other:?}", idx + 2),
        }
    }
}

#[test]
fn parses_if_else_if_else_and_no_struct_lit_ambiguity() {
    let stmts = parse_stmts(
        "\
    if flag {
        a()
    } else if count > 0 {
        b()
    } else {
        c()
    }
    if ok { return }
    if empty {}
",
    );
    assert_eq!(stmts.len(), 3);
    let StmtKind::If(if1) = &stmts[0].kind else {
        panic!("expected if");
    };
    assert_eq!(if1.branches.len(), 2);
    assert!(matches!(&if1.branches[0].cond.kind, ExprKind::Ident(id) if id.name == "flag"));
    assert!(matches!(
        &if1.branches[1].cond.kind,
        ExprKind::Binary {
            op: BinaryOp::Gt,
            ..
        }
    ));
    assert!(if1.else_block.is_some());

    let StmtKind::If(if2) = &stmts[1].kind else {
        panic!("expected second if");
    };
    assert_eq!(if2.branches.len(), 1);
    assert!(if2.else_block.is_none());
    assert!(matches!(
        if2.branches[0].body.stmts[0].kind,
        StmtKind::Return(None)
    ));
}

#[test]
fn parses_3000_else_if_branches_iteratively_without_stack_overflow() {
    let mut src = String::from("fn f(x: int) -> int {\n    if x == 0 {\n        return 0\n    }");
    for i in 1..3000 {
        src.push_str(&format!(" else if x == {i} {{\n        return {i}\n    }}"));
    }
    src.push_str(" else {\n        return -1\n    }\n}\n");

    let file = parse_ok(&src);
    let Item::Fn(f) = &file.items[0] else {
        panic!("expected fn");
    };
    let StmtKind::If(if_stmt) = &f.body.stmts[0].kind else {
        panic!("expected if");
    };
    assert_eq!(if_stmt.branches.len(), 3000);
    assert!(if_stmt.else_block.is_some());
}

#[test]
fn nesting_limit_allows_256_and_rejects_deeper_in_debug_build() {
    // 256 nested parentheses succeed in a debug build without stack overflow.
    let ok_parens = format!(
        "const X = {}1{}\n",
        "(".repeat(256),
        ")".repeat(256)
    );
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
    let parens_257 = format!(
        "const X = {}1{}\n",
        "(".repeat(257),
        ")".repeat(257)
    );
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
fn parses_three_for_loop_forms_and_jumps() {
    let stmts = parse_stmts(
        "\
    for {
        break
    }
    for n > 0 {
        n -= 1
        continue
    }
    for i in 0..=10 {
        sum += i
    }
    for mut p in players {
        p.hp += 1
    }
",
    );
    assert_eq!(stmts.len(), 4);

    let StmtKind::For(f0) = &stmts[0].kind else {
        panic!("expected for");
    };
    assert!(matches!(f0.kind, ForKind::Infinite));
    assert!(matches!(f0.body.stmts[0].kind, StmtKind::Break));

    let StmtKind::For(f1) = &stmts[1].kind else {
        panic!("expected for");
    };
    assert!(matches!(f1.kind, ForKind::While(_)));
    assert!(matches!(f1.body.stmts[1].kind, StmtKind::Continue));

    let StmtKind::For(f2) = &stmts[2].kind else {
        panic!("expected for");
    };
    assert!(matches!(
        &f2.kind,
        ForKind::ForIn {
            mutable: false,
            binding,
            iter,
        } if binding.name == "i"
            && matches!(iter.kind, ExprKind::Range { inclusive: true, .. })
    ));

    let StmtKind::For(f3) = &stmts[3].kind else {
        panic!("expected for");
    };
    assert!(matches!(
        &f3.kind,
        ForKind::ForIn {
            mutable: true,
            binding,
            iter,
        } if binding.name == "p"
            && matches!(&iter.kind, ExprKind::Ident(id) if id.name == "players")
    ));
}

#[test]
fn return_respects_go_newline_rule() {
    let stmts = parse_stmts(
        "\
    return
    x()
    return 42
",
    );
    assert_eq!(stmts.len(), 3);
    assert!(matches!(stmts[0].kind, StmtKind::Return(None)));
    assert!(matches!(stmts[1].kind, StmtKind::Expr(_)));
    assert!(matches!(
        stmts[2].kind,
        StmtKind::Return(Some(Expr {
            kind: ExprKind::IntLit(42),
            ..
        }))
    ));
}

// ===========================================================================
// Parser tests: C precedence + mandatory parens for mixed bit operators
// ===========================================================================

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
            rendered.contains("fix:"),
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
                StringPart::Expr(Expr {
                    kind: ExprKind::Binary {
                        op: BinaryOp::Add,
                        ..
                    },
                    ..
                })
            ));
            assert_eq!(parts[2], StringPart::Literal(", ok=".into()));
            assert!(matches!(
                &parts[3],
                StringPart::Expr(Expr { kind: ExprKind::Ident(id), .. }) if id.name == "flag"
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
                StringPart::Expr(Expr {
                    kind: ExprKind::Field { object, field },
                    ..
                }) if matches!(object.kind, ExprKind::StructLit { .. }) && field.name == "x"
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
                StringPart::Expr(Expr {
                    kind: ExprKind::StringInterp(_),
                    ..
                })
            ));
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

// ===========================================================================
// Snapshot tests of full codespan-reporting rendered error messages
// ===========================================================================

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

#[test]
fn parses_m2_enums_generics_match_try_and_or() {
    let src = "\
pub enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

fn check(opt: Option[int], res: Result[void, string]) -> Result[int, string] {
    res?
    a := opt or 42
    b := opt or { return Err(\"missing\") }
    c := parse() or e {
        return Err(e)
    }
    p := opt or Point{x: 1}
    q := opt or Point{}
    v := switch opt {
    case Some(h): h
    case None: a + b + c
    }
    switch Shape.Circle(v) {
    case Shape.Point:
        return Ok(0)
    case Shape.Circle(r):
        return Ok(r)
    default:
        return Ok(1)
    }
}
";
    let file = parse_ok(src);
    assert_eq!(file.items.len(), 2);
    let Item::Enum(en) = &file.items[0] else {
        panic!("expected enum");
    };
    assert_eq!(en.vis, Visibility::Pub);
    assert_eq!(en.name.name, "Shape");
    assert_eq!(en.variants.len(), 3);
    assert!(en.variants[0].fields.is_empty());
    assert_eq!(en.variants[1].fields.len(), 1);
    assert_eq!(en.variants[2].fields.len(), 2);

    let Item::Fn(f) = &file.items[1] else {
        panic!("expected fn");
    };
    assert_eq!(f.body.stmts.len(), 8);
    assert!(matches!(
        &f.body.stmts[0].kind,
        StmtKind::Expr(Expr { kind: ExprKind::Try(_), .. })
    ));
    assert!(matches!(
        &f.body.stmts[1].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), crate::ast::OrFallback::Default(_))
    ));
    assert!(matches!(
        &f.body.stmts[2].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), crate::ast::OrFallback::Block { binding: None, .. })
    ));
    assert!(matches!(
        &f.body.stmts[3].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), crate::ast::OrFallback::Block { binding: Some(_), .. })
    ));
    // `or Point{x: 1}` and `or Point{}` must parse as Default(StructLit), not Block!
    assert!(matches!(
        &f.body.stmts[4].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), crate::ast::OrFallback::Default(d) if matches!(d.kind, ExprKind::StructLit { .. }))
    ));
    assert!(matches!(
        &f.body.stmts[5].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), crate::ast::OrFallback::Default(d) if matches!(d.kind, ExprKind::StructLit { .. }))
    ));
    assert!(matches!(
        &f.body.stmts[6].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Switch(_), .. },
            ..
        }
    ));
    assert!(matches!(&f.body.stmts[7].kind, StmtKind::Switch(_)));
}

#[test]
fn parses_nested_switch_patterns_and_if_then() {
    let src = "\
fn f(x: Option[Shape], r: Result[int, ErrKind], a: bool, b: bool) -> int {
    k := if a then 1 else if b then 2 else 3
    switch r {
    case Ok(v):
        return v + k
    case Err(ErrKind.Bad(c)):
        return c
    case Err(ErrKind.Empty):
        return 0
    }
    switch x {
    case Some(Shape.Rect(w, h)):
        return w * h
    case Some(Shape.Circle(_)), Some(Shape.Point):
        return 1
    case Some(_):
        return 0
    case None:
        return -1
    }
}
";
    let file = parse_ok(src);
    assert_eq!(file.items.len(), 1);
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
    assert!(rendered_err.contains("= fix: if pos + n >= buf.len { return Err(ParseError.Short) }"));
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
fn lexes_character_literals_and_rejects_non_ascii_utf8() {
    let src = "fn f() {\n    a := 'a'\n    nl := '\\n'\n    t := '\\t'\n    cr := '\\r'\n    z := '\\0'\n    bs := '\\\\'\n    sq := '\\''\n    hx := '\\x7F'\n}\n";
    let lexed = lex(src);
    assert!(lexed.errors.is_empty(), "errors: {:?}", lexed.errors);
    let chars: Vec<u8> = lexed
        .tokens
        .iter()
        .filter_map(|t| match t.kind {
            TokenKind::CharLit(b) => Some(b),
            _ => None,
        })
        .collect();
    assert_eq!(chars, vec![b'a', b'\n', b'\t', b'\r', 0, b'\\', b'\'', 0x7F]);

    let non_ascii = parse_single_error_rendered("fn f(c: u8) {\n    if c == 'é' {\n        return\n    }\n}\n");
    assert!(non_ascii.contains("error: `'é'` is not one byte"), "{non_ascii}");
    assert!(
        non_ascii.contains("in UTF-8, é is two bytes (0xC3 0xA9)"),
        "{non_ascii}"
    );
    assert!(
        non_ascii.contains("fix: compare text instead:  if s.starts_with(\"é\") {"),
        "{non_ascii}"
    );

    let empty = parse_single_error_rendered("fn f() {\n    x := ''\n}\n");
    assert!(empty.contains("empty character literal"), "{empty}");

    let multi = parse_single_error_rendered("fn f() {\n    x := 'ab'\n}\n");
    assert!(multi.contains("`'ab'` is not one byte"), "{multi}");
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
    let sf = res.errors[0].safe_fix.as_ref().expect("safe fix");
    assert_eq!(sf.replacement, ",");
    assert_eq!(sf.description, "added \",\"");
}

#[test]
fn parses_defer_and_stm14_switch_patterns() {
    let src = "\
fn f(c: u8, s: string) {
    defer cleanup()
    defer {
        cleanup()
    }
    switch c {
    case '0'..='9', '-':
        return
    case 0..10:
        return
    default:
        return
    }
    switch s {
    case \"help\", \"h\":
        return
    default:
        return
    }
}
";
    let res = parse(src);
    assert!(res.errors.is_empty(), "errors: {:?}", res.errors);
}

#[test]
fn parses_m3_memory_model_syntax() {
    let src = "\
mut COUNTER: Atomic[int] = Atomic.new(0)
pub mut CACHE: Lock[int] = Lock.new(0)

struct Reader {
    buf: []u8
    pos: int
}

struct Node {
    val: int
    next: Option[ref Node]
    back: Option[weak Node]
}

impl Node {
    fn consume(own self) -> int {
        return self.val
    }
}

fn apply(f: fn(int) -> bool, g: fn(mut []u8) -> void, own xs: [..]int) -> bool {
    _ := g
    return f(xs.len)
}

fn main() {
    mut xs := [..]int{}
    xs.push(1)
    n := ref Node{val: 1, next: None, back: None}
    w := weak n
    same := ref.same(n, n)
    _ := same
    _ := w
    buf := [1, 2, 3]
    with r := Reader{buf: buf, pos: 0} {
        _ := r
    }
    with mut s := xs {
        _ := s
    }
    assert(xs.len >= 0)
    defer assert(xs.len >= 0)
    test assert(xs.len == 1)
    p := x => x > 0
    q := (a, b) => a + b
    h := own (k: int) -> bool => k > 0
    blk := () => {
        return 1
    }
    _ := p
    _ := q
    _ := h
    _ := blk
    _ := apply(x => x > 0, (mut b) => { _ := b }, own xs)
}
";
    let res = parse(src);
    assert!(res.errors.is_empty(), "errors: {:?}", res.errors);
}
