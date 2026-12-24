//! Parser unit tests for declarations, statements, control flow, enums, generics, `switch`, and `defer`.

use crate::ast::{
    AssignOp, BinaryOp, Expr, ExprKind, ForKind, Item, OrFallback, Stmt, StmtKind, StringPart,
    TypeKind, Visibility,
};
use crate::parse;

use super::{parse_ok, parse_stmts};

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

    assert_m1_for_loop(&main_fn.body.stmts[1]);
    assert_m1_print_call(&main_fn.body.stmts[2]);
}

fn assert_m1_for_loop(stmt: &Stmt) {
    let StmtKind::For(for_stmt) = &stmt.kind else {
        panic!("expected For stmt, got {:?}", stmt.kind);
    };
    match &for_stmt.kind {
        ForKind::ForIn {
            mutable,
            binding,
            value_binding: None,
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
        StmtKind::Assign {
            target, op, value, ..
        } => {
            assert!(matches!(&target.kind, ExprKind::Ident(id) if id.name == "total"));
            assert_eq!(*op, AssignOp::AddAssign);
            assert!(matches!(&value.kind, ExprKind::Ident(id) if id.name == "i"));
        }
        other => panic!("expected Assign, got {other:?}"),
    }
}

fn assert_m1_print_call(stmt: &Stmt) {
    let StmtKind::Expr(expr) = &stmt.kind else {
        panic!("expected Expr stmt, got {:?}", stmt.kind);
    };
    let ExprKind::MethodCall {
        receiver,
        method,
        args,
        ..
    } = &expr.kind
    else {
        panic!("expected MethodCall, got {:?}", expr.kind);
    };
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
                StringPart::Expr { expr: e, spec } => {
                    assert!(spec.is_none());
                    assert!(matches!(&e.kind, ExprKind::Ident(id) if id.name == "total"));
                }
                other => panic!("expected Expr part, got {other:?}"),
            }
        }
        other => panic!("expected StringInterp, got {other:?}"),
    }
}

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
fn parses_methods_in_a_struct_and_receivers() {
    let src = "\
struct Counter {
    n: int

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
    let Item::Struct(decl) = &file.items[0] else {
        panic!("expected struct");
    };
    assert_eq!(decl.name.name, "Counter");
    assert_eq!(decl.methods.len(), 3);

    assert_eq!(decl.methods[0].vis, Visibility::Pub);
    assert_eq!(decl.methods[0].name.name, "value");
    assert!(!decl.methods[0].receiver.expect("receiver").mutable);
    assert!(decl.methods[0].params.is_empty());
    assert!(decl.methods[0].return_type.is_some());

    assert_eq!(decl.methods[1].vis, Visibility::Private);
    assert_eq!(decl.methods[1].name.name, "add");
    assert!(decl.methods[1].receiver.expect("receiver").mutable);
    assert_eq!(decl.methods[1].params.len(), 1);
    assert_eq!(decl.methods[1].params[0].name.name, "delta");

    assert!(decl.methods[2].receiver.is_none());
    assert_eq!(decl.methods[2].name.name, "zero");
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
            value_binding: None,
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
            value_binding: None,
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
        StmtKind::Expr(Expr {
            kind: ExprKind::Try(_),
            ..
        })
    ));
    assert!(matches!(
        &f.body.stmts[1].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), OrFallback::Default(_))
    ));
    assert!(matches!(
        &f.body.stmts[2].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), OrFallback::Block { binding: None, .. })
    ));
    assert!(matches!(
        &f.body.stmts[3].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), OrFallback::Block { binding: Some(_), .. })
    ));
    // `or Point{x: 1}` and `or Point{}` must parse as Default(StructLit), not Block!
    assert!(matches!(
        &f.body.stmts[4].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), OrFallback::Default(d) if matches!(d.kind, ExprKind::StructLit { .. }))
    ));
    assert!(matches!(
        &f.body.stmts[5].kind,
        StmtKind::LocalDecl {
            value: Expr { kind: ExprKind::Or { fallback, .. }, .. },
            ..
        } if matches!(fallback.as_ref(), OrFallback::Default(d) if matches!(d.kind, ExprKind::StructLit { .. }))
    ));
    assert!(matches!(
        &f.body.stmts[6].kind,
        StmtKind::LocalDecl {
            value: Expr {
                kind: ExprKind::Switch(_),
                ..
            },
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

#[test]
fn parses_unsafe_concept_methods() {
    let file =
        parse_ok("concept Peek {\n    unsafe fn peek(self) -> int\n    fn size(self) -> int\n}\n");
    let Item::Concept(concept) = &file.items[0] else {
        panic!("expected Concept item");
    };
    assert!(concept.methods[0].is_unsafe);
    assert!(!concept.methods[1].is_unsafe);
}
