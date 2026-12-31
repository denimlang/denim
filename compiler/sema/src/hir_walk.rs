//! Shared pre-order walkers for typed HIR (`HirBlock`/`HirExpr`) and parsed AST (`Block`/`Expr`).
//!
//! Used by `authority.rs`, `oom_error.rs`, `error_sets.rs`, and `packages.rs` so expression
//! traversal lives in one place.

use std::collections::HashSet;

use denim_syntax::ast::{
    Block, ClosureBody, Expr, ExprKind, ForKind, OrFallback, Pattern, PatternKind, Stmt, StmtKind,
    StringPart, SwitchCaseBody, SwitchCaseHeader, TypeExpr, TypeKind,
};

use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirForKind, HirOrFallback, HirStmt, HirStmtKind, HirStringPart,
    HirSwitch,
};

/// A node visited by [`walk_block_nodes`] and [`walk_expr_nodes`].
pub enum HirNode<'a> {
    Stmt(&'a HirStmt),
    Expr(&'a HirExpr),
}

/// Visits every `HirExpr` nested inside `block` in pre-order.
pub fn walk_block_exprs(block: &HirBlock, visit: &mut impl FnMut(&HirExpr)) {
    walk_block_nodes(block, &mut |node| {
        if let HirNode::Expr(e) = node {
            visit(e);
        }
    });
}

/// Visits `expr` and every nested `HirExpr` inside it in pre-order.
pub fn walk_expr(expr: &HirExpr, visit: &mut impl FnMut(&HirExpr)) {
    walk_expr_nodes(expr, &mut |node| {
        if let HirNode::Expr(e) = node {
            visit(e);
        }
    });
}

/// Visits every `HirStmt` and `HirExpr` nested inside `block` in pre-order.
pub fn walk_block_nodes(block: &HirBlock, visit: &mut impl FnMut(HirNode<'_>)) {
    for stmt in &block.stmts {
        walk_stmt_nodes(stmt, visit);
    }
}

/// Visits what `block` runs itself: as `walk_block_nodes`, but not the bodies of closures, whose
/// locals are numbered apart. The closures themselves are visited.
pub fn walk_own_nodes(block: &HirBlock, visit: &mut impl FnMut(HirNode<'_>)) {
    let mut skip = 0usize;
    walk_block_nodes(block, &mut |node| {
        if skip > 0 {
            skip -= 1;
            return;
        }
        if let HirNode::Expr(expr) = node
            && let HirExprKind::Closure(c) = &expr.kind
        {
            walk_block_nodes(&c.body, &mut |_| skip += 1);
        }
        visit(node);
    });
}

/// Visits `expr` and every nested `HirStmt` and `HirExpr` inside it in pre-order.
pub fn walk_expr_nodes(expr: &HirExpr, visit: &mut impl FnMut(HirNode<'_>)) {
    visit(HirNode::Expr(expr));
    match &expr.kind {
        HirExprKind::Closure(c) => walk_block_nodes(&c.body, visit),
        HirExprKind::Unsafe { body, value } => {
            walk_block_nodes(body, visit);
            if let Some(v) = value {
                walk_expr_nodes(v, visit);
            }
        }
        HirExprKind::If(ife) => walk_if_expr(ife, visit),
        HirExprKind::Switch(sw) => walk_switch_exprs(sw, visit),
        HirExprKind::Or { expr: e, fallback } | HirExprKind::BindElse { expr: e, fallback } => {
            walk_or_expr(e, fallback, visit);
        }
        _ => for_each_operand(expr, &mut |e| walk_expr_nodes(e, visit)),
    }
}

/// Visits the direct sub-expressions of `expr` in evaluation order. An expression that holds
/// blocks or picks a branch has none here: its walker decides how to follow it.
pub fn for_each_operand(expr: &HirExpr, visit: &mut dyn FnMut(&HirExpr)) {
    match &expr.kind {
        HirExprKind::StdIntrinsic { args, .. }
        | HirExprKind::Call { args, .. }
        | HirExprKind::GenericCall { args, .. } => {
            args.iter().for_each(|a| visit(&a.value));
        }
        HirExprKind::MethodCall { receiver, args, .. }
        | HirExprKind::ConceptMethodCall { receiver, args, .. } => {
            visit(receiver);
            args.iter().for_each(|a| visit(&a.value));
        }
        HirExprKind::CallIndirect { callee, args } => {
            visit(callee);
            args.iter().for_each(|a| visit(&a.value));
        }
        HirExprKind::Unary { expr: e, .. }
        | HirExprKind::Widen { expr: e, .. }
        | HirExprKind::Convert { expr: e, .. }
        | HirExprKind::FloatConv { expr: e, .. }
        | HirExprKind::DistinctCast(e)
        | HirExprKind::ArrayToView(e)
        | HirExprKind::ListToView(e)
        | HirExprKind::Ref(e)
        | HirExprKind::RefTryNew(e)
        | HirExprKind::Weak(e)
        | HirExprKind::Own(e)
        | HirExprKind::RefDeref(e)
        | HirExprKind::AddrOf { place: e, .. }
        | HirExprKind::Deref(e)
        | HirExprKind::AtomicNew(e)
        | HirExprKind::LockNew(e)
        | HirExprKind::Field { object: e, .. }
        | HirExprKind::OptionSome(e)
        | HirExprKind::ResultErr(e)
        | HirExprKind::Try { expr: e, .. }
        | HirExprKind::ResultOk(Some(e))
        | HirExprKind::RawRead(e)
        | HirExprKind::PtrCast { expr: e, .. } => visit(e),
        HirExprKind::Binary { lhs, rhs, .. }
        | HirExprKind::RefSame { lhs, rhs }
        | HirExprKind::PtrSame { lhs, rhs }
        | HirExprKind::Index {
            object: lhs,
            index: rhs,
        }
        | HirExprKind::RawWrite {
            ptr: lhs,
            value: rhs,
        }
        | HirExprKind::RawSlice {
            ptr: lhs, len: rhs, ..
        } => {
            visit(lhs);
            visit(rhs);
        }
        HirExprKind::Slice {
            object, start, end, ..
        } => {
            visit(object);
            if let Some(s) = start {
                visit(s);
            }
            if let Some(e) = end {
                visit(e);
            }
        }
        HirExprKind::ArrayLit(es)
        | HirExprKind::ListLit { elems: es, .. }
        | HirExprKind::EnumVariant { args: es, .. } => {
            es.iter().for_each(&mut *visit);
        }
        HirExprKind::StructLit { fields, .. } => {
            fields.iter().for_each(|(_, e)| visit(e));
        }
        HirExprKind::StringInterp(parts)
        | HirExprKind::Print { parts, .. }
        | HirExprKind::Panic { parts } => {
            for p in parts {
                if let HirStringPart::Expr { expr: e, .. }
                | HirStringPart::DebugExpr { expr: e, .. } = p
                {
                    visit(e);
                }
            }
        }
        HirExprKind::Closure(_)
        | HirExprKind::Unsafe { .. }
        | HirExprKind::If(_)
        | HirExprKind::Switch(_)
        | HirExprKind::Or { .. }
        | HirExprKind::BindElse { .. }
        | HirExprKind::IntLit(_)
        | HirExprKind::FloatLit { .. }
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Local(_)
        | HirExprKind::Const(_)
        | HirExprKind::Global(_)
        | HirExprKind::SelfRef
        | HirExprKind::FnRef(_)
        | HirExprKind::ListZero { .. }
        | HirExprKind::ArrayZero { .. }
        | HirExprKind::OptionNone
        | HirExprKind::ResultOk(None)
        | HirExprKind::SizeOf(_)
        | HirExprKind::AlignOf(_)
        | HirExprKind::Error => {}
    }
}

fn walk_if_expr(ife: &crate::hir::HirIfExpr, visit: &mut impl FnMut(HirNode<'_>)) {
    for b in &ife.branches {
        walk_expr_nodes(&b.cond, visit);
        walk_expr_nodes(&b.value, visit);
    }
    walk_expr_nodes(&ife.else_expr, visit);
}

fn walk_or_expr(e: &HirExpr, fallback: &HirOrFallback, visit: &mut impl FnMut(HirNode<'_>)) {
    walk_expr_nodes(e, visit);
    match fallback {
        HirOrFallback::Default(d) => walk_expr_nodes(d, visit),
        HirOrFallback::Block { body, .. } => walk_block_nodes(body, visit),
    }
}

fn walk_stmt_nodes(stmt: &HirStmt, visit: &mut impl FnMut(HirNode<'_>)) {
    visit(HirNode::Stmt(stmt));
    match &stmt.kind {
        HirStmtKind::LocalDecl { value, .. } | HirStmtKind::Expr(value) => {
            walk_expr_nodes(value, visit);
        }
        HirStmtKind::Assign { target, value, .. } => {
            walk_expr_nodes(target, visit);
            walk_expr_nodes(value, visit);
        }
        HirStmtKind::If {
            branches,
            else_block,
        } => {
            for b in branches {
                walk_expr_nodes(&b.cond, visit);
                walk_block_nodes(&b.body, visit);
            }
            if let Some(eb) = else_block {
                walk_block_nodes(eb, visit);
            }
        }
        HirStmtKind::For { kind, body } => {
            match kind {
                HirForKind::Infinite => {}
                HirForKind::While(c) => walk_expr_nodes(c, visit),
                HirForKind::ForRange { start, end, .. } => {
                    walk_expr_nodes(start, visit);
                    walk_expr_nodes(end, visit);
                }
                HirForKind::ForEach { iter, .. } | HirForKind::ForCursor { iter, .. } => {
                    walk_expr_nodes(iter, visit);
                }
                HirForKind::ForOpt { expr, .. } => {
                    walk_expr_nodes(expr, visit);
                }
            }
            walk_block_nodes(body, visit);
        }
        HirStmtKind::Switch(sw) => walk_switch_exprs(sw, visit),
        HirStmtKind::Defer(b) => walk_block_nodes(b, visit),
        HirStmtKind::With { value, body, .. } | HirStmtKind::WithContext { value, body, .. } => {
            walk_expr_nodes(value, visit);
            walk_block_nodes(body, visit);
        }
        HirStmtKind::Assert { cond, .. } => walk_expr_nodes(cond, visit),
        HirStmtKind::Return(opt) => {
            if let Some(e) = opt {
                walk_expr_nodes(e, visit);
            }
        }
        HirStmtKind::DeclareLater { .. } | HirStmtKind::Break | HirStmtKind::Continue => {}
    }
}

fn walk_switch_exprs(sw: &HirSwitch, visit: &mut impl FnMut(HirNode<'_>)) {
    walk_expr_nodes(&sw.scrutinee, visit);
    for c in &sw.cases {
        walk_block_nodes(&c.body, visit);
        if let Some(v) = &c.value {
            walk_expr_nodes(v, visit);
        }
    }
}

enum AstNode<'a> {
    Expr(&'a Expr),
    Pat(&'a Pattern),
    Ty(&'a TypeExpr),
}

/// Visits every identifier referenced inside `expr` (including nested subexpressions).
pub fn walk_ast_expr_idents(expr: &Expr, visit: &mut impl FnMut(&str, denim_syntax::Span)) {
    use denim_syntax::ast::TypeKind;
    walk_ast_expr(expr, &mut |node| match node {
        AstNode::Expr(e) => match &e.kind {
            ExprKind::Ident(id) => visit(&id.name, id.span),
            ExprKind::GenericCall(gc) => visit(&gc.callee.name, gc.callee.span),
            _ => {}
        },
        AstNode::Ty(ty) => match &ty.kind {
            TypeKind::Named(id) => visit(&id.name, id.span),
            TypeKind::Generic(g) => visit(&g.name.name, g.name.span),
            TypeKind::Qualified(q) => {
                visit(&q.pkg.name, q.pkg.span);
                visit(&q.name.name, q.name.span);
            }
            _ => {}
        },
        AstNode::Pat(_) => {}
    });
}

/// Visits every AST `Expr` inside `block` in pre-order.
pub fn walk_ast_block_exprs(block: &Block, visit: &mut impl FnMut(&Expr)) {
    walk_ast_block_nodes(block, &mut |node| {
        if let AstNode::Expr(e) = node {
            visit(e);
        }
    });
}

/// Collects every identifier (or qualified package prefix in types/patterns) referenced in `block`.
pub fn collect_ast_block_idents(block: &Block, out: &mut HashSet<String>) {
    walk_ast_block_nodes(block, &mut |node| match node {
        AstNode::Expr(expr) => match &expr.kind {
            ExprKind::Ident(id) => {
                out.insert(id.name.clone());
            }
            ExprKind::GenericCall(gc) => {
                out.insert(gc.callee.name.clone());
            }
            _ => {}
        },
        AstNode::Pat(pat) => {
            if let PatternKind::Variant { pkg: Some(p), .. } = &pat.kind {
                out.insert(p.name.clone());
            }
        }
        AstNode::Ty(ty) => match &ty.kind {
            TypeKind::Qualified(q) => {
                out.insert(q.pkg.name.clone());
                out.insert(q.name.name.clone());
            }
            TypeKind::Generic(g) => {
                out.insert(g.name.name.clone());
            }
            TypeKind::Named(id) => {
                out.insert(id.name.clone());
            }
            _ => {}
        },
    });
}

/// Collects identifiers referenced in AST type annotations, array lengths, `switch` patterns,
/// and (when `include_test_bodies` is true) `test` block bodies across `files`.
pub fn collect_ast_item_ref_idents(
    files: &[denim_syntax::ast::SourceFile],
    include_test_bodies: bool,
    out: &mut HashSet<String>,
) {
    use denim_syntax::ast::Item;
    let mut visit_tp = |node: AstNode<'_>| record_ast_ref_node(node, false, out);
    for file in files {
        for item in &file.items {
            for m in item.type_methods().map_or(&[][..], |(_, ms)| ms) {
                for p in &m.params {
                    walk_ast_type(&p.ty, &mut visit_tp);
                }
                if let Some(ret) = &m.return_type {
                    walk_ast_type(ret, &mut visit_tp);
                }
                walk_ast_block_nodes(&m.body, &mut visit_tp);
            }
            match item {
                Item::Struct(s) => {
                    for f in &s.fields {
                        walk_ast_type(&f.ty, &mut visit_tp);
                    }
                    for inv in &s.rules {
                        walk_ast_expr(&inv.cond, &mut visit_tp);
                    }
                }
                Item::Enum(e) => {
                    for v in &e.variants {
                        for f in &v.fields {
                            walk_ast_type(&f.ty, &mut visit_tp);
                        }
                    }
                }
                Item::Type(t) => walk_ast_type(&t.ty, &mut visit_tp),
                Item::Concept(c) => {
                    for m in &c.methods {
                        for p in &m.params {
                            walk_ast_type(&p.ty, &mut visit_tp);
                        }
                        if let Some(ret) = &m.return_type {
                            walk_ast_type(ret, &mut visit_tp);
                        }
                    }
                }
                Item::Const(c) => {
                    if let Some(ty) = &c.ty {
                        walk_ast_type(ty, &mut visit_tp);
                    }
                    walk_ast_expr(&c.value, &mut visit_tp);
                }
                Item::Global(g) => {
                    if let Some(ty) = &g.ty {
                        walk_ast_type(ty, &mut visit_tp);
                    }
                    walk_ast_expr(&g.value, &mut visit_tp);
                }
                Item::Fn(f) => {
                    for p in &f.params {
                        walk_ast_type(&p.ty, &mut visit_tp);
                    }
                    if let Some(ret) = &f.return_type {
                        walk_ast_type(ret, &mut visit_tp);
                    }
                    walk_ast_block_nodes(&f.body, &mut visit_tp);
                }
                Item::Test(_) | Item::Use(_) | Item::Builtin(_) => {}
            }
        }
    }
    if include_test_bodies {
        let mut visit_all = |node: AstNode<'_>| record_ast_ref_node(node, true, out);
        for file in files {
            for item in &file.items {
                if let Item::Test(t) = item {
                    walk_ast_block_nodes(&t.body, &mut visit_all);
                }
            }
        }
    }
}

fn record_ast_ref_node(node: AstNode<'_>, include_exprs: bool, out: &mut HashSet<String>) {
    use denim_syntax::ast::{PatternKind, TypeKind};
    match node {
        AstNode::Expr(expr) if include_exprs => match &expr.kind {
            ExprKind::Ident(id) => {
                out.insert(id.name.clone());
            }
            ExprKind::MethodCall { method, .. } => {
                out.insert(method.name.clone());
            }
            ExprKind::GenericCall(gc) => {
                out.insert(gc.callee.name.clone());
            }
            _ => {}
        },
        AstNode::Expr(_) => {}
        AstNode::Pat(pat) => match &pat.kind {
            PatternKind::NegConst(id) => {
                out.insert(id.name.clone());
            }
            PatternKind::Variant {
                pkg,
                qualifier,
                name,
                ..
            } => {
                if let Some(p) = pkg {
                    out.insert(p.name.clone());
                }
                if let Some(q) = qualifier {
                    out.insert(q.name.clone());
                }
                out.insert(name.name.clone());
            }
            _ => {}
        },
        AstNode::Ty(ty) => match &ty.kind {
            TypeKind::Named(id) => {
                out.insert(id.name.clone());
            }
            TypeKind::Qualified(q) => {
                out.insert(q.pkg.name.clone());
                out.insert(q.name.name.clone());
            }
            TypeKind::Generic(g) => {
                out.insert(g.name.name.clone());
            }
            TypeKind::Array { len, .. } => {
                walk_ast_expr_idents(len, &mut |name, _| {
                    out.insert(name.to_string());
                });
            }
            _ => {}
        },
    }
}

fn walk_ast_block_nodes(block: &Block, visit: &mut impl FnMut(AstNode<'_>)) {
    for stmt in &block.stmts {
        walk_ast_stmt(stmt, visit);
    }
}

fn walk_ast_stmt(stmt: &Stmt, visit: &mut impl FnMut(AstNode<'_>)) {
    match &stmt.kind {
        StmtKind::LocalDecl { value, .. } | StmtKind::Expr(value) => walk_ast_expr(value, visit),
        StmtKind::Assert { cond, .. } => walk_ast_expr(cond, visit),
        StmtKind::DeclareLater { ty, .. } => walk_ast_type(ty, visit),
        StmtKind::Assign { target, value, .. } => {
            walk_ast_expr(target, visit);
            walk_ast_expr(value, visit);
        }
        StmtKind::If(ifs) => {
            for b in &ifs.branches {
                walk_ast_expr(&b.cond, visit);
                walk_ast_block_nodes(&b.body, visit);
            }
            if let Some(eb) = &ifs.else_block {
                walk_ast_block_nodes(eb, visit);
            }
        }
        StmtKind::For(fs) => {
            match &fs.kind {
                ForKind::Infinite => {}
                ForKind::While(c) => walk_ast_expr(c, visit),
                ForKind::ForIn { iter, .. } => walk_ast_expr(iter, visit),
                ForKind::ForOpt { expr, .. } => walk_ast_expr(expr, visit),
            }
            walk_ast_block_nodes(&fs.body, visit);
        }
        StmtKind::Switch(sw) => {
            walk_ast_expr(&sw.scrutinee, visit);
            for c in &sw.cases {
                if let SwitchCaseHeader::Patterns(pats) = &c.header {
                    for p in pats {
                        walk_ast_pattern(p, visit);
                    }
                }
                match &c.body {
                    SwitchCaseBody::Stmts(b) => walk_ast_block_nodes(b, visit),
                    SwitchCaseBody::Expr(e) => walk_ast_expr(e, visit),
                }
            }
        }
        StmtKind::Defer(b) => walk_ast_block_nodes(b, visit),
        StmtKind::With(w) => {
            walk_ast_expr(&w.value, visit);
            walk_ast_block_nodes(&w.body, visit);
        }
        StmtKind::WithContext(w) => {
            if let Some(v) = &w.value {
                walk_ast_expr(v, visit);
            }
            walk_ast_block_nodes(&w.body, visit);
        }
        StmtKind::Return(Some(e)) => walk_ast_expr(e, visit),
        StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => {}
    }
}

fn walk_ast_pattern(pat: &Pattern, visit: &mut impl FnMut(AstNode<'_>)) {
    visit(AstNode::Pat(pat));
    if let PatternKind::Variant {
        args: Some(sub), ..
    } = &pat.kind
    {
        for s in sub {
            walk_ast_pattern(s, visit);
        }
    }
}

fn walk_ast_type(ty: &TypeExpr, visit: &mut impl FnMut(AstNode<'_>)) {
    visit(AstNode::Ty(ty));
    match &ty.kind {
        TypeKind::Generic(g) => {
            for a in &g.args {
                walk_ast_type(a, visit);
            }
        }
        TypeKind::Array { elem, .. } | TypeKind::View { elem } | TypeKind::List { elem } => {
            walk_ast_type(elem, visit);
        }
        TypeKind::Ref { inner } | TypeKind::Weak { inner } => walk_ast_type(inner, visit),
        TypeKind::Fn(ft) => {
            for p in &ft.params {
                walk_ast_type(&p.ty, visit);
            }
            if let Some(r) = &ft.return_type {
                walk_ast_type(r, visit);
            }
        }
        TypeKind::Ruled { base, rule } => {
            walk_ast_type(base, visit);
            match &rule.kind {
                denim_syntax::ast::TypeRuleKind::Range { lo, hi, .. } => {
                    walk_ast_expr(lo, visit);
                    walk_ast_expr(hi, visit);
                }
                denim_syntax::ast::TypeRuleKind::Cmp { rhs, .. } => walk_ast_expr(rhs, visit),
            }
        }
        TypeKind::Named(_) | TypeKind::Qualified(_) => {}
    }
}

fn walk_ast_expr(expr: &Expr, visit: &mut impl FnMut(AstNode<'_>)) {
    visit(AstNode::Expr(expr));
    match &expr.kind {
        ExprKind::Call { callee, args } => {
            walk_ast_expr(callee, visit);
            for a in args {
                walk_ast_expr(&a.value, visit);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            walk_ast_expr(receiver, visit);
            for a in args {
                walk_ast_expr(&a.value, visit);
            }
        }
        ExprKind::Group(e)
        | ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Ref(e)
        | ExprKind::Weak(e)
        | ExprKind::Own(e)
        | ExprKind::Field { object: e, .. } => walk_ast_expr(e, visit),
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Index {
            object: lhs,
            index: rhs,
        } => {
            walk_ast_expr(lhs, visit);
            walk_ast_expr(rhs, visit);
        }
        ExprKind::Range { start, end, .. } => {
            if let Some(s) = start {
                walk_ast_expr(s, visit);
            }
            if let Some(e) = end {
                walk_ast_expr(e, visit);
            }
        }
        ExprKind::StructLit { ty, fields } => {
            walk_ast_type(ty, visit);
            for f in fields {
                walk_ast_expr(&f.value, visit);
            }
        }
        ExprKind::ListLit(lit) => {
            if let Some(ty) = &lit.ty {
                walk_ast_type(ty, visit);
            }
            for e in &lit.elems {
                walk_ast_expr(e, visit);
            }
        }
        ExprKind::TypeConv(tc) => {
            walk_ast_type(&tc.ty, visit);
            for arg in &tc.args {
                walk_ast_expr(&arg.value, visit);
            }
        }
        ExprKind::PrefixBracket(pb) => {
            if let denim_syntax::ast::PrefixBracketKind::Array(len) = &pb.kind {
                walk_ast_expr(len, visit);
            }
        }
        ExprKind::GenericCall(gc) => {
            for ty in &gc.type_args {
                walk_ast_type(ty, visit);
            }
            for arg in &gc.args {
                walk_ast_expr(&arg.value, visit);
            }
        }
        ExprKind::GenericTypeRef(ty) => walk_ast_type(ty, visit),
        ExprKind::ContextVariant {
            args: Some(args), ..
        } => {
            for arg in args {
                walk_ast_expr(&arg.value, visit);
            }
        }
        ExprKind::ContextVariant { args: None, .. } => {}
        ExprKind::ArrayLit(es) => {
            for e in es {
                walk_ast_expr(e, visit);
            }
        }
        ExprKind::If(ife) => {
            for b in &ife.branches {
                walk_ast_expr(&b.cond, visit);
                walk_ast_expr(&b.value, visit);
            }
            walk_ast_expr(&ife.else_expr, visit);
        }
        ExprKind::Switch(sw) => walk_ast_switch(sw, visit),
        ExprKind::Or { expr: e, fallback } | ExprKind::BindElse { expr: e, fallback } => {
            walk_ast_expr(e, visit);
            match fallback.as_ref() {
                OrFallback::Default(d) => walk_ast_expr(d, visit),
                OrFallback::Block { body, .. } => walk_ast_block_nodes(body, visit),
            }
        }
        ExprKind::Closure(c) => match &c.body {
            ClosureBody::Expr(e) => walk_ast_expr(e, visit),
            ClosureBody::Block(b) => walk_ast_block_nodes(b, visit),
        },
        ExprKind::Unsafe(b) => walk_ast_block_nodes(b, visit),
        ExprKind::StringInterp(parts) => {
            for p in parts {
                if let StringPart::Expr { expr: e, .. } | StringPart::DebugExpr { expr: e, .. } = p
                {
                    walk_ast_expr(e, visit);
                }
            }
        }
        _ => {}
    }
}

fn walk_ast_switch(sw: &denim_syntax::ast::SwitchExpr, visit: &mut impl FnMut(AstNode<'_>)) {
    walk_ast_expr(&sw.scrutinee, visit);
    for c in &sw.cases {
        if let SwitchCaseHeader::Patterns(pats) = &c.header {
            for p in pats {
                walk_ast_pattern(p, visit);
            }
        }
        match &c.body {
            SwitchCaseBody::Stmts(b) => walk_ast_block_nodes(b, visit),
            SwitchCaseBody::Expr(e) => walk_ast_expr(e, visit),
        }
    }
}
