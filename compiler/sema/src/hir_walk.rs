//! Shared pre-order walkers for typed HIR (`HirBlock`/`HirExpr`) and parsed AST (`Block`/`Expr`).
//!
//! Used by `authority.rs`, `oom_error.rs`, `error_sets.rs`, and `packages.rs` so expression
//! traversal lives in one place.

use std::collections::HashSet;

use proto_syntax::ast::{
    Block, ClosureBody, Expr, ExprKind, ForKind, OrFallback, Pattern, PatternKind, Stmt, StmtKind,
    StringPart, SwitchCaseBody, SwitchCaseHeader, TypeExpr, TypeKind,
};

use crate::hir::{
    HirBlock, HirCallArg, HirExpr, HirExprKind, HirForKind, HirOrFallback, HirStmt, HirStmtKind,
    HirStringPart, HirSwitch,
};

/// Visits every `HirExpr` nested inside `block` in pre-order.
pub fn walk_block_exprs(block: &HirBlock, visit: &mut impl FnMut(&HirExpr)) {
    for stmt in &block.stmts {
        walk_stmt_exprs(stmt, visit);
    }
}

/// Visits `expr` and every nested `HirExpr` inside it in pre-order.
pub fn walk_expr(expr: &HirExpr, visit: &mut impl FnMut(&HirExpr)) {
    visit(expr);
    match &expr.kind {
        HirExprKind::StdIntrinsic { args, .. } | HirExprKind::Call { args, .. } => {
            walk_call_args(args, visit);
        }
        HirExprKind::MethodCall { receiver, args, .. } => {
            walk_expr(receiver, visit);
            walk_call_args(args, visit);
        }
        HirExprKind::CallIndirect { callee, args } => {
            walk_expr(callee, visit);
            walk_call_args(args, visit);
        }
        HirExprKind::Closure(c) => walk_block_exprs(&c.body, visit),
        HirExprKind::Unary { expr: e, .. }
        | HirExprKind::Widen { expr: e, .. }
        | HirExprKind::Convert { expr: e, .. }
        | HirExprKind::ArrayToView(e)
        | HirExprKind::ListToView(e)
        | HirExprKind::Ref(e)
        | HirExprKind::RefTryNew(e)
        | HirExprKind::Weak(e)
        | HirExprKind::RefDeref(e)
        | HirExprKind::AtomicNew(e)
        | HirExprKind::LockNew(e)
        | HirExprKind::Field { object: e, .. }
        | HirExprKind::OptionSome(e)
        | HirExprKind::ResultErr(e)
        | HirExprKind::Try { expr: e, .. } => walk_expr(e, visit),
        HirExprKind::ResultOk(Some(e)) => walk_expr(e, visit),
        HirExprKind::Binary { lhs, rhs, .. }
        | HirExprKind::RefSame { lhs, rhs }
        | HirExprKind::Index {
            object: lhs,
            index: rhs,
        } => {
            walk_expr(lhs, visit);
            walk_expr(rhs, visit);
        }
        HirExprKind::Slice {
            object, start, end, ..
        } => {
            walk_expr(object, visit);
            if let Some(s) = start {
                walk_expr(s, visit);
            }
            if let Some(e) = end {
                walk_expr(e, visit);
            }
        }
        HirExprKind::ArrayLit(es) | HirExprKind::EnumVariant { args: es, .. } => {
            for e in es {
                walk_expr(e, visit);
            }
        }
        HirExprKind::StructLit { fields, .. } => {
            for (_, e) in fields {
                walk_expr(e, visit);
            }
        }
        HirExprKind::StringInterp(parts)
        | HirExprKind::Print { parts }
        | HirExprKind::Panic { parts } => walk_parts_exprs(parts, visit),
        HirExprKind::StreamWriteFmt { receiver, parts } => {
            walk_expr(receiver, visit);
            walk_parts_exprs(parts, visit);
        }
        HirExprKind::If(ife) => {
            for b in &ife.branches {
                walk_expr(&b.cond, visit);
                walk_expr(&b.value, visit);
            }
            walk_expr(&ife.else_expr, visit);
        }
        HirExprKind::Switch(sw) => walk_switch_exprs(sw, visit),
        HirExprKind::Or { expr: e, fallback } => {
            walk_expr(e, visit);
            match fallback.as_ref() {
                HirOrFallback::Default(d) => walk_expr(d, visit),
                HirOrFallback::Block { body, .. } => walk_block_exprs(body, visit),
            }
        }
        HirExprKind::IntLit(_)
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
        | HirExprKind::Error => {}
    }
}

fn walk_stmt_exprs(stmt: &HirStmt, visit: &mut impl FnMut(&HirExpr)) {
    match &stmt.kind {
        HirStmtKind::LocalDecl { value, .. } | HirStmtKind::Expr(value) => {
            walk_expr(value, visit);
        }
        HirStmtKind::Assign { target, value, .. } => {
            walk_expr(target, visit);
            walk_expr(value, visit);
        }
        HirStmtKind::If {
            branches,
            else_block,
        } => {
            for b in branches {
                walk_expr(&b.cond, visit);
                walk_block_exprs(&b.body, visit);
            }
            if let Some(eb) = else_block {
                walk_block_exprs(eb, visit);
            }
        }
        HirStmtKind::For { kind, body } => {
            match kind {
                HirForKind::Infinite => {}
                HirForKind::While(c) => walk_expr(c, visit),
                HirForKind::ForRange { start, end, .. } => {
                    walk_expr(start, visit);
                    walk_expr(end, visit);
                }
                HirForKind::ForEach { iter, .. } => walk_expr(iter, visit),
            }
            walk_block_exprs(body, visit);
        }
        HirStmtKind::Switch(sw) => walk_switch_exprs(sw, visit),
        HirStmtKind::Defer(b) => walk_block_exprs(b, visit),
        HirStmtKind::With { value, body, .. } | HirStmtKind::WithContext { value, body, .. } => {
            walk_expr(value, visit);
            walk_block_exprs(body, visit);
        }
        HirStmtKind::Assert { cond, .. } => walk_expr(cond, visit),
        HirStmtKind::Return(opt) => {
            if let Some(e) = opt {
                walk_expr(e, visit);
            }
        }
        HirStmtKind::Break | HirStmtKind::Continue => {}
    }
}

fn walk_switch_exprs(sw: &HirSwitch, visit: &mut impl FnMut(&HirExpr)) {
    walk_expr(&sw.scrutinee, visit);
    for c in &sw.cases {
        walk_block_exprs(&c.body, visit);
        if let Some(v) = &c.value {
            walk_expr(v, visit);
        }
    }
}

fn walk_parts_exprs(parts: &[HirStringPart], visit: &mut impl FnMut(&HirExpr)) {
    for p in parts {
        if let HirStringPart::Expr(e) | HirStringPart::DebugExpr { expr: e, .. } = p {
            walk_expr(e, visit);
        }
    }
}

fn walk_call_args(args: &[HirCallArg], visit: &mut impl FnMut(&HirExpr)) {
    for a in args {
        walk_expr(&a.value, visit);
    }
}

enum AstNode<'a> {
    Expr(&'a Expr),
    Pat(&'a Pattern),
    Ty(&'a TypeExpr),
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
        AstNode::Expr(expr) => {
            if let ExprKind::Ident(id) = &expr.kind {
                out.insert(id.name.clone());
            }
        }
        AstNode::Pat(pat) => {
            if let PatternKind::Variant { pkg: Some(p), .. } = &pat.kind {
                out.insert(p.name.clone());
            }
        }
        AstNode::Ty(ty) => {
            if let TypeKind::Qualified(q) = &ty.kind {
                out.insert(q.pkg.name.clone());
            }
        }
    });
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
    if let PatternKind::Variant { args: Some(sub), .. } = &pat.kind {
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
                proto_syntax::ast::TypeRuleKind::Range { lo, hi, .. } => {
                    walk_ast_expr(lo, visit);
                    walk_ast_expr(hi, visit);
                }
                proto_syntax::ast::TypeRuleKind::Cmp { rhs, .. } => walk_ast_expr(rhs, visit),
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
        ExprKind::Switch(sw) => {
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
        ExprKind::Or { expr: e, fallback } => {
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
        ExprKind::StringInterp(parts) => {
            for p in parts {
                if let StringPart::Expr(e) | StringPart::DebugExpr { expr: e, .. } = p {
                    walk_ast_expr(e, visit);
                }
            }
        }
        _ => {}
    }
}
