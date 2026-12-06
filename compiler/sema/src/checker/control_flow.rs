//! Control-flow reachability queries: definite return, definite leave, and loop `break` detection.

use crate::hir::{HirBlock, HirExpr, HirExprKind, HirForKind, HirOrFallback, HirStmt, HirStmtKind};

pub(super) fn block_always_returns(block: &HirBlock) -> bool {
    for stmt in &block.stmts {
        if stmt_always_returns(stmt) {
            return true;
        }
    }
    false
}

fn stmt_always_returns(stmt: &HirStmt) -> bool {
    match &stmt.kind {
        HirStmtKind::Return(_) => true,
        HirStmtKind::Expr(e) => e.ty.is_never(),
        HirStmtKind::If {
            branches,
            else_block: Some(eb),
        } => branches.iter().all(|b| block_always_returns(&b.body)) && block_always_returns(eb),
        HirStmtKind::Switch(sw) => {
            !sw.cases.is_empty()
                && sw.cases.iter().all(|c| {
                    block_always_returns(&c.body)
                        || c.value.as_ref().is_some_and(|v| v.ty.is_never())
                })
        }
        HirStmtKind::For {
            kind: HirForKind::Infinite,
            body,
        } => !block_has_break(body),
        HirStmtKind::With { body, .. } | HirStmtKind::WithContext { body, .. } => {
            block_always_returns(body)
        }
        _ => false,
    }
}

pub(super) fn block_always_leaves(block: &HirBlock) -> bool {
    for stmt in &block.stmts {
        if stmt_always_leaves(stmt) {
            return true;
        }
    }
    false
}

fn stmt_always_leaves(stmt: &HirStmt) -> bool {
    match &stmt.kind {
        HirStmtKind::Return(_) | HirStmtKind::Break | HirStmtKind::Continue => true,
        HirStmtKind::Expr(e) => e.ty.is_never(),
        HirStmtKind::If {
            branches,
            else_block: Some(eb),
        } => branches.iter().all(|b| block_always_leaves(&b.body)) && block_always_leaves(eb),
        HirStmtKind::Switch(sw) => {
            !sw.cases.is_empty()
                && sw.cases.iter().all(|c| {
                    block_always_leaves(&c.body)
                        || c.value.as_ref().is_some_and(|v| v.ty.is_never())
                })
        }
        HirStmtKind::For {
            kind: HirForKind::Infinite,
            body,
        } => !block_has_break(body),
        HirStmtKind::With { body, .. } | HirStmtKind::WithContext { body, .. } => {
            block_always_leaves(body)
        }
        _ => false,
    }
}

fn block_has_break(block: &HirBlock) -> bool {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::Break => return true,
            HirStmtKind::If {
                branches,
                else_block,
            } if branches.iter().any(|b| block_has_break(&b.body))
                || else_block.as_ref().is_some_and(block_has_break) =>
            {
                return true;
            }
            HirStmtKind::Switch(sw) if sw.cases.iter().any(|c| block_has_break(&c.body)) => {
                return true;
            }
            HirStmtKind::With { body, .. } | HirStmtKind::WithContext { body, .. }
                if block_has_break(body) =>
            {
                return true;
            }
            HirStmtKind::LocalDecl { value, .. } | HirStmtKind::Assign { value, .. } => {
                if expr_has_break(value) {
                    return true;
                }
            }
            HirStmtKind::Expr(e) if expr_has_break(e) => return true,
            // Do not descend into nested loops; their `break` targets the inner loop.
            _ => {}
        }
    }
    false
}

fn expr_has_break(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Or {
            expr: inner,
            fallback,
        } => {
            expr_has_break(inner)
                || match fallback.as_ref() {
                    HirOrFallback::Default(d) => expr_has_break(d),
                    HirOrFallback::Block { body, .. } => block_has_break(body),
                }
        }
        HirExprKind::If(ie) => {
            ie.branches
                .iter()
                .any(|b| expr_has_break(&b.cond) || expr_has_break(&b.value))
                || expr_has_break(&ie.else_expr)
        }
        HirExprKind::Switch(sw) => {
            expr_has_break(&sw.scrutinee)
                || sw.cases.iter().any(|c| {
                    block_has_break(&c.body) || c.value.as_ref().is_some_and(expr_has_break)
                })
        }
        _ => false,
    }
}
