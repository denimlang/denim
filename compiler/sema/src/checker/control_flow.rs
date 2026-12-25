//! Control-flow reachability queries: definite return, definite leave, and loop `break` detection.

use std::collections::HashSet;

use denim_syntax::ast::BinaryOp;
use denim_syntax::span::Span;

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirFn, HirForKind, HirMethod, HirOrFallback, HirStmt,
    HirStmtKind, HirStringPart,
};
use crate::hir_walk::{self, HirNode};
use crate::types::{FnId, Type, TypeOwner, TypeParamId};

use super::Checker;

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

/// True when the block neither reaches its end nor returns: every path exits, panics or loops forever.
fn block_never_completes(block: &HirBlock) -> bool {
    let mut has_return = false;
    hir_walk::walk_block_nodes(block, &mut |node| {
        if let HirNode::Stmt(s) = node {
            has_return |= matches!(s.kind, HirStmtKind::Return(_));
        }
    });
    !has_return && block_always_returns(block)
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

pub(super) fn block_has_break(block: &HirBlock) -> bool {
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
        }
        | HirExprKind::BindElse {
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
        HirExprKind::Unsafe { body, value } => {
            block_has_break(body) || value.as_deref().is_some_and(expr_has_break)
        }
        _ => false,
    }
}

#[derive(Copy, Clone)]
struct SelfCallSite {
    span: Span,
    via_format_self: bool,
    via_own_eq: bool,
}

#[derive(Copy, Clone)]
struct PathOutcome {
    can_fallthrough_clean: bool,
    can_exit_fn_clean: bool,
    can_break_clean: bool,
    first_call: Option<SelfCallSite>,
}

impl PathOutcome {
    fn clean() -> Self {
        Self {
            can_fallthrough_clean: true,
            can_exit_fn_clean: false,
            can_break_clean: false,
            first_call: None,
        }
    }

    fn record_call(&mut self, site: Option<SelfCallSite>) {
        if self.first_call.is_none() {
            self.first_call = site;
        }
    }

    fn then(&mut self, next: Self) {
        self.record_call(next.first_call);
        self.can_exit_fn_clean |= next.can_exit_fn_clean;
        self.can_break_clean |= next.can_break_clean;
        self.can_fallthrough_clean = next.can_fallthrough_clean;
    }

    fn join(&mut self, branch: Self) {
        self.record_call(branch.first_call);
        self.can_fallthrough_clean |= branch.can_fallthrough_clean;
        self.can_exit_fn_clean |= branch.can_exit_fn_clean;
        self.can_break_clean |= branch.can_break_clean;
    }
}

#[derive(Copy, Clone)]
struct SelfTarget<'a> {
    fid: FnId,
    type_params: &'a [TypeParamId],
    eq_owner: Option<TypeOwner>,
}

impl SelfTarget<'_> {
    fn matches(self, callee: FnId) -> bool {
        callee == self.fid
    }

    /// Inside a type's own `eq`, `==` between two values of that type calls the same `eq` again.
    fn compares_own_type(self, ty: &Type) -> bool {
        match (ty.peel_alias(), self.eq_owner) {
            (Type::Struct(id), Some(TypeOwner::Struct(owner))) => *id == owner,
            (Type::Enum(id), Some(TypeOwner::Enum(owner))) => *id == owner,
            (Type::Distinct(id), Some(TypeOwner::Distinct(owner))) => *id == owner,
            _ => false,
        }
    }

    fn matches_type_args(self, type_args: &[Type]) -> bool {
        type_args.len() == self.type_params.len()
            && type_args
                .iter()
                .zip(self.type_params)
                .all(|(arg, tp)| matches!(arg, Type::TypeParam { id, .. } if id == tp))
    }
}

impl Checker<'_> {
    /// Remembers that the block ends in a call to a user function, in case that function never returns.
    pub(super) fn note_trailing_call(&mut self, error_span: Span, block: &HirBlock) {
        if let Some(HirStmt {
            kind: HirStmtKind::Expr(e),
            ..
        }) = block.stmts.last()
            && let HirExprKind::Call { callee, .. } = &e.kind
        {
            self.pending_never_calls.push((error_span, *callee));
        }
    }

    /// Rewrites the hint of a recorded error when the function called last never returns.
    pub(super) fn suggest_never_for_exit_fns(&mut self, hir_fns: &[HirFn]) {
        for (span, callee) in std::mem::take(&mut self.pending_never_calls) {
            let Some(f) = hir_fns.iter().find(|f| f.id == callee) else {
                continue;
            };
            if f.return_type != Type::Void || !block_never_completes(&f.body) {
                continue;
            }
            for err in &mut self.errors {
                if err.span == span && err.is_error() {
                    err.hint = Some(format!(
                        "`{0}` never returns; declare it `fn {0}(...) -> never`",
                        f.name
                    ));
                }
            }
        }
    }

    /// Reports any function that calls itself on every path without returning, before MIR/C.
    pub(super) fn check_unconditional_self_recursion(&mut self, hir_fns: &[HirFn]) {
        let mut reported_spans: HashSet<(usize, usize)> = HashSet::new();
        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
                continue;
            }
            let target = SelfTarget {
                fid: f.id,
                type_params: &f.type_params,
                eq_owner: f.owner.filter(|_| f.name == "eq"),
            };
            let outcome = analyze_block_self_rec(&f.body, target);
            if let Some(site) = outcome.first_call
                && !outcome.can_fallthrough_clean
                && !outcome.can_exit_fn_clean
                && reported_spans.insert((f.span.start, f.span.end))
            {
                let is_format = self.is_format_fn_sig(&self.fn_sigs[f.id.0]);
                let mut err = SemaError::new(
                    format!(
                        "`{}` calls itself on every path, so it never returns",
                        f.name
                    ),
                    site.span,
                );
                if is_format && site.via_format_self {
                    if let Some(literal) = self.lone_self_literal(f.id, site.span) {
                        err = err.with_code_fix(literal, "string(self)");
                    }
                    err = err.with_fix(
                        "`{self}` inside `format` calls `format` again; write its fields or underlying value instead",
                    );
                } else if site.via_own_eq {
                    err = err.with_fix(
                        "`==` inside `eq` calls `eq` again; compare its fields or underlying value instead",
                    );
                } else {
                    err = err.with_fix(format!(
                        "add a base case that returns without calling `{}`",
                        f.name
                    ));
                }
                self.errors.push(err);
            }
        }
    }
}

impl Checker<'_> {
    /// The span of a literal that is exactly `"{self}"`, in the `format` of a `distinct string`,
    /// where `string(self)` says what was meant.
    fn lone_self_literal(&self, fid: FnId, self_span: Span) -> Option<Span> {
        let Some(TypeOwner::Distinct(did)) = self.fn_sigs[fid.0].owner else {
            return None;
        };
        if *self.distinct_defs.get(did.0)?.base_ty.peel_alias() != Type::String {
            return None;
        }
        let literal = Span::new(self_span.start.checked_sub(2)?, self_span.end + 2);
        (self.source.get(literal.start..literal.end) == Some("\"{self}\"")).then_some(literal)
    }
}

fn analyze_block_self_rec(block: &HirBlock, target: SelfTarget<'_>) -> PathOutcome {
    let mut out = PathOutcome::clean();
    for stmt in &block.stmts {
        if !out.can_fallthrough_clean {
            break;
        }
        let step = analyze_stmt_self_rec(stmt, target);
        out.then(step);
    }
    out
}

fn analyze_stmt_self_rec(stmt: &HirStmt, target: SelfTarget<'_>) -> PathOutcome {
    match &stmt.kind {
        HirStmtKind::LocalDecl { value, .. } => analyze_expr_self_rec(value, target),
        HirStmtKind::Assign {
            target: lhs, value, ..
        } => {
            let mut out = analyze_expr_self_rec(lhs, target);
            if out.can_fallthrough_clean {
                out.then(analyze_expr_self_rec(value, target));
            }
            out
        }
        HirStmtKind::Expr(e) | HirStmtKind::Assert { cond: e, .. } => {
            analyze_expr_self_rec(e, target)
        }
        HirStmtKind::Return(opt) => {
            let mut out = match opt {
                Some(e) => analyze_expr_self_rec(e, target),
                None => PathOutcome::clean(),
            };
            if out.can_fallthrough_clean {
                out.can_exit_fn_clean = true;
                out.can_fallthrough_clean = false;
            }
            out
        }
        HirStmtKind::Break => PathOutcome {
            can_fallthrough_clean: false,
            can_exit_fn_clean: false,
            can_break_clean: true,
            first_call: None,
        },
        HirStmtKind::Continue => PathOutcome {
            can_fallthrough_clean: false,
            can_exit_fn_clean: false,
            can_break_clean: false,
            first_call: None,
        },
        HirStmtKind::If {
            branches,
            else_block,
        } => analyze_if_stmt_self_rec(branches, else_block.as_ref(), target),
        HirStmtKind::Switch(sw) => analyze_switch_self_rec(sw, target),
        HirStmtKind::For { kind, body } => analyze_for_self_rec(kind, body, target),
        HirStmtKind::With { value, body, .. } | HirStmtKind::WithContext { value, body, .. } => {
            let mut out = analyze_expr_self_rec(value, target);
            if out.can_fallthrough_clean {
                out.then(analyze_block_self_rec(body, target));
            }
            out
        }
        HirStmtKind::DeclareLater { .. } | HirStmtKind::Defer(_) => PathOutcome::clean(),
    }
}

fn analyze_if_stmt_self_rec(
    branches: &[crate::hir::HirIfBranch],
    else_block: Option<&HirBlock>,
    target: SelfTarget<'_>,
) -> PathOutcome {
    let mut joined = PathOutcome {
        can_fallthrough_clean: false,
        can_exit_fn_clean: false,
        can_break_clean: false,
        first_call: None,
    };
    let mut rem_fallthrough = true;
    for br in branches {
        if !rem_fallthrough {
            break;
        }
        let cond_out = analyze_expr_self_rec(&br.cond, target);
        joined.record_call(cond_out.first_call);
        joined.can_exit_fn_clean |= cond_out.can_exit_fn_clean;
        joined.can_break_clean |= cond_out.can_break_clean;
        if !cond_out.can_fallthrough_clean {
            rem_fallthrough = false;
            break;
        }
        joined.join(analyze_block_self_rec(&br.body, target));
    }
    if rem_fallthrough {
        if let Some(eb) = else_block {
            joined.join(analyze_block_self_rec(eb, target));
        } else {
            joined.can_fallthrough_clean = true;
        }
    }
    joined
}

fn analyze_for_self_rec(kind: &HirForKind, body: &HirBlock, target: SelfTarget<'_>) -> PathOutcome {
    match kind {
        HirForKind::Infinite => {
            let body_out = analyze_block_self_rec(body, target);
            PathOutcome {
                can_fallthrough_clean: body_out.can_break_clean,
                can_exit_fn_clean: body_out.can_exit_fn_clean || body_out.can_fallthrough_clean,
                can_break_clean: false,
                first_call: body_out.first_call,
            }
        }
        HirForKind::While(cond) => {
            let mut out = analyze_expr_self_rec(cond, target);
            if out.can_fallthrough_clean {
                let body_out = analyze_block_self_rec(body, target);
                out.record_call(body_out.first_call);
                out.can_exit_fn_clean |= body_out.can_exit_fn_clean;
            }
            out
        }
        HirForKind::ForRange { start, end, .. } => {
            let mut out = analyze_expr_self_rec(start, target);
            if out.can_fallthrough_clean {
                out.then(analyze_expr_self_rec(end, target));
            }
            if out.can_fallthrough_clean {
                let body_out = analyze_block_self_rec(body, target);
                out.record_call(body_out.first_call);
                out.can_exit_fn_clean |= body_out.can_exit_fn_clean;
            }
            out
        }
        HirForKind::ForEach { iter: expr, .. }
        | HirForKind::ForCursor { iter: expr, .. }
        | HirForKind::ForOpt { expr, .. } => {
            let mut out = analyze_expr_self_rec(expr, target);
            if out.can_fallthrough_clean {
                let body_out = analyze_block_self_rec(body, target);
                out.record_call(body_out.first_call);
                out.can_exit_fn_clean |= body_out.can_exit_fn_clean;
            }
            out
        }
    }
}

fn analyze_switch_self_rec(sw: &crate::hir::HirSwitch, target: SelfTarget<'_>) -> PathOutcome {
    let out = analyze_expr_self_rec(&sw.scrutinee, target);
    if !out.can_fallthrough_clean {
        return out;
    }
    if sw.cases.is_empty() {
        return out;
    }
    let mut joined = PathOutcome {
        can_fallthrough_clean: false,
        can_exit_fn_clean: out.can_exit_fn_clean,
        can_break_clean: out.can_break_clean,
        first_call: out.first_call,
    };
    for case in &sw.cases {
        let mut arm = analyze_block_self_rec(&case.body, target);
        if arm.can_fallthrough_clean
            && let Some(val) = &case.value
        {
            arm.then(analyze_expr_self_rec(val, target));
        }
        joined.join(arm);
    }
    joined
}

fn analyze_string_parts_self_rec(parts: &[HirStringPart], target: SelfTarget<'_>) -> PathOutcome {
    let mut out = PathOutcome::clean();
    for part in parts {
        if !out.can_fallthrough_clean {
            break;
        }
        match part {
            HirStringPart::Literal(_) => {}
            HirStringPart::Expr {
                expr, format_fn, ..
            } => {
                out.then(analyze_expr_self_rec(expr, target));
                if out.can_fallthrough_clean
                    && let Some(fid) = format_fn
                    && target.matches(*fid)
                {
                    let via_format_self = matches!(expr.kind, HirExprKind::SelfRef);
                    out.record_call(Some(SelfCallSite {
                        span: expr.span,
                        via_format_self,
                        via_own_eq: false,
                    }));
                    out.can_fallthrough_clean = false;
                }
            }
            HirStringPart::DebugExpr { expr, .. } => {
                out.then(analyze_expr_self_rec(expr, target));
            }
        }
    }
    out
}

fn analyze_expr_seq_self_rec<'a>(
    exprs: impl IntoIterator<Item = &'a HirExpr>,
    target: SelfTarget<'_>,
) -> PathOutcome {
    let mut out = PathOutcome::clean();
    for e in exprs {
        if !out.can_fallthrough_clean {
            break;
        }
        out.then(analyze_expr_self_rec(e, target));
    }
    out
}

fn mark_direct_self_call(out: &mut PathOutcome, span: Span, is_self_call: bool) {
    if out.can_fallthrough_clean && is_self_call {
        out.record_call(Some(SelfCallSite {
            span,
            via_format_self: false,
            via_own_eq: false,
        }));
        out.can_fallthrough_clean = false;
    }
}

fn analyze_expr_self_rec(expr: &HirExpr, target: SelfTarget<'_>) -> PathOutcome {
    match &expr.kind {
        HirExprKind::Call { callee, args } => {
            let mut out = analyze_expr_seq_self_rec(args.iter().map(|a| &a.value), target);
            mark_direct_self_call(&mut out, expr.span, target.matches(*callee));
            out
        }
        HirExprKind::GenericCall {
            callee,
            type_args,
            args,
        } => {
            let mut out = analyze_expr_seq_self_rec(args.iter().map(|a| &a.value), target);
            mark_direct_self_call(
                &mut out,
                expr.span,
                target.matches(*callee) && target.matches_type_args(type_args),
            );
            out
        }
        HirExprKind::MethodCall {
            receiver,
            method,
            args,
        } => {
            let mut out = analyze_expr_self_rec(receiver, target);
            if out.can_fallthrough_clean {
                out.then(analyze_expr_seq_self_rec(
                    args.iter().map(|a| &a.value),
                    target,
                ));
            }
            let callee_match = match method {
                HirMethod::User(fid) => target.matches(*fid),
                HirMethod::UserGeneric {
                    fn_id: fid,
                    type_args,
                } => target.matches(*fid) && target.matches_type_args(type_args),
                _ => false,
            };
            mark_direct_self_call(&mut out, expr.span, callee_match);
            out
        }
        HirExprKind::CallIndirect { callee, args } => {
            let mut out = analyze_expr_self_rec(callee, target);
            if out.can_fallthrough_clean {
                out.then(analyze_expr_seq_self_rec(
                    args.iter().map(|a| &a.value),
                    target,
                ));
            }
            out
        }
        HirExprKind::ConceptMethodCall { receiver, args, .. } => {
            let mut out = analyze_expr_self_rec(receiver, target);
            if out.can_fallthrough_clean {
                out.then(analyze_expr_seq_self_rec(
                    args.iter().map(|a| &a.value),
                    target,
                ));
            }
            out
        }
        HirExprKind::StringInterp(parts) | HirExprKind::Print { parts, .. } => {
            analyze_string_parts_self_rec(parts, target)
        }
        HirExprKind::Panic { parts } => {
            let mut out = analyze_string_parts_self_rec(parts, target);
            if out.can_fallthrough_clean {
                out.can_exit_fn_clean = true;
                out.can_fallthrough_clean = false;
            }
            out
        }
        _ => analyze_expr_self_rec_tail(expr, target),
    }
}

fn analyze_expr_self_rec_tail(expr: &HirExpr, target: SelfTarget<'_>) -> PathOutcome {
    match &expr.kind {
        HirExprKind::Binary { op, lhs, rhs } => {
            let mut out = analyze_expr_self_rec(lhs, target);
            if out.can_fallthrough_clean {
                if matches!(op, BinaryOp::And | BinaryOp::Or) {
                    let rhs_out = analyze_expr_self_rec(rhs, target);
                    out.record_call(rhs_out.first_call);
                    out.can_exit_fn_clean |= rhs_out.can_exit_fn_clean;
                    out.can_break_clean |= rhs_out.can_break_clean;
                } else {
                    out.then(analyze_expr_self_rec(rhs, target));
                    if out.can_fallthrough_clean
                        && matches!(op, BinaryOp::Eq | BinaryOp::NotEq)
                        && target.compares_own_type(&lhs.ty)
                        && target.compares_own_type(&rhs.ty)
                    {
                        out.record_call(Some(SelfCallSite {
                            span: expr.span,
                            via_format_self: false,
                            via_own_eq: true,
                        }));
                        out.can_fallthrough_clean = false;
                    }
                }
            }
            out
        }
        HirExprKind::Unary { expr: inner, .. }
        | HirExprKind::Widen { expr: inner, .. }
        | HirExprKind::Convert { expr: inner, .. }
        | HirExprKind::FloatConv { expr: inner, .. }
        | HirExprKind::DistinctCast(inner)
        | HirExprKind::ArrayToView(inner)
        | HirExprKind::ListToView(inner)
        | HirExprKind::Field { object: inner, .. }
        | HirExprKind::OptionSome(inner)
        | HirExprKind::ResultOk(Some(inner))
        | HirExprKind::ResultErr(inner)
        | HirExprKind::Ref(inner)
        | HirExprKind::RefTryNew(inner)
        | HirExprKind::RefDeref(inner)
        | HirExprKind::AddrOf { place: inner, .. }
        | HirExprKind::Deref(inner)
        | HirExprKind::Weak(inner)
        | HirExprKind::Own(inner)
        | HirExprKind::AtomicNew(inner)
        | HirExprKind::LockNew(inner) => analyze_expr_self_rec(inner, target),
        HirExprKind::RefSame { lhs, rhs } | HirExprKind::PtrSame { lhs, rhs } => {
            analyze_expr_seq_self_rec([lhs.as_ref(), rhs.as_ref()], target)
        }
        HirExprKind::Index { object, index } => {
            analyze_expr_seq_self_rec([object.as_ref(), index.as_ref()], target)
        }
        HirExprKind::Slice {
            object, start, end, ..
        } => {
            let mut out = analyze_expr_self_rec(object, target);
            if out.can_fallthrough_clean
                && let Some(s) = start
            {
                out.then(analyze_expr_self_rec(s, target));
            }
            if out.can_fallthrough_clean
                && let Some(e) = end
            {
                out.then(analyze_expr_self_rec(e, target));
            }
            out
        }
        HirExprKind::ArrayLit(elems)
        | HirExprKind::ListLit { elems, .. }
        | HirExprKind::EnumVariant { args: elems, .. } => {
            analyze_expr_seq_self_rec(elems.iter(), target)
        }
        HirExprKind::StructLit { fields, .. } => {
            analyze_expr_seq_self_rec(fields.iter().map(|(_, e)| e), target)
        }
        HirExprKind::StdIntrinsic { args, .. } => {
            analyze_expr_seq_self_rec(args.iter().map(|a| &a.value), target)
        }
        HirExprKind::Try { expr: inner, .. } => {
            let mut out = analyze_expr_self_rec(inner, target);
            if out.can_fallthrough_clean {
                out.can_exit_fn_clean = true;
            }
            out
        }
        HirExprKind::Or {
            expr: inner,
            fallback,
        }
        | HirExprKind::BindElse {
            expr: inner,
            fallback,
        } => {
            let mut out = analyze_expr_self_rec(inner, target);
            if out.can_fallthrough_clean {
                let fb = match fallback.as_ref() {
                    HirOrFallback::Default(d) => analyze_expr_self_rec(d, target),
                    HirOrFallback::Block { body, .. } => analyze_block_self_rec(body, target),
                };
                out.join(fb);
            }
            out
        }
        HirExprKind::If(ie) => analyze_if_expr_self_rec(ie, target),
        HirExprKind::Switch(sw) => analyze_switch_self_rec(sw, target),
        _ => PathOutcome::clean(),
    }
}

fn analyze_if_expr_self_rec(ie: &crate::hir::HirIfExpr, target: SelfTarget<'_>) -> PathOutcome {
    let mut joined = PathOutcome {
        can_fallthrough_clean: false,
        can_exit_fn_clean: false,
        can_break_clean: false,
        first_call: None,
    };
    let mut rem = true;
    for br in &ie.branches {
        if !rem {
            break;
        }
        let c_out = analyze_expr_self_rec(&br.cond, target);
        joined.record_call(c_out.first_call);
        joined.can_exit_fn_clean |= c_out.can_exit_fn_clean;
        joined.can_break_clean |= c_out.can_break_clean;
        if !c_out.can_fallthrough_clean {
            rem = false;
            break;
        }
        joined.join(analyze_expr_self_rec(&br.value, target));
    }
    if rem {
        joined.join(analyze_expr_self_rec(&ie.else_expr, target));
    }
    joined
}
