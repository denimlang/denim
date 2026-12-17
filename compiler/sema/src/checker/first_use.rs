//! Types from first use for locals set from bare literals or `None`,
//! plus redundant-type hints for literal conversions (`spec/statements.md`).

use std::collections::HashMap;

use denim_syntax::Span;
use denim_syntax::ast::{Expr, ExprKind};

use crate::diagnostic::SemaError;
use crate::types::{FloatKind, IntKind, LocalId, Type};

use super::Checker;
use super::context::FnContext;
use super::expr::{is_untyped_float_expr, is_untyped_int_expr};
use super::lift::{peel_for_none, peel_lift_target};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(clippy::enum_variant_names)]
pub(super) enum PendingKind {
    IntLit,
    ForRangeLit,
    FloatLit,
    NoneLit,
    RemovedEmptyList,
}

#[derive(Debug, Clone)]
pub(super) struct PendingLocal {
    pub(super) kind: PendingKind,
    pub(super) decl_span: Span,
    pub(super) init_span: Span,
    pub(super) decided: Option<(Type, Span)>,
    pub(super) decider_span: Option<Span>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum RedundantDeclKind {
    IntLitConv(IntKind),
    FloatLitConv(FloatKind),
}

#[derive(Debug, Clone)]
pub(super) struct RedundantDeclCandidate {
    pub(super) kind: RedundantDeclKind,
    pub(super) explicit_ty: Type,
    pub(super) init_span: Span,
    pub(super) replacement: String,
    pub(super) label: String,
    /// `None` = no deciding use yet; `Some(true)` = first deciding use matched; `Some(false)` = disagreed.
    pub(super) matched: Option<bool>,
}

pub(super) fn strip_parens(mut expr: &Expr) -> &Expr {
    while let ExprKind::Group(inner) = &expr.kind {
        expr = inner;
    }
    expr
}

pub(super) fn classify_pending_init(expr: &Expr, ctx: &FnContext) -> Option<PendingKind> {
    let e = strip_parens(expr);
    if is_untyped_int_expr(e) {
        return Some(PendingKind::IntLit);
    }
    if is_untyped_float_expr(e) {
        return Some(PendingKind::FloatLit);
    }
    match &e.kind {
        ExprKind::Ident(id) if id.name == "None" && ctx.lookup("None").is_none() => {
            Some(PendingKind::NoneLit)
        }
        _ => None,
    }
}

pub(super) fn is_undecided_or_literal_expr(expr: &Expr, ctx: &FnContext) -> bool {
    let e = strip_parens(expr);
    if is_untyped_int_expr(e) || is_untyped_float_expr(e) {
        return true;
    }
    match &e.kind {
        ExprKind::Ident(id) => {
            if id.name == "None" && ctx.lookup("None").is_none() {
                return true;
            }
            ctx.lookup(&id.name)
                .is_some_and(|lid| ctx.pending_locals.contains_key(&lid))
        }
        _ => false,
    }
}

pub(super) fn expr_mentions_ident(expr: &Expr, name: &str) -> bool {
    let mut found = false;
    crate::hir_walk::walk_ast_expr_idents(expr, &mut |id, _| {
        if id == name {
            found = true;
        }
    });
    found
}

pub(super) fn unruled_base(ty: &Type) -> Type {
    match ty.peel_alias() {
        Type::Option(inner) => Type::Option(Box::new(unruled_base(inner))),
        Type::List(elem) => Type::List(Box::new(unruled_base(elem))),
        Type::View(elem) => Type::View(Box::new(unruled_base(elem))),
        Type::Array { len, elem } => Type::Array {
            len: *len,
            elem: Box::new(unruled_base(elem)),
        },
        other => other.clone(),
    }
}

/// Carries the types this pass decided into the next one; true when the body must be checked again.
/// A `None` or `list()` still undecided may be waiting on a `for` range, so those then become `int`.
pub(super) fn record_decided_locals(
    ctx: &FnContext,
    predecided: &mut HashMap<Span, (Type, Span)>,
    decider_spans: &mut Vec<Span>,
) -> bool {
    let mut changed = false;
    for pend in ctx.pending_locals.values() {
        if let Some((ty, use_span)) = &pend.decided
            && predecided.get(&pend.decl_span).map(|(t, _)| t) != Some(ty)
        {
            predecided.insert(pend.decl_span, (ty.clone(), *use_span));
            if let Some(ds) = pend.decider_span {
                decider_spans.push(ds);
            }
            changed = true;
        }
    }
    let waiting = ctx.pending_locals.values().any(|p| {
        p.decided.is_none()
            && matches!(p.kind, PendingKind::NoneLit | PendingKind::RemovedEmptyList)
    });
    if changed || !waiting {
        return changed;
    }
    for pend in ctx.pending_locals.values() {
        if pend.decided.is_none() && pend.kind == PendingKind::ForRangeLit {
            predecided.insert(pend.decl_span, (Type::Int(IntKind::Int), pend.decl_span));
            changed = true;
        }
    }
    changed
}

impl<'a> Checker<'a> {
    pub(super) fn is_removed_empty_list_call(&mut self, expr: &Expr, ctx: &FnContext) -> bool {
        let e = strip_parens(expr);
        let ExprKind::Call { callee, args } = &e.kind else {
            return false;
        };
        if !args.is_empty() {
            return false;
        }
        let ExprKind::Ident(id) = &callee.kind else {
            return false;
        };
        if id.name != "list" {
            return false;
        }
        ctx.lookup("list").is_none()
            && !ctx.outer_locals.contains_key("list")
            && !self.fn_map.contains_key("list")
            && !self.struct_map.contains_key("list")
            && !self.enum_map.contains_key("list")
            && !self.const_map.contains_key("list")
            && !self.global_map.contains_key("list")
            && self
                .core_exports()
                .is_none_or(|c| !c.fns.contains_key("list"))
    }

    pub(super) fn decided_type_for_pending(
        &self,
        kind: PendingKind,
        expected: &Type,
        allow_lift: bool,
    ) -> Option<Type> {
        if expected.is_error() || expected.is_never() || !self.all_type_params_in_scope(expected) {
            return None;
        }
        match kind {
            PendingKind::IntLit => {
                let target = if allow_lift {
                    peel_lift_target(expected)
                } else {
                    expected
                };
                match target.peel_alias() {
                    Type::Int(k) => Some(Type::Int(*k)),
                    _ => None,
                }
            }
            PendingKind::ForRangeLit => {
                let target = if allow_lift {
                    peel_lift_target(expected)
                } else {
                    expected
                };
                match target.peel_alias() {
                    Type::Int(k) if !IntKind::Int.can_widen_to(*k) => Some(Type::Int(*k)),
                    _ => None,
                }
            }
            PendingKind::FloatLit => {
                let target = if allow_lift {
                    peel_lift_target(expected)
                } else {
                    expected
                };
                match target.peel_alias() {
                    Type::Float(k) => Some(Type::Float(*k)),
                    _ => None,
                }
            }
            PendingKind::NoneLit => {
                let opt = if allow_lift {
                    peel_for_none(expected)?
                } else {
                    expected.peel_alias()
                };
                match opt.peel_alias() {
                    Type::Option(inner) if !inner.is_error() => {
                        Some(Type::Option(Box::new(unruled_base(inner))))
                    }
                    _ => None,
                }
            }
            PendingKind::RemovedEmptyList => {
                let target = if allow_lift {
                    peel_lift_target(expected)
                } else {
                    expected
                };
                match target.peel_alias() {
                    Type::List(el) | Type::View(el) if !el.is_error() => {
                        Some(Type::List(Box::new(unruled_base(el))))
                    }
                    _ => None,
                }
            }
        }
    }

    pub(super) fn note_local_use_expected(
        &self,
        lid: LocalId,
        expected: &Type,
        use_span: Span,
        allow_lift: bool,
        ctx: &mut FnContext,
    ) {
        self.note_local_use_expected_with_decider(lid, expected, use_span, allow_lift, None, ctx);
    }

    pub(super) fn note_local_use_expected_with_decider(
        &self,
        lid: LocalId,
        expected: &Type,
        use_span: Span,
        allow_lift: bool,
        decider_span: Option<Span>,
        ctx: &mut FnContext,
    ) {
        if let Some(pend) = ctx.pending_locals.get(&lid)
            && pend.decided.is_none()
            && let Some(ty) = self.decided_type_for_pending(pend.kind, expected, allow_lift)
            && let Some(p) = ctx.pending_locals.get_mut(&lid)
        {
            p.decided = Some((ty, use_span));
            p.decider_span = decider_span;
        }

        if !self.suppress_lit_conv_hint
            && let Some(cand) = ctx.redundant_decl_candidates.get(&lid)
            && cand.matched.is_none()
        {
            if self.suppress_lit_conv_hint {
                // This use takes its type from the local, so only a default type can be left out.
                let is_default = matches!(
                    cand.kind,
                    RedundantDeclKind::IntLitConv(IntKind::Int)
                        | RedundantDeclKind::FloatLitConv(FloatKind::F64)
                );
                if !is_default && let Some(c) = ctx.redundant_decl_candidates.get_mut(&lid) {
                    c.matched = Some(false);
                }
                return;
            }
            let pkind = match cand.kind {
                RedundantDeclKind::IntLitConv(_) => PendingKind::IntLit,
                RedundantDeclKind::FloatLitConv(_) => PendingKind::FloatLit,
            };
            if let Some(decided_ty) = self.decided_type_for_pending(pkind, expected, allow_lift) {
                let matches = decided_ty == cand.explicit_ty;
                if let Some(c) = ctx.redundant_decl_candidates.get_mut(&lid) {
                    c.matched = Some(matches);
                }
            }
        }
    }

    pub(super) fn note_local_binary_use(
        &self,
        lid: LocalId,
        other_ty: &Type,
        use_span: Span,
        other_span: Span,
        allow_lift: bool,
        ctx: &mut FnContext,
    ) {
        if let Some(pend) = ctx.pending_locals.get(&lid)
            && pend.kind == PendingKind::ForRangeLit
            && let Type::Int(k) = other_ty.peel_alias()
            && IntKind::common_widened(IntKind::Int, *k).is_some()
        {
            return;
        }
        self.note_local_use_expected_with_decider(
            lid,
            other_ty,
            use_span,
            allow_lift,
            Some(other_span),
            ctx,
        );
    }

    pub(super) fn note_list_local_elem_use(
        &self,
        lid: LocalId,
        elem_ty: &Type,
        use_span: Span,
        ctx: &mut FnContext,
    ) {
        if elem_ty.is_error() || elem_ty.is_never() {
            return;
        }
        let list_ty = Type::List(Box::new(unruled_base(elem_ty)));
        self.note_local_use_expected(lid, &list_ty, use_span, false, ctx);
    }

    pub(super) fn detect_redundant_decl_candidate(
        &self,
        value: &Expr,
        hir_ty: &Type,
        has_elem_rule: bool,
    ) -> Option<RedundantDeclCandidate> {
        if hir_ty.is_error()
            || has_elem_rule
            || matches!(hir_ty, Type::Alias { .. } | Type::Distinct(_))
        {
            return None;
        }
        let e = strip_parens(value);
        match &e.kind {
            ExprKind::Call { callee, args } if args.len() == 1 && !args[0].mutable => {
                let ExprKind::Ident(id) = &callee.kind else {
                    return None;
                };
                let arg_expr = &args[0].value;
                let raw = self.slice(arg_expr.span).trim();
                if raw.is_empty()
                    || raw.contains(['\n', '\r'])
                    || self.slice(value.span).contains(['\n', '\r'])
                {
                    return None;
                }
                if let Some(k) = IntKind::from_name(&id.name)
                    && is_untyped_int_expr(arg_expr)
                    && *hir_ty == Type::Int(k)
                {
                    return Some(RedundantDeclCandidate {
                        kind: RedundantDeclKind::IntLitConv(k),
                        explicit_ty: Type::Int(k),
                        init_span: value.span,
                        replacement: raw.to_string(),
                        label: format!("removed redundant `{}(...)`", k.name()),
                        matched: None,
                    });
                }
                if let Some(fk) = FloatKind::from_name(&id.name)
                    && is_untyped_float_expr(arg_expr)
                    && *hir_ty == Type::Float(fk)
                {
                    return Some(RedundantDeclCandidate {
                        kind: RedundantDeclKind::FloatLitConv(fk),
                        explicit_ty: Type::Float(fk),
                        init_span: value.span,
                        replacement: raw.to_string(),
                        label: format!("removed redundant `{}(...)`", fk.name()),
                        matched: None,
                    });
                }
                None
            }
            _ => None,
        }
    }

    pub(super) fn finish_pending_locals(&mut self, ctx: &FnContext) {
        for pend in ctx.pending_locals.values() {
            if pend.decided.is_some() {
                continue;
            }
            match pend.kind {
                PendingKind::IntLit | PendingKind::ForRangeLit | PendingKind::FloatLit => {}
                PendingKind::NoneLit => {
                    self.errors.push(
                        SemaError::new(
                            "cannot tell what `Option` type `None` has here",
                            pend.init_span,
                        )
                        .with_code_fix(pend.init_span, "Option[int](None)")
                        .with_fix(
                            "give the type with `Option[T](None)`, or use it where an `Option[T]` is expected",
                        ),
                    );
                }
                PendingKind::RemovedEmptyList => {
                    self.errors.push(
                        SemaError::new("`list()` is no longer built in", pend.init_span)
                            .with_hint("write the element type: `[..]T{}`"),
                    );
                }
            }
        }
    }

    pub(super) fn emit_redundant_decl_hints(&mut self, ctx: &FnContext) {
        if self.checking_std_pkg.is_some() {
            return;
        }
        let mut cands: Vec<&RedundantDeclCandidate> =
            ctx.redundant_decl_candidates.values().collect();
        cands.sort_by_key(|c| c.init_span.start);
        for cand in cands {
            let should_emit = matches!(
                (cand.kind, cand.matched),
                (_, Some(true))
                    | (RedundantDeclKind::IntLitConv(IntKind::Int), None)
                    | (RedundantDeclKind::FloatLitConv(FloatKind::F64), None)
            );
            if !should_emit {
                continue;
            }
            let msg = match cand.kind {
                RedundantDeclKind::IntLitConv(k) => {
                    if cand.matched == Some(true) {
                        format!(
                            "`{}(...)` is not needed here; first use decides `{}`",
                            k.name(),
                            k.name()
                        )
                    } else {
                        format!(
                            "`{}(...)` is not needed here; integer literals default to `int`",
                            k.name()
                        )
                    }
                }
                RedundantDeclKind::FloatLitConv(fk) => {
                    if cand.matched == Some(true) {
                        format!(
                            "`{}(...)` is not needed here; first use decides `{}`",
                            fk.name(),
                            fk.name()
                        )
                    } else {
                        format!(
                            "`{}(...)` is not needed here; float literals default to `f64`",
                            fk.name()
                        )
                    }
                }
            };
            self.hints
                .push(SemaError::hint(msg, cand.init_span).with_safe_fix(
                    cand.init_span,
                    cand.replacement.clone(),
                    cand.label.clone(),
                ));
        }
    }

    pub(super) fn annotate_decided_local_errors(&mut self, err_start: usize, ctx: &FnContext) {
        if ctx.decided_local_uses.is_empty() {
            return;
        }
        let mut additions: Vec<(usize, Span, String)> = Vec::new();
        for (idx, err) in self.errors.iter().enumerate().skip(err_start) {
            if let Some((_, decided_ty, decide_span)) =
                ctx.decided_local_uses.iter().find(|(use_span, _, ds)| {
                    *use_span != *ds
                        && err.span.start <= use_span.start
                        && use_span.end <= err.span.end
                        && !err.secondary.iter().any(|(sp, _)| *sp == *ds)
                })
            {
                additions.push((
                    idx,
                    *decide_span,
                    format!(
                        "type `{}` decided from first use here",
                        self.type_name(decided_ty)
                    ),
                ));
            }
        }
        for (idx, decide_span, msg) in additions {
            self.errors[idx].secondary.push((decide_span, msg));
        }
    }
}
