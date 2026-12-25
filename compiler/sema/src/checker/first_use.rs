//! Types from first use for locals set from bare literals or `None`,
//! plus redundant-type hints for literal conversions (`spec/statements.md`).

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{Expr, ExprKind};

use crate::diagnostic::SemaError;
use crate::types::{EnumId, FloatKind, IntKind, LocalId, Type};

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
    pub(super) init_span: Span,
    pub(super) replacement: String,
    pub(super) label: String,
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
                        init_span: value.span,
                        replacement: raw.to_string(),
                        label: format!("removed redundant `{}(...)`", k.name()),
                    });
                }
                if let Some(fk) = FloatKind::from_name(&id.name)
                    && is_untyped_float_expr(arg_expr)
                    && *hir_ty == Type::Float(fk)
                {
                    return Some(RedundantDeclCandidate {
                        kind: RedundantDeclKind::FloatLitConv(fk),
                        init_span: value.span,
                        replacement: raw.to_string(),
                        label: format!("removed redundant `{}(...)`", fk.name()),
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

    /// Checks a function or `test` body until each local set from a bare literal has a type.
    /// `check` runs once per pass, with a new context from `new_ctx`. `errors` is the error set
    /// that the body itself fills, for a function returning `Result[T, _]`.
    pub(super) fn check_body_in_passes<R>(
        &mut self,
        errors: Option<EnumId>,
        new_ctx: &dyn Fn() -> FnContext,
        check: &mut dyn FnMut(&mut Self, &mut FnContext) -> R,
    ) -> (FnContext, R) {
        let err_start = self.errors.len();
        let (ctx, checked) = self.check_body_passes(errors, new_ctx, &HashSet::new(), check);
        self.finish_pending_locals(&ctx);
        self.annotate_decided_local_errors(err_start, &ctx);
        if self.errors.len() == err_start && self.checking_std_pkg.is_none() {
            let hints = self.redundant_decl_hints(errors, new_ctx, &ctx, check);
            self.hints.extend(hints);
        }
        (ctx, checked)
    }

    fn check_body_passes<R>(
        &mut self,
        errors: Option<EnumId>,
        new_ctx: &dyn Fn() -> FnContext,
        bare_decls: &HashSet<Span>,
        check: &mut dyn FnMut(&mut Self, &mut FnContext) -> R,
    ) -> (FnContext, R) {
        const MAX_PASSES: usize = 8;
        let mut predecided: HashMap<Span, (Type, Span)> = HashMap::new();
        let mut decider_spans: Vec<Span> = Vec::new();
        // Checking this body may load a std package, whose bodies then pass through here too.
        let outer_calls = std::mem::take(&mut self.undecided_calls);
        let mut pass = 1;
        loop {
            let err_len = self.errors.len();
            let hint_len = self.hints.len();
            let def_len = self.definitions.len();
            if let Some(eid) = errors {
                self.enum_defs[eid.0].variants.clear();
            }
            let mut ctx = new_ctx();
            ctx.predecided_locals.clone_from(&predecided);
            ctx.decider_spans.clone_from(&decider_spans);
            ctx.bare_decls.clone_from(bare_decls);
            self.undecided_calls.start_pass();
            let checked = check(self, &mut ctx);
            self.undecided_calls.in_body = false;
            let locals_changed = record_decided_locals(&ctx, &mut predecided, &mut decider_spans);
            // Locals first: in `m.set("a", n)` the type of `n` may have just changed.
            let changed = locals_changed || self.undecided_calls.record_pass(&mut decider_spans);
            let settled = !changed || pass >= MAX_PASSES;
            // No stand-in type may be left in a body that is kept.
            if settled && !self.undecided_calls.fail_waiting() {
                self.undecided_calls = outer_calls;
                return (ctx, checked);
            }
            self.errors.truncate(err_len);
            self.hints.truncate(hint_len);
            self.definitions.truncate(def_len);
            pass += 1;
        }
    }

    /// Hints for each `x := T(1)` that means the same as `x := 1`. The body is checked again with
    /// the conversion left out, so a hint is given only when every local keeps its type.
    fn redundant_decl_hints<R>(
        &mut self,
        errors: Option<EnumId>,
        new_ctx: &dyn Fn() -> FnContext,
        ctx: &FnContext,
        check: &mut dyn FnMut(&mut Self, &mut FnContext) -> R,
    ) -> Vec<SemaError> {
        // Trying one conversion at a time checks the body once for each.
        const MAX_SINGLE_TRIALS: usize = 16;
        let mut cands: Vec<(LocalId, &RedundantDeclCandidate)> = ctx
            .redundant_decl_candidates
            .iter()
            .map(|(&local, cand)| (local, cand))
            .collect();
        if cands.is_empty() {
            return Vec::new();
        }
        cands.sort_by_key(|(_, c)| c.init_span.start);
        let error_set = errors.map(|eid| self.enum_defs[eid.0].variants.clone());
        let mut means_the_same = |checker: &mut Self, bare: &HashSet<Span>| {
            let (err_len, hint_len, def_len) = (
                checker.errors.len(),
                checker.hints.len(),
                checker.definitions.len(),
            );
            let (trial, _) = checker.check_body_passes(errors, new_ctx, bare, check);
            checker.finish_pending_locals(&trial);
            let same = checker.errors.len() == err_len
                && trial.locals.len() == ctx.locals.len()
                && trial
                    .locals
                    .iter()
                    .zip(&ctx.locals)
                    .all(|(a, b)| a.ty == b.ty);
            checker.errors.truncate(err_len);
            checker.hints.truncate(hint_len);
            checker.definitions.truncate(def_len);
            same.then_some(trial)
        };
        // Two hints may each be right alone and wrong together, so the trials add up.
        let mut bare: HashSet<Span> = cands.iter().map(|(_, c)| c.init_span).collect();
        let mut accepted = means_the_same(self, &bare);
        if accepted.is_none() {
            bare.clear();
            if cands.len() > 1 && cands.len() <= MAX_SINGLE_TRIALS {
                for (_, cand) in &cands {
                    bare.insert(cand.init_span);
                    if let Some(trial) = means_the_same(self, &bare) {
                        accepted = Some(trial);
                    } else {
                        bare.remove(&cand.init_span);
                    }
                }
            }
        }
        if let (Some(eid), Some(variants)) = (errors, error_set) {
            self.enum_defs[eid.0].variants = variants;
        }
        let Some(trial) = accepted else {
            return Vec::new();
        };
        cands
            .into_iter()
            .filter(|(_, c)| bare.contains(&c.init_span))
            .map(|(local, cand)| {
                let (name, literals) = match cand.kind {
                    RedundantDeclKind::IntLitConv(k) => (k.name(), "integer"),
                    RedundantDeclKind::FloatLitConv(k) => (k.name(), "float"),
                };
                let why = if trial.decided_from_use.contains_key(&local) {
                    format!("first use decides `{name}`")
                } else {
                    format!("{literals} literals default to `{name}`")
                };
                SemaError::hint(
                    format!("`{name}(...)` is not needed here; {why}"),
                    cand.init_span,
                )
                .with_safe_fix(
                    cand.init_span,
                    cand.replacement.clone(),
                    cand.label.clone(),
                )
            })
            .collect()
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
