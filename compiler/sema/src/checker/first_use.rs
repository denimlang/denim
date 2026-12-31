//! Types from first use for locals set from `None` (`spec/statements.md`). A number local
//! takes its type from its own line; where that breaks a body written for the earlier rule,
//! the earlier rule is run on the side to name the type to write.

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

impl PendingKind {
    pub(super) fn is_number(self) -> bool {
        matches!(self, Self::IntLit | Self::FloatLit | Self::ForRangeLit)
    }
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
                .and_then(|lid| ctx.pending_locals.get(&lid))
                .is_some_and(|pending| ctx.takes_type_from_use(pending))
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

/// The numbers whose type from a later use is not the one their own line gives.
fn changed_numbers(decided: Vec<PendingLocal>) -> Vec<PendingLocal> {
    let mut numbers: Vec<PendingLocal> = decided
        .into_iter()
        .filter(|p| {
            let own_line = match p.kind {
                PendingKind::IntLit | PendingKind::ForRangeLit => Type::Int(IntKind::Int),
                PendingKind::FloatLit => Type::Float(FloatKind::F64),
                PendingKind::NoneLit | PendingKind::RemovedEmptyList => return false,
            };
            p.decided.as_ref().is_some_and(|(ty, _)| *ty != own_line)
        })
        .collect();
    numbers.sort_by_key(|p| p.decl_span.start);
    numbers.dedup_by_key(|p| p.decl_span);
    numbers
}

/// Carries the types this pass decided into the next one; true when the body must be checked again.
/// A `None` or `list()` still undecided may be waiting on a `for` range, so those then become `int`.
pub(super) fn record_decided_locals(
    ctx: &FnContext,
    predecided: &mut HashMap<Span, (Type, Span)>,
    decider_spans: &mut Vec<Span>,
    decided: &mut Vec<PendingLocal>,
) -> bool {
    let mut changed = false;
    for pend in ctx.pending_locals.values() {
        if let Some((ty, use_span)) = &pend.decided
            && predecided.get(&pend.decl_span).map(|(t, _)| t) != Some(ty)
        {
            predecided.insert(pend.decl_span, (ty.clone(), *use_span));
            decided.push(pend.clone());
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
            && ctx.takes_type_from_use(pend)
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
        let (ctx, checked) = self.check_body_passes(errors, new_ctx, None, &mut Vec::new(), check);
        self.finish_pending_locals(&ctx);
        self.annotate_decided_local_errors(err_start, &ctx);
        if self.errors.len() > err_start {
            self.name_number_types(err_start, errors, new_ctx, check);
        }
        (ctx, checked)
    }

    fn check_body_passes<R>(
        &mut self,
        errors: Option<EnumId>,
        new_ctx: &dyn Fn() -> FnContext,
        numbers_from_use: Option<&HashSet<Span>>,
        decided: &mut Vec<PendingLocal>,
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
            ctx.numbers_from_use = numbers_from_use.cloned();
            self.undecided_calls.start_pass();
            let checked = check(self, &mut ctx);
            self.undecided_calls.in_body = false;
            let locals_changed =
                record_decided_locals(&ctx, &mut predecided, &mut decider_spans, decided);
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

    /// A number local used to take its type from a later line. Where the body fails only
    /// because it no longer does, those errors give way to one for each such local, with the
    /// type written where the local is set.
    fn name_number_types<R>(
        &mut self,
        err_start: usize,
        errors: Option<EnumId>,
        new_ctx: &dyn Fn() -> FnContext,
        check: &mut dyn FnMut(&mut Self, &mut FnContext) -> R,
    ) {
        let found = self.errors.split_off(err_start);
        let error_set = errors.map(|eid| self.enum_defs[eid.0].variants.clone());
        // What this body gives when the numbers in `own_line` alone keep their own type.
        let mut try_from_use = |checker: &mut Self, own_line: &HashSet<Span>| {
            let (hint_len, def_len) = (checker.hints.len(), checker.definitions.len());
            let mut decided = Vec::new();
            let (trial, _) =
                checker.check_body_passes(errors, new_ctx, Some(own_line), &mut decided, check);
            checker.finish_pending_locals(&trial);
            checker.annotate_decided_local_errors(err_start, &trial);
            checker.hints.truncate(hint_len);
            checker.definitions.truncate(def_len);
            (checker.errors.split_off(err_start), decided)
        };
        let (left, decided) = try_from_use(self, &HashSet::new());
        let numbers = changed_numbers(decided);
        let same_place = |a: &SemaError, b: &SemaError| a.span == b.span;
        // The earlier rule must take errors away and bring none of its own. An error it
        // keeps may not be about one of these numbers: then no single type would fix them.
        let about_a_number = |error: &SemaError| {
            let uses = numbers.iter().filter_map(|n| n.decided.as_ref());
            uses.into_iter()
                .any(|(_, used)| error.secondary.iter().any(|(at, _)| at == used))
        };
        let explains = !numbers.is_empty()
            && left.len() < found.len()
            && left
                .iter()
                .all(|l| !about_a_number(l) && found.iter().any(|f| same_place(f, l)));
        let mut needed = Vec::new();
        if explains {
            for number in &numbers {
                let (without, _) = try_from_use(self, &HashSet::from([number.decl_span]));
                if without.len() > left.len() {
                    needed.push(number.clone());
                }
            }
            if needed.is_empty() {
                needed = numbers;
            }
        }
        if let (Some(eid), Some(variants)) = (errors, error_set) {
            self.enum_defs[eid.0].variants = variants;
        }
        if !explains {
            self.errors.extend(found);
            return;
        }
        self.errors.extend(
            found
                .into_iter()
                .filter(|f| left.iter().any(|l| same_place(f, l))),
        );
        for number in &needed {
            let error = self.number_type_error(number);
            self.errors.push(error);
        }
    }

    fn number_type_error(&self, number: &PendingLocal) -> SemaError {
        let (ty, use_span) = number.decided.as_ref().expect("only decided numbers");
        let ty_name = self.type_name(ty);
        let name = self.slice(number.decl_span);
        let written = self.slice(number.init_span);
        // A `for` range states the type on its first end.
        let (own_type, replacement) = match written.split_once("..") {
            Some((start, end)) if number.kind == PendingKind::ForRangeLit => {
                ("int", format!("{ty_name}({start})..{end}"))
            }
            _ if number.kind == PendingKind::FloatLit => ("f64", format!("{ty_name}({written})")),
            _ => ("int", format!("{ty_name}({written})")),
        };
        SemaError::new(
            format!(
                "`{name}` is `{own_type}` from the line that sets it, but is used as `{ty_name}`"
            ),
            *use_span,
        )
        .with_secondary(number.decl_span, format!("write `{ty_name}` here"))
        .with_safe_fix(
            number.init_span,
            replacement,
            format!("wrote the type `{ty_name}` of `{name}`"),
        )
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
