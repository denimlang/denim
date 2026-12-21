//! Option/Result value lifting and `if`/`switch` arm type joining.

use denim_syntax::Span;
use denim_syntax::ast::{Expr, ExprKind};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind};
use crate::types::Type;

use super::Checker;
use super::coerce::CoerceOutcome;
use super::context::FnContext;
use super::expr::hir_error;

/// Intermediate state for one value arm of an `if ... then ... else` or value `switch`
/// when no outer expected type was supplied and arms may join to `Option` or `Result`.
pub(super) enum PendingArm {
    Concrete(HirExpr),
    None(Span),
    Err { arg: HirExpr, span: Span },
    Ok { arg: Option<HirExpr>, span: Span },
    Error(Span),
}

#[derive(Default)]
pub(super) struct ArmErrorFlags {
    pub(super) none_err: bool,
    pub(super) err_err: bool,
    pub(super) ok_err: bool,
}

/// Peels `Option` and non-void `Result` wrappers to expose the inner target type for
/// untyped literals, arrays, lists, refs, weaks, and closures. Preserves inner aliases.
pub(super) fn peel_lift_target(ty: &Type) -> &Type {
    let mut cur = ty;
    loop {
        match cur.peel_alias() {
            Type::Option(inner) => cur = inner,
            Type::Result { ok, .. } if *ok.peel_alias() != Type::Void => cur = ok,
            _ => return cur,
        }
    }
}

/// Finds the outermost `Option[...]` reachable through non-void `Result` wrappers.
/// `None` fits an `Option[Option[T]]` as the outer one, and lifts into `Result[Option[T], E]`.
pub(super) fn peel_for_none(ty: &Type) -> Option<&Type> {
    let mut cur = ty;
    loop {
        match cur.peel_alias() {
            Type::Option(_) => return Some(cur),
            Type::Result { ok, .. } if *ok.peel_alias() != Type::Void => cur = ok,
            _ => return None,
        }
    }
}

/// Finds the payload type `T` of the outermost `Option[T]` reachable through non-void `Result`.
pub(super) fn peel_for_some(ty: &Type) -> Option<&Type> {
    let mut cur = ty;
    loop {
        match cur.peel_alias() {
            Type::Option(inner) => return Some(inner),
            Type::Result { ok, .. } if *ok.peel_alias() != Type::Void => cur = ok,
            _ => return None,
        }
    }
}

/// Finds `(ok, err)` of the outermost `Result[T, E]` reachable through `Option` wrappers.
pub(super) fn peel_for_ok(ty: &Type) -> Option<(&Type, &Type)> {
    let mut cur = ty;
    loop {
        match cur.peel_alias() {
            Type::Result { ok, err } => return Some((ok, err)),
            Type::Option(inner) => cur = inner,
            _ => return None,
        }
    }
}

pub(super) fn is_result_void(ty: &Type) -> bool {
    matches!(ty.peel_alias(), Type::Result { ok, .. } if *ok.peel_alias() == Type::Void)
}

pub(super) fn is_opt_or_res(ty: &Type) -> bool {
    matches!(ty.peel_alias(), Type::Option(_) | Type::Result { .. })
}

/// Returns true if `expr` (or any arm of a top-level `if`/`switch` expression) is a bare
/// `None` identifier or `Err(...)` call, so removing a surrounding `Some(...)`/`Ok(...)`
/// would change which layer `None` binds to or attempt to lift `Err(...)`.
pub(super) fn expr_has_top_level_wrapper(expr: &Expr, name: &str) -> bool {
    match unwrap_groups(expr).kind {
        ExprKind::Ident(ref id) => id.name == name,
        ExprKind::Call { ref callee, .. } => {
            matches!(&unwrap_groups(callee).kind, ExprKind::Ident(id) if id.name == name)
        }
        ExprKind::If(ref ie) => {
            ie.branches
                .iter()
                .any(|b| expr_has_top_level_wrapper(&b.value, name))
                || expr_has_top_level_wrapper(&ie.else_expr, name)
        }
        ExprKind::Switch(ref sw) => sw.cases.iter().any(|c| match &c.body {
            denim_syntax::ast::SwitchCaseBody::Expr(e) => expr_has_top_level_wrapper(e, name),
            denim_syntax::ast::SwitchCaseBody::Stmts(_) => false,
        }),
        _ => false,
    }
}

fn unwrap_groups(mut expr: &Expr) -> &Expr {
    while let ExprKind::Group(inner) = &expr.kind {
        expr = inner;
    }
    expr
}

impl<'a> Checker<'a> {
    /// Returns true if a value of type `from` can assign, widen, coerce, or lift
    /// through any depth of `Option`/`Result` into `to`.
    pub(super) fn can_lift_to(&self, from: &Type, to: &Type) -> bool {
        if from.is_error() || to.is_error() || from.is_never() || self.can_assign_or_widen(from, to)
        {
            return true;
        }
        if *from.peel_alias() == Type::Void {
            return false;
        }
        match to.peel_alias() {
            Type::Option(inner) => self.can_lift_to(from, inner),
            Type::Result { ok, .. } if *ok.peel_alias() != Type::Void => self.can_lift_to(from, ok),
            _ => false,
        }
    }

    /// Lifts `expr` into an expected `Option[T]` or non-void `Result[T, E]` when `expr`
    /// is not already of `expected` and can coerce/lift into `T`. `Err` and `void` never lift.
    pub(super) fn try_lift_into_expected(
        &mut self,
        expr: HirExpr,
        expected: &Type,
    ) -> CoerceOutcome {
        if matches!(expr.kind, HirExprKind::ResultErr(_)) || *expr.ty.peel_alias() == Type::Void {
            return CoerceOutcome::Unchanged(expr);
        }
        if let Some(hidden_name) = self.hidden_cast_type_name(&expr.ty)
            && Self::is_hidden_builtin_callable(&hidden_name)
            && self.hidden_builtin_type_decl(&hidden_name).is_some()
            && (matches!(expr.kind, HirExprKind::DistinctCast(_))
                || self
                    .slice(expr.span)
                    .trim_start()
                    .strip_prefix(hidden_name.as_str())
                    .is_some_and(|rest| rest.trim_start().starts_with('(')))
        {
            return CoerceOutcome::Unchanged(expr);
        }
        match expected.peel_alias() {
            Type::Option(inner) if self.can_lift_to(&expr.ty, inner) => {
                let span = expr.span;
                let inner_coerced = self.coerce_or_error(expr, inner);
                CoerceOutcome::Handled(HirExpr {
                    kind: HirExprKind::OptionSome(Box::new(inner_coerced)),
                    ty: expected.clone(),
                    span,
                })
            }
            Type::Result { ok, .. }
                if *ok.peel_alias() != Type::Void && self.can_lift_to(&expr.ty, ok) =>
            {
                let span = expr.span;
                let ok_coerced = self.coerce_or_error(expr, ok);
                CoerceOutcome::Handled(HirExpr {
                    kind: HirExprKind::ResultOk(Some(Box::new(ok_coerced))),
                    ty: expected.clone(),
                    span,
                })
            }
            _ => CoerceOutcome::Unchanged(expr),
        }
    }

    /// Checks one arm of an unhinted `if ... then ... else` or value `switch`, deferring
    /// bare `None`, `Err(...)`, and `Ok(...)` until all arms are seen and joined.
    pub(super) fn check_joinable_arm(
        &mut self,
        expr: &Expr,
        hint: &mut Option<Type>,
        ctx: &mut FnContext,
    ) -> PendingArm {
        let inner = unwrap_groups(expr);
        if let ExprKind::Ident(id) = &inner.kind
            && id.name == "None"
            && self.is_prelude_ident_unshadowed("None", ctx)
        {
            return PendingArm::None(expr.span);
        }
        if let ExprKind::Call { callee, args } = &inner.kind
            && let ExprKind::Ident(id) = &callee.kind
        {
            if id.name == "Err" && self.is_prelude_ident_unshadowed("Err", ctx) {
                return self.check_pending_err_arm(args, expr.span, ctx);
            }
            if id.name == "Ok" && self.is_prelude_ident_unshadowed("Ok", ctx) {
                return self.check_pending_ok_arm(args, expr.span, ctx);
            }
        }
        let checked = self.check_expr(expr, hint.as_ref(), ctx);
        if !checked.ty.is_error() && !checked.ty.is_never() {
            match hint {
                None => *hint = Some(checked.ty.clone()),
                Some(cur) if is_opt_or_res(&checked.ty) && self.can_lift_to(cur, &checked.ty) => {
                    *hint = Some(checked.ty.clone());
                }
                _ => {}
            }
        }
        PendingArm::Concrete(checked)
    }

    fn is_prelude_ident_unshadowed(&self, name: &str, ctx: &FnContext) -> bool {
        ctx.lookup(name).is_none()
            && !self.const_map.contains_key(name)
            && !self.global_map.contains_key(name)
            && !self.fn_map.contains_key(name)
            && self.hidden_builtin_type_decl(name).is_none()
    }

    fn check_pending_err_arm(
        &mut self,
        args: &[denim_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> PendingArm {
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`Err` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix("write `Err(<error>)`"),
            );
            return PendingArm::Error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`Err` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `Err({})`", self.slice(arg.value.span))),
            );
        }
        let raw = self.check_expr(&arg.value, None, ctx);
        PendingArm::Err { arg: raw, span }
    }

    fn check_pending_ok_arm(
        &mut self,
        args: &[denim_syntax::ast::CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> PendingArm {
        if args.is_empty() {
            return PendingArm::Ok { arg: None, span };
        }
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`Ok` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix("write `Ok(<value>)`"),
            );
            return PendingArm::Error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`Ok` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `Ok({})`", self.slice(arg.value.span))),
            );
        }
        let raw = self.check_expr(&arg.value, None, ctx);
        PendingArm::Ok {
            arg: Some(raw),
            span,
        }
    }

    /// Computes the joined result type across all arms of an unhinted `if` or value `switch`.
    pub(super) fn join_pending_arms<'b>(
        &self,
        arms: impl IntoIterator<Item = &'b PendingArm>,
    ) -> Option<Type> {
        let mut joined: Option<Type> = None;
        let mut saw_none = false;
        let mut saw_err: Option<Type> = None;
        let mut saw_ok: Option<Type> = None;

        for arm in arms {
            match arm {
                PendingArm::Concrete(e) if !e.ty.is_error() && !e.ty.is_never() => match &joined {
                    None => joined = Some(e.ty.clone()),
                    Some(cur) if is_opt_or_res(&e.ty) && self.can_lift_to(cur, &e.ty) => {
                        joined = Some(e.ty.clone());
                    }
                    Some(cur) if cur.ptr_inner().is_some() => {
                        if let Some((c_in, c_mut)) = cur.ptr_inner() {
                            if let Some((e_in, e_mut)) = e.ty.ptr_inner() {
                                if c_in == e_in && c_mut != e_mut {
                                    joined = Some(Type::Ptr(Box::new(c_in.clone())));
                                }
                            } else if !is_opt_or_res(&e.ty) {
                                joined = Some(c_in.clone());
                            }
                        }
                    }
                    _ => {}
                },
                PendingArm::None(_) => saw_none = true,
                PendingArm::Err { arg, .. } if !arg.ty.is_error() && saw_err.is_none() => {
                    saw_err = Some(arg.ty.clone());
                }
                PendingArm::Ok { arg, .. } if saw_ok.is_none() => {
                    let ok_ty = match arg {
                        Some(e) if !e.ty.is_error() => e.ty.clone(),
                        Some(_) => continue,
                        None => Type::Void,
                    };
                    saw_ok = Some(ok_ty);
                }
                _ => {}
            }
        }

        if saw_none {
            if let Some(j) = &joined {
                if peel_for_none(j).is_none() && *j.peel_alias() != Type::Void {
                    joined = Some(Type::Option(Box::new(j.clone())));
                }
            } else if let Some(ok_ty) = &saw_ok
                && peel_for_none(ok_ty).is_none()
                && *ok_ty.peel_alias() != Type::Void
            {
                saw_ok = Some(Type::Option(Box::new(ok_ty.clone())));
            }
        }

        if let Some(err_ty) = saw_err {
            if let Some(j) = &joined {
                if !matches!(j.peel_alias(), Type::Result { .. }) {
                    joined = Some(Type::Result {
                        ok: Box::new(j.clone()),
                        err: Box::new(err_ty),
                    });
                }
            } else if let Some(ok_ty) = saw_ok {
                joined = Some(Type::Result {
                    ok: Box::new(ok_ty),
                    err: Box::new(err_ty),
                });
            }
        }

        joined
    }

    /// Finalizes one `PendingArm` against the joined result type.
    pub(super) fn finalize_pending_arm(
        &mut self,
        arm: PendingArm,
        joined: Option<&Type>,
        flags: &mut ArmErrorFlags,
    ) -> HirExpr {
        match arm {
            PendingArm::Error(span) => hir_error(span),
            PendingArm::Concrete(e) => {
                if e.ty.is_error() || e.ty.is_never() {
                    return e;
                }
                match joined {
                    Some(target) if !target.is_error() => {
                        if let Type::Ptr(t_in) = target.peel_alias()
                            && let Type::MutPtr(e_in) = e.ty.peel_alias().clone()
                            && t_in == &e_in
                        {
                            let span = e.span;
                            let deref = HirExpr {
                                kind: HirExprKind::Deref(Box::new(e)),
                                ty: *e_in,
                                span,
                            };
                            HirExpr {
                                kind: HirExprKind::AddrOf {
                                    place: Box::new(deref),
                                    mutable: false,
                                },
                                ty: target.clone(),
                                span,
                            }
                        } else if !Self::type_expects_ptr(target) && e.ty.is_ptr() {
                            let derefed = self.auto_deref_ptr(e);
                            self.coerce_or_error(derefed, target)
                        } else {
                            self.coerce_or_error(e, target)
                        }
                    }
                    _ => e,
                }
            }
            PendingArm::None(span) => {
                if let Some(target) = joined
                    && let Some(opt_ty) = peel_for_none(target)
                {
                    let none_expr = HirExpr {
                        kind: HirExprKind::OptionNone,
                        ty: opt_ty.clone(),
                        span,
                    };
                    return self.coerce_or_error(none_expr, target);
                }
                if !flags.none_err {
                    flags.none_err = true;
                    self.errors.push(
                        SemaError::new("cannot tell what `Option` type `None` has here", span)
                            .with_code_fix(span, "Option[int](None)")
                            .with_fix(
                                "give the type with `Option[T](None)`, or use `None` where an `Option[T]` is expected",
                            ),
                    );
                }
                hir_error(span)
            }
            PendingArm::Err { arg, span } => {
                if let Some(target) = joined
                    && let Type::Result { err, .. } = target.peel_alias()
                {
                    let val = self.coerce_or_error(arg, err);
                    return HirExpr {
                        kind: HirExprKind::ResultErr(Box::new(val)),
                        ty: target.clone(),
                        span,
                    };
                }
                if !flags.err_err {
                    flags.err_err = true;
                    if let Some(target) = joined
                        && peel_for_ok(target).is_some()
                    {
                        self.errors.push(
                            SemaError::new("`Err` does not lift into `Option`", span)
                                .with_fix("write `Some(Err(...))`"),
                        );
                    } else if !joined.is_some_and(Type::is_error) {
                        self.errors.push(
                            SemaError::new("cannot tell the success type for `Err` here", span)
                                .with_fix(
                                    "use `Err(...)` where a `Result[T, E]` is expected, such as a function returning `-> Result[T, E]`",
                                ),
                        );
                    }
                }
                hir_error(span)
            }
            PendingArm::Ok { arg, span } => self.finalize_pending_ok(arg, span, joined, flags),
        }
    }

    fn finalize_pending_ok(
        &mut self,
        arg: Option<HirExpr>,
        span: Span,
        joined: Option<&Type>,
        flags: &mut ArmErrorFlags,
    ) -> HirExpr {
        if let Some(target) = joined
            && let Some((ok, err)) = peel_for_ok(target)
        {
            let res_ty = Type::Result {
                ok: Box::new(ok.clone()),
                err: Box::new(err.clone()),
            };
            let ok_expr = match (arg, *ok.peel_alias() == Type::Void) {
                (None, true) => HirExpr {
                    kind: HirExprKind::ResultOk(None),
                    ty: res_ty,
                    span,
                },
                (Some(_), true) => {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`Ok()` takes no arguments for `Result[void, {}]`, but got 1",
                                self.type_name(err)
                            ),
                            span,
                        )
                        .with_fix("write `Ok()`"),
                    );
                    return hir_error(span);
                }
                (None, false) => {
                    self.errors.push(
                        SemaError::new("`Ok` takes 1 argument, but got 0", span)
                            .with_fix(format!("write `Ok(<{}>)`", self.type_name(ok))),
                    );
                    return hir_error(span);
                }
                (Some(raw), false) => {
                    let val = self.coerce_or_error(raw, ok);
                    HirExpr {
                        kind: HirExprKind::ResultOk(Some(Box::new(val))),
                        ty: res_ty,
                        span,
                    }
                }
            };
            return self.coerce_or_error(ok_expr, target);
        }
        if !flags.ok_err {
            flags.ok_err = true;
            if joined.is_some_and(Type::is_error) {
                return hir_error(span);
            }
            self.errors.push(
                SemaError::new("cannot tell the error type for `Ok` here", span).with_fix(
                    "use `Ok(...)` where a `Result[T, E]` is expected, such as a function returning `-> Result[T, E]`",
                ),
            );
        }
        hir_error(span)
    }
}
