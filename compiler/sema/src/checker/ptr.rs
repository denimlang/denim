//! Type checking for `Ptr[T]` and `MutPtr[T]` pointers.

use denim_syntax::Span;
use denim_syntax::ast::{CallArg, Expr, ExprKind, ParamMode, UnaryOp};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirField, HirPattern, HirSwitch, HirSwitchCase,
    contains_mut_ptr, is_copy_type, is_view_type,
};
use crate::types::Type;

use super::Checker;
use super::context::{FnContext, LocalOrigin};
use super::expr::hir_error;
use super::types::contains_capability;

impl<'a> Checker<'a> {
    /// Rejects returning a struct that holds a `MutPtr`, alone or inside an `Option` or `Result`.
    /// The prover does not follow such a pointer out of the call, so it would keep stale facts
    /// about the place it points to.
    pub(super) fn check_no_writable_view_struct_returned(&mut self, ret_ty: &Type, span: Span) {
        match ret_ty.peel_alias() {
            Type::Option(inner) => self.check_no_writable_view_struct_returned(inner, span),
            Type::Result { ok, err } => {
                self.check_no_writable_view_struct_returned(ok, span);
                self.check_no_writable_view_struct_returned(err, span);
            }
            Type::Struct(_)
                if contains_mut_ptr(
                    ret_ty,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) =>
            {
                let name = self.type_name(ret_ty);
                self.errors.push(
                    SemaError::new(
                        format!("cannot return `{name}`, because it holds a `MutPtr`"),
                        span,
                    )
                    .with_fix(format!(
                        "build `{name}` where it is used, or return one `MutPtr[T]`"
                    )),
                );
            }
            _ => {}
        }
    }

    /// Checks `Ptr(place)` or `MutPtr(place)`.
    pub(super) fn check_ptr_ctor_call(
        &mut self,
        mutable: bool,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let ctor_name = if mutable { "MutPtr" } else { "Ptr" };
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`{ctor_name}` takes 1 argument, got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `{ctor_name}(place)`")),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            let arg_text = self.slice(arg.value.span).to_string();
            let fix = format!("{ctor_name}({arg_text})");
            self.errors.push(
                SemaError::new(
                    format!("`{ctor_name}` does not take `mut` on its argument"),
                    arg.span,
                )
                .with_code_fix(span, fix),
            );
        }
        let hir_place = self.check_expr(&arg.value, None, ctx);
        if hir_place.ty.is_error() || hir_place.ty.is_never() {
            return hir_error(span);
        }
        if !self.check_borrowable_place(&hir_place, mutable, arg.value.span, ctx) {
            return hir_error(span);
        }
        let ptr_ty = if mutable {
            Type::MutPtr(Box::new(hir_place.ty.clone()))
        } else {
            Type::Ptr(Box::new(hir_place.ty.clone()))
        };
        if let Some(exp) = expected
            && (!mutable || ctx.mut_prefix_allowed_span == Some(span))
            && self.expected_already_wants_ptr(exp, mutable, &hir_place.ty)
        {
            let arg_text = self.slice(arg.value.span).to_string();
            let replacement = if mutable {
                format!("mut {arg_text}")
            } else {
                arg_text
            };
            self.hints.push(
                SemaError::hint(
                    format!("`{ctor_name}(...)` is not needed when a pointer is already expected"),
                    span,
                )
                .with_safe_fix(
                    span,
                    replacement,
                    format!("removed redundant `{ctor_name}(...)`"),
                ),
            );
        }
        HirExpr {
            kind: HirExprKind::AddrOf {
                place: Box::new(hir_place),
                mutable,
            },
            ty: ptr_ty,
            span,
        }
    }

    fn expected_already_wants_ptr(&self, expected: &Type, mutable: bool, inner_ty: &Type) -> bool {
        match expected.peel_alias() {
            Type::Ptr(t) => !mutable && **t == *inner_ty,
            Type::MutPtr(t) => mutable && **t == *inner_ty,
            Type::Option(inner) => self.expected_already_wants_ptr(inner, mutable, inner_ty),
            Type::Result { ok, .. } => self.expected_already_wants_ptr(ok, mutable, inner_ty),
            _ => false,
        }
    }

    /// Checks `Ptr.same(a, b)` for pointer identity comparison.
    pub(super) fn check_ptr_same_call(
        &mut self,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 2 {
            self.errors.push(
                SemaError::new(
                    format!("`Ptr.same` takes 2 arguments, but got {}", args.len()),
                    span,
                )
                .with_fix("write `Ptr.same(a, b)`"),
            );
            return hir_error(span);
        }
        for a in args {
            if a.mutable {
                self.errors.push(
                    SemaError::new("`Ptr.same` only reads its arguments", a.span)
                        .with_fix("remove `mut`"),
                );
            }
        }
        let lhs = self.check_expr(&args[0].value, None, ctx);
        let rhs = self.check_expr(&args[1].value, None, ctx);
        if lhs.ty.is_error() || rhs.ty.is_error() {
            return hir_error(span);
        }
        if matches!(lhs.ty.peel_alias(), Type::Option(inner) if inner.is_ptr())
            || matches!(rhs.ty.peel_alias(), Type::Option(inner) if inner.is_ptr())
        {
            self.errors.push(
                SemaError::new("`Ptr.same` compares two pointers, not an `Option`", span)
                    .with_fix("unwrap the `Option` first"),
            );
            return hir_error(span);
        }
        match (lhs.ty.ptr_inner(), rhs.ty.ptr_inner()) {
            (Some((a, _)), Some((b, _))) if a == b => HirExpr {
                kind: HirExprKind::PtrSame {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                ty: Type::Bool,
                span,
            },
            (Some(_), Some(_)) => {
                let lt = self.type_name(&lhs.ty);
                let rt = self.type_name(&rhs.ty);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`Ptr.same` expects two pointers of the same type, got `{lt}` and `{rt}`"
                        ),
                        span,
                    )
                    .with_fix("compare two pointers to the same target type"),
                );
                hir_error(span)
            }
            _ => {
                self.errors.push(
                    SemaError::new(
                        "`Ptr.same` expects two `Ptr[T]` or `MutPtr[T]` values",
                        span,
                    )
                    .with_fix("pass two pointers of the same type"),
                );
                hir_error(span)
            }
        }
    }

    /// Checks unary `*expr`.
    pub(super) fn check_deref_expr(
        &mut self,
        inner: &Expr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hir_inner = self.check_expr(inner, None, ctx);
        if hir_inner.ty.is_error() {
            return hir_error(span);
        }
        if hir_inner.ty.is_never() {
            return hir_inner;
        }
        let Some((target_ty, _)) = hir_inner.ty.ptr_inner() else {
            let found = self.type_name(&hir_inner.ty);
            self.errors.push(
                SemaError::new(format!("cannot dereference `{found}`"), span)
                    .with_fix("`*` only dereferences `Ptr[T]` or `MutPtr[T]`"),
            );
            return hir_error(span);
        };
        let target_ty = target_ty.clone();
        HirExpr {
            kind: HirExprKind::Deref(Box::new(hir_inner)),
            ty: target_ty,
            span,
        }
    }

    /// Emits a hint with a safe fix when `*p` is written in a position where reach-through
    /// already applies.
    pub(super) fn emit_redundant_deref_hint(&mut self, expr: &Expr) {
        let stripped = super::first_use::strip_parens(expr);
        if let ExprKind::Unary {
            op: UnaryOp::Deref,
            expr: inner,
        } = &stripped.kind
        {
            let inner_text = self.slice(inner.span).to_string();
            if !inner_text.contains('\n') {
                self.hints.push(
                    SemaError::hint(
                        "redundant `*`: pointers reach through automatically here",
                        expr.span,
                    )
                    .with_safe_fix(
                        expr.span,
                        inner_text,
                        "removed redundant `*`",
                    ),
                );
            }
        }
    }

    /// If `expr` has type `Ptr[T]` or `MutPtr[T]`, wraps it in `HirExprKind::Deref` of type `T`.
    pub(super) fn auto_deref_ptr(&self, expr: HirExpr) -> HirExpr {
        if let Some((inner_ty, _)) = expr.ty.ptr_inner() {
            let inner_ty = inner_ty.clone();
            let span = expr.span;
            HirExpr {
                kind: HirExprKind::Deref(Box::new(expr)),
                ty: inner_ty,
                span,
            }
        } else {
            expr
        }
    }

    /// Checks whether `place` is a valid place to borrow as `Ptr[T]` or `MutPtr[T]`.
    pub(super) fn check_borrowable_place(
        &mut self,
        place: &HirExpr,
        mutable: bool,
        span: Span,
        ctx: &FnContext,
    ) -> bool {
        let is_place = matches!(
            &place.kind,
            HirExprKind::Local(_)
                | HirExprKind::SelfRef
                | HirExprKind::Field {
                    field: HirField::StructField(_),
                    ..
                }
                | HirExprKind::Index { .. }
                | HirExprKind::Deref(_)
                | HirExprKind::RefDeref(_)
        );
        if !is_place {
            self.errors.push(
                SemaError::new("cannot take a pointer to a temporary value", span)
                    .with_fix("bind the value to a local variable first"),
            );
            return false;
        }
        if is_view_type(
            &place.ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let ty_name = self.type_name(&place.ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot take a pointer to view type `{ty_name}`"),
                    span,
                )
                .with_fix("pass or store the view directly"),
            );
            return false;
        }
        if contains_capability(
            &place.ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let ty_name = self.type_name(&place.ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot take a pointer to capability type `{ty_name}`"),
                    span,
                )
                .with_fix("pass the capability directly"),
            );
            return false;
        }
        if mutable && let Err(err) = self.check_place_mutability(place, ctx) {
            self.errors.push(*err);
            return false;
        }
        true
    }

    /// Returns `true` if `expr` is or projects through a `Ptr` / `MutPtr` dereference.
    pub(super) fn expr_passes_through_ptr_deref(expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::Deref(_) => true,
            HirExprKind::Field { object, .. } | HirExprKind::Index { object, .. } => {
                Self::expr_passes_through_ptr_deref(object)
            }
            _ => false,
        }
    }

    /// Degrades a `MutPtr[T]` (or `Option[MutPtr[T]]` / `Result[MutPtr[T], E]`) field read
    /// through a non-`mut` struct to `Ptr[T]`.
    pub(super) fn degrade_mut_ptr_field(
        &self,
        field_expr: HirExpr,
        obj: &HirExpr,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if self.check_place_mutability(obj, ctx).is_ok() {
            return field_expr;
        }
        let span = field_expr.span;
        match field_expr.ty.peel_alias().clone() {
            Type::MutPtr(inner) => {
                let deref = HirExpr {
                    kind: HirExprKind::Deref(Box::new(field_expr)),
                    ty: (*inner).clone(),
                    span,
                };
                HirExpr {
                    kind: HirExprKind::AddrOf {
                        place: Box::new(deref),
                        mutable: false,
                    },
                    ty: Type::Ptr(inner),
                    span,
                }
            }
            Type::Option(opt_inner) => {
                if let Type::MutPtr(inner) = opt_inner.peel_alias().clone() {
                    let binding_id = ctx.declare_with_mode(
                        "_".to_string(),
                        false,
                        ParamMode::Read,
                        Type::MutPtr(inner.clone()),
                        span,
                        LocalOrigin::Other,
                    );
                    let deref = HirExpr {
                        kind: HirExprKind::Deref(Box::new(HirExpr {
                            kind: HirExprKind::Local(binding_id),
                            ty: Type::MutPtr(inner.clone()),
                            span,
                        })),
                        ty: (*inner).clone(),
                        span,
                    };
                    let ptr_expr = HirExpr {
                        kind: HirExprKind::AddrOf {
                            place: Box::new(deref),
                            mutable: false,
                        },
                        ty: Type::Ptr(inner.clone()),
                        span,
                    };
                    let result_ty = Type::Option(Box::new(Type::Ptr(inner)));
                    let some_val = HirExpr {
                        kind: HirExprKind::OptionSome(Box::new(ptr_expr)),
                        ty: result_ty.clone(),
                        span,
                    };
                    let none_val = HirExpr {
                        kind: HirExprKind::OptionNone,
                        ty: result_ty.clone(),
                        span,
                    };
                    HirExpr {
                        kind: HirExprKind::Switch(Box::new(HirSwitch {
                            scrutinee: field_expr,
                            scrutinee_is_mut: false,
                            cases: vec![
                                HirSwitchCase {
                                    patterns: vec![HirPattern::OptionSome(Box::new(
                                        HirPattern::Binding(binding_id),
                                    ))],
                                    body: HirBlock {
                                        stmts: Vec::new(),
                                        span,
                                    },
                                    value: Some(some_val),
                                    span,
                                },
                                HirSwitchCase {
                                    patterns: vec![HirPattern::OptionNone],
                                    body: HirBlock {
                                        stmts: Vec::new(),
                                        span,
                                    },
                                    value: Some(none_val),
                                    span,
                                },
                            ],
                            result_ty: result_ty.clone(),
                            span,
                        })),
                        ty: result_ty,
                        span,
                    }
                } else {
                    field_expr
                }
            }
            Type::Result { ok, err } => {
                if let Type::MutPtr(inner) = ok.peel_alias().clone() {
                    let ok_id = ctx.declare_with_mode(
                        "_".to_string(),
                        false,
                        ParamMode::Read,
                        Type::MutPtr(inner.clone()),
                        span,
                        LocalOrigin::Other,
                    );
                    let err_id = ctx.declare_with_mode(
                        "_".to_string(),
                        false,
                        ParamMode::Read,
                        (*err).clone(),
                        span,
                        LocalOrigin::Other,
                    );
                    let deref = HirExpr {
                        kind: HirExprKind::Deref(Box::new(HirExpr {
                            kind: HirExprKind::Local(ok_id),
                            ty: Type::MutPtr(inner.clone()),
                            span,
                        })),
                        ty: (*inner).clone(),
                        span,
                    };
                    let ptr_expr = HirExpr {
                        kind: HirExprKind::AddrOf {
                            place: Box::new(deref),
                            mutable: false,
                        },
                        ty: Type::Ptr(inner.clone()),
                        span,
                    };
                    let result_ty = Type::Result {
                        ok: Box::new(Type::Ptr(inner)),
                        err: err.clone(),
                    };
                    let ok_val = HirExpr {
                        kind: HirExprKind::ResultOk(Some(Box::new(ptr_expr))),
                        ty: result_ty.clone(),
                        span,
                    };
                    let err_val = HirExpr {
                        kind: HirExprKind::ResultErr(Box::new(HirExpr {
                            kind: HirExprKind::Local(err_id),
                            ty: (*err).clone(),
                            span,
                        })),
                        ty: result_ty.clone(),
                        span,
                    };
                    HirExpr {
                        kind: HirExprKind::Switch(Box::new(HirSwitch {
                            scrutinee: field_expr,
                            scrutinee_is_mut: false,
                            cases: vec![
                                HirSwitchCase {
                                    patterns: vec![HirPattern::ResultOk(Some(Box::new(
                                        HirPattern::Binding(ok_id),
                                    )))],
                                    body: HirBlock {
                                        stmts: Vec::new(),
                                        span,
                                    },
                                    value: Some(ok_val),
                                    span,
                                },
                                HirSwitchCase {
                                    patterns: vec![HirPattern::ResultErr(Box::new(
                                        HirPattern::Binding(err_id),
                                    ))],
                                    body: HirBlock {
                                        stmts: Vec::new(),
                                        span,
                                    },
                                    value: Some(err_val),
                                    span,
                                },
                            ],
                            result_ty: result_ty.clone(),
                            span,
                        })),
                        ty: result_ty,
                        span,
                    }
                } else {
                    field_expr
                }
            }
            _ => field_expr,
        }
    }

    /// Returns `true` if `ty` expects a `Ptr[T]` / `MutPtr[T]` (directly or inside `Option`/`Result`).
    pub(super) fn type_expects_ptr(ty: &Type) -> bool {
        match ty.peel_alias() {
            Type::Ptr(_) | Type::MutPtr(_) => true,
            Type::Option(inner) => Self::type_expects_ptr(inner),
            Type::Result { ok, .. } => Self::type_expects_ptr(ok),
            _ => false,
        }
    }

    /// Returns `true` if `ty` expects a `MutPtr[T]` (directly or inside `Option`).
    pub(super) fn type_expects_mut_ptr(ty: &Type) -> bool {
        match ty.peel_alias() {
            Type::MutPtr(_) => true,
            Type::Option(inner) => Self::type_expects_mut_ptr(inner),
            _ => false,
        }
    }

    /// Attempts to implicitly borrow/coerce `expr` into an expected pointer type (or `Option`/`Result`
    /// wrapping a pointer type). Returns `Some(hir)` if handled (including on error), or `None` if
    /// `expected` does not expect a pointer.
    pub(super) fn try_coerce_into_ptr(
        &mut self,
        expr: HirExpr,
        expected: &Type,
        value_mut: bool,
        ctx: &FnContext,
    ) -> Option<HirExpr> {
        self.decide_type_args_from(&expr, expected);
        if expr.ty.is_error() || expr.ty.is_never() || expected.is_error() {
            return None;
        }
        match expected.peel_alias().clone() {
            Type::Ptr(target_inner) => {
                if expr.ty == *expected {
                    return Some(expr);
                }
                if let Type::MutPtr(src_inner) = expr.ty.peel_alias().clone()
                    && src_inner == target_inner
                {
                    let span = expr.span;
                    let deref = HirExpr {
                        kind: HirExprKind::Deref(Box::new(expr)),
                        ty: (*src_inner).clone(),
                        span,
                    };
                    return Some(HirExpr {
                        kind: HirExprKind::AddrOf {
                            place: Box::new(deref),
                            mutable: false,
                        },
                        ty: expected.clone(),
                        span,
                    });
                }
                if expr.ty == *target_inner {
                    let span = expr.span;
                    if !self.check_borrowable_place(&expr, false, span, ctx) {
                        return Some(hir_error(span));
                    }
                    return Some(HirExpr {
                        kind: HirExprKind::AddrOf {
                            place: Box::new(expr),
                            mutable: false,
                        },
                        ty: expected.clone(),
                        span,
                    });
                }
                None
            }
            Type::MutPtr(target_inner) => {
                let span = expr.span;
                if expr.ty == *expected {
                    if !value_mut && !Self::is_fresh_mut_ptr_expr(&expr) {
                        let expr_text = self.slice(span).to_string();
                        self.errors.push(
                            SemaError::new("passing a `MutPtr` requires `mut`", span)
                                .with_fix(format!("write `mut {expr_text}`")),
                        );
                    }
                    return Some(expr);
                }
                if expr.ty == *target_inner {
                    if !value_mut {
                        let expr_text = self.slice(span).to_string();
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "expected `{}`, got `{}`",
                                    self.type_name(expected),
                                    self.type_name(&expr.ty)
                                ),
                                span,
                            )
                            .with_fix(format!("write `mut {expr_text}` to lend a mutable pointer")),
                        );
                        return Some(hir_error(span));
                    }
                    if !self.check_borrowable_place(&expr, true, span, ctx) {
                        return Some(hir_error(span));
                    }
                    return Some(HirExpr {
                        kind: HirExprKind::AddrOf {
                            place: Box::new(expr),
                            mutable: true,
                        },
                        ty: expected.clone(),
                        span,
                    });
                }
                None
            }
            Type::Option(opt_inner) if Self::type_expects_ptr(&opt_inner) => {
                if matches!(expr.kind, HirExprKind::OptionNone) {
                    return Some(HirExpr {
                        kind: HirExprKind::OptionNone,
                        ty: expected.clone(),
                        span: expr.span,
                    });
                }
                if expr.ty == *expected {
                    if Self::type_expects_mut_ptr(&opt_inner)
                        && !value_mut
                        && !Self::is_fresh_mut_ptr_expr(&expr)
                    {
                        let expr_text = self.slice(expr.span).to_string();
                        self.errors.push(
                            SemaError::new("passing an `Option[MutPtr]` requires `mut`", expr.span)
                                .with_fix(format!("write `mut {expr_text}`")),
                        );
                    }
                    return Some(expr);
                }
                if let Some(coerced) = self.try_coerce_into_ptr(expr, &opt_inner, value_mut, ctx) {
                    let span = coerced.span;
                    if coerced.ty.is_error() {
                        return Some(coerced);
                    }
                    return Some(HirExpr {
                        kind: HirExprKind::OptionSome(Box::new(coerced)),
                        ty: expected.clone(),
                        span,
                    });
                }
                None
            }
            Type::Result { ok, .. } if Self::type_expects_ptr(&ok) => {
                if expr.ty == *expected {
                    return Some(expr);
                }
                if let Some(coerced) = self.try_coerce_into_ptr(expr, &ok, value_mut, ctx) {
                    let span = coerced.span;
                    if coerced.ty.is_error() {
                        return Some(coerced);
                    }
                    return Some(HirExpr {
                        kind: HirExprKind::ResultOk(Some(Box::new(coerced))),
                        ty: expected.clone(),
                        span,
                    });
                }
                None
            }
            _ => None,
        }
    }

    fn is_fresh_mut_ptr_expr(expr: &HirExpr) -> bool {
        match &expr.kind {
            HirExprKind::AddrOf { mutable: true, .. } => true,
            HirExprKind::OptionSome(inner) | HirExprKind::ResultOk(Some(inner)) => {
                Self::is_fresh_mut_ptr_expr(inner)
            }
            _ => false,
        }
    }

    /// Reaches through a `Ptr[T]` / `MutPtr[T]` value when a non-pointer type is expected (e.g.
    /// `return p`, assignment, or call argument).
    pub(super) fn try_reach_through_return(&mut self, expr: HirExpr, expected: &Type) -> HirExpr {
        if expr.ty.is_error() || expr.ty.is_never() || expected.is_error() {
            return expr;
        }
        let Some((inner_ty, _)) = expr.ty.ptr_inner() else {
            return expr;
        };
        let inner_ty = inner_ty.clone();
        if Self::type_expects_ptr(expected) {
            return expr;
        }
        let span = expr.span;
        let exp_peeled = expected.peel_alias();
        // `return p` into `string` gives a borrowed view, never a second owner.
        if *exp_peeled == Type::String && *inner_ty.peel_alias() == Type::String {
            return HirExpr {
                kind: HirExprKind::Deref(Box::new(expr)),
                ty: inner_ty,
                span,
            };
        }
        // Returning through a pointer into any other owning type is an error.
        if !is_copy_type(
            expected,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) && !is_view_type(
            expected,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let exp_name = self.type_name(expected);
            self.errors.push(
                SemaError::new(
                    format!("cannot return a value through a pointer as owned `{exp_name}`"),
                    span,
                )
                .with_fix("return a `Ptr` or copy/clone the value explicitly"),
            );
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::Deref(Box::new(expr)),
            ty: inner_ty,
            span,
        }
    }
}
