//! Binary expression type-checking, integer pair widening, and equality checks.

use proto_syntax::Span;
use proto_syntax::ast::{BinaryOp, Expr, ExprKind};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, contains_fn_or_sync_type};
use crate::types::{IntKind, Type};

use super::Checker;
use super::context::FnContext;
use super::expr::{
    choose_literal_target, hir_error, is_untyped_int_expr, literal_fits_kind,
    needs_expected_type_hint, wrap_widen,
};

impl<'a> Checker<'a> {
    pub(super) fn check_binary_expr(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match op {
            BinaryOp::And | BinaryOp::Or => self.check_logical_binary(op, lhs, rhs, span, ctx),
            BinaryOp::Shl | BinaryOp::Shr => {
                self.check_shift_binary(op, lhs, rhs, span, expected, ctx)
            }
            BinaryOp::Add
            | BinaryOp::Sub
            | BinaryOp::Mul
            | BinaryOp::Div
            | BinaryOp::Rem
            | BinaryOp::BitAnd
            | BinaryOp::BitOr
            | BinaryOp::BitXor => self.check_arith_binary(op, lhs, rhs, span, expected, ctx),
            BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                let (h_lhs, h_rhs, res_ty) =
                    self.check_int_pair_with_expected(lhs, rhs, None, op.as_str(), Some(op), ctx);
                if res_ty.is_error() {
                    return hir_error(span);
                }
                HirExpr {
                    kind: HirExprKind::Binary {
                        op,
                        lhs: Box::new(h_lhs),
                        rhs: Box::new(h_rhs),
                    },
                    ty: Type::Bool,
                    span,
                }
            }
            BinaryOp::Eq | BinaryOp::NotEq => self.check_equality_binary(op, lhs, rhs, span, ctx),
        }
    }

    fn check_logical_binary(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let h_lhs = self.check_expr(lhs, Some(&Type::Bool), ctx);
        let target_bool_ty = if self.distinct_id_of(&h_lhs.ty).is_some()
            && *self.peel_distinct(&h_lhs.ty) == Type::Bool
        {
            h_lhs.ty.clone()
        } else {
            Type::Bool
        };
        let h_rhs = self.check_expr(rhs, Some(&target_bool_ty), ctx);
        let mut had_err = h_lhs.ty.is_error() || h_rhs.ty.is_error();
        if !had_err && self.check_trailing_op_void_or_never(op, lhs, rhs, &h_rhs.ty) {
            return hir_error(span);
        }
        if !h_lhs.ty.is_error() && !h_lhs.ty.is_never() && h_lhs.ty != target_bool_ty {
            had_err = true;
            let found = self.type_name(&h_lhs.ty);
            self.errors.push(
                SemaError::new(
                    format!("`{}` expects `bool`, got `{found}`", op.as_str()),
                    lhs.span,
                )
                .with_fix("use a `bool` expression"),
            );
        }
        if !h_rhs.ty.is_error() && !h_rhs.ty.is_never() && h_rhs.ty != target_bool_ty {
            had_err = true;
            let found = self.type_name(&h_rhs.ty);
            let exp = self.type_name(&target_bool_ty);
            self.errors.push(
                SemaError::new(
                    format!("`{}` expects `{exp}`, got `{found}`", op.as_str()),
                    rhs.span,
                )
                .with_fix(format!("use a `{exp}` expression")),
            );
        }
        if had_err {
            return hir_error(span);
        }
        let res_ty = if h_lhs.ty.is_never() {
            Type::Never
        } else {
            target_bool_ty
        };
        HirExpr {
            kind: HirExprKind::Binary {
                op,
                lhs: Box::new(h_lhs),
                rhs: Box::new(h_rhs),
            },
            ty: res_ty,
            span,
        }
    }

    fn check_shift_binary(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hint = expected.and_then(Type::as_int);
        let lhs_exp = expected.filter(|t| self.underlying_int_kind(t).is_some());
        let mut h_lhs = self.check_expr(lhs, lhs_exp, ctx);
        let h_rhs = self.check_expr(rhs, None, ctx);

        if h_lhs.ty.is_error() || h_rhs.ty.is_error() {
            return hir_error(span);
        }
        if self.check_trailing_op_void_or_never(op, lhs, rhs, &h_rhs.ty) {
            return hir_error(span);
        }
        if h_lhs.ty.is_never() || h_rhs.ty.is_never() {
            return HirExpr {
                kind: HirExprKind::Binary {
                    op,
                    lhs: Box::new(h_lhs),
                    rhs: Box::new(h_rhs),
                },
                ty: Type::Never,
                span,
            };
        }
        let Some(lhs_k) = self.underlying_int_kind(&h_lhs.ty) else {
            let found = self.type_name(&h_lhs.ty);
            self.errors.push(SemaError::new(
                format!(
                    "`{}` expects an integer on the left, got `{found}`",
                    op.as_str()
                ),
                lhs.span,
            ));
            return hir_error(span);
        };
        if h_rhs.ty.as_int().is_none() {
            let found = self.type_name(&h_rhs.ty);
            self.errors.push(SemaError::new(
                format!("shift count must be an integer, got `{found}`"),
                rhs.span,
            ));
            return hir_error(span);
        }

        let is_distinct_lhs = self.distinct_id_of(&h_lhs.ty).is_some();
        // Destination-directed widening before shifting (only for non-distinct ints):
        // e.g. `self.hold |= input[pos] << count` widens `u8` to `u32` before `<<`.
        let (result_k, res_ty) = if is_distinct_lhs {
            (lhs_k, h_lhs.ty.clone())
        } else if let Some(dst) = hint
            && lhs_k != dst
            && lhs_k.can_widen_to(dst)
        {
            h_lhs = wrap_widen(h_lhs, lhs_k, dst);
            (dst, Type::Int(dst))
        } else {
            (lhs_k, Type::Int(lhs_k))
        };

        if !self.check_const_shift_count(result_k, &h_rhs) {
            return hir_error(span);
        }
        if op == BinaryOp::Shl
            && !result_k.is_wrapping()
            && let (Some(a), Some(shift)) = (
                self.eval_hir_const_int(&h_lhs),
                self.eval_hir_const_int(&h_rhs),
            )
            && let Ok(sh) = u32::try_from(shift)
            && !a.checked_shl(sh).is_some_and(|v| result_k.fits_i128(v))
        {
            self.report_const_overflow(result_k, span);
            return hir_error(span);
        }

        HirExpr {
            kind: HirExprKind::Binary {
                op,
                lhs: Box::new(h_lhs),
                rhs: Box::new(h_rhs),
            },
            ty: res_ty,
            span,
        }
    }

    fn check_arith_binary(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let (h_lhs, h_rhs, res_ty) =
            self.check_int_pair_with_expected(lhs, rhs, expected, op.as_str(), Some(op), ctx);
        if res_ty.is_error() {
            return hir_error(span);
        }

        if matches!(op, BinaryOp::Div | BinaryOp::Rem) && self.eval_hir_const_int(&h_rhs) == Some(0)
        {
            let msg = if op == BinaryOp::Div {
                "division by zero"
            } else {
                "remainder by zero"
            };
            self.errors
                .push(SemaError::new(msg, rhs.span).with_fix("use a non-zero divisor"));
            return hir_error(span);
        }

        if let Some(res_k) = self.underlying_int_kind(&res_ty)
            && !res_k.is_wrapping()
            && matches!(
                op,
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem
            )
            && let (Some(a), Some(b)) = (
                self.eval_hir_const_int(&h_lhs),
                self.eval_hir_const_int(&h_rhs),
            )
        {
            let folded = match op {
                BinaryOp::Add => a.checked_add(b),
                BinaryOp::Sub => a.checked_sub(b),
                BinaryOp::Mul => a.checked_mul(b),
                BinaryOp::Div => {
                    if res_k.is_signed() && a == res_k.min_value() && b == -1 {
                        None
                    } else {
                        a.checked_div(b)
                    }
                }
                BinaryOp::Rem => {
                    if b == -1 {
                        Some(0)
                    } else {
                        a.checked_rem(b)
                    }
                }
                _ => None,
            };
            if !folded.is_some_and(|v| res_k.fits_i128(v)) {
                self.report_const_overflow(res_k, span);
                return hir_error(span);
            }
        }

        HirExpr {
            kind: HirExprKind::Binary {
                op,
                lhs: Box::new(h_lhs),
                rhs: Box::new(h_rhs),
            },
            ty: res_ty,
            span,
        }
    }

    fn check_equality_binary(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let (mut h_lhs, mut h_rhs) = self.check_equality_operands(lhs, rhs, ctx);

        if h_lhs.ty.is_error() || h_rhs.ty.is_error() {
            return hir_error(span);
        }
        if self.check_trailing_op_void_or_never(op, lhs, rhs, &h_rhs.ty) {
            return hir_error(span);
        }
        if h_lhs.ty.is_never() || h_rhs.ty.is_never() {
            return HirExpr {
                kind: HirExprKind::Binary {
                    op,
                    lhs: Box::new(h_lhs),
                    rhs: Box::new(h_rhs),
                },
                ty: Type::Never,
                span,
            };
        }

        if let (Some(lk), Some(rk)) = (h_lhs.ty.as_int(), h_rhs.ty.as_int()) {
            if let Some(common) = IntKind::common_widened(lk, rk) {
                if lk != common {
                    h_lhs = wrap_widen(h_lhs, lk, common);
                }
                if rk != common {
                    h_rhs = wrap_widen(h_rhs, rk, common);
                }
            } else {
                let rhs_text = self.slice(rhs.span);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "cannot compare `{}` and `{}` directly",
                            lk.name(),
                            rk.name()
                        ),
                        span,
                    )
                    .with_fix(format!(
                        "convert one side first, e.g. `{}({rhs_text})`",
                        lk.name()
                    )),
                );
                return hir_error(span);
            }
        } else if matches!(
            (h_lhs.ty.peel_alias(), h_rhs.ty.peel_alias()),
            (Type::View(ve), Type::Array { elem: ae, .. }) if ve == ae
        ) {
            let rhs_span = h_rhs.span;
            h_rhs = HirExpr {
                kind: HirExprKind::ArrayToView(Box::new(h_rhs)),
                ty: h_lhs.ty.clone(),
                span: rhs_span,
            };
        } else if matches!(
            (h_lhs.ty.peel_alias(), h_rhs.ty.peel_alias()),
            (Type::Array { elem: ae, .. }, Type::View(ve)) if ae == ve
        ) {
            let lhs_span = h_lhs.span;
            h_lhs = HirExpr {
                kind: HirExprKind::ArrayToView(Box::new(h_lhs)),
                ty: h_rhs.ty.clone(),
                span: lhs_span,
            };
        } else if h_lhs.ty != h_rhs.ty {
            self.report_cannot_compare(&h_lhs.ty, &h_rhs.ty, rhs.span, span);
            return hir_error(span);
        }

        if !self.check_type_comparable(&h_lhs.ty, span) {
            return hir_error(span);
        }

        HirExpr {
            kind: HirExprKind::Binary {
                op,
                lhs: Box::new(h_lhs),
                rhs: Box::new(h_rhs),
            },
            ty: Type::Bool,
            span,
        }
    }

    fn check_type_comparable(&mut self, ty: &Type, span: Span) -> bool {
        let repr = self.peel_distinct(ty);
        if repr.is_capability() || *repr == Type::Void {
            let lt = self.type_name(ty);
            self.errors.push(SemaError::new(
                format!("values of type `{lt}` cannot be compared"),
                span,
            ));
            return false;
        }
        if let Some(kind_desc) =
            contains_fn_or_sync_type(ty, &self.struct_defs, &self.enum_defs, &self.distinct_defs)
        {
            let fix = if kind_desc == "function or closure" {
                "remove the equality comparison on functions or closures"
            } else {
                "compare the inner values using `.get()` or `.load()`"
            };
            self.errors.push(
                SemaError::new(
                    format!("values of {kind_desc} type cannot be compared with `==` or `!=`"),
                    span,
                )
                .with_fix(fix),
            );
            return false;
        }
        true
    }

    fn report_cannot_compare(&mut self, lhs_ty: &Type, rhs_ty: &Type, rhs_span: Span, span: Span) {
        let lt = self.type_name(lhs_ty);
        let rt = self.type_name(rhs_ty);
        let mut err = SemaError::new(format!("cannot compare `{lt}` and `{rt}`"), span);
        if (self.distinct_id_of(lhs_ty).is_some() || self.distinct_id_of(rhs_ty).is_some())
            && (self.peel_distinct(lhs_ty) == self.peel_distinct(rhs_ty)
                || (self.underlying_int_kind(lhs_ty).is_some()
                    && self.underlying_int_kind(rhs_ty).is_some()))
        {
            let rhs_text = self.slice(rhs_span);
            err = err.with_fix(format!("convert one side first, e.g. `{lt}({rhs_text})`"));
        }
        self.errors.push(err);
    }

    fn check_equality_operands(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        ctx: &mut FnContext,
    ) -> (HirExpr, HirExpr) {
        let lhs_arr = matches!(lhs.kind, ExprKind::ArrayLit(_));
        let rhs_arr = matches!(rhs.kind, ExprKind::ArrayLit(_));
        let lhs_needs_hint = is_untyped_int_expr(lhs) || needs_expected_type_hint(lhs) || lhs_arr;
        let rhs_needs_hint = is_untyped_int_expr(rhs) || needs_expected_type_hint(rhs) || rhs_arr;

        if lhs_needs_hint && !rhs_needs_hint {
            let r = self.check_expr(rhs, None, ctx);
            let l = if let Some(did) = self.distinct_id_of(&r.ty)
                && self.distinct_defs[did.0].repr_ty.as_int().is_some()
                && is_untyped_int_expr(lhs)
            {
                self.check_expr(lhs, Some(&Type::Distinct(did)), ctx)
            } else if let Some(k) = r.ty.as_int() {
                if literal_fits_kind(lhs, k) {
                    self.check_expr(lhs, Some(&Type::Int(k)), ctx)
                } else {
                    self.check_expr(lhs, None, ctx)
                }
            } else if needs_expected_type_hint(lhs)
                || (lhs_arr && matches!(r.ty.peel_alias(), Type::View(_)))
            {
                self.check_expr(lhs, Some(&r.ty), ctx)
            } else {
                self.check_expr(lhs, None, ctx)
            };
            (l, r)
        } else if rhs_needs_hint && !lhs_needs_hint {
            let l = self.check_expr(lhs, None, ctx);
            let r = if let Some(did) = self.distinct_id_of(&l.ty)
                && self.distinct_defs[did.0].repr_ty.as_int().is_some()
                && is_untyped_int_expr(rhs)
            {
                self.check_expr(rhs, Some(&Type::Distinct(did)), ctx)
            } else if let Some(k) = l.ty.as_int() {
                if literal_fits_kind(rhs, k) {
                    self.check_expr(rhs, Some(&Type::Int(k)), ctx)
                } else {
                    self.check_expr(rhs, None, ctx)
                }
            } else if needs_expected_type_hint(rhs)
                || (rhs_arr && matches!(l.ty.peel_alias(), Type::View(_)))
            {
                self.check_expr(rhs, Some(&l.ty), ctx)
            } else {
                self.check_expr(rhs, None, ctx)
            };
            (l, r)
        } else {
            (
                self.check_expr(lhs, None, ctx),
                self.check_expr(rhs, None, ctx),
            )
        }
    }

    /// Type-checks two integer (or `distinct` integer) operands with an optional expected type hint.
    pub(super) fn check_int_pair(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<IntKind>,
        op_desc: &str,
        ctx: &mut FnContext,
    ) -> (HirExpr, HirExpr, Type) {
        let hint_ty = hint.map(Type::Int);
        self.check_int_pair_with_expected(lhs, rhs, hint_ty.as_ref(), op_desc, None, ctx)
    }

    fn check_int_pair_operands(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<IntKind>,
        hint_ty: Option<&Type>,
        ctx: &mut FnContext,
    ) -> (HirExpr, HirExpr) {
        let lhs_untyped = is_untyped_int_expr(lhs);
        let rhs_untyped = is_untyped_int_expr(rhs);
        if lhs_untyped && rhs_untyped {
            (
                self.check_expr(lhs, hint_ty, ctx),
                self.check_expr(rhs, hint_ty, ctx),
            )
        } else if lhs_untyped {
            let r = self.check_expr(rhs, hint_ty, ctx);
            let l = if let Some(did) = self.distinct_id_of(&r.ty)
                && self.distinct_defs[did.0].repr_ty.as_int().is_some()
            {
                self.check_expr(lhs, Some(&Type::Distinct(did)), ctx)
            } else {
                let target_k = choose_literal_target(lhs, r.ty.as_int(), hint);
                self.check_expr(lhs, target_k.map(Type::Int).as_ref(), ctx)
            };
            (l, r)
        } else if rhs_untyped {
            let l = self.check_expr(lhs, hint_ty, ctx);
            let r = if let Some(did) = self.distinct_id_of(&l.ty)
                && self.distinct_defs[did.0].repr_ty.as_int().is_some()
            {
                self.check_expr(rhs, Some(&Type::Distinct(did)), ctx)
            } else {
                let target_k = choose_literal_target(rhs, l.ty.as_int(), hint);
                self.check_expr(rhs, target_k.map(Type::Int).as_ref(), ctx)
            };
            (l, r)
        } else {
            (
                self.check_expr(lhs, hint_ty, ctx),
                self.check_expr(rhs, hint_ty, ctx),
            )
        }
    }

    fn check_int_pair_with_expected(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&Type>,
        op_desc: &str,
        trailing_op: Option<BinaryOp>,
        ctx: &mut FnContext,
    ) -> (HirExpr, HirExpr, Type) {
        let hint = expected.and_then(Type::as_int);
        let hint_ty = expected.filter(|t| self.underlying_int_kind(t).is_some());
        let (mut h_lhs, mut h_rhs) = self.check_int_pair_operands(lhs, rhs, hint, hint_ty, ctx);

        if h_lhs.ty.is_error() || h_rhs.ty.is_error() {
            return (h_lhs, h_rhs, Type::Error);
        }
        if let Some(op) = trailing_op
            && self.check_trailing_op_void_or_never(op, lhs, rhs, &h_rhs.ty)
        {
            return (h_lhs, h_rhs, Type::Error);
        }
        if h_lhs.ty.is_never() || h_rhs.ty.is_never() {
            return (h_lhs, h_rhs, Type::Never);
        }

        if self.underlying_int_kind(&h_lhs.ty).is_none() {
            let found = self.type_name(&h_lhs.ty);
            self.errors.push(SemaError::new(
                format!("`{op_desc}` expects integers, got `{found}`"),
                lhs.span,
            ));
            return (h_lhs, h_rhs, Type::Error);
        }
        if self.underlying_int_kind(&h_rhs.ty).is_none() {
            let found = self.type_name(&h_rhs.ty);
            self.errors.push(SemaError::new(
                format!("`{op_desc}` expects integers, got `{found}`"),
                rhs.span,
            ));
            return (h_lhs, h_rhs, Type::Error);
        }

        // Distinct integer types operate only with values of the exact same distinct type.
        if self.distinct_id_of(&h_lhs.ty).is_some() || self.distinct_id_of(&h_rhs.ty).is_some() {
            if h_lhs.ty == h_rhs.ty {
                let res_ty = h_lhs.ty.clone();
                return (h_lhs, h_rhs, res_ty);
            }
            let lt = self.type_name(&h_lhs.ty);
            let rt = self.type_name(&h_rhs.ty);
            let rhs_text = self.slice(rhs.span);
            self.errors.push(
                SemaError::new(
                    format!("cannot mix `{lt}` and `{rt}` with `{op_desc}`"),
                    lhs.span.merge(rhs.span),
                )
                .with_fix(format!("convert one side first, e.g. `{lt}({rhs_text})`")),
            );
            return (h_lhs, h_rhs, Type::Error);
        }

        let Some(lk) = h_lhs.ty.as_int() else {
            return (h_lhs, h_rhs, Type::Error);
        };
        let Some(rk) = h_rhs.ty.as_int() else {
            return (h_lhs, h_rhs, Type::Error);
        };

        // Destination-directed widening: if both sides widen losslessly into `hint`, widen both.
        let target = if let Some(dst) = hint
            && lk.can_widen_to(dst)
            && rk.can_widen_to(dst)
        {
            dst
        } else if let Some(common) = IntKind::common_widened(lk, rk) {
            common
        } else {
            let rhs_text = self.slice(rhs.span);
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot mix `{}` and `{}` with `{op_desc}`",
                        lk.name(),
                        rk.name()
                    ),
                    lhs.span.merge(rhs.span),
                )
                .with_fix(format!(
                    "convert one side first, e.g. `{}({rhs_text})`",
                    lk.name()
                )),
            );
            return (h_lhs, h_rhs, Type::Error);
        };

        if lk != target {
            h_lhs = wrap_widen(h_lhs, lk, target);
        }
        if rk != target {
            h_rhs = wrap_widen(h_rhs, rk, target);
        }

        (h_lhs, h_rhs, Type::Int(target))
    }

    fn check_trailing_op_void_or_never(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        rhs_ty: &Type,
    ) -> bool {
        if !matches!(rhs_ty, Type::Void | Type::Never)
            || !matches!(
                rhs.kind,
                ExprKind::Call { .. } | ExprKind::MethodCall { .. }
            )
        {
            return false;
        }
        let Some(op_span) = self.trailing_line_op_span(op, lhs, rhs) else {
            return false;
        };
        self.errors.push(
            SemaError::new(
                format!("`{}` has no right side on this line", op.as_str()),
                op_span,
            )
            .with_secondary(rhs.span, "continues onto line {line}, which gives no value"),
        );
        true
    }

    fn trailing_line_op_span(&self, op: BinaryOp, lhs: &Expr, rhs: &Expr) -> Option<Span> {
        if lhs.span.end > rhs.span.start
            || rhs.span.start > self.source.len()
            || !self.source.is_char_boundary(lhs.span.end)
            || !self.source.is_char_boundary(rhs.span.start)
        {
            return None;
        }
        let gap = &self.source[lhs.span.end..rhs.span.start];
        let op_str = op.as_str();
        let bytes = gap.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            match bytes[i] {
                b' ' | b'\t' | b'\r' | b'\n' => i += 1,
                b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'/' => {
                    i += 2;
                    while i < bytes.len() && bytes[i] != b'\n' {
                        i += 1;
                    }
                }
                _ => break,
            }
        }
        if !gap[i..].starts_with(op_str) {
            return None;
        }
        let op_start = lhs.span.end + i;
        let op_end = op_start + op_str.len();
        let mut j = i + op_str.len();
        while j < bytes.len() {
            match bytes[j] {
                b' ' | b'\t' | b'\r' => j += 1,
                b'/' if j + 1 < bytes.len() && bytes[j + 1] == b'/' => {
                    j += 2;
                    while j < bytes.len() && bytes[j] != b'\n' {
                        j += 1;
                    }
                }
                b'\n' => return Some(Span::new(op_start, op_end)),
                _ => return None,
            }
        }
        None
    }
}
