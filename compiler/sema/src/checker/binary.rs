//! Binary expression type-checking, integer pair widening, and equality checks.

use denim_syntax::Span;
use denim_syntax::ast::{BinaryOp, Expr, ExprKind};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, contains_fn_or_sync_type};
use crate::types::{FloatKind, IntKind, Type};

use super::Checker;
use super::context::FnContext;
use super::expr::{
    choose_literal_target, hir_error, is_untyped_float_expr, is_untyped_int_expr,
    literal_fits_kind, needs_expected_type_hint, wrap_widen,
};
use super::lift::peel_lift_target;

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
        self.emit_redundant_deref_hint(lhs);
        self.emit_redundant_deref_hint(rhs);
        let expected = expected.map(peel_lift_target);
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
                self.check_ordered_binary(op, lhs, rhs, span, ctx)
            }
            BinaryOp::Eq | BinaryOp::NotEq => self.check_equality_binary(op, lhs, rhs, span, ctx),
        }
    }

    fn check_ordered_binary(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let probe_lhs = self.check_expr(lhs, None, ctx);
        if probe_lhs.ty.is_error() {
            let _ = self.check_expr(rhs, None, ctx);
            return hir_error(span);
        }
        let probe_lhs = self.auto_deref_ptr(probe_lhs);
        if *self.peel_distinct(&probe_lhs.ty) == Type::String {
            let expected_rhs = probe_lhs.ty.clone();
            let h_rhs = self.check_expr(rhs, Some(&expected_rhs), ctx);
            let h_rhs = self.auto_deref_ptr(h_rhs);
            if h_rhs.ty.is_error() {
                return hir_error(span);
            }
            if h_rhs.ty != expected_rhs {
                self.report_cannot_compare(&probe_lhs.ty, &h_rhs.ty, rhs.span, span);
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::Binary {
                    op,
                    lhs: Box::new(probe_lhs),
                    rhs: Box::new(h_rhs),
                },
                ty: Type::Bool,
                span,
            };
        }
        if let Type::TypeParam { id, name, .. } = probe_lhs.ty.peel_alias().clone() {
            if matches!(
                self.type_param_bound(id),
                Some(crate::types::ConceptBound::Ordered | crate::types::ConceptBound::Int)
            ) {
                let h_rhs = self.check_expr(rhs, Some(&probe_lhs.ty), ctx);
                if h_rhs.ty.is_error() {
                    return hir_error(span);
                }
                if h_rhs.ty != probe_lhs.ty {
                    self.report_cannot_compare(&probe_lhs.ty, &h_rhs.ty, rhs.span, span);
                    return hir_error(span);
                }
                return HirExpr {
                    kind: HirExprKind::Binary {
                        op,
                        lhs: Box::new(probe_lhs),
                        rhs: Box::new(h_rhs),
                    },
                    ty: Type::Bool,
                    span,
                };
            }
            let _ = self.check_expr(rhs, None, ctx);
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot compare type parameter `{name}` with `{}`",
                        op.as_str()
                    ),
                    span,
                )
                .with_fix(format!("add bound `[{name}: Ordered]`")),
            );
            return hir_error(span);
        }
        let (h_lhs, h_rhs, res_ty) =
            self.check_num_pair_with_expected(lhs, rhs, None, op.as_str(), Some(op), true, ctx);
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

    fn check_logical_binary(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let h_lhs = self.check_expr(lhs, Some(&Type::Bool), ctx);
        let h_lhs = self.auto_deref_ptr(h_lhs);
        let target_bool_ty = if self.distinct_id_of(&h_lhs.ty).is_some()
            && *self.peel_distinct(&h_lhs.ty) == Type::Bool
        {
            h_lhs.ty.clone()
        } else {
            Type::Bool
        };
        let h_rhs = self.check_expr(rhs, Some(&target_bool_ty), ctx);
        let h_rhs = self.auto_deref_ptr(h_rhs);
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

    fn check_int_param_shift(
        &mut self,
        op: BinaryOp,
        h_lhs: HirExpr,
        h_rhs: HirExpr,
        rhs_span: Span,
        span: Span,
    ) -> HirExpr {
        if self.underlying_int_kind(&h_rhs.ty).is_none() && h_rhs.ty != h_lhs.ty {
            let found = self.type_name(&h_rhs.ty);
            self.errors.push(SemaError::new(
                format!(
                    "`{}` shift count expects an integer, got `{found}`",
                    op.as_str()
                ),
                rhs_span,
            ));
            return hir_error(span);
        }
        let res_ty = h_lhs.ty.clone();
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
        let lhs_exp = expected.filter(|t| {
            self.underlying_int_kind(t).is_some()
                || matches!(t.peel_alias(), Type::TypeParam { id, .. } if self.type_param_bound(*id) == Some(crate::types::ConceptBound::Int))
        });
        let h_lhs = self.check_expr(lhs, lhs_exp, ctx);
        let mut h_lhs = self.auto_deref_ptr(h_lhs);
        let h_rhs = self.check_expr(rhs, None, ctx);
        let h_rhs = self.auto_deref_ptr(h_rhs);

        if h_lhs.ty.is_error() || h_rhs.ty.is_error() {
            return hir_error(span);
        }
        if let Type::TypeParam { id, .. } = h_lhs.ty.peel_alias()
            && self.type_param_bound(*id) == Some(crate::types::ConceptBound::Int)
        {
            return self.check_int_param_shift(op, h_lhs, h_rhs, rhs.span, span);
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
            && !a
                .checked_shl(sh)
                .is_some_and(|v| result_k.fits_i128_for(v, self.active_int_width))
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
        let allow_float = matches!(
            op,
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem
        );
        if let Some(tp_res) = self.try_check_int_type_param_arith(op, lhs, rhs, span, expected, ctx)
        {
            return tp_res;
        }
        let (h_lhs, h_rhs, res_ty) = self.check_num_pair_with_expected(
            lhs,
            rhs,
            expected,
            op.as_str(),
            Some(op),
            allow_float,
            ctx,
        );
        if res_ty.is_error() {
            return hir_error(span);
        }
        if self.peel_distinct(&res_ty).is_float() {
            if op == BinaryOp::Rem {
                self.errors.push(
                    SemaError::new("modulo `%` is not supported on floats", span)
                        .with_fix("compute `a - (a / b).trunc() * b` instead"),
                );
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::Binary {
                    op,
                    lhs: Box::new(h_lhs),
                    rhs: Box::new(h_rhs),
                },
                ty: res_ty,
                span,
            };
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
                    if res_k.is_signed()
                        && a == res_k.min_value_for(self.active_int_width)
                        && b == -1
                    {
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
            if !folded.is_some_and(|v| res_k.fits_i128_for(v, self.active_int_width)) {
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
        let (h_lhs, h_rhs) = self.check_equality_operands(lhs, rhs, ctx);
        let mut h_lhs = self.auto_deref_ptr(h_lhs);
        let mut h_rhs = self.auto_deref_ptr(h_rhs);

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

        if matches!(h_lhs.ty.peel_alias(), Type::Option(_))
            && h_lhs.ty == h_rhs.ty
            && (matches!(h_lhs.kind, HirExprKind::OptionNone)
                || matches!(h_rhs.kind, HirExprKind::OptionNone))
        {
            return HirExpr {
                kind: HirExprKind::Binary {
                    op,
                    lhs: Box::new(h_lhs),
                    rhs: Box::new(h_rhs),
                },
                ty: Type::Bool,
                span,
            };
        }

        if let Some(opt_eq) = self.try_check_option_value_eq(op, &mut h_lhs, &mut h_rhs, span) {
            return opt_eq;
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
        if let Type::TypeParam { id, name, .. } = repr {
            if matches!(
                self.type_param_bound(*id),
                Some(
                    crate::types::ConceptBound::Key
                        | crate::types::ConceptBound::Ordered
                        | crate::types::ConceptBound::Int
                )
            ) {
                return true;
            }
            self.errors.push(
                SemaError::new(
                    format!("cannot compare type parameter `{name}` with `==` or `!=`"),
                    span,
                )
                .with_fix(format!("add bound `[{name}: Key]`")),
            );
            return false;
        }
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
        let is_num_mix = (self.underlying_int_kind(lhs_ty).is_some()
            || self.peel_distinct(lhs_ty).is_float())
            && (self.underlying_int_kind(rhs_ty).is_some()
                || self.peel_distinct(rhs_ty).is_float());
        if is_num_mix
            || ((self.distinct_id_of(lhs_ty).is_some() || self.distinct_id_of(rhs_ty).is_some())
                && self.peel_distinct(lhs_ty) == self.peel_distinct(rhs_ty))
        {
            let rhs_text = self.slice(rhs_span);
            err = err.with_fix(format!("convert one side first, e.g. `{lt}({rhs_text})`"));
        }
        self.errors.push(err);
    }

    fn try_check_option_value_eq(
        &mut self,
        op: BinaryOp,
        h_lhs: &mut HirExpr,
        h_rhs: &mut HirExpr,
        span: Span,
    ) -> Option<HirExpr> {
        if h_lhs.ty == h_rhs.ty {
            return None;
        }
        let (opt_inner, val_is_rhs) = match (h_lhs.ty.peel_alias(), h_rhs.ty.peel_alias()) {
            (Type::Option(inner), _) => (inner.as_ref().clone(), true),
            (_, Type::Option(inner)) => (inner.as_ref().clone(), false),
            _ => return None,
        };
        let val = if val_is_rhs { &mut *h_rhs } else { &mut *h_lhs };
        let compatible = if opt_inner == val.ty {
            true
        } else if let (Some(ok), Some(vk)) = (opt_inner.as_int(), val.ty.as_int()) {
            IntKind::common_widened(ok, vk).is_some()
        } else if matches!(
            (opt_inner.peel_alias(), val.ty.peel_alias()),
            (Type::View(ve), Type::Array { elem: ae, .. }) if ve == ae
        ) {
            let vspan = val.span;
            let orig = std::mem::replace(val, hir_error(vspan));
            *val = HirExpr {
                kind: HirExprKind::ArrayToView(Box::new(orig)),
                ty: opt_inner.clone(),
                span: vspan,
            };
            true
        } else if matches!(
            (opt_inner.peel_alias(), val.ty.peel_alias()),
            (Type::View(ve), Type::List(ae)) if ve == ae
        ) || (matches!(
            opt_inner.peel_alias(),
            Type::View(ve) if **ve == Type::Int(IntKind::U8)
        ) && val.ty == Type::String)
        {
            let vspan = val.span;
            let orig = std::mem::replace(val, hir_error(vspan));
            *val = HirExpr {
                kind: HirExprKind::ListToView(Box::new(orig)),
                ty: opt_inner.clone(),
                span: vspan,
            };
            true
        } else {
            false
        };
        if !compatible {
            return None;
        }
        if !self.check_type_comparable(&opt_inner, span) {
            return Some(hir_error(span));
        }
        let lhs_e = std::mem::replace(h_lhs, hir_error(span));
        let rhs_e = std::mem::replace(h_rhs, hir_error(span));
        Some(HirExpr {
            kind: HirExprKind::Binary {
                op,
                lhs: Box::new(lhs_e),
                rhs: Box::new(rhs_e),
            },
            ty: Type::Bool,
            span,
        })
    }

    fn equality_hint_for_other(&self, expr: &Expr, other_ty: &Type) -> Option<Type> {
        if needs_expected_type_hint(expr) {
            return Some(other_ty.clone());
        }
        let target = match other_ty.peel_alias() {
            Type::Option(inner) => inner.as_ref(),
            _ => other_ty,
        };
        if is_number_literal(expr) && self.peel_distinct(target).is_float() {
            return Some(target.clone());
        }
        if let Some(did) = self.distinct_id_of(target)
            && self.distinct_defs[did.0].repr_ty.as_int().is_some()
            && is_untyped_int_expr(expr)
        {
            return Some(Type::Distinct(did));
        }
        if let Type::TypeParam { id, .. } = target.peel_alias()
            && self.type_param_bound(*id) == Some(crate::types::ConceptBound::Int)
            && is_untyped_int_expr(expr)
        {
            return Some(target.clone());
        }
        if let Some(k) = target.as_int()
            && is_untyped_int_expr(expr)
            && literal_fits_kind(expr, k, self.active_int_width)
        {
            return Some(Type::Int(k));
        }
        if matches!(expr.kind, ExprKind::ArrayLit(_))
            && matches!(target.peel_alias(), Type::View(_))
        {
            return Some(target.clone());
        }
        None
    }

    fn check_equality_operands(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        ctx: &mut FnContext,
    ) -> (HirExpr, HirExpr) {
        let lhs_arr = matches!(lhs.kind, ExprKind::ArrayLit(_));
        let rhs_arr = matches!(rhs.kind, ExprKind::ArrayLit(_));
        let lhs_flt = is_untyped_float_expr(lhs);
        let rhs_flt = is_untyped_float_expr(rhs);
        let lhs_needs_hint =
            is_untyped_int_expr(lhs) || lhs_flt || needs_expected_type_hint(lhs) || lhs_arr;
        let rhs_needs_hint =
            is_untyped_int_expr(rhs) || rhs_flt || needs_expected_type_hint(rhs) || rhs_arr;

        let (l, r) = if mixes_float_and_whole_literal(lhs, rhs) {
            let float = Type::Float(FloatKind::F64);
            (
                self.check_expr(lhs, Some(&float), ctx),
                self.check_expr(rhs, Some(&float), ctx),
            )
        } else if lhs_needs_hint && !rhs_needs_hint {
            let r = self.check_expr(rhs, None, ctx);
            let r_val_ty = r.ty.ptr_inner().map_or(&r.ty, |(t, _)| t);
            let hint = self.equality_hint_for_other(lhs, r_val_ty);
            let l = self.check_expr(lhs, hint.as_ref(), ctx);
            (l, r)
        } else if rhs_needs_hint && !lhs_needs_hint {
            let l = self.check_expr(lhs, None, ctx);
            let l_val_ty = l.ty.ptr_inner().map_or(&l.ty, |(t, _)| t);
            let hint = self.equality_hint_for_other(rhs, l_val_ty);
            let r = self.check_expr(rhs, hint.as_ref(), ctx);
            (l, r)
        } else {
            let lhs_is_enum_ctor = is_likely_enum_variant_expr(lhs);
            let rhs_is_enum_ctor = is_likely_enum_variant_expr(rhs);
            if lhs_is_enum_ctor && !rhs_is_enum_ctor {
                let r = self.check_expr(rhs, None, ctx);
                let l_hint = matches!(self.peel_distinct(peel_lift_target(&r.ty)), Type::Enum(_))
                    .then_some(&r.ty);
                let l = self.check_expr(lhs, l_hint, ctx);
                (l, r)
            } else {
                let l = self.check_expr(lhs, None, ctx);
                let r_hint = matches!(self.peel_distinct(peel_lift_target(&l.ty)), Type::Enum(_))
                    .then_some(&l.ty);
                let r = self.check_expr(rhs, r_hint, ctx);
                (l, r)
            }
        };
        if let HirExprKind::Local(lid) = l.kind
            && !super::first_use::is_undecided_or_literal_expr(rhs, ctx)
            && !r.ty.is_error()
        {
            self.note_local_binary_use(lid, &r.ty, l.span, rhs.span, true, ctx);
        }
        if let HirExprKind::Local(lid) = r.kind
            && !super::first_use::is_undecided_or_literal_expr(lhs, ctx)
            && !l.ty.is_error()
        {
            self.note_local_binary_use(lid, &l.ty, r.span, lhs.span, true, ctx);
        }
        (l, r)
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
        allow_float: bool,
        ctx: &mut FnContext,
    ) -> (HirExpr, HirExpr) {
        let lhs_untyped = is_untyped_int_expr(lhs);
        let rhs_untyped = is_untyped_int_expr(rhs);
        let (l, r) = if lhs_untyped && !rhs_untyped {
            let r = self.check_expr(rhs, hint_ty, ctx);
            let l = self.check_whole_literal_beside(lhs, &r.ty, hint, allow_float, ctx);
            (l, r)
        } else if rhs_untyped && !lhs_untyped {
            let l = self.check_expr(lhs, hint_ty, ctx);
            let r = self.check_whole_literal_beside(rhs, &l.ty, hint, allow_float, ctx);
            (l, r)
        } else {
            // Two whole-number literals stay integers: `1 / 2` is never `0.5`.
            let int_hint = hint_ty.filter(|t| self.underlying_int_kind(t).is_some());
            (
                self.check_expr(lhs, int_hint, ctx),
                self.check_expr(rhs, int_hint, ctx),
            )
        };
        if let HirExprKind::Local(lid) = l.kind
            && !super::first_use::is_undecided_or_literal_expr(rhs, ctx)
            && !r.ty.is_error()
        {
            self.note_local_binary_use(lid, &r.ty, l.span, rhs.span, false, ctx);
        }
        if let HirExprKind::Local(lid) = r.kind
            && !super::first_use::is_undecided_or_literal_expr(lhs, ctx)
            && !l.ty.is_error()
        {
            self.note_local_binary_use(lid, &l.ty, r.span, lhs.span, false, ctx);
        }
        (l, r)
    }

    /// Checks a whole-number literal that stands beside a value of type `other`.
    fn check_whole_literal_beside(
        &mut self,
        literal: &Expr,
        other: &Type,
        hint: Option<IntKind>,
        allow_float: bool,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if allow_float && let Some(float) = self.float_behind(other) {
            return self.check_expr(literal, Some(&float), ctx);
        }
        if let Some(did) = self.distinct_id_of(other)
            && self.distinct_defs[did.0].repr_ty.as_int().is_some()
        {
            return self.check_expr(literal, Some(&Type::Distinct(did)), ctx);
        }
        let target = choose_literal_target(literal, other.as_int(), hint, self.active_int_width);
        self.check_expr(literal, target.map(Type::Int).as_ref(), ctx)
    }

    /// `ty`, or what a pointer to it reaches, when that is a float.
    fn float_behind(&self, ty: &Type) -> Option<Type> {
        let target = ty.ptr_inner().map_or(ty, |(inner, _)| inner);
        self.peel_distinct(target)
            .is_float()
            .then(|| target.clone())
    }

    #[allow(clippy::too_many_arguments)]
    fn check_num_pair_with_expected(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        expected: Option<&Type>,
        op_desc: &str,
        trailing_op: Option<BinaryOp>,
        allow_float: bool,
        ctx: &mut FnContext,
    ) -> (HirExpr, HirExpr, Type) {
        let hint = expected.and_then(Type::as_int);
        let hint_ty = expected.filter(|t| {
            self.underlying_int_kind(t).is_some()
                || (allow_float && self.peel_distinct(t).is_float())
        });
        let (h_lhs, h_rhs) =
            self.check_num_pair_operands(lhs, rhs, hint, hint_ty, allow_float, ctx);
        let mut h_lhs = self.auto_deref_ptr(h_lhs);
        let mut h_rhs = self.auto_deref_ptr(h_rhs);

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

        let lhs_flt = self.peel_distinct(&h_lhs.ty).as_float();
        let rhs_flt = self.peel_distinct(&h_rhs.ty).as_float();
        if allow_float && (lhs_flt.is_some() || rhs_flt.is_some()) {
            return self.finish_float_pair(h_lhs, h_rhs, lhs_flt, rhs_flt, lhs, rhs, op_desc);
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

    fn check_num_pair_operands(
        &mut self,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<IntKind>,
        hint_ty: Option<&Type>,
        allow_float: bool,
        ctx: &mut FnContext,
    ) -> (HirExpr, HirExpr) {
        let lhs_flt = allow_float && is_untyped_float_expr(lhs);
        let rhs_flt = allow_float && is_untyped_float_expr(rhs);
        let flt_hint = hint_ty.filter(|t| self.peel_distinct(t).is_float());
        if (lhs_flt && rhs_flt) || (allow_float && mixes_float_and_whole_literal(lhs, rhs)) {
            let float = flt_hint.cloned().unwrap_or(Type::Float(FloatKind::F64));
            return (
                self.check_expr(lhs, Some(&float), ctx),
                self.check_expr(rhs, Some(&float), ctx),
            );
        }
        if lhs_flt {
            let r = self.check_expr(rhs, hint_ty, ctx);
            let other = self.float_behind(&r.ty);
            let l = self.check_expr(lhs, other.as_ref().or(flt_hint), ctx);
            return (l, r);
        }
        if rhs_flt {
            let l = self.check_expr(lhs, hint_ty, ctx);
            let other = self.float_behind(&l.ty);
            let r = self.check_expr(rhs, other.as_ref().or(flt_hint), ctx);
            return (l, r);
        }
        self.check_int_pair_operands(lhs, rhs, hint, hint_ty, allow_float, ctx)
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_float_pair(
        &mut self,
        h_lhs: HirExpr,
        h_rhs: HirExpr,
        lhs_flt: Option<FloatKind>,
        rhs_flt: Option<FloatKind>,
        lhs: &Expr,
        rhs: &Expr,
        op_desc: &str,
    ) -> (HirExpr, HirExpr, Type) {
        if lhs_flt.is_some() && rhs_flt.is_some() && h_lhs.ty == h_rhs.ty {
            let res_ty = h_lhs.ty.clone();
            return (h_lhs, h_rhs, res_ty);
        }
        let lt = self.type_name(&h_lhs.ty);
        let rt = self.type_name(&h_rhs.ty);
        let rhs_text = self.slice(rhs.span);
        let lhs_text = self.slice(lhs.span);
        let fix = if lhs_flt.is_some() && self.underlying_int_kind(&h_rhs.ty).is_some() {
            format!("convert the integer first, e.g. `{lt}({rhs_text})`")
        } else if rhs_flt.is_some() && self.underlying_int_kind(&h_lhs.ty).is_some() {
            format!("convert the integer first, e.g. `{rt}({lhs_text})`")
        } else if lhs_flt.is_some() && rhs_flt.is_some() {
            format!("convert one side first, e.g. `{lt}({rhs_text})`")
        } else {
            format!("both operands of `{op_desc}` must have the same float type")
        };
        self.errors.push(
            SemaError::new(
                format!("cannot mix `{lt}` and `{rt}` with `{op_desc}`"),
                lhs.span.merge(rhs.span),
            )
            .with_fix(fix),
        );
        (h_lhs, h_rhs, Type::Error)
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
        self.check_num_pair_with_expected(lhs, rhs, expected, op_desc, trailing_op, false, ctx)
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

    fn try_check_int_type_param_arith(
        &mut self,
        op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        let exp_tp = expected.filter(|t| matches!(t.peel_alias(), Type::TypeParam { .. }));
        let lhs_untyped = is_untyped_int_expr(lhs);
        let rhs_untyped = is_untyped_int_expr(rhs);
        let probe_tp = if let Some(tp) = exp_tp {
            Some(tp.clone())
        } else if !lhs_untyped {
            let saved_errs = self.errors.len();
            let saved_hints = self.hints.len();
            let l = self.check_expr(lhs, None, ctx);
            self.errors.truncate(saved_errs);
            self.hints.truncate(saved_hints);
            matches!(l.ty.peel_alias(), Type::TypeParam { .. }).then_some(l.ty)
        } else if !rhs_untyped {
            let saved_errs = self.errors.len();
            let saved_hints = self.hints.len();
            let r = self.check_expr(rhs, None, ctx);
            self.errors.truncate(saved_errs);
            self.hints.truncate(saved_hints);
            matches!(r.ty.peel_alias(), Type::TypeParam { .. }).then_some(r.ty)
        } else {
            None
        }?;
        let Type::TypeParam { id, name, .. } = probe_tp.peel_alias().clone() else {
            return None;
        };
        if self.type_param_bound(id) != Some(crate::types::ConceptBound::Int) {
            let _ = self.check_expr(lhs, None, ctx);
            let _ = self.check_expr(rhs, None, ctx);
            self.errors.push(
                SemaError::new(
                    format!(
                        "operator `{}` cannot be used on type parameter `{name}`",
                        op.as_str()
                    ),
                    span,
                )
                .with_fix(format!("add bound `[{name}: Int]`")),
            );
            return Some(hir_error(span));
        }
        let h_lhs = self.check_expr(lhs, Some(&probe_tp), ctx);
        let h_rhs = self.check_expr(rhs, Some(&probe_tp), ctx);
        if h_lhs.ty.is_error() || h_rhs.ty.is_error() {
            return Some(hir_error(span));
        }
        if h_lhs.ty != probe_tp || h_rhs.ty != probe_tp {
            let lt = self.type_name(&h_lhs.ty);
            let rt = self.type_name(&h_rhs.ty);
            self.errors.push(SemaError::new(
                format!("cannot apply `{}` to `{lt}` and `{rt}`", op.as_str()),
                span,
            ));
            return Some(hir_error(span));
        }
        Some(HirExpr {
            kind: HirExprKind::Binary {
                op,
                lhs: Box::new(h_lhs),
                rhs: Box::new(h_rhs),
            },
            ty: probe_tp,
            span,
        })
    }
}

fn is_number_literal(expr: &Expr) -> bool {
    is_untyped_int_expr(expr) || is_untyped_float_expr(expr)
}

/// `1 + 2.0` or `2.0 + 1`: the whole number beside the float is a float too.
fn mixes_float_and_whole_literal(lhs: &Expr, rhs: &Expr) -> bool {
    (is_untyped_float_expr(lhs) && is_untyped_int_expr(rhs))
        || (is_untyped_int_expr(lhs) && is_untyped_float_expr(rhs))
}

fn is_likely_enum_variant_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Group(inner) => is_likely_enum_variant_expr(inner),
        ExprKind::Field { object, .. } => {
            matches!(
                &object.kind,
                ExprKind::Ident(id) if id.name.chars().next().is_some_and(char::is_uppercase)
            ) || matches!(
                &object.kind,
                ExprKind::Field { field, .. } if field.name.chars().next().is_some_and(char::is_uppercase)
            ) || matches!(&object.kind, ExprKind::GenericTypeRef(_))
        }
        ExprKind::MethodCall { receiver, .. } => {
            matches!(
                &receiver.kind,
                ExprKind::Ident(id) if id.name.chars().next().is_some_and(char::is_uppercase)
            ) || matches!(
                &receiver.kind,
                ExprKind::Field { field, .. } if field.name.chars().next().is_some_and(char::is_uppercase)
            ) || matches!(&receiver.kind, ExprKind::GenericTypeRef(_))
        }
        _ => false,
    }
}
