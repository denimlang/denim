//! General expression checking: literals, identifiers, unary ops, `ref`/`weak`, and `if` expressions.

use std::collections::HashSet;

use denim_syntax::Span;
use denim_syntax::ast::{
    Expr, ExprKind, Ident, IfExpr, PrefixBracketExpr, PrefixBracketKind, StringPart, UnaryOp,
};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirIfExpr, HirIfExprBranch, HirStringPart, is_view_type};
use crate::types::{FloatKind, FnParamType, IntKind, Type};

use super::Checker;
use super::constructors::expr_to_type_expr;
use super::context::FnContext;
use super::lift::{ArmErrorFlags, peel_for_none, peel_lift_target};
use super::raw_ptr::layout_builtin_name;
use super::types::{contains_unstorable_capability, is_builtin_type_name};

impl<'a> Checker<'a> {
    pub(super) fn check_expr(
        &mut self,
        expr: &Expr,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if !matches!(&expr.kind, ExprKind::Call { .. } | ExprKind::Group(_)) {
            ctx.needs_own_on_unwrap = false;
            ctx.in_return_expr = false;
        }
        let expected = expected.filter(|ty| !self.is_undecided_type_arg(ty));
        match &expr.kind {
            ExprKind::IntLit(v) => self.check_int_lit(*v, false, expr.span, expected),
            ExprKind::FloatLit(raw) => self.check_float_lit(raw, false, expr.span, expected),
            ExprKind::BoolLit(b) => HirExpr {
                kind: HirExprKind::BoolLit(*b),
                ty: Type::Bool,
                span: expr.span,
            },
            ExprKind::StringLit(s) => HirExpr {
                kind: HirExprKind::StringLit(s.clone()),
                ty: Type::String,
                span: expr.span,
            },
            ExprKind::StringInterp(parts) => self.check_string_interp_expr(parts, expr.span, ctx),
            ExprKind::Ident(ident) => self.check_ident_expr(ident, expected, ctx),
            ExprKind::SelfExpr => self.check_self_expr(expr.span, ctx),
            ExprKind::Group(inner) => self.check_expr(inner, expected, ctx),
            ExprKind::Unary { op, expr: inner } => {
                self.check_unary_expr(*op, inner, expr.span, expected, ctx)
            }
            ExprKind::Binary { op, lhs, rhs } => {
                self.check_binary_expr(*op, lhs, rhs, expr.span, expected, ctx)
            }
            ExprKind::Range { .. } => {
                self.errors.push(
                    SemaError::new(
                        "ranges can only be used in `for` loops or slices",
                        expr.span,
                    )
                    .with_fix("use this range in `for i in ...` or `arr[...]`"),
                );
                hir_error(expr.span)
            }
            ExprKind::Call { callee, args } => {
                self.check_call_expr(callee, args, expr.span, expected, ctx)
            }
            ExprKind::MethodCall {
                receiver,
                method,
                type_args,
                args,
            } => {
                self.check_method_call(receiver, method, type_args, args, expr.span, expected, ctx)
            }
            ExprKind::Field { object, field } => {
                self.check_field_expr(object, field, expr.span, expected, ctx)
            }
            ExprKind::ContextVariant { variant, args } => {
                self.check_context_variant_expr(variant, args.as_deref(), expr.span, expected, ctx)
            }
            ExprKind::Index { object, index } => {
                self.check_index_or_slice_expr(object, index, expr.span, ctx)
            }
            ExprKind::ArrayLit(elems) => self.check_array_lit(elems, expr.span, expected, ctx),
            ExprKind::ListLit(lit) => self.check_list_lit(lit, expr.span, expected, ctx),
            ExprKind::StructLit { ty, fields } => {
                self.check_struct_or_array_zero_lit(ty, fields, expr.span, expected, ctx)
            }
            ExprKind::TypeConv(tc) => self.check_type_conv_expr(&tc.ty, &tc.args, expr.span, ctx),
            ExprKind::GenericCall(gc) => self.check_generic_call_expr(gc, expr.span, expected, ctx),
            ExprKind::GenericTypeRef(ty_expr) => {
                self.check_generic_type_ref_expr(ty_expr, expr.span, expected, ctx)
            }
            ExprKind::If(ie) => self.check_if_expr(ie, expected, ctx),
            ExprKind::Switch(sw) => {
                let hir_sw = self.check_switch(sw, expected, true, ctx);
                let ty = hir_sw.result_ty.clone();
                HirExpr {
                    kind: HirExprKind::Switch(Box::new(hir_sw)),
                    ty,
                    span: expr.span,
                }
            }
            ExprKind::Try(inner) => self.check_try_expr(inner, expr.span, ctx),
            ExprKind::Or {
                expr: inner,
                fallback,
            } => self.check_or_expr(inner, fallback, expr.span, expected, ctx),
            ExprKind::BindElse {
                expr: inner,
                fallback,
            } => self.check_bind_else_expr(inner, fallback, expr.span, ctx),
            ExprKind::Ref(inner) => self.check_ref_expr(inner, expr.span, expected, ctx),
            ExprKind::Weak(inner) => self.check_weak_expr(inner, expr.span, expected, ctx),
            ExprKind::Own(inner) => {
                let h_inner = self.check_expr(inner, expected, ctx);
                if !h_inner.ty.is_error()
                    && (h_inner.ty.is_ptr() || Self::expr_passes_through_ptr_deref(&h_inner))
                {
                    self.errors.push(
                        SemaError::new("cannot move out of a pointer", expr.span).with_fix(
                            "copy or clone the value instead of moving through a pointer",
                        ),
                    );
                    return hir_error(expr.span);
                }
                self.maybe_hint_redundant_own(&h_inner.ty, inner.span, expr.span);
                let ty = h_inner.ty.clone();
                HirExpr {
                    kind: HirExprKind::Own(Box::new(h_inner)),
                    ty,
                    span: expr.span,
                }
            }
            ExprKind::Closure(closure) => self.check_closure_expr(closure, expected, ctx),
            ExprKind::PrefixBracket(pb) => self.check_prefix_bracket_expr(pb, expr.span, ctx),
            ExprKind::Unsafe(blk) => self.check_unsafe_block_expr(blk, expr.span, expected, ctx),
        }
    }

    fn check_generic_type_ref_expr(
        &mut self,
        ty_expr: &denim_syntax::ast::TypeExpr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let Some(index_expr) = self.try_reparse_generic_type_ref_as_index(ty_expr, ctx) {
            return self.check_expr(&index_expr, expected, ctx);
        }
        self.report_type_as_value(ty_expr, span);
        hir_error(span)
    }

    fn check_prefix_bracket_expr(
        &mut self,
        pb: &PrefixBracketExpr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let name = pb.name.name.as_str();
        let is_local = if let Some(lid) = ctx.lookup(name) {
            ctx.mark_used(lid);
            true
        } else {
            false
        };
        let is_value =
            is_local || self.global_map.contains_key(name) || self.const_map.contains_key(name);
        let is_type = is_builtin_type_name(name)
            || self.struct_map.contains_key(name)
            || self.enum_map.contains_key(name)
            || self.type_map.contains_key(name);

        if is_value && !is_type {
            let (msg, repl) = match &pb.kind {
                PrefixBracketKind::List => (
                    format!("`[..]{name}` is a list type; a view of `{name}` is `{name}[..]`"),
                    format!("{name}[..]"),
                ),
                PrefixBracketKind::View => (
                    format!("`[]{name}` is a view type; a view of `{name}` is `{name}[..]`"),
                    format!("{name}[..]"),
                ),
                PrefixBracketKind::Array(idx) => {
                    let idx_text = self.slice(idx.span);
                    (
                        format!(
                            "`[{idx_text}]{name}` is an array type; an element of `{name}` is `{name}[{idx_text}]`"
                        ),
                        format!("{name}[{idx_text}]"),
                    )
                }
            };
            self.errors
                .push(SemaError::new(msg, span).with_code_fix(span, repl));
            return hir_error(span);
        }

        match &pb.kind {
            // A `const` cannot hold a list, so adding `{}` there would not be enough.
            PrefixBracketKind::List if matches!(self.global_value, Some((value, true)) if value == span) =>
            {
                let expr = Expr {
                    kind: ExprKind::PrefixBracket(Box::new(pb.clone())),
                    span,
                };
                if let Some(ty_expr) = expr_to_type_expr(&expr) {
                    self.report_type_as_value(&ty_expr, span);
                }
            }
            PrefixBracketKind::List => {
                self.errors.push(
                    SemaError::new(format!("expected `{{` after `[..]{name}`"), span)
                        .with_code_fix(span, format!("[..]{name}{{}}")),
                );
            }
            PrefixBracketKind::View => {
                self.errors.push(SemaError::new(
                    format!("`[]{name}` is a view type, not a value"),
                    span,
                ));
            }
            PrefixBracketKind::Array(_) => {
                let expr = Expr {
                    kind: ExprKind::PrefixBracket(Box::new(pb.clone())),
                    span,
                };
                if let Some(ty_expr) = expr_to_type_expr(&expr) {
                    self.report_type_as_value(&ty_expr, span);
                }
            }
        }
        hir_error(span)
    }

    pub(super) fn check_string_interp_expr(
        &mut self,
        parts: &[StringPart],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let mut hir_parts = Vec::with_capacity(parts.len());
        for part in parts {
            match part {
                StringPart::Literal(s) => hir_parts.push(HirStringPart::Literal(s.clone())),
                StringPart::Expr { expr: inner, spec } => {
                    self.interp_part_spans.insert(inner.span);
                    self.emit_redundant_deref_hint(inner);
                    let hir_e = self.check_expr(inner, None, ctx);
                    let hir_e = self.auto_deref_ptr(hir_e);
                    let mut format_fn = None;
                    if let Some(ff) = self.check_plain_fmt_expr(&hir_e, None) {
                        format_fn = ff;
                        if let Some(spec) = *spec {
                            let repr = self.peel_distinct(&hir_e.ty);
                            let is_custom_or_tp = format_fn.is_some()
                                || matches!(hir_e.ty.peel_alias(), Type::TypeParam { .. });
                            self.check_format_spec(
                                inner.span,
                                !is_custom_or_tp && matches!(repr, Type::Int(_)),
                                !is_custom_or_tp && matches!(repr, Type::Float(_)),
                                is_custom_or_tp || matches!(repr, Type::String),
                                spec,
                            );
                        }
                    }
                    hir_parts.push(HirStringPart::Expr {
                        expr: hir_e,
                        spec: *spec,
                        format_fn,
                    });
                }
                StringPart::DebugExpr { expr: inner, text } => {
                    self.interp_part_spans.insert(inner.span);
                    self.emit_redundant_deref_hint(inner);
                    let hir_e = self.check_expr(inner, None, ctx);
                    let hir_e = self.auto_deref_ptr(hir_e);
                    if !hir_e.ty.is_error() && !hir_e.ty.is_never() && hir_e.ty == Type::Void {
                        self.errors.push(
                            SemaError::new("cannot format `void` inside `{...=}`", inner.span)
                                .with_fix("use a value expression inside `{...=}`"),
                        );
                    }
                    hir_parts.push(HirStringPart::DebugExpr {
                        text: text.clone(),
                        expr: hir_e,
                    });
                }
            }
        }
        HirExpr {
            kind: HirExprKind::StringInterp(hir_parts),
            ty: Type::String,
            span,
        }
    }

    /// Checks whether `hir_e` can be formatted with plain `{x}` (when `call_name` is `None`)
    /// or passed directly to `print`/`eprint` (when `call_name` is `Some(name)`).
    /// Emits the format error and debug-form fix on failure and returns `false`.
    pub(super) fn check_plain_fmt_expr(
        &mut self,
        hir_e: &HirExpr,
        call_name: Option<&str>,
    ) -> Option<Option<crate::types::FnId>> {
        if let Some(fid) = self.find_user_format_fn(&hir_e.ty) {
            self.concept_used_fns.insert(fid);
            return Some(Some(fid));
        }
        if let Type::TypeParam { id, .. } = hir_e.ty.peel_alias() {
            if self.type_param_has_format_bound(*id) {
                return Some(None);
            }
        } else {
            let repr = self.peel_distinct(&hir_e.ty);
            if repr.is_error()
                || repr.is_never()
                || repr.is_printable()
                || matches!(repr, Type::Enum(_))
            {
                return Some(None);
            }
        }
        let in_interp = call_name.is_none();
        let where_desc = match call_name {
            Some(name) => format!("in `{name}`"),
            None => "inside a string".to_string(),
        };
        let ty_name = self.type_name(&hir_e.ty);
        if hir_e.ty == Type::Void {
            let fix = if in_interp {
                "interpolate a value instead of a `void` expression"
            } else {
                "pass a value instead of a `void` expression"
            };
            self.errors.push(
                SemaError::new(format!("cannot format `void` {where_desc}"), hir_e.span)
                    .with_fix(fix),
            );
            return None;
        }
        let expr_text = self.slice(hir_e.span).trim().to_string();
        let mut err = SemaError::new(
            format!("cannot format `{ty_name}` {where_desc}"),
            hir_e.span,
        );
        err = if expr_text.contains('\n') {
            let hint_form = if in_interp {
                format!("{{{expr_text}=}}")
            } else {
                format!("\"{{{expr_text}=}}\"")
            };
            err.with_hint(format!("use debug form `{hint_form}`"))
        } else {
            let repl = if in_interp {
                format!("{expr_text}=")
            } else {
                format!("\"{{{expr_text}=}}\"")
            };
            err.with_code_fix(hir_e.span, repl)
        };
        self.errors.push(err);
        None
    }

    fn check_format_spec(
        &mut self,
        expr_span: Span,
        is_int: bool,
        is_float: bool,
        is_string: bool,
        spec: denim_syntax::ast::FormatSpec,
    ) {
        if let Some(prec) = spec.precision {
            if !is_float {
                let err = if is_string {
                    let expr_text = self.slice(expr_span).trim();
                    let sliced = if expr_text.contains(char::is_whitespace) {
                        format!("({expr_text})[..{prec}]")
                    } else {
                        format!("{expr_text}[..{prec}]")
                    };
                    SemaError::new("precision needs a float", spec.span)
                        .with_code_fix(Span::new(expr_span.start, spec.span.end), sliced)
                } else {
                    SemaError::new("precision needs a float", spec.span)
                        .with_code_fix(spec.span, spec.render_filtered(true, false, true))
                };
                self.errors.push(err);
                return;
            }
            if prec > 20 {
                let mut clamped = spec;
                clamped.precision = Some(20);
                self.errors.push(
                    SemaError::new("float precision must be between 0 and 20", spec.span)
                        .with_code_fix(spec.span, clamped.render_filtered(true, true, true)),
                );
                return;
            }
        }
        if spec.zero_pad && !(is_int || is_float) {
            self.errors.push(
                SemaError::new("zero padding needs a number", spec.span)
                    .with_code_fix(spec.span, spec.render_filtered(false, true, true)),
            );
            return;
        }
        if let Some(ch) = spec.radix.letter()
            && !is_int
        {
            self.errors.push(
                SemaError::new(format!("`{ch}` formatting needs an integer"), spec.span)
                    .with_code_fix(spec.span, spec.render_filtered(true, true, false)),
            );
        }
    }

    fn check_self_expr(&mut self, span: Span, ctx: &FnContext) -> HirExpr {
        if let (Some(owner), Some(_)) = (ctx.owner, ctx.receiver) {
            HirExpr {
                kind: HirExprKind::SelfRef,
                ty: Self::owner_type(owner),
                span,
            }
        } else {
            self.errors.push(
                SemaError::new(
                    "`self` is only available in methods with a `self` parameter",
                    span,
                )
                .with_fix("add `self` or `mut self` as the first parameter"),
            );
            hir_error(span)
        }
    }

    fn check_unary_expr(
        &mut self,
        op: UnaryOp,
        inner: &Expr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        // Handle negated integer literals directly so `-128` fits in `i8`
        // and `-9223372036854775808` fits in `i64`/`int`.
        if op == UnaryOp::Neg
            && let ExprKind::IntLit(mag) = inner.kind
        {
            return self.check_int_lit(mag, true, span, expected);
        }
        if op == UnaryOp::Neg
            && let ExprKind::FloatLit(raw) = &inner.kind
        {
            return self.check_float_lit(raw, true, span, expected);
        }

        if op == UnaryOp::Deref {
            return self.check_deref_expr(inner, span, ctx);
        }

        let hir_inner = match op {
            UnaryOp::Neg | UnaryOp::BitNot => {
                self.emit_redundant_deref_hint(inner);
                // `~2` stays an integer, so that the error names the missing float conversion.
                let inner_expected = expected
                    .map(peel_lift_target)
                    .filter(|t| op == UnaryOp::Neg || self.expected_float(t).is_none());
                let e = self.check_expr(inner, inner_expected, ctx);
                self.auto_deref_ptr(e)
            }
            UnaryOp::Not => {
                self.emit_redundant_deref_hint(inner);
                let e = self.check_expr(inner, Some(&Type::Bool), ctx);
                self.auto_deref_ptr(e)
            }
            UnaryOp::Deref => unreachable!(),
        };

        if hir_inner.ty.is_error() {
            return hir_error(span);
        }
        if hir_inner.ty.is_never() {
            return hir_inner;
        }

        match op {
            UnaryOp::Neg => self.check_unary_neg(hir_inner, inner.span, span),
            UnaryOp::Deref => unreachable!(),
            UnaryOp::Not => {
                if *self.peel_distinct(&hir_inner.ty) == Type::Bool {
                    let res_ty = if self.distinct_id_of(&hir_inner.ty).is_some() {
                        hir_inner.ty.clone()
                    } else {
                        Type::Bool
                    };
                    HirExpr {
                        kind: HirExprKind::Unary {
                            op: UnaryOp::Not,
                            expr: Box::new(hir_inner),
                        },
                        ty: res_ty,
                        span,
                    }
                } else {
                    let inner_text = self.slice(inner.span).to_string();
                    let found = self.type_name(&hir_inner.ty);
                    let fix = if self.underlying_int_kind(&hir_inner.ty).is_some() {
                        format!(
                            "write `{inner_text} == 0` for a boolean check, or `~{inner_text}` to flip bits"
                        )
                    } else {
                        "use a `bool` value with `!`".to_string()
                    };
                    self.errors.push(
                        SemaError::new(format!("`!` expects `bool`, got `{found}`"), span)
                            .with_fix(fix),
                    );
                    hir_error(span)
                }
            }
            UnaryOp::BitNot => {
                if let Type::TypeParam { id, .. } = hir_inner.ty.peel_alias()
                    && self.type_param_bound(*id) == Some(crate::types::ConceptBound::Int)
                {
                    let res_ty = hir_inner.ty.clone();
                    return HirExpr {
                        kind: HirExprKind::Unary {
                            op: UnaryOp::BitNot,
                            expr: Box::new(hir_inner),
                        },
                        ty: res_ty,
                        span,
                    };
                }
                if let Some(k) = self.underlying_int_kind(&hir_inner.ty) {
                    let res_ty = if self.distinct_id_of(&hir_inner.ty).is_some() {
                        hir_inner.ty.clone()
                    } else {
                        Type::Int(k)
                    };
                    HirExpr {
                        kind: HirExprKind::Unary {
                            op: UnaryOp::BitNot,
                            expr: Box::new(hir_inner),
                        },
                        ty: res_ty,
                        span,
                    }
                } else {
                    let inner_text = self.slice(inner.span).to_string();
                    let found = self.type_name(&hir_inner.ty);
                    let fix = if hir_inner.ty == Type::Bool {
                        format!("write `!{inner_text}` for boolean NOT")
                    } else {
                        "use an integer value with `~`".to_string()
                    };
                    self.errors.push(
                        SemaError::new(format!("`~` expects an integer, got `{found}`"), span)
                            .with_fix(fix),
                    );
                    hir_error(span)
                }
            }
        }
    }

    fn check_unary_neg(&mut self, hir_inner: HirExpr, inner_span: Span, span: Span) -> HirExpr {
        if let Some(fk) = self.peel_distinct(&hir_inner.ty).as_float() {
            let res_ty = if self.distinct_id_of(&hir_inner.ty).is_some() {
                hir_inner.ty.clone()
            } else {
                Type::Float(fk)
            };
            return HirExpr {
                ty: res_ty,
                kind: HirExprKind::Unary {
                    op: UnaryOp::Neg,
                    expr: Box::new(hir_inner),
                },
                span,
            };
        }
        match self.underlying_int_kind(&hir_inner.ty) {
            Some(k) if k.is_signed() => {
                if let Some(v) = self.eval_hir_const_int(&hir_inner)
                    && !v
                        .checked_neg()
                        .is_some_and(|n| k.fits_i128_for(n, self.active_int_width))
                {
                    self.report_const_overflow(k, span);
                    return hir_error(span);
                }
                let res_ty = if self.distinct_id_of(&hir_inner.ty).is_some() {
                    hir_inner.ty.clone()
                } else {
                    Type::Int(k)
                };
                HirExpr {
                    ty: res_ty,
                    kind: HirExprKind::Unary {
                        op: UnaryOp::Neg,
                        expr: Box::new(hir_inner),
                    },
                    span,
                }
            }
            Some(_) => {
                let inner_text = self.slice(inner_span);
                let found = self.type_name(&hir_inner.ty);
                self.errors.push(
                    SemaError::new(format!("cannot negate unsigned `{found}`"), span).with_fix(
                        format!("convert to a signed integer first, e.g. `int({inner_text})`"),
                    ),
                );
                hir_error(span)
            }
            None => {
                let found = self.type_name(&hir_inner.ty);
                self.errors.push(
                    SemaError::new(format!("cannot negate `{found}`"), span)
                        .with_fix("unary `-` only works on signed integers"),
                );
                hir_error(span)
            }
        }
    }

    fn check_ref_expr(
        &mut self,
        inner: &Expr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let exp_inner = match expected.map(|t| peel_lift_target(t).peel_alias()) {
            Some(Type::Ref(t)) => Some(t.as_ref()),
            _ => None,
        };
        let h_inner = self.check_expr(inner, exp_inner, ctx);
        if h_inner.ty.is_error() {
            return hir_error(span);
        }
        if is_view_type(
            &h_inner.ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let name = self.type_name(&h_inner.ty);
            self.errors.push(
                SemaError::new(format!("cannot store view `{name}` inside `ref`"), span)
                    .with_fix("use an owned type such as `[..]T` instead of a view"),
            );
            return hir_error(span);
        }
        if contains_unstorable_capability(
            &h_inner.ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            self.errors.push(
                SemaError::new("cannot store a capability inside `ref`", span)
                    .with_fix("pass capabilities explicitly as parameters"),
            );
            return hir_error(span);
        }
        if self.type_can_reach_mut_fn(&h_inner.ty, false, &mut HashSet::new()) {
            let name = self.type_name(&h_inner.ty);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`ref {name}` can form a reference cycle through `Lock` and a closure (`fn(...)`) that would leak memory"
                    ),
                    span,
                )
                .with_fix("break the cycle with `weak` or store nodes in a `Pool`"),
            );
            return hir_error(span);
        }
        self.check_non_string_move_place("`ref`", &h_inner, inner.span, ctx);
        let inner_ty = h_inner.ty.clone();
        HirExpr {
            kind: HirExprKind::Ref(Box::new(h_inner)),
            ty: Type::Ref(Box::new(inner_ty)),
            span,
        }
    }

    fn check_weak_expr(
        &mut self,
        inner: &Expr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let exp_ref = match expected.map(|t| peel_lift_target(t).peel_alias()) {
            Some(Type::Weak(t)) => Some(Type::Ref(t.clone())),
            _ => None,
        };
        let h_inner = self.check_expr(inner, exp_ref.as_ref(), ctx);
        if h_inner.ty.is_error() {
            return hir_error(span);
        }
        if let Type::Ref(inner_ty) = h_inner.ty.peel_alias().clone() {
            HirExpr {
                kind: HirExprKind::Weak(Box::new(h_inner)),
                ty: Type::Weak(inner_ty),
                span,
            }
        } else {
            let found = self.type_name(&h_inner.ty);
            self.errors.push(
                SemaError::new(
                    format!("`weak` expects a `ref T` value, got `{found}`"),
                    span,
                )
                .with_fix("create a `ref` first with `ref value`"),
            );
            hir_error(span)
        }
    }

    fn check_int_param_lit(
        &mut self,
        mag: u128,
        negative: bool,
        span: Span,
        tp_ty: &Type,
        name: &str,
    ) -> HirExpr {
        if negative {
            self.errors.push(
                SemaError::new(
                    format!(
                        "negative number `-{mag}` cannot be `{name}` (`Int` includes unsigned types)"
                    ),
                    span,
                )
                .with_fix("use a non-negative literal or a signed integer type"),
            );
            return hir_error(span);
        }
        if !IntKind::I8.fits_non_negative(mag) {
            self.errors.push(
                SemaError::new(
                    format!("`{mag}` does not fit every `Int` type (`i8` holds -128..=127)"),
                    span,
                )
                .with_fix("use a literal in `0..=127` or convert explicitly"),
            );
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::IntLit(crate::hir::HirIntLit::Val(i128::try_from(mag).unwrap_or(0))),
            ty: tp_ty.clone(),
            span,
        }
    }

    fn check_int_lit(
        &mut self,
        mag: u128,
        negative: bool,
        span: Span,
        expected: Option<&Type>,
    ) -> HirExpr {
        let expected = expected.map(peel_lift_target);
        if let Some(tp_ty @ Type::TypeParam { id, name, .. }) = expected.map(Type::peel_alias)
            && self.type_param_bound(*id) == Some(crate::types::ConceptBound::Int)
        {
            return self.check_int_param_lit(mag, negative, span, tp_ty, name);
        }
        if let Some((kind, float_ty)) = expected.and_then(|t| self.expected_float(t)) {
            return self.check_whole_float_lit(mag, negative, span, kind, float_ty);
        }
        let distinct_id = expected.and_then(|t| self.distinct_id_of(t));
        let (target, res_ty, target_label) = match distinct_id {
            Some(did) => match self.distinct_defs[did.0].repr_ty.as_int() {
                Some(k) => (k, Type::Distinct(did), self.distinct_names[did.0].clone()),
                None => (IntKind::Int, Type::Int(IntKind::Int), "int".to_string()),
            },
            None => {
                let k = expected.and_then(Type::as_int).unwrap_or(IntKind::Int);
                (k, Type::Int(k), k.name().to_string())
            }
        };

        let val = if negative {
            if !target.is_signed() {
                self.errors.push(
                    SemaError::new(
                        format!("negative number `-{mag}` cannot be `{target_label}`"),
                        span,
                    )
                    .with_fix("use a signed integer type or a non-negative number"),
                );
                return hir_error(span);
            }
            if !target.fits_negative_for(mag, self.active_int_width) {
                return self.int_lit_range_error(
                    mag,
                    true,
                    target,
                    &target_label,
                    distinct_id.is_some(),
                    span,
                );
            }
            -(i128::try_from(mag).unwrap_or(0))
        } else {
            if !target.fits_non_negative_for(mag, self.active_int_width) {
                return self.int_lit_range_error(
                    mag,
                    false,
                    target,
                    &target_label,
                    distinct_id.is_some(),
                    span,
                );
            }
            i128::try_from(mag).unwrap_or(0)
        };

        // Literals adopting a ruled `distinct` or ruled `type` alias meet its rule at compile time.
        if let Some(did) = distinct_id {
            if let Some(rule) = self.distinct_defs[did.0].rule.clone()
                && self.eval_const_rule_violation(&rule, val)
            {
                self.errors.push(SemaError::new(
                    format!(
                        "`{val}` does not satisfy `{target_label}` (`{}`)",
                        rule.text
                    ),
                    span,
                ));
                return hir_error(span);
            }
        } else if let Some((alias_name, rule)) = expected.and_then(|t| self.alias_rule_of(t))
            && self.eval_const_rule_violation(&rule, val)
        {
            self.errors.push(SemaError::new(
                format!("`{val}` does not satisfy `{alias_name}` (`{}`)", rule.text),
                span,
            ));
            return hir_error(span);
        }

        HirExpr {
            kind: HirExprKind::IntLit(crate::hir::HirIntLit::Val(val)),
            ty: res_ty,
            span,
        }
    }

    fn int_lit_range_error(
        &mut self,
        mag: u128,
        negative: bool,
        target: IntKind,
        target_label: &str,
        is_distinct: bool,
        span: Span,
    ) -> HirExpr {
        let sign = if negative { "-" } else { "" };
        let mut err = SemaError::new(
            format!(
                "`{sign}{mag}` does not fit in `{target_label}` ({})",
                target.range_desc_for(self.active_int_width)
            ),
            span,
        );
        if target == IntKind::Int
            && self.active_int_width == crate::types::IntWidth::Portable32Or64
            && !is_distinct
        {
            err = err.with_fix(format!(
                "`int` is only guaranteed to be 32 bits; write `i64({sign}{mag})`"
            ));
        } else if negative {
            err = err.with_fix("use a wider signed integer type");
        } else {
            err = err.with_fix("use a wider integer type");
        }
        self.errors.push(err);
        hir_error(span)
    }

    /// The float type a number literal takes where `expected` is wanted, if it is one.
    fn expected_float(&self, expected: &Type) -> Option<(FloatKind, Type)> {
        let kind = self.peel_distinct(expected).as_float()?;
        let ty = match self.distinct_id_of(expected) {
            Some(did) => Type::Distinct(did),
            None => Type::Float(kind),
        };
        Some((kind, ty))
    }

    /// A whole-number literal such as `2` where a float is expected: the same bits as `2.0`.
    fn check_whole_float_lit(
        &mut self,
        mag: u128,
        negative: bool,
        span: Span,
        kind: FloatKind,
        ty: Type,
    ) -> HirExpr {
        if let Some(bits) = kind.exact_whole_bits(mag, negative) {
            return HirExpr {
                kind: HirExprKind::FloatLit { bits, kind },
                ty,
                span,
            };
        }
        let sign = if negative { "-" } else { "" };
        let nearest = kind
            .parse_literal(&mag.to_string(), negative)
            .map(|bits| match kind {
                FloatKind::F32 => {
                    format!("{:.1}", f32::from_bits(u32::try_from(bits).unwrap_or(0)))
                }
                FloatKind::F64 => format!("{:.1}", f64::from_bits(bits)),
            });
        let err = SemaError::new(
            format!("`{}` cannot hold `{sign}{mag}` exactly", kind.name()),
            span,
        );
        self.errors.push(match nearest {
            Some(text) => err.with_code_fix(span, text),
            None => err.with_fix("use a smaller value or `f64`"),
        });
        hir_error(span)
    }

    fn check_float_lit(
        &mut self,
        raw: &str,
        neg: bool,
        span: Span,
        expected: Option<&Type>,
    ) -> HirExpr {
        let expected = expected.map(peel_lift_target);
        let (kind, res_ty) = expected
            .and_then(|t| self.expected_float(t))
            .unwrap_or((FloatKind::F64, Type::Float(FloatKind::F64)));

        let Some(bits) = kind.parse_literal(raw, neg) else {
            let shown = if neg {
                format!("-{raw}")
            } else {
                raw.to_string()
            };
            let fix = if kind == FloatKind::F32 {
                "use a smaller value, `f64`, or `f32.INF`"
            } else {
                "use a smaller value or `f64.INF`"
            };
            self.errors.push(
                SemaError::new(
                    format!("float literal `{shown}` overflows `{}`", kind.name()),
                    span,
                )
                .with_fix(fix),
            );
            return hir_error(span);
        };

        HirExpr {
            kind: HirExprKind::FloatLit { bits, kind },
            ty: res_ty,
            span,
        }
    }

    pub(super) fn alias_rule_of(&self, ty: &Type) -> Option<(String, crate::hir::HirRule)> {
        let Type::Alias { name, .. } = ty else {
            return None;
        };
        let rule = if let Some((pkg, tname)) = name.split_once('.') {
            self.pkg_exports
                .get(pkg)
                .and_then(|ex| ex.types.get(tname))
                .and_then(|td| td.rule.clone())?
        } else {
            self.type_map.get(name).and_then(|td| td.rule.clone())?
        };
        Some((name.clone(), rule))
    }

    fn check_ident_expr(
        &mut self,
        ident: &Ident,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if ident.name == "_" {
            self.errors.push(
                SemaError::new("`_` discards a value and cannot be read", ident.span)
                    .with_fix("give the variable a name instead of `_`"),
            );
            return hir_error(ident.span);
        }
        if let Some(lid) = ctx.lookup(&ident.name) {
            ctx.mark_used(lid);
            self.record_def(ident.span, ctx.name_span(lid));
            if let Some(exp) = expected {
                self.note_local_use_expected(lid, exp, ident.span, true, ctx);
            }
            if let Some((decided_ty, decide_span)) = ctx.decided_from_use.get(&lid).cloned()
                && ident.span != decide_span
            {
                ctx.decided_local_uses
                    .push((ident.span, decided_ty, decide_span));
            }
            let ty = ctx.locals[lid.0].ty.clone();
            return HirExpr {
                kind: HirExprKind::Local(lid),
                ty,
                span: ident.span,
            };
        }
        if let Some(sid) = ctx.struct_field_scope
            && let Some((field_idx, fdef)) = self.struct_defs[sid.0]
                .fields
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == ident.name)
        {
            let fspan = fdef.span;
            let ty = fdef.ty.clone();
            self.record_def(ident.span, fspan);
            return HirExpr {
                kind: HirExprKind::Field {
                    object: Box::new(HirExpr {
                        kind: HirExprKind::SelfRef,
                        ty: Type::Struct(sid),
                        span: ident.span,
                    }),
                    field: crate::hir::HirField::StructField(field_idx),
                },
                ty,
                span: ident.span,
            };
        }
        if let Some(inner_lid) = ctx.capture_outer(&ident.name, ident.span) {
            self.record_def(ident.span, ctx.name_span(inner_lid));
            let ty = ctx.locals[inner_lid.0].ty.clone();
            return HirExpr {
                kind: HirExprKind::Local(inner_lid),
                ty,
                span: ident.span,
            };
        }
        if let Some(&cid) = self.const_map.get(&ident.name) {
            let def_span = self.const_infos[cid.0].span;
            self.record_def(ident.span, def_span);
            let ty = self.const_infos[cid.0].ty.clone();
            return HirExpr {
                kind: HirExprKind::Const(cid),
                ty,
                span: ident.span,
            };
        }
        if let Some(&gid) = self.global_map.get(&ident.name) {
            let def_span = self.global_infos[gid.0].span;
            self.record_def(ident.span, def_span);
            let ty = self.global_infos[gid.0].ty.clone();
            return HirExpr {
                kind: HirExprKind::Global(gid),
                ty,
                span: ident.span,
            };
        }
        if ident.name == "None" && self.hidden_builtin_type_decl("None").is_none() {
            if let Some(opt_ty) = expected.and_then(peel_for_none) {
                return HirExpr {
                    kind: HirExprKind::OptionNone,
                    ty: opt_ty.clone(),
                    span: ident.span,
                };
            }
            self.errors.push(
                SemaError::new("cannot tell what `Option` type `None` has here", ident.span)
                    .with_code_fix(ident.span, "Option[int](None)")
                    .with_fix("give the type with `Option[T](None)`, or use `None` where an `Option[T]` is expected"),
            );
            return hir_error(ident.span);
        }
        if let Some(&fid) = self.fn_map.get(&ident.name) {
            return self.check_fn_ref_ident(fid, ident.span);
        }
        if let Some(core) = self.core_exports() {
            if let Some(&cid) = core.consts.get(&ident.name) {
                let def_span = self.const_infos[cid.0].span;
                self.record_def(ident.span, def_span);
                let ty = self.const_infos[cid.0].ty.clone();
                return HirExpr {
                    kind: HirExprKind::Const(cid),
                    ty,
                    span: ident.span,
                };
            }
            if let Some(&fid) = core.fns.get(&ident.name) {
                return self.check_fn_ref_ident(fid, ident.span);
            }
        }
        self.report_non_value_ident(ident, ctx)
    }

    fn check_fn_ref_ident(&mut self, fid: crate::types::FnId, span: Span) -> HirExpr {
        let def_span = self.fn_sigs[fid.0].span;
        self.record_def(span, def_span);
        let sig = &self.fn_sigs[fid.0];
        if sig.is_unsafe {
            let name = sig.name.clone();
            self.errors.push(
                SemaError::new(
                    format!("cannot use `unsafe fn {name}` as a function value"),
                    span,
                )
                .with_fix("wrap the call in a closure inside an `unsafe` block"),
            );
            return hir_error(span);
        }
        let fn_ty = Type::Fn {
            is_mut: false,
            params: sig
                .params
                .iter()
                .map(|p| FnParamType {
                    mode: p.mode,
                    ty: p.ty.clone(),
                })
                .collect(),
            ret: Box::new(sig.return_type.clone()),
        };
        HirExpr {
            kind: HirExprKind::FnRef(fid),
            ty: fn_ty,
            span,
        }
    }

    fn report_non_value_ident(&mut self, ident: &Ident, ctx: &mut FnContext) -> HirExpr {
        if let Some((kind, decl_span)) = self.hidden_builtin_type_decl(&ident.name) {
            let err = if kind == "enum" {
                SemaError::new(
                    format!("`{}` is an enum type, not a value", ident.name),
                    ident.span,
                )
                .with_fix(format!("pick a variant like `{}.Variant`", ident.name))
            } else {
                let fix = if IntKind::from_name(&ident.name).is_some()
                    || self.type_map.contains_key(&ident.name)
                {
                    format!("convert a value with `{}(...)`", ident.name)
                } else {
                    self.how_to_make_named(&ident.name)
                        .unwrap_or_else(|| format!("create a value with `{}{{...}}`", ident.name))
                };
                SemaError::new(
                    format!("`{}` is a type, not a value", ident.name),
                    ident.span,
                )
                .with_fix(fix)
            };
            let err = if ident.name == "None" {
                Self::annotate_hidden_builtin_type(
                    err,
                    &ident.name,
                    "None",
                    Some((kind, decl_span)),
                )
            } else if Self::is_hidden_builtin_callable(&ident.name) {
                Self::annotate_hidden_builtin_type(
                    err,
                    &ident.name,
                    &format!("{}(...)", ident.name),
                    Some((kind, decl_span)),
                )
            } else {
                err
            };
            self.errors.push(err);
            return hir_error(ident.span);
        }
        if matches!(ident.name.as_str(), "Some" | "Ok" | "Err") {
            let fix = if ident.name == "Ok" {
                "write `Ok(value)` or `Ok()`".to_string()
            } else {
                format!("write `{}(value)`", ident.name)
            };
            self.errors.push(
                SemaError::new(
                    format!("`{}` must be called with parentheses", ident.name),
                    ident.span,
                )
                .with_fix(fix),
            );
            return hir_error(ident.span);
        }
        if matches!(ident.name.as_str(), "panic" | "print" | "eprint") {
            self.errors.push(
                SemaError::new(
                    format!("`{}` is a function, not a value", ident.name),
                    ident.span,
                )
                .with_fix(format!("call it with `{}(...)`", ident.name)),
            );
            return hir_error(ident.span);
        }
        if is_builtin_type_name(&ident.name) || self.names_a_type(&ident.name, ctx) {
            let fix = if IntKind::from_name(&ident.name).is_some() {
                format!("convert a value with `{}(...)`", ident.name)
            } else {
                self.how_to_make_named(&ident.name)
                    .unwrap_or_else(|| format!("create a value with `{}{{...}}`", ident.name))
            };
            self.errors.push(
                SemaError::new(
                    format!("`{}` is a type, not a value", ident.name),
                    ident.span,
                )
                .with_fix(fix),
            );
            return hir_error(ident.span);
        }

        if let Some(name) = layout_builtin_name(&ident.name) {
            self.report_layout_builtin_misuse(name, ident.span, None, ctx);
            return hir_error(ident.span);
        }
        self.errors.push(
            SemaError::new(format!("unknown variable `{}`", ident.name), ident.span).with_fix(
                format!(
                    "declare it with `{} := ...` or check the spelling",
                    ident.name
                ),
            ),
        );
        hir_error(ident.span)
    }

    fn check_if_expr(
        &mut self,
        ie: &IfExpr,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let Some(target) = expected {
            return self.check_if_expr_with_expected(ie, target, ctx);
        }

        let has_ctx_variant = ie
            .branches
            .iter()
            .any(|b| expr_is_context_variant(&b.value))
            || expr_is_context_variant(&ie.else_expr);
        let (mut hint, anchor_idx) = if has_ctx_variant {
            self.probe_if_sibling_hint(ie, ctx)
        } else {
            (None, None)
        };
        let mut heads = Vec::with_capacity(ie.branches.len());
        let mut pending = Vec::with_capacity(ie.branches.len() + 1);
        for (idx, br) in ie.branches.iter().enumerate() {
            let mut arm_hint = if anchor_idx == Some(idx) {
                None
            } else {
                hint.clone()
            };
            if let Some(bind) = &br.bind {
                let (cond, inner_ty) = self.check_opt_bind_expr(&br.cond, "if", bind, ctx);
                let allow_unwrap = Self::expr_is_ident(&br.cond, &bind.name.name);
                ctx.push_scope();
                let lid =
                    self.declare_opt_bind_local(bind, &cond, inner_ty, br.span, allow_unwrap, ctx);
                let arm = self.check_joinable_arm(&br.value, &mut arm_hint, ctx);
                ctx.pop_scope();
                heads.push((Some(lid), cond, br.span));
                pending.push(arm);
            } else {
                let cond = self.check_bool_condition(&br.cond, "if", ctx);
                let arm = self.check_joinable_arm(&br.value, &mut arm_hint, ctx);
                heads.push((None, cond, br.span));
                pending.push(arm);
            }
            if hint.is_none() {
                hint = arm_hint;
            }
        }
        let else_idx = ie.branches.len();
        let mut else_hint = if anchor_idx == Some(else_idx) {
            None
        } else {
            hint.clone()
        };
        pending.push(self.check_joinable_arm(&ie.else_expr, &mut else_hint, ctx));

        let joined = self.join_pending_arms(&pending);
        let mut flags = ArmErrorFlags::default();
        let mut finalized: Vec<HirExpr> = pending
            .into_iter()
            .map(|arm| self.finalize_pending_arm(arm, joined.as_ref(), &mut flags))
            .collect();
        let else_expr = finalized.pop().unwrap_or_else(|| hir_error(ie.span));
        let had_error = else_expr.ty.is_error() || finalized.iter().any(|e| e.ty.is_error());
        let hir_branches = heads
            .into_iter()
            .zip(finalized)
            .map(|((binding, cond, span), value)| HirIfExprBranch {
                binding,
                cond,
                value,
                span,
            })
            .collect();
        let result_ty = match joined {
            Some(t) => t,
            None if had_error => Type::Error,
            None => Type::Never,
        };
        HirExpr {
            kind: HirExprKind::If(Box::new(HirIfExpr {
                branches: hir_branches,
                else_expr,
            })),
            ty: result_ty,
            span: ie.span,
        }
    }

    fn check_if_expr_with_expected(
        &mut self,
        ie: &IfExpr,
        target: &Type,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let mut hir_branches = Vec::with_capacity(ie.branches.len());
        for br in &ie.branches {
            let (binding, cond, raw_val) = if let Some(bind) = &br.bind {
                let (cond, inner_ty) = self.check_opt_bind_expr(&br.cond, "if", bind, ctx);
                let allow_unwrap = Self::expr_is_ident(&br.cond, &bind.name.name);
                ctx.push_scope();
                let lid =
                    self.declare_opt_bind_local(bind, &cond, inner_ty, br.span, allow_unwrap, ctx);
                let val = self.check_expr(&br.value, Some(target), ctx);
                ctx.pop_scope();
                (Some(lid), cond, val)
            } else {
                let cond = self.check_bool_condition(&br.cond, "if", ctx);
                let val = self.check_expr(&br.value, Some(target), ctx);
                (None, cond, val)
            };
            let value = if raw_val.ty.is_error() || raw_val.ty.is_never() || target.is_error() {
                raw_val
            } else {
                self.coerce_or_error(raw_val, target)
            };
            hir_branches.push(HirIfExprBranch {
                binding,
                cond,
                value,
                span: br.span,
            });
        }
        let raw_else = self.check_expr(&ie.else_expr, Some(target), ctx);
        let else_expr = if raw_else.ty.is_error() || raw_else.ty.is_never() || target.is_error() {
            raw_else
        } else {
            self.coerce_or_error(raw_else, target)
        };
        HirExpr {
            kind: HirExprKind::If(Box::new(HirIfExpr {
                branches: hir_branches,
                else_expr,
            })),
            ty: target.clone(),
            span: ie.span,
        }
    }
    fn probe_if_sibling_hint(
        &mut self,
        ie: &IfExpr,
        ctx: &mut FnContext,
    ) -> (Option<Type>, Option<usize>) {
        for (idx, br) in ie.branches.iter().enumerate() {
            if br.bind.is_none() && !needs_expected_type_hint(&br.value) {
                let saved_errs = self.errors.len();
                let saved_hints = self.hints.len();
                let probe = self.check_expr(&br.value, None, ctx);
                self.errors.truncate(saved_errs);
                self.hints.truncate(saved_hints);
                if !probe.ty.is_error() && !probe.ty.is_never() {
                    return (Some(probe.ty), Some(idx));
                }
            }
        }
        if !needs_expected_type_hint(&ie.else_expr) {
            let saved_errs = self.errors.len();
            let saved_hints = self.hints.len();
            let probe = self.check_expr(&ie.else_expr, None, ctx);
            self.errors.truncate(saved_errs);
            self.hints.truncate(saved_hints);
            if !probe.ty.is_error() && !probe.ty.is_never() {
                return (Some(probe.ty), Some(ie.branches.len()));
            }
        }
        (None, None)
    }
}

pub(super) fn expr_is_context_variant(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::ContextVariant { .. } => true,
        ExprKind::Group(inner) => expr_is_context_variant(inner),
        _ => false,
    }
}

pub(super) fn needs_expected_type_hint(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::ContextVariant { .. } => true,
        ExprKind::Ident(id) => id.name == "None",
        ExprKind::Call { callee, .. } => matches!(
            &callee.kind,
            ExprKind::Ident(id) if matches!(id.name.as_str(), "Some" | "Ok" | "Err")
        ),
        ExprKind::Group(inner) => needs_expected_type_hint(inner),
        _ => false,
    }
}

pub(super) fn hir_error(span: Span) -> HirExpr {
    HirExpr {
        kind: HirExprKind::Error,
        ty: Type::Error,
        span,
    }
}

pub(super) fn wrap_widen(expr: HirExpr, from: IntKind, to: IntKind) -> HirExpr {
    let span = expr.span;
    HirExpr {
        kind: HirExprKind::Widen {
            expr: Box::new(expr),
            from,
            to,
        },
        ty: Type::Int(to),
        span,
    }
}

pub(super) fn is_untyped_float_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::FloatLit(_) => true,
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => matches!(inner.kind, ExprKind::FloatLit(_)),
        ExprKind::Group(inner) => is_untyped_float_expr(inner),
        _ => false,
    }
}

pub(super) fn is_untyped_int_expr(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::IntLit(_) => true,
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => matches!(inner.kind, ExprKind::IntLit(_)),
        ExprKind::Group(inner) => is_untyped_int_expr(inner),
        _ => false,
    }
}

pub(super) fn literal_fits_kind(expr: &Expr, kind: IntKind, width: crate::types::IntWidth) -> bool {
    match &expr.kind {
        ExprKind::IntLit(v) => kind.fits_non_negative_for(*v, width),
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            if let ExprKind::IntLit(mag) = inner.kind {
                kind.fits_negative_for(mag, width)
            } else {
                false
            }
        }
        ExprKind::Group(inner) => literal_fits_kind(inner, kind, width),
        _ => false,
    }
}

pub(super) fn choose_literal_target(
    lit_expr: &Expr,
    other_kind: Option<IntKind>,
    hint: Option<IntKind>,
    width: crate::types::IntWidth,
) -> Option<IntKind> {
    if let Some(dst) = hint
        && other_kind.is_none_or(|ok| ok.can_widen_to(dst))
        && literal_fits_kind(lit_expr, dst, width)
    {
        return Some(dst);
    }
    if let Some(ok) = other_kind
        && literal_fits_kind(lit_expr, ok, width)
    {
        return Some(ok);
    }
    hint
}
