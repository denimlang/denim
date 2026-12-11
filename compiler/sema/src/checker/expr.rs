//! General expression checking: literals, identifiers, unary ops, `ref`/`weak`, and `if` expressions.

use std::collections::HashSet;

use proto_syntax::Span;
use proto_syntax::ast::{
    Expr, ExprKind, Ident, IfExpr, PrefixBracketExpr, PrefixBracketKind, StringPart, UnaryOp,
};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirIfExpr, HirIfExprBranch, HirStringPart, is_view_type};
use crate::types::{FnParamType, IntKind, Type};

use super::Checker;
use super::context::FnContext;
use super::types::{contains_capability, is_builtin_type_name};

impl<'a> Checker<'a> {
    pub(super) fn check_expr(
        &mut self,
        expr: &Expr,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match &expr.kind {
            ExprKind::IntLit(v) => self.check_int_lit(*v, false, expr.span, expected),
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
                args,
            } => self.check_method_call(receiver, method, args, expr.span, ctx),
            ExprKind::Field { object, field } => {
                self.check_field_expr(object, field, expr.span, ctx)
            }
            ExprKind::Index { object, index } => {
                self.check_index_or_slice_expr(object, index, expr.span, ctx)
            }
            ExprKind::ArrayLit(elems) => self.check_array_lit(elems, expr.span, expected, ctx),
            ExprKind::StructLit { ty, fields } => {
                self.check_struct_or_array_zero_lit(ty, fields, expr.span, ctx)
            }
            ExprKind::TypeConv(tc) => self.check_type_conv_expr(&tc.ty, &tc.args, expr.span, ctx),
            ExprKind::GenericCall(gc) => self.check_generic_call_expr(gc, expr.span, expected, ctx),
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
            ExprKind::Ref(inner) => self.check_ref_expr(inner, expr.span, expected, ctx),
            ExprKind::Weak(inner) => self.check_weak_expr(inner, expr.span, expected, ctx),
            ExprKind::Closure(closure) => self.check_closure_expr(closure, expected, ctx),
            ExprKind::PrefixBracket(pb) => self.check_prefix_bracket_expr(pb, expr.span, ctx),
        }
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
            PrefixBracketKind::Array(idx) => {
                let idx_text = self.slice(idx.span);
                self.errors.push(
                    SemaError::new(format!("expected `{{` after `[{idx_text}]{name}`"), span)
                        .with_code_fix(span, format!("[{idx_text}]{name}{{}}")),
                );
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
                    let hir_e = self.check_expr(inner, None, ctx);
                    let repr = self.peel_distinct(&hir_e.ty);
                    let is_err_or_never = repr.is_error() || repr.is_never();
                    let is_int = matches!(repr, Type::Int(_));
                    let is_string = matches!(repr, Type::String);
                    let can_plain_fmt =
                        is_err_or_never || repr.is_printable() || matches!(repr, Type::Enum(_));
                    if !can_plain_fmt {
                        let ty_name = self.type_name(&hir_e.ty);
                        if hir_e.ty == Type::Void {
                            self.errors.push(
                                SemaError::new("cannot format `void` inside a string", inner.span)
                                    .with_fix("interpolate a value instead of a `void` expression"),
                            );
                        } else {
                            let expr_text = self.slice(inner.span).trim().to_string();
                            let mut err = SemaError::new(
                                format!("cannot format `{ty_name}` inside a string"),
                                inner.span,
                            );
                            err = if expr_text.contains('\n') {
                                err.with_hint(format!("use debug form `{{{expr_text}=}}`"))
                            } else {
                                err.with_code_fix(inner.span, format!("{expr_text}="))
                            };
                            self.errors.push(err);
                        }
                    } else if !is_err_or_never && let Some(spec) = *spec {
                        self.check_format_spec(inner.span, is_int, is_string, spec);
                    }
                    hir_parts.push(HirStringPart::Expr {
                        expr: hir_e,
                        spec: *spec,
                    });
                }
                StringPart::DebugExpr { expr: inner, text } => {
                    self.interp_part_spans.insert(inner.span);
                    let hir_e = self.check_expr(inner, None, ctx);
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

    fn check_format_spec(
        &mut self,
        expr_span: Span,
        is_int: bool,
        is_string: bool,
        spec: proto_syntax::ast::FormatSpec,
    ) {
        if let Some(prec) = spec.precision {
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
        if spec.zero_pad && !is_int {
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

        let hir_inner = match op {
            UnaryOp::Neg | UnaryOp::BitNot => self.check_expr(inner, expected, ctx),
            UnaryOp::Not => self.check_expr(inner, Some(&Type::Bool), ctx),
        };

        if hir_inner.ty.is_error() {
            return hir_error(span);
        }
        if hir_inner.ty.is_never() {
            return hir_inner;
        }

        match op {
            UnaryOp::Neg => self.check_unary_neg(hir_inner, inner.span, span),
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
        match self.underlying_int_kind(&hir_inner.ty) {
            Some(k) if k.is_signed() => {
                if let Some(v) = self.eval_hir_const_int(&hir_inner)
                    && !v.checked_neg().is_some_and(|n| k.fits_i128(n))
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
        let exp_inner = match expected.map(Type::peel_alias) {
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
        if contains_capability(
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
        let exp_ref = match expected.map(Type::peel_alias) {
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

    fn check_int_lit(
        &mut self,
        mag: u128,
        negative: bool,
        span: Span,
        expected: Option<&Type>,
    ) -> HirExpr {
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
            if !target.fits_negative(mag) {
                let mut err = SemaError::new(
                    format!(
                        "`-{mag}` does not fit in `{target_label}` ({})",
                        target.range_desc()
                    ),
                    span,
                );
                if target == IntKind::Int && distinct_id.is_none() {
                    err = err.with_fix(format!(
                        "`int` is only guaranteed to be 32 bits; write `i64(-{mag})`"
                    ));
                } else {
                    err = err.with_fix("use a wider signed integer type");
                }
                self.errors.push(err);
                return hir_error(span);
            }
            -(i128::try_from(mag).unwrap_or(0))
        } else {
            if !target.fits_non_negative(mag) {
                let mut err = SemaError::new(
                    format!(
                        "`{mag}` does not fit in `{target_label}` ({})",
                        target.range_desc()
                    ),
                    span,
                );
                if target == IntKind::Int && distinct_id.is_none() {
                    err = err.with_fix(format!(
                        "`int` is only guaranteed to be 32 bits; write `i64({mag})`"
                    ));
                } else {
                    err = err.with_fix("use a wider integer type");
                }
                self.errors.push(err);
                return hir_error(span);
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
            kind: HirExprKind::IntLit(val),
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
            if let Some(Type::Option(inner)) = expected.map(Type::peel_alias) {
                return HirExpr {
                    kind: HirExprKind::OptionNone,
                    ty: Type::Option(inner.clone()),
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
        self.report_non_value_ident(ident)
    }

    fn check_fn_ref_ident(&mut self, fid: crate::types::FnId, span: Span) -> HirExpr {
        let def_span = self.fn_sigs[fid.0].span;
        self.record_def(span, def_span);
        let sig = &self.fn_sigs[fid.0];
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

    fn report_non_value_ident(&mut self, ident: &Ident) -> HirExpr {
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
                    format!("create a value with `{}{{...}}`", ident.name)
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
        if matches!(ident.name.as_str(), "list" | "try_list") {
            self.errors.push(SemaError::new(
                format!(
                    "`{}` is built in and can only be called: `{}(...)`",
                    ident.name, ident.name
                ),
                ident.span,
            ));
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
        if is_builtin_type_name(&ident.name) {
            let fix = if IntKind::from_name(&ident.name).is_some() {
                format!("convert a value with `{}(...)`", ident.name)
            } else {
                format!("create a value with `{}{{...}}`", ident.name)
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
        let mut inferred_ty: Option<Type> = expected.cloned();
        let mut had_error = false;
        let mut hir_branches = Vec::with_capacity(ie.branches.len());

        for br in &ie.branches {
            let cond = self.check_bool_condition(&br.cond, "if", ctx);
            let raw_val = self.check_expr(&br.value, inferred_ty.as_ref(), ctx);
            let value = if raw_val.ty.is_error() {
                had_error = true;
                raw_val
            } else if raw_val.ty.is_never() {
                raw_val
            } else if let Some(target) = &inferred_ty {
                if target.is_error() {
                    raw_val
                } else {
                    self.coerce_or_error(raw_val, target)
                }
            } else {
                inferred_ty = Some(raw_val.ty.clone());
                raw_val
            };
            hir_branches.push(HirIfExprBranch {
                cond,
                value,
                span: br.span,
            });
        }

        let raw_else = self.check_expr(&ie.else_expr, inferred_ty.as_ref(), ctx);
        let else_expr = if raw_else.ty.is_error() {
            had_error = true;
            raw_else
        } else if raw_else.ty.is_never() {
            raw_else
        } else if let Some(target) = &inferred_ty {
            if target.is_error() {
                raw_else
            } else {
                self.coerce_or_error(raw_else, target)
            }
        } else {
            inferred_ty = Some(raw_else.ty.clone());
            raw_else
        };

        let result_ty = match inferred_ty {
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
}

pub(super) fn needs_expected_type_hint(expr: &Expr) -> bool {
    match &expr.kind {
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

pub(super) fn literal_fits_kind(expr: &Expr, kind: IntKind) -> bool {
    match &expr.kind {
        ExprKind::IntLit(v) => kind.fits_non_negative(*v),
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            if let ExprKind::IntLit(mag) = inner.kind {
                kind.fits_negative(mag)
            } else {
                false
            }
        }
        ExprKind::Group(inner) => literal_fits_kind(inner, kind),
        _ => false,
    }
}

pub(super) fn choose_literal_target(
    lit_expr: &Expr,
    other_kind: Option<IntKind>,
    hint: Option<IntKind>,
) -> Option<IntKind> {
    if let Some(dst) = hint
        && other_kind.is_none_or(|ok| ok.can_widen_to(dst))
        && literal_fits_kind(lit_expr, dst)
    {
        return Some(dst);
    }
    if let Some(ok) = other_kind
        && literal_fits_kind(lit_expr, ok)
    {
        return Some(ok);
    }
    hint
}
