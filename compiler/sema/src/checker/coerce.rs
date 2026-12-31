//! Value/view/function coercion, writable-view source checks, and place mutability.

use denim_syntax::Span;

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirField, is_copy_type};
use crate::types::{FloatKind, IntKind, LocalId, Type};

use super::Checker;
use super::context::{FnContext, LocalOrigin};
use super::expr::{hir_error, wrap_widen};

pub(super) enum CoerceOutcome {
    Handled(HirExpr),
    Unchanged(HirExpr),
}

impl<'a> Checker<'a> {
    pub(super) fn type_is_or_opt_view(&self, ty: &Type) -> bool {
        match self.peel_distinct(ty) {
            Type::View(_) => true,
            Type::Option(inner) => matches!(self.peel_distinct(inner), Type::View(_)),
            _ => false,
        }
    }

    /// Returns true if `expr` yields a writable view source (`mut` local/param/field/slice,
    /// `None`, or `Some` of a writable source). Returned views from calls are always read-only.
    pub(super) fn expr_is_writable_view_source(&self, expr: &HirExpr, ctx: &FnContext) -> bool {
        match &expr.kind {
            HirExprKind::Error | HirExprKind::OptionNone => true,
            HirExprKind::Local(lid) => {
                ctx.locals[lid.0].mutable && !ctx.readonly_view_locals.contains(lid)
            }
            HirExprKind::SelfRef => ctx.receiver.is_some_and(|r| r.mutable),
            HirExprKind::Index { object, .. } | HirExprKind::Field { object, .. } => {
                !self.type_is_or_opt_view(&expr.ty)
                    && self.expr_is_writable_view_source(object, ctx)
            }
            HirExprKind::Slice { object, .. }
            | HirExprKind::ArrayToView(object)
            | HirExprKind::OptionSome(object) => self.expr_is_writable_view_source(object, ctx),
            HirExprKind::ListToView(object) => {
                *object.ty.peel_alias() != Type::String
                    && self.expr_is_writable_view_source(object, ctx)
            }
            HirExprKind::If(ie) => {
                ie.branches
                    .iter()
                    .all(|b| self.expr_is_writable_view_source(&b.value, ctx))
                    && self.expr_is_writable_view_source(&ie.else_expr, ctx)
            }
            HirExprKind::RawSlice { mutable, .. } => *mutable,
            HirExprKind::Switch(sw) => sw.cases.iter().all(|arm| match &arm.value {
                Some(v) => self.expr_is_writable_view_source(v, ctx),
                None => true,
            }),
            // Returned views (`Call`, `MethodCall`, `CallIndirect`), constants, literals: read-only!
            _ => false,
        }
    }

    pub(super) fn can_assign_or_widen(&self, from: &Type, to: &Type) -> bool {
        if from == to {
            return true;
        }
        if let (Some(a), Some(b)) = (from.as_int(), to.as_int()) {
            return a.can_widen_to(b);
        }
        if let (Type::Array { elem: a, .. } | Type::List(a), Type::View(b)) =
            (from.peel_alias(), to.peel_alias())
        {
            return a == b;
        }
        if matches!(
            (from.peel_alias(), to.peel_alias()),
            (Type::String, Type::View(b)) if *b.peel_alias() == Type::Int(IntKind::U8)
        ) {
            return true;
        }
        matches!(
            (from.peel_alias(), to.peel_alias()),
            (
                Type::Fn {
                    is_mut: false,
                    params: a,
                    ret: ra,
                },
                Type::Fn {
                    is_mut: true,
                    params: b,
                    ret: rb,
                },
            ) if a == b && ra == rb
        )
    }

    /// Attempts view (`[N]T`/`[..]T` -> `[]T`, and read-only `string` -> `[]u8`)
    /// or function (`fn` -> `mut fn`) coercion.
    fn try_coerce_view_or_fn(
        &mut self,
        expr: HirExpr,
        expected: &Type,
        allow_string_to_u8_view: bool,
    ) -> CoerceOutcome {
        if let (Type::Array { elem: from_el, .. }, Type::View(to_el)) =
            (expr.ty.peel_alias(), expected.peel_alias())
            && from_el == to_el
        {
            let span = expr.span;
            return CoerceOutcome::Handled(HirExpr {
                kind: HirExprKind::ArrayToView(Box::new(expr)),
                ty: expected.clone(),
                span,
            });
        }
        if let (Type::List(from_el), Type::View(to_el)) =
            (expr.ty.peel_alias(), expected.peel_alias())
            && from_el == to_el
        {
            let span = expr.span;
            return CoerceOutcome::Handled(HirExpr {
                kind: HirExprKind::ListToView(Box::new(expr)),
                ty: expected.clone(),
                span,
            });
        }
        if allow_string_to_u8_view
            && *self.peel_distinct(&expr.ty) == Type::String
            && matches!(expected.peel_alias(), Type::View(to_el) if **to_el == Type::Int(IntKind::U8))
        {
            let span = expr.span;
            return CoerceOutcome::Handled(HirExpr {
                kind: HirExprKind::ListToView(Box::new(expr)),
                ty: expected.clone(),
                span,
            });
        }

        // Plain `fn(...)` widens safely to `mut fn(...)`.
        if let (
            Type::Fn {
                is_mut: false,
                params: from_p,
                ret: from_r,
            },
            Type::Fn {
                is_mut: true,
                params: to_p,
                ret: to_r,
            },
        ) = (expr.ty.peel_alias(), expected.peel_alias())
            && from_p == to_p
            && from_r == to_r
        {
            let mut widened = expr;
            widened.ty = expected.clone();
            return CoerceOutcome::Handled(widened);
        }

        if let (
            Type::Fn {
                is_mut: true,
                params: from_p,
                ret: from_r,
            },
            Type::Fn {
                is_mut: false,
                params: to_p,
                ret: to_r,
            },
        ) = (expr.ty.peel_alias(), expected.peel_alias())
            && from_p == to_p
            && from_r == to_r
        {
            let exp_name = self.type_name(expected);
            self.errors.push(
                SemaError::new(
                    format!("cannot use a `mut fn` closure where plain `{exp_name}` is expected"),
                    expr.span,
                )
                .with_fix(format!("change the type to `mut {exp_name}`")),
            );
            return CoerceOutcome::Handled(hir_error(expr.span));
        }

        CoerceOutcome::Unchanged(expr)
    }

    pub(super) fn coerce_or_error(&mut self, expr: HirExpr, expected: &Type) -> HirExpr {
        self.decide_type_args_from(&expr, expected);
        if expr.ty.is_error() || expected.is_error() || expr.ty.is_never() || expr.ty == *expected {
            return expr;
        }

        // Lossless automatic integer widening.
        if let (Some(from), Some(to)) = (expr.ty.as_int(), expected.as_int())
            && from.can_widen_to(to)
        {
            return wrap_widen(expr, from, to);
        }

        let expr = match self.try_coerce_view_or_fn(expr, expected, true) {
            CoerceOutcome::Handled(coerced) => return coerced,
            CoerceOutcome::Unchanged(orig) => orig,
        };

        let expr = match self.try_lift_into_expected(expr, expected) {
            CoerceOutcome::Handled(lifted) => return lifted,
            CoerceOutcome::Unchanged(orig) => orig,
        };

        self.report_coerce_mismatch(expr, expected)
    }

    fn report_coerce_mismatch(&mut self, expr: HirExpr, expected: &Type) -> HirExpr {
        let found_name = self.type_name(&expr.ty);
        let exp_name = self.type_name(expected);
        let expr_text = self.slice(expr.span).to_string();
        if self.try_report_char_as_string(&expr, expected, &expr_text) {
            return hir_error(expr.span);
        }
        let mut err = SemaError::new(
            format!("expected `{exp_name}`, got `{found_name}`"),
            expr.span,
        )
        .with_label(format!("expected `{exp_name}` here"));
        if let (Some(_), Some(to)) = (expr.ty.as_int(), expected.as_int()) {
            let fix = if to.is_wrapping() {
                format!(
                    "write `{}({expr_text})` for a wrapping conversion",
                    to.name()
                )
            } else {
                format!(
                    "write `{}({expr_text})` for a checked conversion",
                    to.name()
                )
            };
            err = err.with_fix(fix);
        } else if expr.ty.as_int().is_some()
            && let Some(float) = expected.as_float()
        {
            err = err.with_fix(Self::int_as_float_fix(&expr, float, &expr_text));
        } else if let Type::List(exp_el) = expected.peel_alias()
            && matches!(expr.ty.peel_alias(), Type::Array { len, .. } if *len > 0)
            && matches!(expr.kind, HirExprKind::ArrayLit(_))
        {
            if let Some(inner) = expr_text
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(']'))
            {
                let inner = inner.trim();
                let elem_str = self
                    .type_name_in_scope(exp_el)
                    .unwrap_or_else(|| self.type_name(exp_el));
                let replacement = format!("[..]{elem_str}{{{inner}}}");
                err = if expr_text.contains('\n') {
                    err.with_hint(format!("write `{replacement}` to allocate a list"))
                } else {
                    err.with_code_fix(expr.span, replacement)
                };
            }
        } else if self.distinct_id_of(&expr.ty).is_some()
            && let Type::View(to_el) = expected.peel_alias()
            && matches!(
                self.peel_distinct(&expr.ty),
                Type::List(from_el) | Type::Array { elem: from_el, .. } if from_el == to_el
            )
        {
            err = err.with_fix(format!("take a read-only view with `{expr_text}[..]`"));
        } else if (self.distinct_id_of(&expr.ty).is_some()
            || self.distinct_id_of(expected).is_some())
            && (self.peel_distinct(&expr.ty) == self.peel_distinct(expected)
                || (self.underlying_int_kind(&expr.ty).is_some()
                    && self.underlying_int_kind(expected).is_some()))
        {
            let is_string_view = *expected.peel_alias() == Type::String
                && *self.peel_distinct(&expr.ty) == Type::String;
            let needs_own = !is_string_view
                && !is_copy_type(
                    &expr.ty,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                )
                && matches!(
                    expr.kind,
                    HirExprKind::Local(_) | HirExprKind::SelfRef | HirExprKind::Field { .. }
                );
            let arg_hint = if needs_own {
                if matches!(expr.kind, HirExprKind::SelfRef) {
                    format!("{expr_text}.clone()")
                } else {
                    format!("own {expr_text}")
                }
            } else {
                expr_text
            };
            err = err.with_fix(format!("convert explicitly with `{exp_name}({arg_hint})`"));
        } else if let Some(hidden_name) = self.hidden_cast_type_name(&expr.ty)
            && Self::is_hidden_builtin_callable(&hidden_name)
            && let Some(decl) = self.hidden_builtin_type_decl(&hidden_name)
            && (matches!(expr.kind, HirExprKind::DistinctCast(_))
                || expr_text
                    .trim_start()
                    .strip_prefix(hidden_name.as_str())
                    .is_some_and(|rest| rest.trim_start().starts_with('(')))
        {
            err = Self::annotate_hidden_builtin_type(
                err,
                &hidden_name,
                &format!("{hidden_name}(...)"),
                Some(decl),
            );
        }

        self.errors.push(err);
        hir_error(expr.span)
    }

    fn int_as_float_fix(expr: &HirExpr, float: FloatKind, text: &str) -> String {
        if let HirExprKind::Binary { lhs, rhs, .. } = &expr.kind
            && matches!(lhs.kind, HirExprKind::IntLit(_))
            && matches!(rhs.kind, HirExprKind::IntLit(_))
        {
            return "two whole numbers give an integer; write one side as a float, such as `1.0`"
                .to_string();
        }
        format!("write `{}({text})`", float.name())
    }

    fn try_report_char_as_string(
        &mut self,
        expr: &HirExpr,
        expected: &Type,
        expr_text: &str,
    ) -> bool {
        if *expected.peel_alias() != Type::String
            || !expr_text.starts_with('\'')
            || !expr_text.ends_with('\'')
            || expr_text.len() < 2
        {
            return false;
        }
        let inner = &expr_text[1..expr_text.len() - 1];
        let str_lit = match inner {
            "\"" => "\"\\\"\"".to_string(),
            "\\'" => "\"'\"".to_string(),
            other => format!("\"{other}\""),
        };
        self.errors.push(
            SemaError::new(
                format!(
                    "expected `string`, got byte literal `{expr_text}` (single quotes make one byte, not a string)"
                ),
                expr.span,
            )
            .with_label("expected `string` here")
            .with_code_fix(expr.span, str_lit),
        );
        true
    }

    pub(super) fn hidden_cast_type_name(&self, ty: &Type) -> Option<String> {
        match ty {
            Type::Enum(eid) => Some(self.enum_defs[eid.0].name.clone()),
            Type::Struct(sid) => Some(self.struct_defs[sid.0].name.clone()),
            Type::Distinct(did) => Some(self.distinct_defs[did.0].name.clone()),
            Type::Alias { name, .. } => Some(name.clone()),
            _ => None,
        }
    }

    pub(super) fn ruled_target_type_name(
        &self,
        expected_ty: &Type,
        src_ty: &Type,
        src_rule: &crate::hir::HirRule,
    ) -> String {
        let src_elem = match self.peel_distinct(src_ty) {
            Type::View(el) | Type::List(el) | Type::Array { elem: el, .. } => Some(el.as_ref()),
            Type::Option(inner) => match self.peel_distinct(inner) {
                Type::View(el) | Type::List(el) | Type::Array { elem: el, .. } => Some(el.as_ref()),
                _ => None,
            },
            _ => None,
        };
        if let Some(el) = src_elem
            && self.scalar_type_rule(el).is_some()
        {
            let el_name = self.type_name(el);
            return match expected_ty.peel_alias() {
                Type::View(_) => format!("[]{el_name}"),
                Type::List(_) => format!("[..]{el_name}"),
                Type::Array { len, .. } => format!("[{len}]{el_name}"),
                Type::Option(inner) => match inner.peel_alias() {
                    Type::View(_) => format!("Option[[]{el_name}]"),
                    Type::List(_) => format!("Option[[..]{el_name}]"),
                    Type::Array { len, .. } => format!("Option[[{len}]{el_name}]"),
                    _ => self.type_name(expected_ty),
                },
                _ => self.type_name(expected_ty),
            };
        }
        let rule_tail = src_rule
            .text
            .split_once(' ')
            .map_or(src_rule.text.as_str(), |(_, rest)| rest);
        match expected_ty.peel_alias() {
            Type::Option(inner) => format!("Option[{} {rule_tail}]", self.type_name(inner)),
            _ => format!("{} {rule_tail}", self.type_name(expected_ty)),
        }
    }

    pub(super) fn check_mut_collection_lend(
        &mut self,
        raw_expr: &HirExpr,
        expected_ty: &Type,
        expected_elem_rule: Option<&crate::hir::HirRule>,
        callee_name: Option<&str>,
        assign_target_name: Option<&str>,
        ctx: &FnContext,
    ) -> bool {
        let Some((src_rule, _)) = self.infer_expr_elem_rule_info(raw_expr, ctx) else {
            return true;
        };
        if let Some(exp_rule) = expected_elem_rule
            && super::contracts::hir_rules_same(&src_rule, exp_rule)
        {
            return true;
        }
        let src_name = if self.view_or_opt_type_elem_rule(&raw_expr.ty).is_some() {
            self.type_name(&raw_expr.ty)
        } else {
            let rule_tail = src_rule
                .text
                .split_once(' ')
                .map_or(src_rule.text.as_str(), |(_, rest)| rest);
            format!("{} {rule_tail}", self.type_name(&raw_expr.ty))
        };
        let ruled_target = self.ruled_target_type_name(expected_ty, &raw_expr.ty, &src_rule);
        let dst_name = match expected_elem_rule {
            Some(r) if self.view_or_opt_type_elem_rule(expected_ty).is_none() => {
                let tail = r
                    .text
                    .split_once(' ')
                    .map_or(r.text.as_str(), |(_, rest)| rest);
                format!("{} {tail}", self.type_name(expected_ty))
            }
            _ => self.type_name(expected_ty),
        };
        let (msg, fix) = match (
            expected_elem_rule.is_some(),
            callee_name,
            assign_target_name,
        ) {
            (false, Some(callee), _) => (
                format!(
                    "cannot lend ruled `{src_name}` as unruled `mut {dst_name}` in call to `{callee}`"
                ),
                format!("change `{callee}`'s `mut` parameter to `{ruled_target}`"),
            ),
            (false, None, Some(lhs)) => (
                format!("cannot lend ruled `{src_name}` as unruled `mut {dst_name}`"),
                format!("change `{lhs}` to `{ruled_target}`"),
            ),
            (false, None, None) => (
                format!("cannot lend ruled `{src_name}` as unruled `mut {dst_name}`"),
                format!("change the `mut` parameter type to `{ruled_target}`"),
            ),
            (true, Some(callee), _) => (
                format!(
                    "cannot lend `{src_name}` as `mut {dst_name}` with a different element rule in call to `{callee}`"
                ),
                format!("change `{callee}`'s `mut` parameter to `{ruled_target}`"),
            ),
            (true, None, Some(lhs)) => (
                format!(
                    "cannot lend `{src_name}` as `mut {dst_name}` with a different element rule"
                ),
                format!("change `{lhs}` to `{ruled_target}`"),
            ),
            (true, None, None) => (
                format!(
                    "cannot lend `{src_name}` as `mut {dst_name}` with a different element rule"
                ),
                format!("change the `mut` parameter type to `{ruled_target}`"),
            ),
        };
        self.errors
            .push(SemaError::new(msg, raw_expr.span).with_fix(fix));
        false
    }

    /// Coercion rules for `mut` call-site arguments: exact type match or `[N]T` -> `[]T`
    /// (never widens an integer in place because mutations write back to the caller's slot).
    pub(super) fn coerce_mut_arg_or_error(
        &mut self,
        expr: HirExpr,
        expected: &Type,
        expected_elem_rule: Option<&crate::hir::HirRule>,
        callee_name: Option<&str>,
        ctx: &FnContext,
    ) -> HirExpr {
        self.decide_type_args_from(&expr, expected);
        if expr.ty.is_error() || expected.is_error() {
            return expr;
        }
        let eff_rule = expected_elem_rule
            .cloned()
            .or_else(|| self.view_or_opt_type_elem_rule(expected));
        if expr.ty == *expected {
            if !self.check_mut_collection_lend(
                &expr,
                expected,
                eff_rule.as_ref(),
                callee_name,
                None,
                ctx,
            ) {
                return hir_error(expr.span);
            }
            return expr;
        }

        if expr.ty == Type::String
            && matches!(expected.peel_alias(), Type::View(el) if **el == Type::Int(IntKind::U8))
        {
            self.errors.push(
                SemaError::new(
                    "cannot pass `string` as `mut []u8`; string bytes are read-only",
                    expr.span,
                )
                .with_fix("use a read-only `[]u8` parameter or copy into a `mut [..]u8`"),
            );
            return hir_error(expr.span);
        }

        let raw_before_coerce = expr.clone();
        let expr = match self.try_coerce_view_or_fn(expr, expected, false) {
            CoerceOutcome::Handled(coerced) => {
                if !self.check_mut_collection_lend(
                    &raw_before_coerce,
                    expected,
                    eff_rule.as_ref(),
                    callee_name,
                    None,
                    ctx,
                ) {
                    return hir_error(raw_before_coerce.span);
                }
                return coerced;
            }
            CoerceOutcome::Unchanged(orig) => orig,
        };

        if let Type::Option(inner) = expected.peel_alias()
            && matches!(inner.peel_alias(), Type::View(_))
            && !matches!(expr.ty.peel_alias(), Type::Option(_))
            && (expr.ty == **inner || self.can_assign_or_widen(&expr.ty, inner))
        {
            let span = expr.span;
            let coerced_inner =
                self.coerce_mut_arg_or_error(expr, inner, eff_rule.as_ref(), callee_name, ctx);
            if coerced_inner.ty.is_error() {
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::OptionSome(Box::new(coerced_inner)),
                ty: expected.clone(),
                span,
            };
        }

        let found_name = self.type_name(&expr.ty);
        let exp_name = self.type_name(expected);
        let hint = if let Type::Ref(inner) = expr.ty.peel_alias()
            && inner.peel_alias() == expected.peel_alias()
        {
            let arg_src = self.slice(expr.span).trim();
            let call_part = callee_name
                .map(|c| format!("{c}(mut s)"))
                .unwrap_or_else(|| "...".to_string());
            format!("write `with mut s := {arg_src}.clone_mut() {{ {call_part} }}`")
        } else {
            format!("pass a `mut` variable of type `{exp_name}`")
        };
        self.errors.push(
            SemaError::new(
                format!("`mut` argument expects exact type `{exp_name}`, got `{found_name}`"),
                expr.span,
            )
            .with_fix(hint),
        );
        hir_error(expr.span)
    }

    pub(super) fn hir_expr_ref_deref_target(&self, expr: &HirExpr) -> Option<String> {
        match &expr.kind {
            HirExprKind::RefDeref(object) => {
                let raw = self.slice(object.span).trim();
                Some(if raw.is_empty() || raw.contains('\n') {
                    "r".to_string()
                } else {
                    raw.to_string()
                })
            }
            HirExprKind::Field { object, .. }
            | HirExprKind::Index { object, .. }
            | HirExprKind::Slice { object, .. }
            | HirExprKind::ArrayToView(object)
            | HirExprKind::ListToView(object)
            | HirExprKind::OptionSome(object) => self.hir_expr_ref_deref_target(object),
            _ => None,
        }
    }

    pub(super) fn check_place_mutability(
        &self,
        expr: &HirExpr,
        ctx: &FnContext,
    ) -> Result<(), Box<SemaError>> {
        match &expr.kind {
            HirExprKind::Error => Ok(()),
            HirExprKind::Local(lid) => {
                if ctx.locals[lid.0].mutable {
                    return Ok(());
                }
                Err(self.immutable_local_error(*lid, expr.span, ctx))
            }
            HirExprKind::SelfRef => {
                if ctx.receiver.is_some_and(|r| r.mutable) {
                    return Ok(());
                }
                let recv_span = ctx.receiver.map_or(expr.span, |r| r.span);
                Err(Box::new(
                    SemaError::new("`self` is fixed and cannot be changed", expr.span)
                        .with_secondary(recv_span, "declared as `self` without `mut` here")
                        .with_fix("change the parameter to `mut self`"),
                ))
            }
            HirExprKind::Const(cid) => {
                let info = &self.const_infos[cid.0];
                Err(Box::new(
                    SemaError::new(
                        format!("constant `{}` cannot be changed", info.name),
                        expr.span,
                    )
                    .with_secondary(info.span, "defined as `const` here")
                    .with_fix(format!(
                        "copy it into a `mut` variable first: `mut x := {}`",
                        info.name
                    )),
                ))
            }
            HirExprKind::Field { object, field } => match field {
                HirField::Len => Err(Box::new(SemaError::new(
                    "`.len` is read-only and cannot be changed",
                    expr.span,
                ))),
                HirField::StructField(idx) => {
                    self.check_rule_named_field_write(object, *idx, expr.span)?;
                    self.check_place_mutability(object, ctx)
                }
            },
            HirExprKind::Index { object, .. } => {
                self.check_place_mutability(object, ctx)?;
                if matches!(self.peel_distinct(&object.ty), Type::View(_))
                    && !self.expr_is_writable_view_source(object, ctx)
                {
                    return Err(Box::new(
                        SemaError::new("cannot write through a read-only view", expr.span)
                            .with_fix(
                                "stored views in containers are read-only; copy with `.clone()` to edit",
                            ),
                    ));
                }
                Ok(())
            }
            HirExprKind::Deref(object) => {
                if object.ty.is_mut_ptr() {
                    Ok(())
                } else {
                    Err(Box::new(
                        SemaError::new(
                            format!(
                                "cannot mutate through `{}` because `Ptr` is read-only",
                                self.type_name(&object.ty)
                            ),
                            expr.span,
                        )
                        .with_fix("use `MutPtr` to mutate through a pointer"),
                    ))
                }
            }
            HirExprKind::RefDeref(object) => {
                let ref_raw = self.slice(object.span).trim();
                let target = if ref_raw.is_empty() || ref_raw.contains('\n') {
                    "r"
                } else {
                    ref_raw
                };
                Err(Box::new(
                    SemaError::new(
                        format!(
                            "cannot mutate through `ref {}` because `ref` is read-only",
                            self.type_name(&expr.ty)
                        ),
                        expr.span,
                    )
                    .with_fix(format!("use `with mut s := {target}.clone_mut() {{ ... }}`")),
                ))
            }
            HirExprKind::Global(gid) => {
                let info = &self.global_infos[gid.0];
                Err(Box::new(
                    SemaError::new(
                        format!("global `{}` cannot be reassigned directly", info.name),
                        expr.span,
                    )
                    .with_fix(format!(
                        "use `{}.store(...)`, `{}.add(...)`, or `{}.set(...)` to update it safely",
                        info.name, info.name, info.name
                    )),
                ))
            }
            _ => Err(Box::new(
                SemaError::new(
                    "cannot assign to this expression; only a `mut` variable, field, or array element can be changed",
                    expr.span,
                )
                .with_fix("assign to a `mut` variable, struct field, or array element"),
            )),
        }
    }

    fn immutable_local_error(
        &self,
        lid: LocalId,
        use_span: Span,
        ctx: &FnContext,
    ) -> Box<SemaError> {
        let local = &ctx.locals[lid.0];
        let err = SemaError::new(
            format!("`{}` is fixed and cannot be changed", local.name),
            use_span,
        )
        .with_secondary(local.span, "declared without `mut` here");
        let err = match ctx.local_origins[lid.0] {
            LocalOrigin::Param => err.with_fix(format!(
                "mark the parameter `mut {}: {}`",
                local.name,
                self.type_name(&local.ty)
            )),
            LocalOrigin::LocalDecl => err.with_safe_fix(
                Span::new(local.span.start, local.span.start),
                "mut ",
                format!("added `mut` to `{}`", local.name),
            ),
            LocalOrigin::ForMut | LocalOrigin::SetLater | LocalOrigin::Other => {
                err.with_fix(format!("declare it with `mut {} := ...`", local.name))
            }
        };
        Box::new(err)
    }

    fn check_rule_named_field_write(
        &self,
        object: &HirExpr,
        idx: usize,
        span: Span,
    ) -> Result<(), Box<SemaError>> {
        let Type::Struct(sid) = object.ty else {
            return Ok(());
        };
        let sdef = &self.struct_defs[sid.0];
        if sdef.pkg != self.active_pkg_prefix()
            && let Some(fdef) = sdef.fields.get(idx)
            && fdef.read_only_outside
        {
            let sname = &self.struct_names[sid.0];
            return Err(Box::new(
                SemaError::new(
                    format!(
                        "field `{}` of `{sname}` is read-only outside its package",
                        fdef.name
                    ),
                    span,
                )
                .with_fix(format!(
                    "use a method on `{sname}` to update `{}`",
                    fdef.name
                )),
            ));
        }
        Ok(())
    }
}
