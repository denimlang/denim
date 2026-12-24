//! Function call checking, integer conversions, call-site argument modes, and static built-in constructors.

use denim_syntax::Span;
use denim_syntax::ast::{
    BinaryOp, CallArg, Expr, ExprKind, GenericCallExpr, GenericType, ParamMode, TypeExpr, TypeKind,
    UnaryOp,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirCallArg, HirExpr, HirExprKind, HirField, HirRule, HirRuleKind, is_copy_type, is_view_type,
};
use crate::types::{FloatKind, IntKind, StdIntrinsic, Type};

use super::Checker;
use super::context::{FnContext, ParamSig};
use super::expr::{hir_error, is_untyped_float_expr, is_untyped_int_expr, wrap_widen};
use super::lift::{expr_has_top_level_wrapper, peel_for_ok, peel_lift_target};
use super::raw_ptr::layout_builtin_name;
use super::types::{contains_capability, contains_unstorable_capability};

const HIDDEN_BUILTIN_CALLABLES: &[&str] = &["Err", "Ok", "Some", "print", "eprint", "panic"];

impl<'a> Checker<'a> {
    pub(super) fn is_hidden_builtin_callable(name: &str) -> bool {
        HIDDEN_BUILTIN_CALLABLES.contains(&name)
    }

    pub(super) fn hidden_builtin_type_decl(&self, name: &str) -> Option<(&'static str, Span)> {
        if let Some(&eid) = self.enum_map.get(name) {
            Some(("enum", self.enum_defs[eid.0].span))
        } else if let Some(&sid) = self.struct_map.get(name) {
            Some(("struct", self.struct_defs[sid.0].span))
        } else if let Some(td) = self.type_map.get(name) {
            Some(("type", td.span))
        } else {
            None
        }
    }

    pub(super) fn annotate_hidden_builtin_type(
        err: SemaError,
        name: &str,
        hidden_form: &str,
        decl: Option<(&'static str, Span)>,
    ) -> SemaError {
        if let Some((kind, decl_span)) = decl {
            err.with_secondary(
                decl_span,
                format!(
                    "`{name}` here is the {kind} from line {{line}}, which hides `{hidden_form}`"
                ),
            )
            .with_hint(format!("rename the {kind}"))
        } else {
            err
        }
    }

    fn annotate_conversion_errors_if_hidden_builtin(&mut self, err_before: usize, name: &str) {
        if self.errors.len() <= err_before || !Self::is_hidden_builtin_callable(name) {
            return;
        }
        let Some(decl) = self.hidden_builtin_type_decl(name) else {
            return;
        };
        let hidden_form = format!("{name}(...)");
        for err in &mut self.errors[err_before..] {
            let updated =
                Self::annotate_hidden_builtin_type(err.clone(), name, &hidden_form, Some(decl));
            *err = updated;
        }
    }

    pub(super) fn check_call_expr(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let ExprKind::Ident(ident) = &callee.kind
            && let Some(res) = self.try_check_ident_call(ident, args, span, expected, ctx)
        {
            return res;
        }

        // Indirect call through a `fn(...) -> R` value / closure.
        let h_callee = self.check_expr(callee, None, ctx);
        if h_callee.ty.is_error() {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        }
        if let Type::Fn {
            is_mut,
            params,
            ret,
        } = h_callee.ty.peel_alias().clone()
        {
            if is_mut {
                self.check_mut_fn_binding(&h_callee, callee.span, true, ctx);
            }
            let param_sigs: Vec<ParamSig> = params
                .iter()
                .enumerate()
                .map(|(i, p)| ParamSig {
                    mutable: p.mode.is_mut(),
                    mode: p.mode,
                    name: format!("arg{i}"),
                    ty: p.ty.clone(),
                    rule: None,
                    elem_rule: None,
                    span: callee.span,
                    name_span: callee.span,
                })
                .collect();
            let callee_desc = self.slice(callee.span).to_string();
            let hir_args = self.check_call_args(&callee_desc, &param_sigs, args, span, ctx);
            HirExpr {
                kind: HirExprKind::CallIndirect {
                    callee: Box::new(h_callee),
                    args: hir_args,
                },
                ty: *ret,
                span,
            }
        } else {
            self.mark_call_args_used(args, ctx);
            let found = self.type_name(&h_callee.ty);
            let err = if let ExprKind::Ident(id) = &callee.kind
                && matches!(id.name.as_str(), "print" | "eprint" | "panic")
                && let Some(decl_span) = Self::local_decl_span(&id.name, ctx)
            {
                let word = Self::local_word(&id.name, ctx);
                SemaError::new(format!("cannot call value of type `{found}`"), callee.span)
                    .with_secondary(
                        decl_span,
                        format!(
                            "`{}` here is the {word} from line {{line}}, which hides the built-in",
                            id.name
                        ),
                    )
                    .with_hint(format!("rename the {word}"))
            } else {
                SemaError::new(format!("cannot call value of type `{found}`"), callee.span)
                    .with_fix("only functions, closures, and conversions can be called")
            };
            self.errors.push(err);
            hir_error(span)
        }
    }

    fn try_check_ident_call(
        &mut self,
        ident: &denim_syntax::ast::Ident,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        // Explicit checked/wrapping integer or float conversion: `u16(x)`, `f32(x)`, ...
        if let Some(target_k) = IntKind::from_name(&ident.name) {
            return Some(self.check_int_conversion(target_k, args, span, expected, ctx, true));
        }
        if let Some(target_f) = FloatKind::from_name(&ident.name) {
            return Some(self.check_float_conversion(target_f, args, span, expected, ctx, true));
        }

        let is_local =
            ctx.lookup(&ident.name).is_some() || ctx.outer_locals.contains_key(&ident.name);

        if let Some(res) = self.try_check_named_type_conv(ident, args, span, is_local, ctx) {
            return Some(res);
        }

        // Prelude constructors and built-in `panic` / `print` (shadowable by locals).
        match ident.name.as_str() {
            "Ptr" if !is_local => {
                return Some(self.check_ptr_ctor_call(false, args, span, expected, ctx));
            }
            "MutPtr" if !is_local => {
                return Some(self.check_ptr_ctor_call(true, args, span, expected, ctx));
            }
            "RawPtr" if !is_local => {
                return Some(self.check_raw_ptr_ctor_call(false, args, span, ctx));
            }
            "RawMutPtr" if !is_local => {
                return Some(self.check_raw_ptr_ctor_call(true, args, span, ctx));
            }
            "Some" => return Some(self.check_prelude_some(args, span, expected, ctx)),
            "Ok" => return Some(self.check_prelude_ok(args, span, expected, ctx)),
            "Err" => return Some(self.check_prelude_err(args, span, expected, ctx)),
            "panic" if !is_local => return Some(self.check_panic_call(args, span, ctx)),
            "print" if !is_local => return Some(self.check_print_call(args, span, false, ctx)),
            "eprint" if !is_local => return Some(self.check_print_call(args, span, true, ctx)),
            _ => {}
        }

        // Compiler-internal runtime intrinsics (callable only inside `std/` packages).
        if self.checking_std_pkg.is_some()
            && let Some(kind) = StdIntrinsic::from_name(&ident.name)
            && self.may_use_std_intrinsic(kind)
        {
            return Some(self.check_std_intrinsic_call(kind, args, span, ctx));
        }

        if is_local {
            return None;
        }

        // Direct call to a free function (if not shadowed by a local closure variable).
        let free_fid = self.fn_map.get(&ident.name).copied().or_else(|| {
            self.core_exports()
                .and_then(|c| c.fns.get(&ident.name).copied())
        });
        if let Some(fid) = free_fid {
            let sig = self.fn_sigs[fid.0].clone();
            self.record_def(ident.span, sig.span);
            if sig.is_generic_template {
                return Some(self.check_generic_free_call(fid, &[], args, span, ctx));
            }
            if sig.is_unsafe {
                self.require_unsafe_call(fid, span, ctx);
            }
            let hir_args = self.check_call_args(&sig.name, &sig.params, args, span, ctx);
            return Some(HirExpr {
                kind: HirExprKind::Call {
                    callee: fid,
                    args: hir_args,
                },
                ty: sig.return_type,
                span,
            });
        }

        if matches!(ident.name.as_str(), "list" | "try_list") {
            return Some(self.report_removed_list_builtin_call(
                &ident.name,
                None,
                ident.span.end,
                args,
                span,
                expected,
                ctx,
            ));
        }

        self.mark_call_args_used(args, ctx);
        if let Some(cap) = crate::types::CapKind::from_name(&ident.name) {
            let hint = if let [arg] = args {
                let arg_src = self.slice(arg.value.span).trim();
                format!(
                    "use `with {} = {arg_src} {{ ... }}` to override this capability",
                    cap.name()
                )
            } else {
                format!(
                    "use `with {} = <value> {{ ... }}` to override this capability",
                    cap.name()
                )
            };
            self.errors.push(
                SemaError::new(
                    format!("`{}` is a capability kind, not a function", cap.name()),
                    ident.span,
                )
                .with_fix(hint),
            );
            return Some(hir_error(span));
        }
        if let Some(name) = layout_builtin_name(&ident.name) {
            self.report_layout_builtin_misuse(name, span, args.first().map(|a| &a.value), ctx);
            return Some(hir_error(span));
        }
        if self.names_a_type(&ident.name, ctx)
            && let Some(hint) = self.how_to_call(&ident.name, None, args)
        {
            self.report_type_called(&ident.name, ident.span, hint);
            return Some(hir_error(span));
        }
        self.errors.push(
            SemaError::new(format!("unknown function `{}`", ident.name), ident.span).with_fix(
                format!(
                    "define `fn {}(...) {{ ... }}` or check the spelling",
                    ident.name
                ),
            ),
        );
        Some(hir_error(span))
    }

    pub(super) fn mark_call_args_used(&self, args: &[CallArg], ctx: &mut FnContext) {
        for arg in args {
            crate::hir_walk::walk_ast_expr_idents(&arg.value, &mut |name, id_span| {
                if let Some(lid) = ctx.lookup(name) {
                    ctx.mark_used(lid);
                } else {
                    let _ = ctx.capture_outer(name, id_span);
                }
            });
        }
    }

    fn try_check_named_type_conv(
        &mut self,
        ident: &denim_syntax::ast::Ident,
        args: &[CallArg],
        span: Span,
        is_local: bool,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        if is_local {
            return None;
        }
        if let Some(td) = self.type_map.get(&ident.name).cloned() {
            self.record_def(ident.span, td.span);
            let err_before = self.errors.len();
            let res = self.check_type_def_conversion(&ident.name, &td, args, span, ctx);
            self.annotate_conversion_errors_if_hidden_builtin(err_before, &ident.name);
            return Some(res);
        }
        if !self.fn_map.contains_key(&ident.name)
            && let Some(target_ty) = self.lookup_distinct_cast_target(&ident.name)
        {
            if let Type::Struct(sid) = target_ty {
                self.record_def(ident.span, self.struct_defs[sid.0].span);
            } else if let Type::Enum(eid) = target_ty {
                self.record_def(ident.span, self.enum_defs[eid.0].span);
            }
            let err_before = self.errors.len();
            let res =
                self.check_distinct_repr_conversion(&ident.name, target_ty, args, span, ctx, true);
            self.annotate_conversion_errors_if_hidden_builtin(err_before, &ident.name);
            return Some(res);
        }
        None
    }

    fn check_int_conversion(
        &mut self,
        target: IntKind,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
        allow_same_type_hint: bool,
    ) -> HirExpr {
        let err_before = self.errors.len();
        let Some(arg) = self.check_single_conv_arg(target.name(), args, span, ctx) else {
            return hir_error(span);
        };
        if is_untyped_int_expr(&arg.value) {
            let lit = self.check_expr(&arg.value, Some(&Type::Int(target)), ctx);
            if allow_same_type_hint
                && !self.suppress_lit_conv_hint
                && self.checking_std_pkg.is_none()
                && self.errors.len() == err_before
                && !lit.ty.is_error()
                && expected.map(|t| peel_lift_target(t).peel_alias()) == Some(&Type::Int(target))
            {
                self.emit_same_type_conversion_hint(target.name(), &arg.value, span, ctx);
            }
            return lit;
        }

        let hir_arg = self.check_expr(&arg.value, None, ctx);
        if hir_arg.ty.is_error() {
            return hir_error(span);
        }
        if hir_arg.ty.is_raw_ptr() {
            self.require_unsafe(
                &format!("converting raw pointer to `{}`", target.name()),
                span,
                ctx,
            );
            return HirExpr {
                kind: HirExprKind::PtrCast {
                    expr: Box::new(hir_arg),
                    to: Type::Int(target),
                },
                ty: Type::Int(target),
                span,
            };
        }
        if let Some(from_f) = self.peel_distinct(&hir_arg.ty).as_float() {
            return HirExpr {
                kind: HirExprKind::FloatConv {
                    expr: Box::new(hir_arg),
                    from: Type::Float(from_f),
                    to: Type::Int(target),
                },
                ty: Type::Int(target),
                span,
            };
        }
        let Some(from) = self.underlying_int_kind(&hir_arg.ty) else {
            let found = self.type_name(&hir_arg.ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot convert `{found}` to `{}`", target.name()),
                    arg.span,
                )
                .with_fix("only integer or float types can be converted this way"),
            );
            return hir_error(span);
        };

        if from == target {
            if hir_arg.ty == Type::Int(target) {
                if allow_same_type_hint
                    && !matches!(hir_arg.ty, Type::Alias { .. })
                    && self.checking_std_pkg.is_none()
                    && self.errors.len() == err_before
                {
                    self.emit_same_type_conversion_hint(target.name(), &arg.value, span, ctx);
                }
                return hir_arg;
            }
            return HirExpr {
                kind: HirExprKind::DistinctCast(Box::new(hir_arg)),
                ty: Type::Int(target),
                span,
            };
        }
        if !target.is_wrapping()
            && let Some(v) = self.eval_hir_const_int(&hir_arg)
            && !target.fits_i128_for(v, self.active_int_width)
        {
            let mut err = SemaError::new(
                format!(
                    "`{v}` does not fit in `{}` ({})",
                    target.name(),
                    target.range_desc_for(self.active_int_width)
                ),
                span,
            );
            if target == IntKind::Int
                && self.active_int_width == crate::types::IntWidth::Portable32Or64
            {
                err = err.with_fix("`int` is only guaranteed to be 32 bits; use `i64`");
            } else {
                err = err.with_fix("use a wider integer type");
            }
            self.errors.push(err);
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::Convert {
                expr: Box::new(hir_arg),
                from,
                to: target,
                rule: None,
            },
            ty: Type::Int(target),
            span,
        }
    }

    fn check_single_conv_arg<'b>(
        &mut self,
        name: &str,
        args: &'b [CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Option<&'b CallArg> {
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`{name}` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `{name}(value)`")),
            );
            return None;
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new(
                    format!("`{name}` does not change its argument, so do not write `mut`"),
                    arg.span,
                )
                .with_fix(format!("write `{name}({})`", self.slice(arg.value.span))),
            );
        }
        Some(arg)
    }

    fn check_float_conversion(
        &mut self,
        target: FloatKind,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
        allow_same_type_hint: bool,
    ) -> HirExpr {
        let err_before = self.errors.len();
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` takes 1 argument, but got {}",
                        target.name(),
                        args.len()
                    ),
                    span,
                )
                .with_fix(format!("write `{}(value)`", target.name())),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` does not change its argument, so do not write `mut`",
                        target.name()
                    ),
                    arg.span,
                )
                .with_fix(format!(
                    "write `{}({})`",
                    target.name(),
                    self.slice(arg.value.span)
                )),
            );
        }

        if is_untyped_float_expr(&arg.value) {
            let lit = self.check_expr(&arg.value, Some(&Type::Float(target)), ctx);
            if allow_same_type_hint
                && !self.suppress_lit_conv_hint
                && self.checking_std_pkg.is_none()
                && self.errors.len() == err_before
                && !lit.ty.is_error()
                && expected.map(|t| peel_lift_target(t).peel_alias()) == Some(&Type::Float(target))
            {
                self.emit_same_type_conversion_hint(target.name(), &arg.value, span, ctx);
            }
            return lit;
        }

        let mut hir_arg = self.check_expr(&arg.value, None, ctx);
        if hir_arg.ty.is_error() {
            return hir_error(span);
        }
        let repr = self.peel_distinct(&hir_arg.ty).clone();
        if let Some(from_f) = repr.as_float() {
            if from_f == target {
                if hir_arg.ty == Type::Float(target) {
                    if allow_same_type_hint
                        && !matches!(hir_arg.ty, Type::Alias { .. })
                        && self.checking_std_pkg.is_none()
                        && self.errors.len() == err_before
                    {
                        self.emit_same_type_conversion_hint(target.name(), &arg.value, span, ctx);
                    }
                    return hir_arg;
                }
                return HirExpr {
                    kind: HirExprKind::DistinctCast(Box::new(hir_arg)),
                    ty: Type::Float(target),
                    span,
                };
            }
            return HirExpr {
                kind: HirExprKind::FloatConv {
                    expr: Box::new(hir_arg),
                    from: Type::Float(from_f),
                    to: Type::Float(target),
                },
                ty: Type::Float(target),
                span,
            };
        }
        if let Some(mut from_i) = repr.as_int() {
            // A float takes the byte value of a `c_char`, so read it as a `u8` first.
            if from_i == IntKind::CChar {
                hir_arg = wrap_widen(hir_arg, from_i, IntKind::U8);
                from_i = IntKind::U8;
            }
            return HirExpr {
                kind: HirExprKind::FloatConv {
                    expr: Box::new(hir_arg),
                    from: Type::Int(from_i),
                    to: Type::Float(target),
                },
                ty: Type::Float(target),
                span,
            };
        }
        let found = self.type_name(&hir_arg.ty);
        self.errors.push(
            SemaError::new(
                format!("cannot convert `{found}` to `{}`", target.name()),
                arg.span,
            )
            .with_fix("only integer or float types can be converted this way"),
        );
        hir_error(span)
    }

    fn lookup_distinct_cast_target(&self, name: &str) -> Option<Type> {
        match name {
            "string" => Some(Type::String),
            "bool" => Some(Type::Bool),
            _ => {
                if let Some(&sid) = self.struct_map.get(name) {
                    Some(Type::Struct(sid))
                } else {
                    self.enum_map.get(name).copied().map(Type::Enum)
                }
            }
        }
    }

    pub(super) fn check_type_def_conversion(
        &mut self,
        type_name: &str,
        td: &super::context::TypeDefInfo,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if td.base_ty.is_error() {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        }
        let result_ty = if let Some(did) = td.distinct_id {
            Type::Distinct(did)
        } else {
            Type::Alias {
                name: td.display_name.clone(),
                target: Box::new(td.base_ty.clone()),
            }
        };
        if let Some(target) = self.underlying_int_kind(&td.base_ty) {
            if let Some(rule) = &td.rule {
                return self
                    .check_subset_conversion(type_name, target, result_ty, rule, args, span, ctx);
            }
            let mut conv = self.check_int_conversion(target, args, span, None, ctx, false);
            if !conv.ty.is_error() {
                conv.ty = result_ty;
                conv.span = span;
            }
            return conv;
        }
        self.check_distinct_repr_conversion(type_name, result_ty, args, span, ctx, false)
    }

    pub(super) fn check_type_conv_expr(
        &mut self,
        ty_ast: &TypeExpr,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let target_ty = self.resolve_type(ty_ast);
        if target_ty.is_error() {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        }
        let target_name = self.type_name(&target_ty);
        let allow_hint = !matches!(target_ty, Type::Alias { .. } | Type::Distinct(_));
        self.check_distinct_repr_conversion(&target_name, target_ty, args, span, ctx, allow_hint)
    }

    pub(super) fn check_generic_call_expr(
        &mut self,
        gc: &GenericCallExpr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if ctx.lookup(&gc.callee.name).is_some() || ctx.outer_locals.contains_key(&gc.callee.name) {
            return self.check_local_generic_call(gc, span, expected, ctx);
        }
        match gc.callee.name.as_str() {
            "size_of" => return self.check_size_or_align_of(true, gc, span, ctx),
            "align_of" => return self.check_size_or_align_of(false, gc, span, ctx),
            "RawPtr" => return self.check_raw_ptr_generic_cast(false, gc, span, ctx),
            "RawMutPtr" => return self.check_raw_ptr_generic_cast(true, gc, span, ctx),
            _ => {}
        }
        let generic_fid = self.fn_map.get(&gc.callee.name).copied().or_else(|| {
            self.core_exports()
                .and_then(|c| c.fns.get(&gc.callee.name).copied())
        });
        if let Some(fid) = generic_fid {
            return self.check_user_generic_call(fid, gc, span, ctx);
        }
        if gc.type_args.len() == 1
            && (self.const_map.contains_key(&gc.callee.name)
                || self.global_map.contains_key(&gc.callee.name))
            && let Some(idx) = super::access::type_expr_to_value_expr(&gc.type_args[0])
        {
            return self.reparse_index_call(
                &gc.callee,
                idx,
                gc.type_args[0].span.end,
                &gc.args,
                span,
                expected,
                ctx,
            );
        }
        if matches!(gc.callee.name.as_str(), "list" | "try_list") {
            if gc.type_args.len() != 1 {
                self.mark_call_args_used(&gc.args, ctx);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{}` is no longer built in; use `[..]T{{...}}`",
                            gc.callee.name
                        ),
                        span,
                    )
                    .with_fix("write `[..]T{...}` with the element type"),
                );
                return hir_error(span);
            }
            let explicit_ty = self.resolve_type(&gc.type_args[0]);
            return self.report_removed_list_builtin_call(
                &gc.callee.name,
                Some((explicit_ty, gc.type_args[0].span)),
                gc.type_args[0].span.end,
                &gc.args,
                span,
                expected,
                ctx,
            );
        }
        self.mark_call_args_used(&gc.args, ctx);
        if let Some(name) = layout_builtin_name(&gc.callee.name) {
            self.errors.push(
                SemaError::new(
                    format!("the built-in is `{name}`, not `{}`", gc.callee.name),
                    gc.callee.span,
                )
                .with_code_fix(gc.callee.span, name),
            );
            return hir_error(span);
        }
        let name = &gc.callee.name;
        if self.names_a_type(name, ctx) {
            let ty_expr = TypeExpr {
                kind: TypeKind::Generic(Box::new(GenericType {
                    name: gc.callee.clone(),
                    args: gc.type_args.clone(),
                })),
                span: gc.callee.span,
            };
            let ty = self.resolve_type(&ty_expr);
            if !ty.is_error()
                && let Some(hint) = self.how_to_call(name, Some(&ty), &gc.args)
            {
                self.report_type_called(name, gc.callee.span, hint);
            }
            return hir_error(span);
        }
        self.errors.push(
            SemaError::new(
                format!("unknown generic function `{}`", gc.callee.name),
                gc.callee.span,
            )
            .with_fix(format!(
                "define `fn {}[T](...)` or check the spelling",
                gc.callee.name
            )),
        );
        hir_error(span)
    }

    fn check_local_generic_call(
        &mut self,
        gc: &GenericCallExpr,
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if gc.type_args.len() == 1
            && let Some(idx) = super::access::type_expr_to_value_expr(&gc.type_args[0])
            && match &gc.type_args[0].kind {
                TypeKind::Named(id) => self.is_value_ident(&id.name, ctx),
                TypeKind::Qualified(q) => {
                    self.is_value_ident(&q.pkg.name, ctx)
                        || self
                            .pkg_exports
                            .get(&q.pkg.name)
                            .is_some_and(|e| e.consts.contains_key(&q.name.name))
                }
                TypeKind::Generic(g) => self.is_value_ident(&g.name.name, ctx),
                _ => false,
            }
        {
            return self.reparse_index_call(
                &gc.callee,
                idx,
                gc.type_args[0].span.end,
                &gc.args,
                span,
                expected,
                ctx,
            );
        }
        self.mark_call_args_used(&gc.args, ctx);
        let mut err = SemaError::new(
            format!("cannot pass type arguments to local `{}`", gc.callee.name),
            gc.callee.span,
        );
        if let Some(decl_span) = Self::local_decl_span(&gc.callee.name, ctx) {
            let word = Self::local_word(&gc.callee.name, ctx);
            err = err
                .with_secondary(
                    decl_span,
                    format!(
                        "`{}` here is the {word} from line {{line}}, which hides the built-in",
                        gc.callee.name
                    ),
                )
                .with_hint(format!("rename the {word}"));
        }
        self.errors.push(err);
        hir_error(span)
    }

    fn check_user_generic_call(
        &mut self,
        fid: crate::types::FnId,
        gc: &GenericCallExpr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let sig = self.fn_sigs[fid.0].clone();
        self.record_def(gc.callee.span, sig.span);
        if !sig.is_generic_template {
            self.mark_call_args_used(&gc.args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("function `{}` does not take type arguments", gc.callee.name),
                    gc.callee.span,
                )
                .with_fix(format!("call `{}(...)` without `[...]`", gc.callee.name)),
            );
            return hir_error(span);
        }
        let explicit_args: Vec<Type> = gc.type_args.iter().map(|t| self.resolve_type(t)).collect();
        if explicit_args.iter().any(Type::is_error) {
            self.mark_call_args_used(&gc.args, ctx);
            return hir_error(span);
        }
        self.check_generic_free_call(fid, &explicit_args, &gc.args, span, ctx)
    }

    #[allow(clippy::too_many_arguments)]
    fn reparse_index_call(
        &mut self,
        callee: &denim_syntax::ast::Ident,
        index: Expr,
        idx_end: usize,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let idx_expr = Expr {
            kind: ExprKind::Index {
                object: Box::new(Expr {
                    kind: ExprKind::Ident(callee.clone()),
                    span: callee.span,
                }),
                index: Box::new(index),
            },
            span: Span::new(callee.span.start, idx_end),
        };
        self.check_call_expr(&idx_expr, args, span, expected, ctx)
    }

    pub(super) fn check_generic_free_call(
        &mut self,
        fid: crate::types::FnId,
        explicit_type_args: &[Type],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let sig = self.fn_sigs[fid.0].clone();
        if sig.is_unsafe {
            self.require_unsafe(&format!("calling `unsafe fn {}`", sig.name), span, ctx);
        }
        let Some((subst, subst_params, ret_ty)) = self.resolve_generic_call_sig(
            &sig.name,
            &sig.type_params,
            &[],
            explicit_type_args,
            &sig.params,
            &sig.return_type,
            args,
            span,
            ctx,
        ) else {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        };
        let prev_suppress = self.suppress_lit_conv_hint;
        if explicit_type_args.is_empty() {
            self.suppress_lit_conv_hint = true;
        }
        let mut hir_args = self.check_call_args(&sig.name, &subst_params, args, span, ctx);
        self.suppress_lit_conv_hint = prev_suppress;
        self.mark_closures_returning_type_param(&sig.params, &mut hir_args);
        let type_args: Vec<Type> = subst.into_iter().map(|(_, t)| t).collect();
        HirExpr {
            kind: HirExprKind::GenericCall {
                callee: fid,
                type_args,
                args: hir_args,
            },
            ty: ret_ty,
            span,
        }
    }

    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    pub(super) fn resolve_generic_call_sig(
        &mut self,
        callee_name: &str,
        fn_type_params: &[crate::types::TypeParamId],
        owner_bindings: &[(crate::types::TypeParamId, Type)],
        explicit_fn_args: &[Type],
        tmpl_params: &[ParamSig],
        tmpl_ret: &Type,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Option<(Vec<(crate::types::TypeParamId, Type)>, Vec<ParamSig>, Type)> {
        let mut all_tps: Vec<crate::types::TypeParamId> =
            owner_bindings.iter().map(|(id, _)| *id).collect();
        all_tps.extend_from_slice(fn_type_params);

        let mut initial = owner_bindings.to_vec();
        if !explicit_fn_args.is_empty() {
            if explicit_fn_args.len() != fn_type_params.len() {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{callee_name}` expects {} type argument(s), got {}",
                            fn_type_params.len(),
                            explicit_fn_args.len()
                        ),
                        span,
                    )
                    .with_fix("pass one type argument for each type parameter"),
                );
                return None;
            }
            for (&tp, arg_ty) in fn_type_params.iter().zip(explicit_fn_args.iter()) {
                initial.push((tp, arg_ty.clone()));
            }
        }

        let subst = if initial.len() == all_tps.len() {
            initial
        } else {
            self.infer_generic_type_args(
                callee_name,
                &all_tps,
                &initial,
                tmpl_params,
                args,
                span,
                ctx,
            )?
        };

        let errors_before = self.errors.len();
        for (tp_id, arg_ty) in &subst {
            self.validate_generic_type_arg(*tp_id, arg_ty, span);
        }
        if self.errors.len() > errors_before {
            // Going on would report the same fault again inside the callee.
            return None;
        }

        let subst_params: Vec<ParamSig> = tmpl_params
            .iter()
            .map(|p| ParamSig {
                mutable: p.mutable,
                mode: p.mode,
                name: p.name.clone(),
                ty: self.substitute_type(&p.ty, &subst, span),
                rule: p
                    .rule
                    .as_ref()
                    .map(|r| self.substitute_rule(r, &subst, span)),
                elem_rule: p
                    .elem_rule
                    .as_ref()
                    .map(|r| self.substitute_rule(r, &subst, span)),
                span: p.span,
                name_span: p.name_span,
            })
            .collect();
        let ret_ty = self.substitute_type(tmpl_ret, &subst, span);
        Some((subst, subst_params, ret_ty))
    }

    #[allow(clippy::too_many_arguments)]
    fn report_removed_list_builtin_call(
        &mut self,
        name: &str,
        explicit_elem: Option<(Type, Span)>,
        open_paren_search_start: usize,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let fallible = name == "try_list";
        let explicit_span = explicit_elem.as_ref().map(|(_, s)| *s);
        let expected_elem = if let Some((t, _)) = explicit_elem {
            if t.is_error() {
                self.mark_call_args_used(args, ctx);
                return hir_error(span);
            }
            Some(t)
        } else if !fallible {
            match expected.map(|t| peel_lift_target(t).peel_alias()) {
                Some(Type::List(el)) => Some(el.as_ref().clone()),
                _ => None,
            }
        } else {
            match expected.and_then(peel_for_ok) {
                Some((ok, _)) => match ok.peel_alias() {
                    Type::List(el) => Some(el.as_ref().clone()),
                    _ => None,
                },
                _ => None,
            }
        };

        if args.is_empty() {
            let err = SemaError::new(format!("`{name}()` is no longer built in"), span);
            if let Some(el_ty) = expected_elem.as_ref() {
                let ty_str = explicit_span
                    .map(|sp| self.slice(sp).trim().to_string())
                    .or_else(|| self.type_name_in_scope(el_ty));
                let err = if !fallible && let Some(ts) = ty_str {
                    err.with_safe_fix(
                        span,
                        format!("[..]{ts}{{}}"),
                        "replaced `list()` with `[..]T{}`",
                    )
                } else {
                    let ts = ty_str.unwrap_or_else(|| self.type_name(el_ty));
                    err.with_fix(format!("use `[..]{ts}{{}}`"))
                };
                self.errors.push(err);
                return HirExpr {
                    kind: HirExprKind::Error,
                    ty: Type::List(Box::new(el_ty.clone())),
                    span,
                };
            }
            self.errors
                .push(err.with_hint("write the element type: `[..]T{}`"));
            return hir_error(span);
        }

        let errs_before = self.errors.len();
        let Some((_hir_elems, final_elem)) =
            self.check_list_builtin_args(name, args, expected_elem, ctx)
        else {
            if self.errors.len() == errs_before {
                self.errors.push(
                    SemaError::new(
                        format!("`{name}(...)` is no longer built in; use `[..]T{{...}}`"),
                        span,
                    )
                    .with_hint("write `[..]T{...}` with the element type"),
                );
            }
            return hir_error(span);
        };
        if !self.validate_list_elem_type(&final_elem, span) {
            return hir_error(span);
        }

        let open_paren = self
            .source
            .get(open_paren_search_start..span.end)
            .and_then(|s| s.find('('))
            .map(|off| open_paren_search_start + off);
        let interior = open_paren
            .and_then(|lp| self.source.get(lp + 1..span.end.saturating_sub(1)))
            .unwrap_or("");
        let ty_str = explicit_span
            .map(|sp| self.slice(sp).trim().to_string())
            .or_else(|| self.type_name_in_scope(&final_elem));

        if !fallible {
            if let Some(ty_str) = ty_str {
                let repl = format!("[..]{ty_str}{{{interior}}}");
                self.errors.push(
                    SemaError::new(
                        format!("`list(...)` is no longer built in; use `[..]{ty_str}{{...}}`"),
                        span,
                    )
                    .with_safe_fix(
                        span,
                        repl,
                        "replaced `list(...)` with `[..]T{...}`",
                    ),
                );
            } else {
                self.errors.push(
                    SemaError::new("`list(...)` is no longer built in; use `[..]T{...}`", span)
                        .with_hint("write `[..]T{...}` with the element type"),
                );
            }
        } else {
            let is_copy = is_copy_type(
                &final_elem,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            );
            if is_copy {
                let array_interior = if let Some(ts) = ty_str.as_ref()
                    && let Some(first) = args.first()
                    && (is_untyped_int_expr(&first.value) || is_untyped_float_expr(&first.value))
                    && *final_elem.peel_alias() != Type::Int(IntKind::Int)
                    && *final_elem.peel_alias() != Type::Float(FloatKind::F64)
                    && let Some(lp) = open_paren
                    && first.value.span.start > lp
                    && first.value.span.end < span.end
                {
                    let before = &self.source[lp + 1..first.value.span.start];
                    let first_src = self.slice(first.value.span);
                    let after = &self.source[first.value.span.end..span.end.saturating_sub(1)];
                    format!("{before}{ts}({first_src}){after}")
                } else {
                    interior.to_string()
                };
                let repl = format!("[{array_interior}][..].try_clone()");
                self.errors.push(
                    SemaError::new(
                        "`try_list(...)` is no longer built in; use `[...][..].try_clone()`",
                        span,
                    )
                    .with_safe_fix(
                        span,
                        repl,
                        "replaced `try_list(...)` with `[...][..].try_clone()`",
                    ),
                );
            } else {
                let ts = ty_str.unwrap_or_else(|| self.type_name(&final_elem));
                self.errors.push(
                    SemaError::new(
                        "`try_list(...)` is no longer built in; use `try_reserve` and `push` for owning elements",
                        span,
                    )
                    .with_hint(format!(
                        "use `mut xs := [..]{ts}{{}}; xs.try_reserve({})?;` and then `xs.push(...)`",
                        args.len()
                    )),
                );
            }
        }

        let list_ty = Type::List(Box::new(final_elem));
        let ty = if fallible {
            let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
            Type::Result {
                ok: Box::new(list_ty),
                err: Box::new(alloc_err),
            }
        } else {
            list_ty
        };
        HirExpr {
            kind: HirExprKind::Error,
            ty,
            span,
        }
    }

    fn check_list_builtin_args(
        &mut self,
        name: &str,
        args: &[CallArg],
        mut elem_ty: Option<Type>,
        ctx: &mut FnContext,
    ) -> Option<(Vec<HirExpr>, Type)> {
        let mut hir_elems = Vec::with_capacity(args.len());
        let mut had_error = false;
        let mut anchor_idx: Option<usize> = None;
        if elem_ty.is_none()
            && args
                .iter()
                .any(|a| super::expr::expr_is_context_variant(&a.value))
        {
            for (idx, arg) in args.iter().enumerate() {
                if !super::expr::needs_expected_type_hint(&arg.value) {
                    let saved_errs = self.errors.len();
                    let saved_hints = self.hints.len();
                    let probe = self.check_expr(&arg.value, None, ctx);
                    self.errors.truncate(saved_errs);
                    self.hints.truncate(saved_hints);
                    if !probe.ty.is_error() && !probe.ty.is_never() {
                        elem_ty = Some(probe.ty);
                        anchor_idx = Some(idx);
                        break;
                    }
                }
            }
        }
        for (idx, arg) in args.iter().enumerate() {
            let arg_text = self.slice(arg.value.span).to_string();
            if arg.mutable {
                let mut err = SemaError::new(
                    format!("`{name}` does not change its argument, so remove `mut` here"),
                    arg.span,
                );
                err = if arg_text.contains('\n') {
                    err.with_hint(format!("write `{arg_text}`"))
                } else {
                    err.with_code_fix(arg.span, &arg_text)
                };
                self.errors.push(err);
            }
            let prev_own = ctx.needs_own_on_unwrap;
            ctx.needs_own_on_unwrap = arg.mode != ParamMode::Own;
            let elem_exp = if anchor_idx == Some(idx) {
                None
            } else {
                elem_ty.as_ref()
            };
            let checked = self.check_expr(&arg.value, elem_exp, ctx);
            ctx.needs_own_on_unwrap = prev_own;
            if checked.ty.is_error() {
                had_error = true;
                continue;
            }
            let elem_expr = match &elem_ty {
                None => {
                    elem_ty = Some(checked.ty.clone());
                    checked
                }
                Some(target) => self.coerce_or_error(checked, target),
            };
            if elem_expr.ty.is_error() {
                had_error = true;
                continue;
            }
            if arg.mode == ParamMode::Own {
                self.maybe_hint_redundant_own(&elem_expr.ty, arg.value.span, arg.span);
            }
            let is_copy = is_copy_type(
                &elem_expr.ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            );
            let is_index = matches!(elem_expr.kind, HirExprKind::Index { .. });
            if !is_copy
                && arg.mode != ParamMode::Own
                && (is_named_place_for_own(&elem_expr) || is_index)
            {
                let borrowed = is_index || self.expr_is_borrowed_place(&elem_expr, ctx);
                let mut err = SemaError::new(
                    if borrowed {
                        format!("`{name}` moves `{arg_text}`, which is borrowed")
                    } else {
                        format!("`{name}` moves `{arg_text}`, so mark it `own` here")
                    },
                    arg.span,
                );
                let repl = if borrowed {
                    format!("{arg_text}.clone()")
                } else {
                    format!("own {arg_text}")
                };
                err = if arg_text.contains('\n') {
                    err.with_hint(format!("write `{repl}`"))
                } else if !borrowed {
                    err.with_safe_fix(arg.span, repl, "marked move `own`")
                } else {
                    err.with_code_fix(arg.span, repl)
                };
                self.errors.push(err);
            }
            let elem_expr = if arg.mode == ParamMode::Own {
                let ty = elem_expr.ty.clone();
                HirExpr {
                    kind: HirExprKind::Own(Box::new(elem_expr)),
                    ty,
                    span: arg.span,
                }
            } else {
                elem_expr
            };
            hir_elems.push(elem_expr);
        }
        if had_error {
            return None;
        }
        Some((hir_elems, elem_ty.unwrap_or(Type::Error)))
    }

    pub(super) fn validate_list_elem_type(&mut self, elem: &Type, span: Span) -> bool {
        if elem.is_error() {
            return false;
        }
        if elem.peel_alias() == &Type::Void {
            self.errors
                .push(SemaError::new("list cannot store `void` elements", span));
            return false;
        }
        if contains_unstorable_capability(
            elem,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let tname = self.type_name(elem);
            self.errors.push(SemaError::new(
                format!("list cannot store capability type `{tname}`"),
                span,
            ));
            return false;
        }
        let err_before = self.errors.len();
        self.check_type_container_rules(elem, span);
        self.errors.len() == err_before
    }

    fn check_distinct_repr_conversion(
        &mut self,
        target_name: &str,
        target_ty: Type,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
        allow_same_type_hint: bool,
    ) -> HirExpr {
        let err_before = self.errors.len();
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            let hint = self
                .how_to_construct(&target_ty, args)
                .unwrap_or_else(|| format!("write `{target_name}(value)`"));
            self.errors.push(
                SemaError::new(
                    format!("`{target_name}` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix(hint),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new(
                    format!("`{target_name}` does not change its argument, so do not write `mut`"),
                    arg.span,
                )
                .with_fix(format!(
                    "write `{target_name}({})`",
                    self.slice(arg.value.span)
                )),
            );
        }
        let target_repr = self.peel_distinct(&target_ty).clone();
        let hints_before = self.hints.len();
        let hir_arg = self.check_expr(&arg.value, Some(&target_repr), ctx);
        if ["Some", "Ok"]
            .iter()
            .any(|w| expr_has_top_level_wrapper(&arg.value, w))
        {
            // A conversion does not add `Some` or `Ok`, so one written here is needed.
            let mut wrapper = &arg.value;
            while let ExprKind::Group(inner) = &wrapper.kind {
                wrapper = inner;
            }
            let mut i = 0;
            self.hints.retain(|h| {
                i += 1;
                i <= hints_before || h.span != wrapper.span
            });
        }
        if hir_arg.ty.is_error() {
            return hir_error(span);
        }
        if let Some(bytes_view) =
            self.try_check_string_to_u8_view_conv(target_name, &target_ty, arg, &hir_arg, span)
        {
            return bytes_view;
        }
        let arg_repr = self.peel_distinct(&hir_arg.ty).clone();
        if arg_repr != target_repr {
            self.report_distinct_conv_type_mismatch(
                target_name,
                &target_repr,
                &arg_repr,
                arg,
                &hir_arg,
            );
            return hir_error(span);
        }
        if hir_arg.ty == target_ty {
            if allow_same_type_hint
                && !Self::is_hidden_builtin_callable(target_name)
                && !matches!(hir_arg.ty, Type::Alias { .. } | Type::Distinct(_))
                && !matches!(target_ty, Type::Alias { .. } | Type::Distinct(_))
                && self.checking_std_pkg.is_none()
                && self.errors.len() == err_before
                && has_type_without_context(&arg.value)
            {
                self.emit_same_type_conversion_hint(target_name, &arg.value, span, ctx);
            }
            return HirExpr {
                kind: HirExprKind::DistinctCast(Box::new(hir_arg)),
                ty: target_ty,
                span,
            };
        }
        if *target_ty.peel_alias() == Type::String
            && arg_repr == Type::String
            && arg.mode != ParamMode::Own
            && is_named_place_for_own(&hir_arg)
        {
            return HirExpr {
                kind: HirExprKind::Slice {
                    object: Box::new(hir_arg),
                    start: None,
                    end: None,
                    inclusive: false,
                },
                ty: target_ty,
                span,
            };
        }
        if !is_copy_type(
            &hir_arg.ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) && arg.mode != ParamMode::Own
            && is_named_place_for_own(&hir_arg)
        {
            self.report_distinct_conv_move_error(target_name, arg, &hir_arg, ctx);
        }
        let hir_arg = wrap_own_if(hir_arg, arg.mode == ParamMode::Own, arg.span);
        HirExpr {
            kind: HirExprKind::DistinctCast(Box::new(hir_arg)),
            ty: target_ty,
            span,
        }
    }

    fn report_distinct_conv_type_mismatch(
        &mut self,
        target_name: &str,
        target_repr: &Type,
        arg_repr: &Type,
        arg: &CallArg,
        hir_arg: &HirExpr,
    ) {
        let found = self.type_name(&hir_arg.ty);
        let hint = if let Type::View(to_el) = target_repr
            && matches!(
                arg_repr,
                Type::List(from_el) | Type::Array { elem: from_el, .. } if from_el == to_el
            ) {
            let arg_text = self.slice(arg.value.span);
            format!("take a read-only view with `{arg_text}[..]`")
        } else if let Some(hint) = self.how_to_construct(target_repr, std::slice::from_ref(arg)) {
            hint
        } else {
            format!(
                "`{target_name}` expects a value with underlying type `{}`",
                self.type_name(target_repr)
            )
        };
        self.errors.push(
            SemaError::new(
                format!("cannot convert `{found}` to `{target_name}`"),
                arg.span,
            )
            .with_fix(hint),
        );
    }

    fn report_distinct_conv_move_error(
        &mut self,
        target_name: &str,
        arg: &CallArg,
        hir_arg: &HirExpr,
        ctx: &FnContext,
    ) {
        let arg_text = self.slice(arg.value.span);
        if self.expr_is_borrowed_place(hir_arg, ctx) {
            self.errors.push(
                SemaError::new(
                    format!("`{target_name}` moves `{arg_text}`, which is borrowed"),
                    arg.span,
                )
                .with_code_fix(arg.span, format!("{arg_text}.clone()")),
            );
        } else {
            self.errors.push(
                SemaError::new(
                    format!("`{target_name}` moves `{arg_text}`, so write `own`"),
                    arg.span,
                )
                .with_safe_fix(
                    arg.span,
                    format!("own {arg_text}"),
                    "marked move `own`",
                ),
            );
        }
    }

    fn emit_same_type_conversion_hint(
        &mut self,
        target_name: &str,
        arg_expr: &Expr,
        span: Span,
        ctx: &FnContext,
    ) {
        if ctx
            .decider_spans
            .iter()
            .any(|ds| ds.start <= span.start && span.end <= ds.end)
        {
            return;
        }
        let raw = self.slice(arg_expr.span).trim();
        let single_line = !raw.is_empty() && !raw.contains(['\n', '\r']);
        let msg = if single_line {
            format!("`{raw}` already has type `{target_name}`")
        } else {
            format!("this value already has type `{target_name}`")
        };
        self.emit_redundant_wrapper_hint(target_name, msg, arg_expr, span, false);
    }

    pub(super) fn emit_redundant_wrapper_hint(
        &mut self,
        wrapper_name: &str,
        msg: String,
        arg_expr: &Expr,
        span: Span,
        prefix_own: bool,
    ) {
        let raw = self.slice(arg_expr.span).trim();
        let single_line = !raw.is_empty() && !raw.contains(['\n', '\r']);
        let mut diag = SemaError::hint(msg, span);
        if single_line && !self.slice(span).contains(['\n', '\r']) {
            let repl = if prefix_own {
                format!("own {raw}")
            } else if needs_parens_when_unwrapped(&arg_expr.kind) {
                format!("({raw})")
            } else {
                raw.to_string()
            };
            diag = diag.with_safe_fix(
                span,
                repl,
                format!("removed redundant `{wrapper_name}(...)`"),
            );
        }
        self.hints.push(diag);
    }

    fn try_check_string_to_u8_view_conv(
        &mut self,
        target_name: &str,
        target_ty: &Type,
        arg: &CallArg,
        hir_arg: &HirExpr,
        span: Span,
    ) -> Option<HirExpr> {
        if !matches!(
            target_ty.peel_alias(),
            Type::View(el) if *el.peel_alias() == Type::Int(IntKind::U8)
        ) || *hir_arg.ty.peel_alias() != Type::String
        {
            return None;
        }
        if arg.mode == ParamMode::Own {
            self.errors.push(
                SemaError::new(
                    format!("`{target_name}` borrows its argument, so do not write `own`"),
                    arg.span,
                )
                .with_fix(format!(
                    "write `{target_name}({})`",
                    self.slice(arg.value.span)
                )),
            );
        }
        Some(HirExpr {
            kind: HirExprKind::ListToView(Box::new(hir_arg.clone())),
            ty: target_ty.clone(),
            span,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn check_subset_conversion(
        &mut self,
        type_name: &str,
        target: IntKind,
        result_ty: Type,
        rule: &HirRule,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`{type_name}` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `{type_name}(value)`")),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new(
                    format!("`{type_name}` does not change its argument, so do not write `mut`"),
                    arg.span,
                )
                .with_fix(format!(
                    "write `{type_name}({})`",
                    self.slice(arg.value.span)
                )),
            );
        }

        if let Some(raw_v) = extract_untyped_int_lit(&arg.value) {
            return self.check_const_subset_value(type_name, target, result_ty, rule, raw_v, span);
        }

        let hir_arg = self.check_expr(&arg.value, None, ctx);
        if hir_arg.ty.is_error() {
            return hir_error(span);
        }
        let Some(from) = self.underlying_int_kind(&hir_arg.ty) else {
            let found = self.type_name(&hir_arg.ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot convert `{found}` to `{type_name}`"),
                    arg.span,
                )
                .with_fix("only integer types can be converted this way"),
            );
            return hir_error(span);
        };

        if let Some(raw_v) = self.eval_hir_const_int(&hir_arg) {
            return self.check_const_subset_value(type_name, target, result_ty, rule, raw_v, span);
        }

        HirExpr {
            kind: HirExprKind::Convert {
                expr: Box::new(hir_arg),
                from,
                to: target,
                rule: Some(Box::new((type_name.to_string(), rule.clone()))),
            },
            ty: result_ty,
            span,
        }
    }

    fn check_const_subset_value(
        &mut self,
        type_name: &str,
        target: IntKind,
        result_ty: Type,
        rule: &HirRule,
        raw_v: i128,
        span: Span,
    ) -> HirExpr {
        let checked_v = if target.is_wrapping() {
            target.wrap_value(raw_v)
        } else {
            raw_v
        };
        if self.eval_const_rule_violation(rule, checked_v) {
            self.errors.push(SemaError::new(
                format!(
                    "`{checked_v}` does not satisfy `{type_name}` (`{}`)",
                    rule.text
                ),
                span,
            ));
            return hir_error(span);
        }
        if !target.is_wrapping() && !target.fits_i128_for(raw_v, self.active_int_width) {
            self.errors.push(SemaError::new(
                format!(
                    "`{raw_v}` does not fit in `{}` ({})",
                    target.name(),
                    target.range_desc_for(self.active_int_width)
                ),
                span,
            ));
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::IntLit(crate::hir::HirIntLit::Val(checked_v)),
            ty: result_ty,
            span,
        }
    }

    pub(super) fn eval_const_rule_violation(&self, rule: &HirRule, v: i128) -> bool {
        match &rule.kind {
            HirRuleKind::Range { lo, hi, inclusive } => {
                if let (Some(lo_v), Some(hi_v)) =
                    (self.eval_hir_const_int(lo), self.eval_hir_const_int(hi))
                {
                    let ok = if *inclusive {
                        v >= lo_v && v <= hi_v
                    } else {
                        v >= lo_v && v < hi_v
                    };
                    return !ok;
                }
                false
            }
            HirRuleKind::Cmp { op, rhs } => {
                if let Some(r) = self.eval_hir_const_int(rhs) {
                    let ok = match op {
                        BinaryOp::Lt => v < r,
                        BinaryOp::LtEq => v <= r,
                        BinaryOp::Gt => v > r,
                        BinaryOp::GtEq => v >= r,
                        BinaryOp::Eq => v == r,
                        BinaryOp::NotEq => v != r,
                        _ => return false,
                    };
                    return !ok;
                }
                false
            }
        }
    }

    pub(super) fn check_call_args(
        &mut self,
        callee_name: &str,
        params: &[ParamSig],
        args: &[CallArg],
        call_span: Span,
        ctx: &mut FnContext,
    ) -> Vec<HirCallArg> {
        if args.len() != params.len() {
            let expected_s = if params.len() == 1 {
                "1 argument".to_string()
            } else {
                format!("{} arguments", params.len())
            };
            self.errors.push(
                SemaError::new(
                    format!("`{callee_name}` takes {expected_s}, but got {}", args.len()),
                    call_span,
                )
                .with_fix(format!("pass {expected_s} to `{callee_name}`")),
            );
            // Still check each argument expression without cascading argument-count errors.
            return args
                .iter()
                .map(|a| HirCallArg {
                    mutable: a.mutable,
                    mode: a.mode,
                    value: self.check_expr(&a.value, None, ctx),
                    span: a.span,
                })
                .collect();
        }

        let mut hir_args = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(params.iter()) {
            let arg_text = self.slice(arg.value.span).to_string();

            if let Some(special) =
                self.try_check_mut_opt_view_arg(callee_name, param, arg, &arg_text, ctx)
            {
                hir_args.push(special);
                continue;
            }

            let checked = if param.mode == ParamMode::Mut {
                if !Self::type_expects_ptr(&param.ty) {
                    self.emit_redundant_deref_hint(&arg.value);
                }
                let raw = self.check_expr(&arg.value, None, ctx);
                let raw = if !Self::type_expects_ptr(&param.ty) && raw.ty.is_ptr() {
                    self.auto_deref_ptr(raw)
                } else {
                    raw
                };
                if let HirExprKind::Local(lid) = raw.kind {
                    self.note_local_use_expected(lid, &param.ty, arg.value.span, false, ctx);
                }
                let is_string_to_mut_u8_view = raw.ty == Type::String
                    && matches!(param.ty.peel_alias(), Type::View(el) if **el == Type::Int(IntKind::U8));
                if !is_string_to_mut_u8_view {
                    self.check_call_arg_mode(callee_name, param, arg, &arg_text);
                    if !raw.ty.is_error() && arg.mutable {
                        let place_target = if self.type_is_or_opt_view(&param.ty)
                            && let HirExprKind::Slice { object, .. } = &raw.kind
                        {
                            object.as_ref()
                        } else {
                            &raw
                        };
                        if let Err(err) = self.check_place_mutability(place_target, ctx) {
                            self.errors.push(*err);
                        } else if self.type_is_or_opt_view(&param.ty)
                            && !self.expr_is_writable_view_source(&raw, ctx)
                        {
                            self.errors.push(
                                SemaError::new(
                                    "cannot pass a read-only view stored in a container as `mut`",
                                    arg.span,
                                )
                                .with_fix("stored views in containers are read-only; copy with `.clone()` to edit"),
                            );
                        }
                    }
                    if arg.mutable {
                        self.mark_capture_mutated(&raw, ctx);
                    }
                }
                self.coerce_mut_arg_or_error(
                    raw,
                    &param.ty,
                    param.elem_rule.as_ref(),
                    Some(callee_name),
                    ctx,
                )
            } else {
                self.check_call_arg_mode(callee_name, param, arg, &arg_text);
                self.check_non_mut_call_arg_value(callee_name, param, arg, &arg_text, ctx)
            };

            hir_args.push(HirCallArg {
                mutable: arg.mutable,
                mode: if param.mode == ParamMode::Own {
                    ParamMode::Own
                } else {
                    arg.mode
                },
                value: checked,
                span: arg.span,
            });
        }
        hir_args
    }

    /// `mut x: Option[[]T]`: `None` cannot change, so no `mut` at call site;
    /// `mut Some(xs)` checks that `xs` is a mutable place coercing to `[]T`.
    fn try_check_mut_opt_view_arg(
        &mut self,
        callee_name: &str,
        param: &ParamSig,
        arg: &CallArg,
        arg_text: &str,
        ctx: &mut FnContext,
    ) -> Option<HirCallArg> {
        let is_mut_opt_view = param.mode == ParamMode::Mut
            && matches!(param.ty.peel_alias(), Type::Option(inner) if matches!(inner.peel_alias(), Type::View(_)));
        if !is_mut_opt_view {
            return None;
        }
        if matches!(&arg.value.kind, ExprKind::Ident(id) if id.name == "None") {
            if arg.mutable || arg.mode == ParamMode::Own {
                self.errors.push(
                    SemaError::new(
                        "nothing can change when passing `None`, so remove `mut`",
                        arg.span,
                    )
                    .with_code_fix(arg.span, "None"),
                );
            }
            let checked = self.check_expr(&arg.value, Some(&param.ty), ctx);
            return Some(HirCallArg {
                mutable: false,
                mode: ParamMode::Read,
                value: checked,
                span: arg.span,
            });
        }
        if let ExprKind::Call {
            callee: c,
            args: some_args,
        } = &arg.value.kind
            && matches!(&c.kind, ExprKind::Ident(id) if id.name == "Some")
            && some_args.len() == 1
        {
            if !arg.mutable {
                let mut err = SemaError::new(
                    format!(
                        "`{callee_name}` changes its argument `{}`, so mark it `mut` here",
                        param.name
                    ),
                    arg.span,
                )
                .with_secondary(param.span, "parameter declared `mut` here");
                err = if arg_text.contains('\n') {
                    err.with_hint(format!("write `mut {arg_text}`"))
                } else {
                    err.with_safe_fix(
                        arg.span,
                        format!("mut {arg_text}"),
                        "added `mut` to argument",
                    )
                };
                self.errors.push(err);
            }
            let Type::Option(inner_view_ty) = &param.ty else {
                unreachable!()
            };
            let inner_raw = self.check_expr(&some_args[0].value, None, ctx);
            let is_string_to_mut_u8_view = inner_raw.ty == Type::String
                && matches!(inner_view_ty.as_ref(), Type::View(el) if **el == Type::Int(IntKind::U8));
            let place_target = if let HirExprKind::Slice { object, .. } = &inner_raw.kind {
                object.as_ref()
            } else {
                &inner_raw
            };
            if !is_string_to_mut_u8_view
                && !inner_raw.ty.is_error()
                && let Err(err) = self.check_place_mutability(place_target, ctx)
            {
                self.errors.push(*err);
            }
            let coerced_inner = self.coerce_mut_arg_or_error(
                inner_raw,
                inner_view_ty,
                param.elem_rule.as_ref(),
                Some(callee_name),
                ctx,
            );
            if !coerced_inner.ty.is_error() {
                let exp_name = self.type_name(&param.ty);
                self.emit_redundant_wrapper_hint(
                    "Some",
                    format!("`Some` is not needed here; `{exp_name}` is already expected"),
                    &some_args[0].value,
                    arg.value.span,
                    false,
                );
            }
            let wrapped = HirExpr {
                kind: HirExprKind::OptionSome(Box::new(coerced_inner)),
                ty: param.ty.clone(),
                span: arg.value.span,
            };
            return Some(HirCallArg {
                mutable: true,
                mode: ParamMode::Mut,
                value: wrapped,
                span: arg.span,
            });
        }
        None
    }

    fn check_call_arg_mode(
        &mut self,
        callee_name: &str,
        param: &ParamSig,
        arg: &CallArg,
        arg_text: &str,
    ) {
        match param.mode {
            ParamMode::Mut => {
                if !arg.mutable {
                    let mut err = SemaError::new(
                        format!(
                            "`{callee_name}` changes its argument `{}`, so mark it `mut` here",
                            param.name
                        ),
                        arg.span,
                    )
                    .with_secondary(param.span, "parameter declared `mut` here");
                    err = if arg_text.contains('\n') {
                        err.with_hint(format!("write `mut {arg_text}`"))
                    } else {
                        err.with_safe_fix(
                            arg.span,
                            format!("mut {arg_text}"),
                            "added `mut` to argument",
                        )
                    };
                    self.errors.push(err);
                }
            }
            ParamMode::Read => {
                if arg.mutable && Self::type_expects_mut_ptr(&param.ty) {
                    if matches!(&arg.value.kind, ExprKind::Ident(id) if id.name == "None") {
                        self.errors.push(
                            SemaError::new(
                                "nothing can change when passing `None`, so remove `mut`",
                                arg.span,
                            )
                            .with_code_fix(arg.span, "None"),
                        );
                    }
                } else if arg.mutable {
                    let mut err = SemaError::new(
                        format!(
                            "`{callee_name}` does not change `{}`, so remove `mut` here",
                            param.name
                        ),
                        arg.span,
                    )
                    .with_secondary(param.span, "parameter is not `mut` here");
                    err = if arg_text.contains('\n') {
                        err.with_hint(format!("write `{arg_text}`"))
                    } else {
                        err.with_safe_fix(arg.span, arg_text, "removed `mut` from argument")
                    };
                    self.errors.push(err);
                } else if arg.mode == ParamMode::Own {
                    let mut err = SemaError::new(
                        format!(
                            "`{callee_name}` does not take ownership of `{}`, so remove `own` here",
                            param.name
                        ),
                        arg.span,
                    )
                    .with_secondary(param.span, "parameter is not `own` here");
                    err = if arg_text.contains('\n') {
                        err.with_hint(format!("write `{arg_text}`"))
                    } else {
                        err.with_safe_fix(arg.span, arg_text, "removed `mut` from argument")
                    };
                    self.errors.push(err);
                }
            }
            ParamMode::Own => {
                if arg.mutable {
                    let mut err = SemaError::new(
                        format!(
                            "`{callee_name}` takes ownership of `{}` (`own`), not `mut`",
                            param.name
                        ),
                        arg.span,
                    )
                    .with_secondary(param.span, "parameter declared `own` here");
                    err = if arg_text.contains('\n') {
                        err.with_hint(format!("write `own {arg_text}`"))
                    } else {
                        err.with_code_fix(arg.span, format!("own {arg_text}"))
                    };
                    self.errors.push(err);
                }
            }
        }
    }

    fn check_non_mut_call_arg_value(
        &mut self,
        callee_name: &str,
        param: &ParamSig,
        arg: &CallArg,
        arg_text: &str,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if !Self::type_expects_ptr(&param.ty) && param.mode != ParamMode::Own {
            self.emit_redundant_deref_hint(&arg.value);
        }
        let prev_own = ctx.needs_own_on_unwrap;
        let prev_mut_span = ctx.mut_prefix_allowed_span;
        ctx.needs_own_on_unwrap = param.mode == ParamMode::Own && arg.mode != ParamMode::Own;
        ctx.mut_prefix_allowed_span = Some(arg.value.span);
        let raw = self.check_expr(&arg.value, Some(&param.ty), ctx);
        ctx.mut_prefix_allowed_span = prev_mut_span;
        ctx.needs_own_on_unwrap = prev_own;
        if param.mode == ParamMode::Own
            && !raw.ty.is_error()
            && Self::expr_passes_through_ptr_deref(&raw)
        {
            self.errors.push(
                SemaError::new("cannot move out of a pointer", arg.span)
                    .with_fix("copy or clone the value instead of moving through a pointer"),
            );
            return hir_error(arg.span);
        }
        if arg.mode == ParamMode::Own {
            self.maybe_hint_redundant_own(&raw.ty, arg.value.span, arg.span);
        }
        // Named non-copy variables passed to `own` params require call-site `own`.
        let is_index = matches!(raw.kind, HirExprKind::Index { .. });
        if param.mode == ParamMode::Own
            && !raw.ty.is_error()
            && !is_copy_type(
                &raw.ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            )
            && (is_named_place_for_own(&raw) || is_index)
            && arg.mode != ParamMode::Own
        {
            let borrowed = is_index || self.expr_is_borrowed_place(&raw, ctx);
            let mut err = SemaError::new(
                if borrowed {
                    format!(
                        "`{callee_name}` takes ownership of `{}`, but `{arg_text}` is borrowed",
                        param.name
                    )
                } else {
                    format!(
                        "`{callee_name}` takes ownership of `{}`, so mark it `own` here",
                        param.name
                    )
                },
                arg.span,
            )
            .with_secondary(param.span, "parameter declared `own` here");
            let repl = if borrowed {
                format!("{arg_text}.clone()")
            } else {
                format!("own {arg_text}")
            };
            err = if arg_text.contains('\n') {
                err.with_hint(format!("write `{repl}`"))
            } else if !borrowed {
                err.with_safe_fix(arg.span, repl, "marked move `own`")
            } else {
                err.with_code_fix(arg.span, repl)
            };
            self.errors.push(err);
        }
        if let Type::Fn {
            is_mut: true,
            params: raw_p,
            ret: raw_r,
        } = &raw.ty
            && let Type::Fn {
                is_mut: false,
                params: exp_p,
                ret: exp_r,
            } = &param.ty
            && raw_p == exp_p
            && raw_r == exp_r
        {
            let exp_name = self.type_name(&param.ty);
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot pass a `mut fn` closure to plain `{exp_name}` parameter `{}`",
                        param.name
                    ),
                    arg.span,
                )
                .with_secondary(param.span, "parameter declared as plain `fn` here")
                .with_fix(format!(
                    "change the parameter to `{}: mut {exp_name}`",
                    param.name
                )),
            );
            raw
        } else {
            if matches!(raw.ty, Type::Fn { is_mut: true, .. })
                && matches!(param.ty, Type::Fn { is_mut: true, .. })
            {
                self.check_mut_fn_binding(&raw, arg.span, false, ctx);
            }
            if let Some(ptr_coerced) =
                self.try_coerce_into_ptr(raw.clone(), &param.ty, arg.mutable, ctx)
            {
                ptr_coerced
            } else {
                let raw = if !Self::type_expects_ptr(&param.ty) {
                    self.auto_deref_ptr(raw)
                } else {
                    raw
                };
                self.coerce_or_error(raw, &param.ty)
            }
        }
    }

    pub(super) fn check_ref_same_call(
        &mut self,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 2 {
            self.errors.push(
                SemaError::new(
                    format!("`ref.same` takes 2 arguments, but got {}", args.len()),
                    span,
                )
                .with_fix("write `ref.same(a, b)`"),
            );
            return hir_error(span);
        }
        for a in args {
            if a.mutable || a.mode == ParamMode::Own {
                self.errors.push(
                    SemaError::new("`ref.same` only reads its arguments", a.span)
                        .with_fix(format!("write `{}`", self.slice(a.value.span))),
                );
            }
        }
        let lhs = self.check_expr(&args[0].value, None, ctx);
        let rhs = self.check_expr(&args[1].value, Some(&lhs.ty), ctx);
        if lhs.ty.is_error() || rhs.ty.is_error() {
            return hir_error(span);
        }
        match (&lhs.ty, &rhs.ty) {
            (Type::Ref(t1), Type::Ref(t2)) if t1 == t2 => HirExpr {
                kind: HirExprKind::RefSame {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                ty: Type::Bool,
                span,
            },
            (Type::Ref(_), Type::Ref(_)) => {
                let lt = self.type_name(&lhs.ty);
                let rt = self.type_name(&rhs.ty);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`ref.same` expects two refs of the same type, got `{lt}` and `{rt}`"
                        ),
                        span,
                    )
                    .with_fix("compare two `ref` values of the same type"),
                );
                hir_error(span)
            }
            _ => {
                self.errors.push(
                    SemaError::new("`ref.same` expects two `ref T` values", span)
                        .with_fix("use `==` for value equality or pass two `ref` handles"),
                );
                hir_error(span)
            }
        }
    }

    pub(super) fn check_atomic_new_call(
        &mut self,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`Atomic.new` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix("write `Atomic.new(0)`"),
            );
            return hir_error(span);
        }
        let val = self.check_expr(&args[0].value, None, ctx);
        if val.ty.is_error() {
            return hir_error(span);
        }
        if !matches!(val.ty, Type::Int(_) | Type::Bool) {
            let name = self.type_name(&val.ty);
            self.errors.push(
                SemaError::new(
                    format!("`Atomic.new` only supports integer types and `bool`, got `{name}`"),
                    args[0].span,
                )
                .with_fix(format!(
                    "use `Lock.new({})` for non-scalar shared state",
                    self.argument_text(&args[0].value)
                )),
            );
            return hir_error(span);
        }
        let inner = val.ty.clone();
        HirExpr {
            kind: HirExprKind::AtomicNew(Box::new(val)),
            ty: Type::Atomic(Box::new(inner)),
            span,
        }
    }

    pub(super) fn check_lock_new_call(
        &mut self,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`Lock.new` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix("write `Lock.new(initial_value)`"),
            );
            return hir_error(span);
        }
        let val = self.check_expr(&args[0].value, None, ctx);
        if val.ty.is_error() {
            return hir_error(span);
        }
        if args[0].mode == ParamMode::Own {
            self.maybe_hint_redundant_own(&val.ty, args[0].value.span, args[0].span);
        } else {
            self.check_non_string_move_place("`Lock.new`", &val, args[0].span, ctx);
        }
        if is_view_type(
            &val.ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let name = self.type_name(&val.ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot store view `{name}` inside `Lock`"),
                    args[0].span,
                )
                .with_fix("use an owned type inside `Lock`"),
            );
            return hir_error(span);
        }
        if contains_capability(
            &val.ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            self.errors.push(
                SemaError::new("cannot store a capability inside `Lock`", args[0].span)
                    .with_fix("pass capabilities explicitly as parameters"),
            );
            return hir_error(span);
        }
        let inner = val.ty.clone();
        HirExpr {
            kind: HirExprKind::LockNew(Box::new(val)),
            ty: Type::Lock(Box::new(inner)),
            span,
        }
    }
}

fn extract_untyped_int_lit(expr: &Expr) -> Option<i128> {
    match &expr.kind {
        ExprKind::IntLit(v) => i128::try_from(*v).ok(),
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => {
            if let ExprKind::IntLit(mag) = inner.kind {
                if mag == (i128::MAX as u128) + 1 {
                    Some(i128::MIN)
                } else {
                    i128::try_from(mag).ok().and_then(i128::checked_neg)
                }
            } else {
                None
            }
        }
        ExprKind::Group(inner) => extract_untyped_int_lit(inner),
        _ => None,
    }
}

impl Checker<'_> {
    pub(super) fn mark_closures_returning_type_param(
        &self,
        tmpl_params: &[ParamSig],
        hir_args: &mut [HirCallArg],
    ) {
        for (param, arg) in tmpl_params.iter().zip(hir_args.iter_mut()) {
            let expects_tp_ret = matches!(
                param.ty.peel_alias(),
                Type::Fn { ret, .. } if self.holds_type_param_without_view(ret)
            );
            if expects_tp_ret && let HirExprKind::Closure(c) = &mut arg.value.kind {
                c.returns_type_param = true;
            }
        }
    }

    fn holds_type_param_without_view(&self, ty: &Type) -> bool {
        ty.contains_type_param()
            && !is_view_type(ty, &self.struct_defs, &self.enum_defs, &self.distinct_defs)
            && !contains_fn_or_cap(ty)
    }

    pub(super) fn expr_is_borrowed_place(&self, expr: &HirExpr, ctx: &FnContext) -> bool {
        match &expr.kind {
            HirExprKind::SelfRef => ctx.receiver.is_some_and(|r| r.mode != ParamMode::Own),
            HirExprKind::Local(lid) => {
                if ctx.read_locals.contains(lid) {
                    return true;
                }
                match ctx.local_origins.get(lid.0) {
                    Some(super::context::LocalOrigin::Param) => ctx
                        .locals
                        .get(lid.0)
                        .is_some_and(|l| l.mode != ParamMode::Own),
                    Some(
                        super::context::LocalOrigin::ForMut | super::context::LocalOrigin::Other,
                    ) => true,
                    _ => false,
                }
            }
            HirExprKind::Field { object, .. } | HirExprKind::Index { object, .. } => {
                self.expr_is_borrowed_place(object, ctx)
            }
            _ => false,
        }
    }
}

fn wrap_own_if(expr: HirExpr, is_own: bool, span: Span) -> HirExpr {
    if !is_own {
        return expr;
    }
    let ty = expr.ty.clone();
    HirExpr {
        kind: HirExprKind::Own(Box::new(expr)),
        ty,
        span,
    }
}

fn contains_fn_or_cap(ty: &Type) -> bool {
    match ty.peel_alias() {
        Type::Fn { .. } | Type::Cap(_) => true,
        Type::Array { elem, .. }
        | Type::View(elem)
        | Type::List(elem)
        | Type::Ref(elem)
        | Type::Weak(elem)
        | Type::Atomic(elem)
        | Type::Lock(elem)
        | Type::Option(elem) => contains_fn_or_cap(elem),
        Type::Result { ok, err } => contains_fn_or_cap(ok) || contains_fn_or_cap(err),
        _ => false,
    }
}

pub(super) fn is_named_place_for_own(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Local(_) | HirExprKind::SelfRef => true,
        HirExprKind::Field {
            object,
            field: HirField::StructField(_),
        } => is_named_place_for_own(object),
        _ => false,
    }
}

/// Whether `e` keeps its type wherever it is written. `[1, 2]` or `Some(1)` takes its type
/// from the conversion around it, so calling that conversion redundant would be wrong.
fn has_type_without_context(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Group(inner) => has_type_without_context(inner),
        ExprKind::Ident(id) => id.name != "None",
        ExprKind::SelfExpr
        | ExprKind::StringLit(_)
        | ExprKind::StringInterp(_)
        | ExprKind::MethodCall { .. }
        | ExprKind::Field { .. }
        | ExprKind::Index { .. }
        | ExprKind::ListLit(_)
        | ExprKind::StructLit { .. }
        | ExprKind::TypeConv(_) => true,
        _ => false,
    }
}

fn needs_parens_when_unwrapped(kind: &ExprKind) -> bool {
    matches!(
        kind,
        ExprKind::Binary { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Or { .. }
            | ExprKind::If(_)
            | ExprKind::Switch(_)
            | ExprKind::Closure(_)
            | ExprKind::Ref(_)
            | ExprKind::Weak(_)
            | ExprKind::Own(_)
    )
}
