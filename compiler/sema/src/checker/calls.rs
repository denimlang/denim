//! Function call checking, integer conversions, call-site argument modes, and static built-in constructors.

use proto_syntax::Span;
use proto_syntax::ast::{
    BinaryOp, CallArg, Expr, ExprKind, GenericCallExpr, ParamMode, TypeExpr, TypeKind, UnaryOp,
};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirCallArg, HirExpr, HirExprKind, HirField, HirRule, HirRuleKind, is_copy_type, is_view_type,
};
use crate::types::{IntKind, StdIntrinsic, Type};

use super::Checker;
use super::context::{FnContext, ParamSig};
use super::expr::{hir_error, is_untyped_int_expr};
use super::types::contains_capability;

const HIDDEN_BUILTIN_CALLABLES: &[&str] = &[
    "Err", "Ok", "Some", "list", "try_list", "print", "eprint", "panic",
];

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
                && matches!(
                    id.name.as_str(),
                    "list" | "try_list" | "print" | "eprint" | "panic"
                )
                && let Some(decl_span) = Self::local_decl_span(&id.name, ctx)
            {
                SemaError::new(format!("cannot call value of type `{found}`"), callee.span)
                    .with_secondary(
                        decl_span,
                        format!(
                            "`{}` here is the local from line {{line}}, which hides the built-in",
                            id.name
                        ),
                    )
                    .with_hint("rename the local")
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
        ident: &proto_syntax::ast::Ident,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        // Explicit checked/wrapping integer conversion: `u16(x)`, `w32(x)`, `int(x)`, ...
        if let Some(target_k) = IntKind::from_name(&ident.name) {
            return Some(self.check_int_conversion(target_k, args, span, ctx, true));
        }

        let is_local =
            ctx.lookup(&ident.name).is_some() || ctx.outer_locals.contains_key(&ident.name);

        // Explicit conversion into a `type` / distinct / subset type (`Digit(x)`, `UserId(x)`).
        if !is_local && let Some(td) = self.type_map.get(&ident.name).cloned() {
            self.record_def(ident.span, td.span);
            let err_before = self.errors.len();
            let res = self.check_type_def_conversion(&ident.name, &td, args, span, ctx);
            self.annotate_conversion_errors_if_hidden_builtin(err_before, &ident.name);
            return Some(res);
        }

        // Explicit conversion back from a `distinct` type to a non-int base (`string(x)`, `bool(x)`, `Point(x)`).
        if !is_local
            && !self.fn_map.contains_key(&ident.name)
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

        // Built-in `list(...)` / `try_list(...)` (shadowable by a local variable).
        if !is_local && matches!(ident.name.as_str(), "list" | "try_list") {
            return Some(self.check_list_builtin_call(
                &ident.name,
                None,
                args,
                span,
                expected,
                ctx,
            ));
        }

        // Prelude constructors and built-in `panic` / `print` (shadowable by locals).
        match ident.name.as_str() {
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
        {
            return Some(self.check_std_intrinsic_call(kind, args, span, ctx));
        }

        if is_local {
            return None;
        }

        // Direct call to a free function (if not shadowed by a local closure variable).
        if let Some(&fid) = self.fn_map.get(&ident.name) {
            let sig = self.fn_sigs[fid.0].clone();
            self.record_def(ident.span, sig.span);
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

    fn check_int_conversion(
        &mut self,
        target: IntKind,
        args: &[CallArg],
        span: Span,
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

        if is_untyped_int_expr(&arg.value) {
            return self.check_expr(&arg.value, Some(&Type::Int(target)), ctx);
        }

        let hir_arg = self.check_expr(&arg.value, None, ctx);
        if hir_arg.ty.is_error() {
            return hir_error(span);
        }
        let Some(from) = self.underlying_int_kind(&hir_arg.ty) else {
            let found = self.type_name(&hir_arg.ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot convert `{found}` to `{}`", target.name()),
                    arg.span,
                )
                .with_fix("only integer types can be converted this way"),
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
                    self.emit_same_type_conversion_hint(target.name(), &arg.value, span);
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
            && !target.fits_i128(v)
        {
            let mut err = SemaError::new(
                format!(
                    "`{v}` does not fit in `{}` ({})",
                    target.name(),
                    target.range_desc()
                ),
                span,
            );
            if target == IntKind::Int {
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
            let mut conv = self.check_int_conversion(target, args, span, ctx, false);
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
        let is_local =
            ctx.lookup(&gc.callee.name).is_some() || ctx.outer_locals.contains_key(&gc.callee.name);
        if is_local {
            // A local hides the built-in `list`/`try_list`; re-parse `list[i](x)` as index + call
            // only when `i` resolves to a value (not a type name like `u8`).
            if gc.type_args.len() == 1
                && let TypeKind::Named(idx_ident) = &gc.type_args[0].kind
                && (ctx.lookup(&idx_ident.name).is_some()
                    || ctx.outer_locals.contains_key(&idx_ident.name)
                    || self.const_map.contains_key(&idx_ident.name)
                    || self.global_map.contains_key(&idx_ident.name))
            {
                let idx_expr = Expr {
                    kind: ExprKind::Index {
                        object: Box::new(Expr {
                            kind: ExprKind::Ident(gc.callee.clone()),
                            span: gc.callee.span,
                        }),
                        index: Box::new(Expr {
                            kind: ExprKind::Ident(idx_ident.clone()),
                            span: idx_ident.span,
                        }),
                    },
                    span: Span::new(gc.callee.span.start, gc.type_args[0].span.end),
                };
                return self.check_call_expr(&idx_expr, &gc.args, span, expected, ctx);
            }
            self.mark_call_args_used(&gc.args, ctx);
            let mut err = SemaError::new(
                format!("cannot pass type arguments to local `{}`", gc.callee.name),
                gc.callee.span,
            );
            if let Some(decl_span) = Self::local_decl_span(&gc.callee.name, ctx) {
                err = err
                    .with_secondary(
                        decl_span,
                        format!(
                            "`{}` here is the local from line {{line}}, which hides the built-in",
                            gc.callee.name
                        ),
                    )
                    .with_hint("rename the local");
            }
            self.errors.push(err);
            return hir_error(span);
        }
        if let Some((kind, decl_span)) = self.hidden_builtin_type_decl(&gc.callee.name) {
            self.mark_call_args_used(&gc.args, ctx);
            self.errors.push(Self::annotate_hidden_builtin_type(
                SemaError::new(
                    format!("cannot pass type arguments to {kind} `{}`", gc.callee.name),
                    gc.callee.span,
                ),
                &gc.callee.name,
                &format!("{}(...)", gc.callee.name),
                Some((kind, decl_span)),
            ));
            return hir_error(span);
        }
        if gc.type_args.len() != 1 {
            self.mark_call_args_used(&gc.args, ctx);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` takes 1 type argument, got {}",
                        gc.callee.name,
                        gc.type_args.len()
                    ),
                    span,
                )
                .with_fix(format!("write `{}[T](...)`", gc.callee.name)),
            );
            return hir_error(span);
        }
        let explicit_ty = self.resolve_type(&gc.type_args[0]);
        self.check_list_builtin_call(
            &gc.callee.name,
            Some(explicit_ty),
            &gc.args,
            span,
            expected,
            ctx,
        )
    }

    fn check_list_builtin_call(
        &mut self,
        name: &str,
        explicit_elem: Option<Type>,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let fallible = name == "try_list";
        let expected_elem = if let Some(t) = explicit_elem {
            if t.is_error() {
                self.mark_call_args_used(args, ctx);
                return hir_error(span);
            }
            Some(t)
        } else if !fallible {
            match expected.map(Type::peel_alias) {
                Some(Type::List(el)) => Some(el.as_ref().clone()),
                _ => None,
            }
        } else {
            match expected.map(Type::peel_alias) {
                Some(Type::Result { ok, .. }) => match ok.peel_alias() {
                    Type::List(el) => Some(el.as_ref().clone()),
                    _ => None,
                },
                _ => None,
            }
        };

        if args.is_empty() {
            let err = SemaError::new(format!("`{name}()` takes at least one element"), span);
            let err = if let Some(el_ty) = expected_elem.as_ref() {
                err.with_code_fix(span, format!("[..]{}{{}}", self.type_name(el_ty)))
            } else {
                err.with_hint("write the element type: `[..]int{}`")
            };
            self.errors.push(err);
            return hir_error(span);
        }

        let Some((hir_elems, final_elem)) =
            self.check_list_builtin_args(name, args, expected_elem, ctx)
        else {
            return hir_error(span);
        };
        if !self.validate_list_elem_type(&final_elem, span) {
            return hir_error(span);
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
            kind: HirExprKind::ListLit {
                elems: hir_elems,
                fallible,
            },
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
        for arg in args {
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
            let checked = self.check_expr(&arg.value, elem_ty.as_ref(), ctx);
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
            let is_copy = is_copy_type(
                &elem_expr.ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            );
            if !is_copy && arg.mode != ParamMode::Own && is_named_place_for_own(&elem_expr) {
                let mut err = SemaError::new(
                    format!("`{name}` moves `{arg_text}`, so mark it `own` here"),
                    arg.span,
                );
                err = if arg_text.contains('\n') {
                    err.with_hint(format!("write `own {arg_text}`"))
                } else {
                    err.with_code_fix(arg.span, format!("own {arg_text}"))
                };
                self.errors.push(err);
            }
            hir_elems.push(elem_expr);
        }
        if had_error {
            return None;
        }
        Some((hir_elems, elem_ty.unwrap_or(Type::Error)))
    }

    fn validate_list_elem_type(&mut self, elem: &Type, span: Span) -> bool {
        if elem.is_error() {
            return false;
        }
        if elem.peel_alias() == &Type::Void {
            self.errors
                .push(SemaError::new("list cannot store `void` elements", span));
            return false;
        }
        if contains_capability(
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
            self.errors.push(
                SemaError::new(
                    format!("`{target_name}` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `{target_name}(value)`")),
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
        let hir_arg = self.check_expr(&arg.value, Some(&target_repr), ctx);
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
            let found = self.type_name(&hir_arg.ty);
            let hint = if let Type::View(to_el) = &target_repr
                && matches!(
                    &arg_repr,
                    Type::List(from_el) | Type::Array { elem: from_el, .. } if from_el == to_el
                ) {
                let arg_text = self.slice(arg.value.span);
                format!("take a read-only view with `{arg_text}[..]`")
            } else {
                format!(
                    "`{target_name}` expects a value with underlying type `{}`",
                    self.type_name(&target_repr)
                )
            };
            self.errors.push(
                SemaError::new(
                    format!("cannot convert `{found}` to `{target_name}`"),
                    arg.span,
                )
                .with_fix(hint),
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
            {
                self.emit_same_type_conversion_hint(target_name, &arg.value, span);
            }
            return HirExpr {
                kind: HirExprKind::DistinctCast(Box::new(hir_arg)),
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
            let arg_text = self.slice(arg.value.span);
            self.errors.push(
                SemaError::new(
                    format!("`{target_name}` moves `{arg_text}`, so write `own`"),
                    arg.span,
                )
                .with_code_fix(arg.span, format!("own {arg_text}")),
            );
        }
        HirExpr {
            kind: HirExprKind::DistinctCast(Box::new(hir_arg)),
            ty: target_ty,
            span,
        }
    }

    fn emit_same_type_conversion_hint(&mut self, target_name: &str, arg_expr: &Expr, span: Span) {
        let raw = self.slice(arg_expr.span).trim();
        let single_line = !raw.is_empty() && !raw.contains(['\n', '\r']);
        let msg = if single_line {
            format!("`{raw}` already has type `{target_name}`")
        } else {
            format!("this value already has type `{target_name}`")
        };
        let mut diag = SemaError::hint(msg, span);
        if single_line && !self.slice(span).contains(['\n', '\r']) {
            let repl = if needs_parens_when_unwrapped(&arg_expr.kind) {
                format!("({raw})")
            } else {
                raw.to_string()
            };
            diag = diag.with_safe_fix(
                span,
                repl,
                format!("removed redundant `{target_name}(...)`"),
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
        if !target.is_wrapping() && !target.fits_i128(raw_v) {
            self.errors.push(SemaError::new(
                format!(
                    "`{raw_v}` does not fit in `{}` ({})",
                    target.name(),
                    target.range_desc()
                ),
                span,
            ));
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::IntLit(checked_v),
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
                let raw = self.check_expr(&arg.value, None, ctx);
                let is_string_to_mut_u8_view = raw.ty == Type::String
                    && matches!(param.ty.peel_alias(), Type::View(el) if **el == Type::Int(IntKind::U8));
                if !is_string_to_mut_u8_view {
                    self.check_call_arg_mode(callee_name, param, arg, &arg_text);
                    if !raw.ty.is_error() && arg.mutable {
                        if let Err(err) = self.check_place_mutability(&raw, ctx) {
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
                self.coerce_mut_arg_or_error(raw, &param.ty, Some(callee_name))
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
            if !is_string_to_mut_u8_view
                && !inner_raw.ty.is_error()
                && let Err(err) = self.check_place_mutability(&inner_raw, ctx)
            {
                self.errors.push(*err);
            }
            let coerced_inner = self.coerce_mut_arg_or_error(inner_raw, inner_view_ty, None);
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
                if arg.mutable {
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
        let raw = self.check_expr(&arg.value, Some(&param.ty), ctx);
        // Named non-copy variables passed to `own` params require call-site `own`.
        if param.mode == ParamMode::Own
            && !raw.ty.is_error()
            && !is_copy_type(
                &raw.ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            )
            && is_named_place_for_own(&raw)
            && arg.mode != ParamMode::Own
        {
            let mut err = SemaError::new(
                format!(
                    "`{callee_name}` takes ownership of `{}`, so mark it `own` here",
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
            self.coerce_or_error(raw, &param.ty)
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
                .with_fix("use `Lock.new(...)` for non-scalar shared state"),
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

fn is_named_place_for_own(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Local(_) | HirExprKind::SelfRef => true,
        HirExprKind::Field {
            object,
            field: HirField::StructField(_),
        } => is_named_place_for_own(object),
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
    )
}
