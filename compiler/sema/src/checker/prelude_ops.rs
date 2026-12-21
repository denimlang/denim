//! Enum constructors, prelude `Some`/`Ok`/`Err`, `panic`, `?`, and `or` expressions.

use denim_syntax::Span;
use denim_syntax::ast::{Block, CallArg, Expr, Ident, OrFallback, ParamMode};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirOrFallback, HirStringPart, HirTryKind, is_copy_type};
use crate::types::{EnumId, Type};

use super::Checker;
use super::calls::is_named_place_for_own;
use super::context::FnContext;
use super::control_flow::block_always_leaves;
use super::expr::hir_error;
use super::lift::{expr_has_top_level_wrapper, peel_for_none, peel_for_ok, peel_for_some};

impl<'a> Checker<'a> {
    pub(super) fn check_enum_variant_ctor(
        &mut self,
        eid: EnumId,
        v_idx: usize,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let ename = self.enum_names[eid.0].clone();
        let vdef = self.enum_defs[eid.0].variants[v_idx].clone();
        if vdef.fields.is_empty() {
            if !args.is_empty() {
                self.mark_call_args_used(args, ctx);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{ename}.{}` takes no arguments, but got {}",
                            vdef.name,
                            args.len()
                        ),
                        span,
                    )
                    .with_fix(format!("write `{ename}.{}`", vdef.name)),
                );
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::EnumVariant {
                    enum_id: eid,
                    variant_idx: v_idx,
                    args: Vec::new(),
                },
                ty: Type::Enum(eid),
                span,
            };
        }

        if args.len() != vdef.fields.len() {
            self.mark_call_args_used(args, ctx);
            let expected_s = if vdef.fields.len() == 1 {
                "1 argument".to_string()
            } else {
                format!("{} arguments", vdef.fields.len())
            };
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{ename}.{}` takes {expected_s}, but got {}",
                        vdef.name,
                        args.len()
                    ),
                    span,
                )
                .with_fix(format!("pass {expected_s} to `{ename}.{}`", vdef.name)),
            );
            return hir_error(span);
        }

        let mut hir_args = Vec::with_capacity(args.len());
        for (arg, field) in args.iter().zip(vdef.fields.iter()) {
            if arg.mutable {
                self.errors.push(
                    SemaError::new(
                        format!("`{ename}.{}` does not take a `mut` argument", vdef.name),
                        arg.span,
                    )
                    .with_fix(format!("write `{}`", self.slice(arg.value.span))),
                );
            }
            let raw = self.check_expr(&arg.value, Some(&field.ty), ctx);
            let mut coerced = self.coerce_or_error(raw, &field.ty);
            if arg.mode == ParamMode::Own {
                self.maybe_hint_redundant_own(&coerced.ty, arg.value.span, arg.span);
                let ty = coerced.ty.clone();
                coerced = HirExpr {
                    kind: HirExprKind::Own(Box::new(coerced)),
                    ty,
                    span: arg.span,
                };
            } else {
                self.check_non_string_move_place(
                    &format!("`{ename}.{}`", vdef.name),
                    &coerced,
                    arg.span,
                    ctx,
                );
            }
            hir_args.push(coerced);
        }

        HirExpr {
            kind: HirExprKind::EnumVariant {
                enum_id: eid,
                variant_idx: v_idx,
                args: hir_args,
            },
            ty: Type::Enum(eid),
            span,
        }
    }

    pub(super) fn check_prelude_some(
        &mut self,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`Some` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix("write `Some(value)`"),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`Some` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `Some({})`", self.slice(arg.value.span))),
            );
        }
        let needs_own = ctx.needs_own_on_unwrap;
        let in_return = ctx.in_return_expr;
        ctx.needs_own_on_unwrap = false;
        ctx.in_return_expr = false;
        let exp_inner = expected.and_then(peel_for_some);
        let raw = self.check_expr(&arg.value, exp_inner, ctx);
        if raw.ty.is_error() {
            return hir_error(span);
        }
        let val = if let Some(target) = exp_inner {
            if let Some(coerced) = self.try_coerce_into_ptr(raw.clone(), target, arg.mutable, ctx) {
                coerced
            } else {
                self.coerce_or_error(raw, target)
            }
        } else {
            if raw.ty == Type::Void {
                self.errors.push(
                    SemaError::new(
                        "cannot put a function that returns nothing inside `Some(...)`",
                        arg.span,
                    )
                    .with_fix("pass a value to `Some(...)`"),
                );
                return hir_error(span);
            }
            raw
        };
        if let (Some(exp), Some(target)) = (expected, exp_inner)
            && !(peel_for_none(target).is_some() && expr_has_top_level_wrapper(&arg.value, "None"))
        {
            self.maybe_hint_redundant_wrapper("Some", exp, &arg.value, &val, span, needs_own);
        }
        let inner_ty = val.ty.clone();
        let val = if arg.mode == ParamMode::Own {
            self.maybe_hint_redundant_own(&inner_ty, arg.value.span, arg.span);
            HirExpr {
                kind: HirExprKind::Own(Box::new(val)),
                ty: inner_ty.clone(),
                span: arg.span,
            }
        } else {
            let dying_return_place = in_return
                && is_named_place_for_own(&val)
                && !self.expr_is_borrowed_place(&val, ctx);
            if !dying_return_place {
                self.check_non_string_move_place("`Some`", &val, arg.span, ctx);
            }
            val
        };
        HirExpr {
            kind: HirExprKind::OptionSome(Box::new(val)),
            ty: Type::Option(Box::new(inner_ty)),
            span,
        }
    }

    pub(super) fn check_prelude_ok(
        &mut self,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let Some((ok, err)) = expected.and_then(peel_for_ok) else {
            self.mark_call_args_used(args, ctx);
            if !expected.is_some_and(Type::is_error) {
                self.errors.push(
                    SemaError::new("cannot tell the error type for `Ok` here", span).with_fix(
                        "use `Ok(...)` where a `Result[T, E]` is expected, such as a function returning `-> Result[T, E]`",
                    ),
                );
            }
            return hir_error(span);
        };

        if *ok.peel_alias() == Type::Void {
            if !args.is_empty() {
                self.mark_call_args_used(args, ctx);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`Ok()` takes no arguments for `Result[void, {}]`, but got {}",
                            self.type_name(err),
                            args.len()
                        ),
                        span,
                    )
                    .with_fix("write `Ok()`"),
                );
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::ResultOk(None),
                ty: Type::Result {
                    ok: Box::new(ok.clone()),
                    err: Box::new(err.clone()),
                },
                span,
            };
        }

        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`Ok` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `Ok(<{}>)`", self.type_name(ok))),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`Ok` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `Ok({})`", self.slice(arg.value.span))),
            );
        }
        let needs_own = ctx.needs_own_on_unwrap;
        let in_return = ctx.in_return_expr;
        ctx.needs_own_on_unwrap = false;
        ctx.in_return_expr = false;
        let raw = self.check_expr(&arg.value, Some(ok), ctx);
        let val = self.coerce_or_error(raw, ok);
        if let Some(exp) = expected
            && !(matches!(exp.peel_alias(), Type::Option(_))
                && expr_has_top_level_wrapper(&arg.value, "None"))
        {
            self.maybe_hint_redundant_wrapper("Ok", exp, &arg.value, &val, span, needs_own);
        }
        let val = if arg.mode == ParamMode::Own {
            self.maybe_hint_redundant_own(&val.ty, arg.value.span, arg.span);
            let ty = val.ty.clone();
            HirExpr {
                kind: HirExprKind::Own(Box::new(val)),
                ty,
                span: arg.span,
            }
        } else {
            let dying_return_place = in_return
                && is_named_place_for_own(&val)
                && !self.expr_is_borrowed_place(&val, ctx);
            if !dying_return_place {
                self.check_non_string_move_place("`Ok`", &val, arg.span, ctx);
            }
            val
        };
        HirExpr {
            kind: HirExprKind::ResultOk(Some(Box::new(val))),
            ty: Type::Result {
                ok: Box::new(ok.clone()),
                err: Box::new(err.clone()),
            },
            span,
        }
    }

    fn maybe_hint_redundant_wrapper(
        &mut self,
        wrapper_name: &str,
        expected: &Type,
        arg_expr: &Expr,
        val: &HirExpr,
        span: Span,
        needs_own: bool,
    ) {
        if val.ty.is_error() || val.ty.is_never() || expr_has_top_level_wrapper(arg_expr, "Err") {
            return;
        }
        let prefix_own = needs_own
            && !is_copy_type(
                &val.ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            )
            && is_named_place_for_own(val);
        let exp_name = self.type_name(expected);
        self.emit_redundant_wrapper_hint(
            wrapper_name,
            format!("`{wrapper_name}` is not needed here; `{exp_name}` is already expected"),
            arg_expr,
            span,
            prefix_own,
        );
    }

    pub(super) fn check_prelude_err(
        &mut self,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let Some(Type::Result { ok, err }) = expected.map(Type::peel_alias) else {
            self.mark_call_args_used(args, ctx);
            if expected.and_then(peel_for_ok).is_some() {
                self.errors.push(
                    SemaError::new("`Err` does not lift into `Option`", span)
                        .with_fix("write `Some(Err(...))`"),
                );
            } else if expected.is_some_and(Type::is_error) {
                // The expected type already failed to resolve and was reported.
            } else {
                self.errors.push(
                    SemaError::new("cannot tell the success type for `Err` here", span).with_fix(
                        "use `Err(...)` where a `Result[T, E]` is expected, such as a function returning `-> Result[T, E]`",
                    ),
                );
            }
            return hir_error(span);
        };

        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`Err` takes 1 argument, but got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `Err(<{}>)`", self.type_name(err))),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`Err` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `Err({})`", self.slice(arg.value.span))),
            );
        }
        if let Type::Enum(errset_eid) = **err
            && self.is_error_set_enum(errset_eid)
        {
            let mut inner_arg = &arg.value;
            while let denim_syntax::ast::ExprKind::Group(inner) = &inner_arg.kind {
                inner_arg = inner;
            }
            if let denim_syntax::ast::ExprKind::ContextVariant {
                variant,
                args: v_args,
            } = &inner_arg.kind
            {
                if let Some(call_args) = v_args {
                    self.mark_call_args_used(call_args, ctx);
                }
                let candidates = self.find_enums_with_variant(&variant.name);
                let mut err = SemaError::new(
                    format!(
                        "cannot tell which error enum `.{}` belongs to in a `Result[..., _]` function",
                        variant.name
                    ),
                    inner_arg.span,
                );
                if candidates.len() == 1 {
                    let ename = &candidates[0];
                    let src = self.slice(inner_arg.span);
                    if !src.contains(['\n', '\r']) {
                        err = err.with_code_fix(inner_arg.span, format!("{ename}{src}"));
                    } else {
                        err = err.with_fix(format!("write `Err({ename}.{}`)", variant.name));
                    }
                } else {
                    err = err.with_fix(format!(
                        "name the error enum, e.g. `Err(MyError.{})`",
                        variant.name
                    ));
                }
                self.errors.push(err);
                return hir_error(span);
            }
            let raw = self.check_expr(&arg.value, None, ctx);
            if raw.ty.is_error() {
                return hir_error(span);
            }
            let member_ty = raw.ty.clone();
            let raw = if arg.mode == ParamMode::Own {
                self.maybe_hint_redundant_own(&member_ty, arg.value.span, arg.span);
                HirExpr {
                    kind: HirExprKind::Own(Box::new(raw)),
                    ty: member_ty.clone(),
                    span: arg.span,
                }
            } else {
                self.check_non_string_move_place("`Err`", &raw, arg.span, ctx);
                raw
            };
            let v_idx = self.add_error_set_member(errset_eid, member_ty, arg.span);
            let wrapped = HirExpr {
                kind: HirExprKind::EnumVariant {
                    enum_id: errset_eid,
                    variant_idx: v_idx,
                    args: vec![raw],
                },
                ty: Type::Enum(errset_eid),
                span: arg.span,
            };
            return HirExpr {
                kind: HirExprKind::ResultErr(Box::new(wrapped)),
                ty: Type::Result {
                    ok: ok.clone(),
                    err: err.clone(),
                },
                span,
            };
        }
        let in_return = ctx.in_return_expr;
        ctx.in_return_expr = false;
        let raw = self.check_expr(&arg.value, Some(err), ctx);
        let mut val = self.coerce_or_error(raw, err);
        if arg.mode == ParamMode::Own {
            self.maybe_hint_redundant_own(&val.ty, arg.value.span, arg.span);
            let ty = val.ty.clone();
            val = HirExpr {
                kind: HirExprKind::Own(Box::new(val)),
                ty,
                span: arg.span,
            };
        } else if !(in_return
            && super::calls::is_named_place_for_own(&val)
            && !self.expr_is_borrowed_place(&val, ctx))
        {
            self.check_non_string_move_place("`Err`", &val, arg.span, ctx);
        }
        HirExpr {
            kind: HirExprKind::ResultErr(Box::new(val)),
            ty: Type::Result {
                ok: ok.clone(),
                err: err.clone(),
            },
            span,
        }
    }

    pub(super) fn check_print_call(
        &mut self,
        args: &[CallArg],
        span: Span,
        to_stderr: bool,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let name = if to_stderr { "eprint" } else { "print" };
        if args.len() != 1 {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    format!("`{name}` takes 1 value, but got {}", args.len()),
                    span,
                )
                .with_fix(format!("write `{name}(\"message\")`")),
            );
            return HirExpr {
                kind: HirExprKind::Print {
                    parts: Vec::new(),
                    to_stderr,
                },
                ty: Type::Void,
                span,
            };
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new(
                    format!("`{name}` does not change its argument, so remove `mut` here"),
                    arg.span,
                )
                .with_fix(format!("write `{name}({})`", self.slice(arg.value.span))),
            );
        }
        let checked = self.check_expr(&arg.value, None, ctx);
        let parts = match checked.kind {
            HirExprKind::StringLit(s) => vec![HirStringPart::Literal(s)],
            HirExprKind::StringInterp(ps) => ps,
            HirExprKind::Error => Vec::new(),
            _ => {
                if let Some(format_fn) = self.check_plain_fmt_expr(&checked, Some(name)) {
                    vec![HirStringPart::Expr {
                        expr: checked,
                        spec: None,
                        format_fn,
                    }]
                } else {
                    Vec::new()
                }
            }
        };
        HirExpr {
            kind: HirExprKind::Print { parts, to_stderr },
            ty: Type::Void,
            span,
        }
    }

    pub(super) fn check_panic_call(
        &mut self,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`panic` takes 1 message string, but got {}", args.len()),
                    span,
                )
                .with_fix("write `panic(\"message\")`"),
            );
            return HirExpr {
                kind: HirExprKind::Panic { parts: Vec::new() },
                ty: Type::Never,
                span,
            };
        }
        let arg = &args[0];
        if arg.mutable {
            self.errors.push(
                SemaError::new("`panic` does not take a `mut` argument", arg.span)
                    .with_fix(format!("write `panic({})`", self.slice(arg.value.span))),
            );
        }
        let checked = self.check_expr(&arg.value, Some(&Type::String), ctx);
        let coerced = self.coerce_or_error(checked, &Type::String);
        let parts = match coerced.kind {
            HirExprKind::StringLit(s) => vec![HirStringPart::Literal(s)],
            HirExprKind::StringInterp(ps) => ps,
            HirExprKind::Error => Vec::new(),
            _ => vec![HirStringPart::Expr {
                expr: coerced,
                spec: None,
                format_fn: None,
            }],
        };
        HirExpr {
            kind: HirExprKind::Panic { parts },
            ty: Type::Never,
            span,
        }
    }

    pub(super) fn check_try_expr(
        &mut self,
        inner: &Expr,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hir_inner = self.check_expr(inner, None, ctx);
        if ctx.defer_depth > 0 {
            self.errors.push(
                SemaError::new("`?` is not allowed inside `defer`", span).with_fix(
                    "handle the error inside `defer` with `or` or `switch` instead of `?`",
                ),
            );
            return hir_error(span);
        }
        if hir_inner.ty.is_error() {
            return hir_error(span);
        }

        let fn_ret = ctx.return_type.clone();
        let inner_text = self.slice(inner.span);
        match hir_inner.ty.peel_alias() {
            Type::Option(ok_ty) => {
                if !matches!(fn_ret.peel_alias(), Type::Option(_) | Type::Error) {
                    let ret_name = self.type_name(&fn_ret);
                    let mut err = SemaError::new(
                        format!(
                            "`?` on `Option` requires this function to return `Option[...]`, but it returns `{ret_name}`"
                        ),
                        span,
                    );
                    if matches!(fn_ret.peel_alias(), Type::Result { .. }) {
                        let repl = format!("{inner_text} or {{ return Err(...) }}");
                        err = if inner_text.contains(['\n', '\r']) {
                            err.with_fix(format!("handle `None` with `{repl}`"))
                        } else {
                            err.with_code_fix(span, repl)
                        };
                    } else {
                        err = err.with_fix(format!(
                            "handle `None` with `{inner_text} or {{ return ... }}` or change the return type to `Option[...]`"
                        ));
                    }
                    self.errors.push(err);
                    return hir_error(span);
                }
                let ty = (**ok_ty).clone();
                HirExpr {
                    kind: HirExprKind::Try {
                        expr: Box::new(hir_inner),
                        kind: HirTryKind::Option,
                    },
                    ty,
                    span,
                }
            }
            Type::Result { ok, err } => {
                let ok_ty = (**ok).clone();
                let err_ty = (**err).clone();
                self.check_try_result(hir_inner, ok_ty, err_ty, &fn_ret, inner_text, span)
            }
            other => {
                let found = self.type_name(other);
                self.errors.push(
                    SemaError::new(
                        format!("`?` only works on `Option` or `Result`, got `{found}`"),
                        span,
                    )
                    .with_fix("remove `?`"),
                );
                hir_error(span)
            }
        }
    }

    fn check_try_result(
        &mut self,
        hir_inner: HirExpr,
        ok_ty: Type,
        err_ty: Type,
        fn_ret: &Type,
        inner_text: &str,
        span: Span,
    ) -> HirExpr {
        match fn_ret.peel_alias() {
            Type::Result { err: fn_err, .. } if **fn_err == err_ty => HirExpr {
                kind: HirExprKind::Try {
                    expr: Box::new(hir_inner),
                    kind: HirTryKind::Result { err_ty },
                },
                ty: ok_ty,
                span,
            },
            Type::Result { err: fn_err, .. } if matches!(**fn_err, Type::Enum(eid) if self.is_error_set_enum(eid)) =>
            {
                let Type::Enum(target_enum) = **fn_err else {
                    unreachable!()
                };
                if let Type::Enum(src_enum) = err_ty
                    && self.is_error_set_enum(src_enum)
                {
                    let members = self.error_set_member_types(src_enum);
                    let mut variant_map = Vec::with_capacity(members.len());
                    for m_ty in members {
                        let dst_idx = self.add_error_set_member(target_enum, m_ty, span);
                        variant_map.push(dst_idx);
                    }
                    return HirExpr {
                        kind: HirExprKind::Try {
                            expr: Box::new(hir_inner),
                            kind: HirTryKind::ResultWrapSet {
                                source_enum: src_enum,
                                target_enum,
                                variant_map,
                            },
                        },
                        ty: ok_ty,
                        span,
                    };
                }
                let variant_idx = self.add_error_set_member(target_enum, err_ty.clone(), span);
                HirExpr {
                    kind: HirExprKind::Try {
                        expr: Box::new(hir_inner),
                        kind: HirTryKind::ResultWrap {
                            err_ty,
                            target_enum,
                            variant_idx,
                        },
                    },
                    ty: ok_ty,
                    span,
                }
            }
            Type::Result { err: fn_err, .. } if matches!(**fn_err, Type::Enum(_)) => {
                let Type::Enum(target_enum) = **fn_err else {
                    unreachable!()
                };
                self.check_try_wrap_into_written_enum(
                    hir_inner,
                    ok_ty,
                    err_ty,
                    target_enum,
                    inner_text,
                    span,
                )
            }
            Type::Result { err: fn_err, .. } => {
                let from_name = self.type_name(&err_ty);
                let to_name = self.type_name(fn_err);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`?` cannot return error `{from_name}` from a function returning `{to_name}`"
                        ),
                        span,
                    )
                    .with_fix(format!("write `{inner_text} or e {{ return Err(...) }}`")),
                );
                hir_error(span)
            }
            Type::Error => hir_error(span),
            _ => {
                let err_name = self.type_name(&err_ty);
                let ret_name = self.type_name(fn_ret);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`?` on `Result` requires this function to return `Result[..., {err_name}]`, but it returns `{ret_name}`"
                        ),
                        span,
                    )
                    .with_fix(format!(
                        "write `{inner_text} or e {{ return Err(...) }}` or change the return type"
                    )),
                );
                hir_error(span)
            }
        }
    }

    pub(super) fn check_or_expr(
        &mut self,
        inner: &Expr,
        fallback: &OrFallback,
        span: Span,
        _expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hir_inner = self.check_expr(inner, None, ctx);
        if hir_inner.ty.is_error() {
            return hir_error(span);
        }

        if hir_inner.ty == Type::Bool {
            let lhs_text = self.slice(inner.span);
            let fix = match fallback {
                OrFallback::Default(rhs) => {
                    format!("write `{lhs_text} || {}`", self.slice(rhs.span))
                }
                OrFallback::Block { .. } => "for booleans write `||` or `if`".to_string(),
            };
            self.errors.push(
                SemaError::new(
                    "`or` handles an `Option` or `Result`; for booleans write `||`",
                    span,
                )
                .with_fix(fix),
            );
            return hir_error(span);
        }

        let (ok_ty, opt_err_ty) = match hir_inner.ty.peel_alias() {
            Type::Option(t) => ((**t).clone(), None),
            Type::Result { ok, err } => ((**ok).clone(), Some((**err).clone())),
            _ => {
                let found = self.type_name(&hir_inner.ty);
                self.errors.push(
                    SemaError::new(
                        format!("`or` only works on `Option` or `Result`, got `{found}`"),
                        inner.span,
                    )
                    .with_fix("use `or` only on an `Option` or `Result`"),
                );
                return hir_error(span);
            }
        };

        match fallback {
            OrFallback::Default(def_expr) => {
                if ok_ty == Type::Void {
                    self.errors.push(
                        SemaError::new(
                            "`Result[void, E]` has no success value for a default",
                            def_expr.span,
                        )
                        .with_fix("use `or { return ... }` or `or e { return ... }`"),
                    );
                    return hir_error(span);
                }
                let raw = self.check_expr(def_expr, Some(&ok_ty), ctx);
                let coerced = self.coerce_or_error(raw, &ok_ty);
                HirExpr {
                    kind: HirExprKind::Or {
                        expr: Box::new(hir_inner),
                        fallback: Box::new(HirOrFallback::Default(coerced)),
                    },
                    ty: ok_ty,
                    span,
                }
            }
            OrFallback::Block { binding, body } => self.check_or_block_fallback(
                hir_inner,
                ok_ty,
                opt_err_ty,
                binding.as_ref(),
                body,
                span,
                ctx,
            ),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_or_block_fallback(
        &mut self,
        hir_inner: HirExpr,
        ok_ty: Type,
        opt_err_ty: Option<Type>,
        binding: Option<&Ident>,
        body: &Block,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let mut err_local = None;
        ctx.push_scope();
        if let Some(bind_ident) = binding {
            if let Some(err_ty) = opt_err_ty {
                if bind_ident.name != "_" {
                    let bad_name = self.check_local_decl_name(bind_ident, "a local", false, ctx);
                    let origin = if Self::is_place_expr_kind(&hir_inner) {
                        super::context::LocalOrigin::Other
                    } else {
                        super::context::LocalOrigin::LocalDecl
                    };
                    let lid = ctx.declare_with_origin(
                        bind_ident.name.clone(),
                        false,
                        err_ty,
                        bind_ident.span,
                        origin,
                    );
                    if bad_name {
                        ctx.mark_used(lid);
                    }
                    err_local = Some(lid);
                }
            } else {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`Option` has no error value to bind to `{}`",
                            bind_ident.name
                        ),
                        bind_ident.span,
                    )
                    .with_fix("write `or { ... }` without an error name"),
                );
                if bind_ident.name != "_" {
                    let lid =
                        ctx.declare(bind_ident.name.clone(), false, Type::Error, bind_ident.span);
                    ctx.mark_used(lid);
                }
            }
        }
        let body_errs_before = self.errors.len();
        let hir_body = self.check_block(body, ctx, false);
        ctx.pop_scope();

        if self.errors.len() == body_errs_before && !block_always_leaves(&hir_body) {
            self.errors.push(
                SemaError::new(
                    "`or` block must leave with `return`, `break`, `continue`, or `panic`",
                    body.span,
                )
                .with_fix("end the block with `return`, `break`, `continue`, or `panic(...)`"),
            );
            self.note_trailing_call(body.span, &hir_body);
        }

        HirExpr {
            kind: HirExprKind::Or {
                expr: Box::new(hir_inner),
                fallback: Box::new(HirOrFallback::Block {
                    err_local,
                    body: hir_body,
                }),
            },
            ty: ok_ty,
            span,
        }
    }
}
