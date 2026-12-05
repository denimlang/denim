//! Function call checking, integer conversions, call-site argument modes, and static built-in constructors.

use proto_syntax::Span;
use proto_syntax::ast::{CallArg, Expr, ExprKind, ParamMode};

use crate::diagnostic::SemaError;
use crate::hir::{HirCallArg, HirExpr, HirExprKind, is_copy_type, is_view_type};
use crate::types::{IntKind, StdIntrinsic, Type};

use super::Checker;
use super::context::{FnContext, ParamSig};
use super::expr::{hir_error, is_untyped_int_expr};
use super::types::contains_capability;

impl<'a> Checker<'a> {
    pub(super) fn check_call_expr(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let ExprKind::Ident(ident) = &callee.kind {
            // Explicit checked/wrapping integer conversion: `u16(x)`, `w32(x)`, `int(x)`, ...
            if let Some(target_k) = IntKind::from_name(&ident.name) {
                return self.check_int_conversion(target_k, args, span, ctx);
            }

            // Prelude constructors and built-in `panic` / `print`
            match ident.name.as_str() {
                "Some" => return self.check_prelude_some(args, span, expected, ctx),
                "Ok" => return self.check_prelude_ok(args, span, expected, ctx),
                "Err" => return self.check_prelude_err(args, span, expected, ctx),
                "panic" => return self.check_panic_call(args, span, ctx),
                "print" => return self.check_print_call(args, span, ctx),
                _ => {}
            }

            // Compiler-internal runtime intrinsics (callable only inside `std/` packages).
            if self.checking_std_pkg.is_some()
                && let Some(kind) = StdIntrinsic::from_name(&ident.name)
            {
                return self.check_std_intrinsic_call(kind, args, span, ctx);
            }

            // Direct call to a free function (if not shadowed by a local closure variable).
            if ctx.lookup(&ident.name).is_none()
                && !ctx.outer_locals.contains_key(&ident.name)
                && let Some(&fid) = self.fn_map.get(&ident.name)
            {
                let sig = self.fn_sigs[fid.0].clone();
                let hir_args = self.check_call_args(&sig.name, &sig.params, args, span, ctx);
                return HirExpr {
                    kind: HirExprKind::Call {
                        callee: fid,
                        args: hir_args,
                    },
                    ty: sig.return_type,
                    span,
                };
            }
            if ctx.lookup(&ident.name).is_none() && !ctx.outer_locals.contains_key(&ident.name) {
                self.errors.push(
                    SemaError::new(format!("unknown function `{}`", ident.name), ident.span)
                        .with_fix(format!(
                            "define `fn {}(...) {{ ... }}` or check the spelling",
                            ident.name
                        )),
                );
                return hir_error(span);
            }
        }

        // Indirect call through a `fn(...) -> R` value / closure.
        let h_callee = self.check_expr(callee, None, ctx);
        if h_callee.ty.is_error() {
            return hir_error(span);
        }
        if let Type::Fn {
            is_mut,
            params,
            ret,
        } = h_callee.ty.clone()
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
            let found = self.type_name(&h_callee.ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot call value of type `{found}`"),
                    callee.span,
                )
                .with_fix("only functions, closures, and integer conversions can be called"),
            );
            hir_error(span)
        }
    }

    fn check_int_conversion(
        &mut self,
        target: IntKind,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if args.len() != 1 {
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
        let Some(from) = hir_arg.ty.as_int() else {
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
            return hir_arg;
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
                err = err
                    .with_note("`int` is only guaranteed to be 32 bits")
                    .with_fix("use `i64`");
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
            },
            ty: Type::Int(target),
            span,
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
                    format!(
                        "`{callee_name}` takes {expected_s}, but got {}",
                        args.len()
                    ),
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

            self.check_call_arg_mode(callee_name, param, arg, &arg_text);

            let checked = if param.mode == ParamMode::Mut {
                let raw = self.check_expr(&arg.value, None, ctx);
                if !raw.ty.is_error()
                    && arg.mutable
                    && let Err(err) = self.check_place_mutability(&raw, ctx)
                {
                    self.errors.push(*err);
                }
                if arg.mutable {
                    self.mark_capture_mutated(&raw, ctx);
                }
                self.coerce_mut_arg_or_error(raw, &param.ty)
            } else {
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

    /// `TYP-09` / `STM-14`: `mut x: Option[[]T]` — `None` cannot change, so no `mut` at call site;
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
            && matches!(&param.ty, Type::Option(inner) if matches!(inner.as_ref(), Type::View(_)));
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
                    err.with_code_fix(arg.span, format!("mut {arg_text}"))
                };
                self.errors.push(err);
            }
            let Type::Option(inner_view_ty) = &param.ty else {
                unreachable!()
            };
            let inner_raw = self.check_expr(&some_args[0].value, None, ctx);
            if !inner_raw.ty.is_error()
                && let Err(err) = self.check_place_mutability(&inner_raw, ctx)
            {
                self.errors.push(*err);
            }
            let coerced_inner = self.coerce_mut_arg_or_error(inner_raw, inner_view_ty);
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
                        err.with_code_fix(arg.span, format!("mut {arg_text}"))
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
                        err.with_code_fix(arg.span, arg_text)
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
                        err.with_code_fix(arg.span, arg_text)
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
        // `EXP-14` / `TYP-18`: named non-copy variables passed to `own` params require call-site `own`.
        if param.mode == ParamMode::Own
            && !raw.ty.is_error()
            && !is_copy_type(&raw.ty, &self.struct_defs, &self.enum_defs)
            && matches!(raw.kind, HirExprKind::Local(_) | HirExprKind::SelfRef)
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
        if is_view_type(&val.ty, &self.struct_defs, &self.enum_defs) {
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
        if contains_capability(&val.ty, &self.struct_defs, &self.enum_defs) {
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
