//! Built-in container and concurrency method checking: `[..]T`, `ref`, `weak`, `Atomic`, `Lock`.

use proto_syntax::Span;
use proto_syntax::ast::{CallArg, Ident, ParamMode};

use crate::diagnostic::SemaError;
use crate::hir::{HirCallArg, HirExpr, HirExprKind, HirMethod, is_copy_type};
use crate::types::{CapKind, IntKind, Type, TypeOwner};

use super::Checker;
use super::context::{FnContext, ParamSig};
use super::expr::hir_error;

impl<'a> Checker<'a> {
    pub(super) fn check_list_method_call(
        &mut self,
        hir_recv: HirExpr,
        elem_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match method.name.as_str() {
            "clone" => self.check_list_clone_method(hir_recv, elem_ty, false, args, span, ctx),
            "try_clone" => self.check_list_clone_method(hir_recv, elem_ty, true, args, span, ctx),
            "clone_in" | "try_clone_in" => {
                self.check_generic_clone_method(hir_recv, method, args, span, ctx)
            }
            "push" | "try_push" | "pop" | "clear" | "truncate" | "reserve" | "try_reserve" => {
                self.check_list_mut_method(hir_recv, elem_ty, method, args, span, ctx)
            }
            _ => {
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    pub(super) fn check_string_method_call(
        &mut self,
        hir_recv: HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if matches!(
            method.name.as_str(),
            "clone" | "try_clone" | "clone_in" | "try_clone_in"
        ) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        self.report_missing_method(&hir_recv, hir_recv.span, method, args);
        hir_error(span)
    }

    pub(super) fn check_generic_clone_method(
        &mut self,
        hir_recv: HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let recv_ty = hir_recv.ty.clone();
        if self.type_contains_unboxed_fn(&recv_ty) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot clone `{}` because `fn(...)` values cannot be cloned",
                        self.type_name(&recv_ty)
                    ),
                    span,
                )
                .with_fix("wrap the closure in `ref` or avoid cloning it"),
            );
        }
        let needs_alloc_arg = matches!(method.name.as_str(), "clone_in" | "try_clone_in");
        let fallible = matches!(method.name.as_str(), "try_clone" | "try_clone_in");
        let hir_args = if needs_alloc_arg {
            if args.len() != 1 {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{}` expects 1 allocator argument, got {}",
                            method.name,
                            args.len()
                        ),
                        span,
                    )
                    .with_fix(format!(
                        "pass an allocator such as `x.{}(mem.heap)`",
                        method.name
                    )),
                );
                return hir_error(span);
            }
            let raw = self.check_expr(&args[0].value, Some(&Type::Cap(CapKind::Alloc)), ctx);
            let coerced_alloc = self.coerce_alloc_provider(raw);
            if !coerced_alloc.ty.is_error()
                && !coerced_alloc.ty.is_never()
                && coerced_alloc.ty != Type::Cap(CapKind::Alloc)
            {
                let got = self.type_name(&coerced_alloc.ty);
                self.errors.push(
                    SemaError::new(
                        format!("`{}` expects `Alloc`, got `{got}`", method.name),
                        args[0].span,
                    )
                    .with_fix("pass `mem.heap` or an allocator such as `arena`"),
                );
            }
            vec![HirCallArg {
                mutable: false,
                mode: ParamMode::Read,
                value: coerced_alloc,
                span: args[0].span,
            }]
        } else {
            self.check_call_args(&method.name, &[], args, span, ctx)
        };
        let clone_ty = match self.peel_distinct(&recv_ty) {
            Type::View(elem) => Type::List(elem.clone()),
            _ => recv_ty,
        };
        let (hir_method, ty) = match (needs_alloc_arg, fallible) {
            (false, false) => (HirMethod::ValueClone, clone_ty),
            (false, true) => {
                let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
                (
                    HirMethod::ValueTryClone,
                    Type::Result {
                        ok: Box::new(clone_ty),
                        err: Box::new(alloc_err),
                    },
                )
            }
            (true, false) => (HirMethod::CloneIn, clone_ty),
            (true, true) => {
                let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
                (
                    HirMethod::TryCloneIn,
                    Type::Result {
                        ok: Box::new(clone_ty),
                        err: Box::new(alloc_err),
                    },
                )
            }
        };
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method: hir_method,
                args: hir_args,
            },
            ty,
            span,
        }
    }

    pub(super) fn check_ref_new_call(
        &mut self,
        fallible: bool,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let name = if fallible { "ref.try_new" } else { "ref.new" };
        if args.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!("`{name}` expects 1 argument, got {}", args.len()),
                    span,
                )
                .with_fix(format!("call `{name}(value)`")),
            );
            return hir_error(span);
        }
        let arg = &args[0];
        let inner = self.check_expr(&arg.value, None, ctx);
        if inner.ty.is_error() {
            return hir_error(span);
        }
        let inner_ty = inner.ty.clone();
        if crate::hir::is_view_type(
            &inner_ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            let ty_name = self.type_name(&inner_ty);
            self.errors.push(
                SemaError::new(
                    format!("cannot allocate view type `{ty_name}` inside `ref`"),
                    arg.span,
                )
                .with_fix("use an owned type such as `[..]T` instead of a view"),
            );
            return hir_error(span);
        }
        let ref_ty = Type::Ref(Box::new(inner_ty));
        if fallible {
            let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
            HirExpr {
                kind: HirExprKind::RefTryNew(Box::new(inner)),
                ty: Type::Result {
                    ok: Box::new(ref_ty),
                    err: Box::new(alloc_err),
                },
                span,
            }
        } else {
            HirExpr {
                kind: HirExprKind::Ref(Box::new(inner)),
                ty: ref_ty,
                span,
            }
        }
    }

    fn check_list_mut_method(
        &mut self,
        hir_recv: HirExpr,
        elem_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let Err(err) = self.check_place_mutability(&hir_recv, ctx) {
            self.errors.push(*err);
        }
        self.mark_capture_mutated(&hir_recv, ctx);

        let int_ty = Type::Int(IntKind::Int);
        let (hir_method, params, ret_ty) = match method.name.as_str() {
            "push" => (
                HirMethod::ListPush,
                vec![ParamSig::plain(
                    ParamMode::Own,
                    "value",
                    elem_ty,
                    method.span,
                )],
                Type::Void,
            ),
            "try_push" => {
                let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
                (
                    HirMethod::ListTryPush,
                    vec![ParamSig::plain(
                        ParamMode::Own,
                        "value",
                        elem_ty,
                        method.span,
                    )],
                    Type::Result {
                        ok: Box::new(Type::Void),
                        err: Box::new(alloc_err),
                    },
                )
            }
            "pop" => (
                HirMethod::ListPop,
                Vec::new(),
                Type::Option(Box::new(elem_ty)),
            ),
            "clear" => (HirMethod::ListClear, Vec::new(), Type::Void),
            "truncate" => (
                HirMethod::ListTruncate,
                vec![ParamSig::plain(
                    ParamMode::Read,
                    "new_len",
                    int_ty,
                    method.span,
                )],
                Type::Void,
            ),
            "reserve" => (
                HirMethod::ListReserve,
                vec![ParamSig::plain(ParamMode::Read, "cap", int_ty, method.span)],
                Type::Void,
            ),
            "try_reserve" => {
                let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
                (
                    HirMethod::ListTryReserve,
                    vec![ParamSig::plain(ParamMode::Read, "cap", int_ty, method.span)],
                    Type::Result {
                        ok: Box::new(Type::Void),
                        err: Box::new(alloc_err),
                    },
                )
            }
            _ => unreachable!(),
        };

        let hir_args = self.check_call_args(&method.name, &params, args, span, ctx);
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method: hir_method,
                args: hir_args,
            },
            ty: ret_ty,
            span,
        }
    }

    fn check_list_clone_method(
        &mut self,
        hir_recv: HirExpr,
        elem_ty: Type,
        fallible: bool,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let name = if fallible { "try_clone" } else { "clone" };
        let hir_args = self.check_call_args(name, &[], args, span, ctx);
        if self.type_contains_unboxed_fn(&elem_ty) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot clone `[..]{}` because `fn(...)` values cannot be cloned",
                        self.type_name(&elem_ty)
                    ),
                    span,
                )
                .with_fix("wrap the closure in `ref` or avoid cloning the list"),
            );
        }
        let recv_ty = hir_recv.ty.clone();
        let (method, ty) = if fallible {
            let alloc_err = Type::Enum(self.ensure_alloc_error_enum());
            (
                HirMethod::ListTryClone,
                Type::Result {
                    ok: Box::new(recv_ty),
                    err: Box::new(alloc_err),
                },
            )
        } else {
            (HirMethod::ListClone, recv_ty)
        };
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method,
                args: hir_args,
            },
            ty,
            span,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_ref_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        recv_span: Span,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if method.name == "clone" {
            let hir_args = self.check_call_args("clone", &[], args, span, ctx);
            let recv_ty = hir_recv.ty.clone();
            return HirExpr {
                kind: HirExprKind::MethodCall {
                    receiver: Box::new(hir_recv),
                    method: HirMethod::RefClone,
                    args: hir_args,
                },
                ty: recv_ty,
                span,
            };
        }
        if matches!(method.name.as_str(), "clone_in" | "try_clone_in") {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        if let Some((owner, owner_name, deref_ty)) = self.ref_inner_method_owner(&inner_ty, method)
        {
            let deref = HirExpr {
                kind: HirExprKind::RefDeref(Box::new(hir_recv)),
                ty: deref_ty,
                span: recv_span,
            };
            return self.check_owner_method_call(
                owner,
                &owner_name,
                deref,
                recv_span,
                method,
                args,
                span,
                ctx,
            );
        }
        if method.name == "get" {
            let hir_args = self.check_call_args("get", &[], args, span, ctx);
            if !is_copy_type(
                &inner_ty,
                &self.struct_defs,
                &self.enum_defs,
                &self.distinct_defs,
            ) {
                let name = self.type_name(&inner_ty);
                self.errors.push(
                    SemaError::new(
                        format!("cannot copy `{name}` out of `ref` with `.get()`"),
                        method.span,
                    )
                    .with_fix("access fields directly or call `.clone()` on the `ref`"),
                );
                return hir_error(span);
            }
            return HirExpr {
                kind: HirExprKind::MethodCall {
                    receiver: Box::new(hir_recv),
                    method: HirMethod::RefGet,
                    args: hir_args,
                },
                ty: inner_ty,
                span,
            };
        }
        self.report_missing_method(&hir_recv, recv_span, method, args);
        hir_error(span)
    }

    fn ref_inner_method_owner(
        &self,
        inner_ty: &Type,
        method: &Ident,
    ) -> Option<(TypeOwner, String, Type)> {
        let (owner, name, deref_ty) = match inner_ty.peel_alias() {
            Type::Struct(sid) => (
                TypeOwner::Struct(*sid),
                self.struct_names[sid.0].clone(),
                Type::Struct(*sid),
            ),
            Type::Enum(eid) => (
                TypeOwner::Enum(*eid),
                self.enum_names[eid.0].clone(),
                Type::Enum(*eid),
            ),
            Type::Distinct(did) => (
                TypeOwner::Distinct(*did),
                self.distinct_names[did.0].clone(),
                Type::Distinct(*did),
            ),
            _ => return None,
        };
        if self.method_map.contains_key(&(owner, method.name.clone())) {
            Some((owner, name, deref_ty))
        } else {
            None
        }
    }

    pub(super) fn check_weak_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match method.name.as_str() {
            "upgrade" => {
                let hir_args = self.check_call_args("upgrade", &[], args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::WeakUpgrade,
                        args: hir_args,
                    },
                    ty: Type::Option(Box::new(Type::Ref(Box::new(inner_ty)))),
                    span,
                }
            }
            "clone" => {
                let hir_args = self.check_call_args("clone", &[], args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::WeakClone,
                        args: hir_args,
                    },
                    ty: Type::Weak(Box::new(inner_ty)),
                    span,
                }
            }
            _ => {
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    pub(super) fn check_atomic_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match method.name.as_str() {
            "load" => {
                let hir_args = self.check_call_args("load", &[], args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::AtomicLoad,
                        args: hir_args,
                    },
                    ty: inner_ty,
                    span,
                }
            }
            "store" => {
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Read,
                    name: "value".to_string(),
                    ty: inner_ty,
                    rule: None,
                    elem_rule: None,
                    span: method.span,
                }];
                let hir_args = self.check_call_args("store", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::AtomicStore,
                        args: hir_args,
                    },
                    ty: Type::Void,
                    span,
                }
            }
            "add" => {
                if inner_ty.as_int().is_none() {
                    let name = self.type_name(&inner_ty);
                    self.errors.push(
                        SemaError::new(
                            format!("`Atomic[{name}].add` only works on integer atomics"),
                            method.span,
                        )
                        .with_fix("use `.store(...)` on `Atomic[bool]`"),
                    );
                    return hir_error(span);
                }
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Read,
                    name: "delta".to_string(),
                    ty: inner_ty.clone(),
                    rule: None,
                    elem_rule: None,
                    span: method.span,
                }];
                let hir_args = self.check_call_args("add", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::AtomicAdd,
                        args: hir_args,
                    },
                    ty: inner_ty,
                    span,
                }
            }
            _ => {
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }

    pub(super) fn check_lock_method_call(
        &mut self,
        hir_recv: HirExpr,
        inner_ty: Type,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        match method.name.as_str() {
            "get" => {
                let hir_args = self.check_call_args("get", &[], args, span, ctx);
                if !is_copy_type(
                    &inner_ty,
                    &self.struct_defs,
                    &self.enum_defs,
                    &self.distinct_defs,
                ) {
                    let name = self.type_name(&inner_ty);
                    self.errors.push(
                        SemaError::new(
                            format!("cannot copy `{name}` out of `Lock` with `.get()`"),
                            method.span,
                        )
                        .with_fix("use `.replace(...)` for non-copy values"),
                    );
                    return hir_error(span);
                }
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::LockGet,
                        args: hir_args,
                    },
                    ty: inner_ty,
                    span,
                }
            }
            "set" => {
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Own,
                    name: "value".to_string(),
                    ty: inner_ty,
                    rule: None,
                    elem_rule: None,
                    span: method.span,
                }];
                let hir_args = self.check_call_args("set", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::LockSet,
                        args: hir_args,
                    },
                    ty: Type::Void,
                    span,
                }
            }
            "replace" => {
                let params = [ParamSig {
                    mutable: false,
                    mode: ParamMode::Own,
                    name: "value".to_string(),
                    ty: inner_ty.clone(),
                    rule: None,
                    elem_rule: None,
                    span: method.span,
                }];
                let hir_args = self.check_call_args("replace", &params, args, span, ctx);
                HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::LockReplace,
                        args: hir_args,
                    },
                    ty: inner_ty,
                    span,
                }
            }
            _ => {
                self.report_missing_method(&hir_recv, hir_recv.span, method, args);
                hir_error(span)
            }
        }
    }
}
