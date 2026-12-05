//! Method call dispatch on user types, static associated calls, and `Out.print`.

use proto_syntax::Span;
use proto_syntax::ast::{CallArg, Expr, ExprKind, Ident};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirField, HirMethod};
use crate::types::{FnId, Type, TypeOwner};

use super::Checker;
use super::context::{FnContext, ParamSig};
use super::expr::hir_error;

impl<'a> Checker<'a> {
    pub(super) fn check_method_call(
        &mut self,
        receiver: &Expr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let Some(pkg_res) = self.try_check_pkg_call(receiver, method, args, span, ctx) {
            return pkg_res;
        }
        if let Some(static_res) =
            self.try_check_static_method_call(receiver, method, args, span, ctx)
        {
            return static_res;
        }

        let hir_recv = self.check_expr(receiver, None, ctx);
        if hir_recv.ty.is_error() {
            return hir_error(span);
        }

        match &hir_recv.ty {
            Type::String => self.check_string_method_call(hir_recv, method, args, span, ctx),
            Type::List(elem) => {
                let elem_ty = (**elem).clone();
                self.check_list_method_call(hir_recv, elem_ty, method, args, span, ctx)
            }
            Type::Ref(inner) => {
                let inner_ty = (**inner).clone();
                self.check_ref_method_call(
                    hir_recv,
                    inner_ty,
                    receiver.span,
                    method,
                    args,
                    span,
                    ctx,
                )
            }
            Type::Weak(inner) => {
                let inner_ty = (**inner).clone();
                self.check_weak_method_call(hir_recv, inner_ty, method, args, span, ctx)
            }
            Type::Atomic(inner) => {
                let inner_ty = (**inner).clone();
                self.check_atomic_method_call(hir_recv, inner_ty, method, args, span, ctx)
            }
            Type::Lock(inner) => {
                let inner_ty = (**inner).clone();
                self.check_lock_method_call(hir_recv, inner_ty, method, args, span, ctx)
            }
            Type::Struct(sid) => {
                let owner = TypeOwner::Struct(*sid);
                if matches!(method.name.as_str(), "clone" | "try_clone" | "clone_in" | "try_clone_in")
                    && !self.method_map.contains_key(&(owner, method.name.clone()))
                {
                    return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
                }
                if let Some(fmt_write) =
                    self.try_check_stream_write_fmt(*sid, &hir_recv, method, args, span, ctx)
                {
                    return fmt_write;
                }
                let sname = self.struct_names[sid.0].clone();
                self.check_owner_method_call(
                    owner,
                    &sname,
                    hir_recv,
                    receiver.span,
                    method,
                    args,
                    span,
                    ctx,
                )
            }
            Type::Enum(eid) => {
                let owner = TypeOwner::Enum(*eid);
                if matches!(method.name.as_str(), "clone" | "try_clone" | "clone_in" | "try_clone_in")
                    && !self.method_map.contains_key(&(owner, method.name.clone()))
                {
                    return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
                }
                let ename = self.enum_names[eid.0].clone();
                self.check_owner_method_call(
                    owner,
                    &ename,
                    hir_recv,
                    receiver.span,
                    method,
                    args,
                    span,
                    ctx,
                )
            }
            _ => {
                if matches!(method.name.as_str(), "clone" | "try_clone" | "clone_in" | "try_clone_in") {
                    return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
                }
                self.report_missing_method(&hir_recv, receiver.span, method, args);
                hir_error(span)
            }
        }
    }

    fn try_check_stream_write_fmt(
        &mut self,
        sid: crate::types::StructId,
        hir_recv: &HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        if self.struct_defs[sid.0].pkg.as_deref() != Some("std_io")
            || self.struct_defs[sid.0].name != "Stream"
            || method.name != "write"
            || args.len() != 1
            || args[0].mutable
        {
            return None;
        }
        let ExprKind::StringInterp(parts) = &args[0].value.kind else {
            return None;
        };
        let &fid = self
            .method_map
            .get(&(TypeOwner::Struct(sid), method.name.clone()))?;
        let ret_ty = self.fn_sigs[fid.0].return_type.clone();
        let interp = self.check_string_interp_expr(parts, args[0].value.span, ctx);
        let hir_parts = match interp.kind {
            HirExprKind::StringInterp(ps) => ps,
            _ => Vec::new(),
        };
        Some(HirExpr {
            kind: HirExprKind::StreamWriteFmt {
                receiver: Box::new(hir_recv.clone()),
                parts: hir_parts,
            },
            ty: ret_ty,
            span,
        })
    }

    fn try_check_pkg_call(
        &mut self,
        receiver: &Expr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        match &receiver.kind {
            ExprKind::Ident(pkg_ident) => {
                self.try_check_pkg_fn_call(pkg_ident, method, args, span, ctx)
            }
            ExprKind::Field { object, field } => {
                let ExprKind::Ident(pkg_ident) = &object.kind else {
                    return None;
                };
                self.try_check_pkg_type_call(pkg_ident, field, method, args, span, ctx)
            }
            _ => None,
        }
    }

    fn try_check_pkg_fn_call(
        &mut self,
        pkg_ident: &Ident,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        if ctx.lookup(&pkg_ident.name).is_some()
            || ctx.outer_locals.contains_key(&pkg_ident.name)
            || self.const_map.contains_key(&pkg_ident.name)
            || self.global_map.contains_key(&pkg_ident.name)
        {
            return None;
        }
        if let Some(exports) = self.pkg_exports.get(&pkg_ident.name).cloned() {
            self.mark_pkg_used(&pkg_ident.name);
            let Some(&fid) = exports.fns.get(&method.name) else {
                if exports.private_names.contains(&method.name) {
                    self.errors.push(
                        SemaError::new(
                            format!("function `{}.{}` is private", pkg_ident.name, method.name),
                            method.span,
                        )
                        .with_fix(format!(
                            "mark `fn {}` as `pub fn` in package `{}`",
                            method.name, pkg_ident.name
                        )),
                    );
                } else {
                    let pkg_label = if exports.is_std {
                        format!("std.{}", pkg_ident.name)
                    } else {
                        pkg_ident.name.clone()
                    };
                    self.errors.push(
                        SemaError::new(
                            format!("package `{}` has no function `{}`", pkg_ident.name, method.name),
                            method.span,
                        )
                        .with_fix(format!("check the functions exported by `{pkg_label}`")),
                    );
                }
                return Some(hir_error(span));
            };
            let sig = self.fn_sigs[fid.0].clone();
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
        if self.report_unimported_pkg(&pkg_ident.name, pkg_ident.span) {
            return Some(hir_error(span));
        }
        None
    }

    fn try_check_pkg_type_call(
        &mut self,
        pkg_ident: &Ident,
        type_ident: &Ident,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        if ctx.lookup(&pkg_ident.name).is_some() || ctx.outer_locals.contains_key(&pkg_ident.name) {
            return None;
        }
        if let Some(exports) = self.pkg_exports.get(&pkg_ident.name).cloned() {
            self.mark_pkg_used(&pkg_ident.name);
            if let Some(&eid) = exports.enums.get(&type_ident.name) {
                if let Some(v_idx) = self.enum_defs[eid.0]
                    .variants
                    .iter()
                    .position(|v| v.name == method.name)
                {
                    return Some(self.check_enum_variant_ctor(eid, v_idx, args, span, ctx));
                }
                if let Some(&fid) = self
                    .method_map
                    .get(&(TypeOwner::Enum(eid), method.name.clone()))
                {
                    return Some(self.check_associated_fn_call(
                        &format!("{}.{}", pkg_ident.name, type_ident.name),
                        method,
                        fid,
                        args,
                        span,
                        ctx,
                    ));
                }
            }
            if let Some(&sid) = exports.structs.get(&type_ident.name)
                && let Some(&fid) = self
                    .method_map
                    .get(&(TypeOwner::Struct(sid), method.name.clone()))
            {
                return Some(self.check_associated_fn_call(
                    &format!("{}.{}", pkg_ident.name, type_ident.name),
                    method,
                    fid,
                    args,
                    span,
                    ctx,
                ));
            }
            self.errors.push(SemaError::new(
                format!(
                    "`{}.{}` has no function named `{}`",
                    pkg_ident.name, type_ident.name, method.name
                ),
                method.span,
            ));
            return Some(hir_error(span));
        }
        if self.report_unimported_pkg(&pkg_ident.name, pkg_ident.span) {
            return Some(hir_error(span));
        }
        None
    }

    fn try_check_static_method_call(
        &mut self,
        receiver: &Expr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        let ExprKind::Ident(type_ident) = &receiver.kind else {
            return None;
        };
        if ctx.lookup(&type_ident.name).is_some()
            || ctx.outer_locals.contains_key(&type_ident.name)
            || self.const_map.contains_key(&type_ident.name)
            || self.global_map.contains_key(&type_ident.name)
        {
            return None;
        }

        if type_ident.name == "ref" && method.name == "same" {
            return Some(self.check_ref_same_call(args, span, ctx));
        }
        if type_ident.name == "ref" && (method.name == "new" || method.name == "try_new") {
            return Some(self.check_ref_new_call(method.name == "try_new", args, span, ctx));
        }
        if type_ident.name == "Atomic" && method.name == "new" {
            return Some(self.check_atomic_new_call(args, span, ctx));
        }
        if type_ident.name == "Lock" && method.name == "new" {
            return Some(self.check_lock_new_call(args, span, ctx));
        }
        if let Some(&eid) = self.enum_map.get(&type_ident.name) {
            if let Some(v_idx) = self.enum_defs[eid.0]
                .variants
                .iter()
                .position(|v| v.name == method.name)
            {
                return Some(self.check_enum_variant_ctor(eid, v_idx, args, span, ctx));
            }
            if let Some(&fid) = self
                .method_map
                .get(&(TypeOwner::Enum(eid), method.name.clone()))
            {
                return Some(self.check_associated_fn_call(
                    &type_ident.name,
                    method,
                    fid,
                    args,
                    span,
                    ctx,
                ));
            }
            self.errors.push(
                SemaError::new(
                    format!(
                        "enum `{}` has no variant or function named `{}`",
                        type_ident.name, method.name
                    ),
                    method.span,
                )
                .with_fix(format!(
                    "check the variants and `impl {}` methods",
                    type_ident.name
                )),
            );
            return Some(hir_error(span));
        }
        if let Some(&sid) = self.struct_map.get(&type_ident.name) {
            let Some(&fid) = self
                .method_map
                .get(&(TypeOwner::Struct(sid), method.name.clone()))
            else {
                self.errors.push(
                    SemaError::new(
                        format!("`{}` has no function named `{}`", type_ident.name, method.name),
                        method.span,
                    )
                    .with_fix(format!(
                        "define `fn {}(...)` inside `impl {}`",
                        method.name, type_ident.name
                    )),
                );
                return Some(hir_error(span));
            };
            return Some(self.check_associated_fn_call(
                &type_ident.name,
                method,
                fid,
                args,
                span,
                ctx,
            ));
        }
        None
    }

    fn check_associated_fn_call(
        &mut self,
        type_name: &str,
        method: &Ident,
        fid: FnId,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let sig = self.fn_sigs[fid.0].clone();
        if sig.pkg != self.active_pkg_prefix()
            && sig.vis != proto_syntax::ast::Visibility::Pub
        {
            self.errors.push(
                SemaError::new(
                    format!("function `{type_name}.{}` is private", method.name),
                    method.span,
                )
                .with_fix(format!("mark `fn {}` as `pub fn` in its package", method.name)),
            );
            return hir_error(span);
        }
        if sig.receiver.is_some() {
            let art = super::a_or_an(type_name);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{type_name}.{}` needs {art} `{type_name}` value to run on",
                        method.name
                    ),
                    method.span,
                )
                .with_fix(format!(
                    "call `value.{}(...)` on {art} `{type_name}` value",
                    method.name
                )),
            );
            return hir_error(span);
        }
        let hir_args = self.check_call_args(&sig.name, &sig.params, args, span, ctx);
        HirExpr {
            kind: HirExprKind::Call {
                callee: fid,
                args: hir_args,
            },
            ty: sig.return_type,
            span,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_owner_method_call(
        &mut self,
        owner: TypeOwner,
        owner_name: &str,
        hir_recv: HirExpr,
        recv_span: Span,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let Some(&fid) = self.method_map.get(&(owner, method.name.clone())) {
            let sig = self.fn_sigs[fid.0].clone();
            if sig.pkg != self.active_pkg_prefix()
                && sig.vis != proto_syntax::ast::Visibility::Pub
            {
                self.errors.push(
                    SemaError::new(
                        format!("method `{}` on `{owner_name}` is private", method.name),
                        method.span,
                    )
                    .with_fix(format!("mark `fn {}` as `pub fn` in its package", method.name)),
                );
                return hir_error(span);
            }
            let Some(recv) = sig.receiver else {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{owner_name}.{}` does not take `self`, so call it on the type",
                            method.name
                        ),
                        method.span,
                    )
                    .with_fix(format!("write `{owner_name}.{}(...)`", method.name)),
                );
                return hir_error(span);
            };

            if recv.mutable
                && let Err(err) = self.check_place_mutability(&hir_recv, ctx)
            {
                self.errors.push(
                    (*err).with_note(format!(
                        "method `{}` changes `self` and needs `mut self`",
                        method.name
                    )),
                );
            }
            if recv.mutable {
                self.mark_capture_mutated(&hir_recv, ctx);
            }

            let hir_args = self.check_call_args(&sig.name, &sig.params, args, span, ctx);
            HirExpr {
                kind: HirExprKind::MethodCall {
                    receiver: Box::new(hir_recv),
                    method: HirMethod::User(fid),
                    args: hir_args,
                },
                ty: sig.return_type,
                span,
            }
        } else if let TypeOwner::Struct(sid) = owner
            && let Some((field_idx, field_ty)) = self.struct_defs[sid.0]
                .fields
                .iter()
                .enumerate()
                .find(|(_, f)| f.name == method.name)
                .map(|(i, f)| (i, f.ty.clone()))
            && let Type::Fn {
                is_mut,
                params,
                ret,
            } = field_ty.clone()
        {
            let field_span = recv_span.merge(method.span);
            let h_callee = HirExpr {
                kind: HirExprKind::Field {
                    object: Box::new(hir_recv),
                    field: HirField::StructField(field_idx),
                },
                ty: field_ty,
                span: field_span,
            };
            if is_mut {
                self.check_mut_fn_binding(&h_callee, field_span, true, ctx);
            }
            let param_sigs: Vec<ParamSig> = params
                .iter()
                .enumerate()
                .map(|(i, p)| ParamSig {
                    mutable: p.mode.is_mut(),
                    mode: p.mode,
                    name: format!("arg{i}"),
                    ty: p.ty.clone(),
                    span: field_span,
                })
                .collect();
            let callee_desc = self.slice(field_span).to_string();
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
            self.report_missing_method(&hir_recv, recv_span, method, args);
            hir_error(span)
        }
    }

    pub(super) fn report_missing_method(
        &mut self,
        hir_recv: &HirExpr,
        recv_span: Span,
        method: &Ident,
        args: &[CallArg],
    ) {
        let ty_name = self.type_name(&hir_recv.ty);
        if self.fn_map.contains_key(&method.name) {
            let recv_text = self.slice(recv_span);
            let call_fix = if args.is_empty() {
                format!("write `{}({recv_text})`", method.name)
            } else {
                format!("write `{}({recv_text}, ...)`", method.name)
            };
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{ty_name}` has no method `{}`, but a function `{}(...)` exists",
                        method.name, method.name
                    ),
                    method.span,
                )
                .with_fix(call_fix),
            );
        } else {
            self.errors.push(SemaError::new(
                format!("`{ty_name}` has no method `{}`", method.name),
                method.span,
            ));
        }
    }
}
