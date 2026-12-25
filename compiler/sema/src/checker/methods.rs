//! Method call dispatch on user types, static associated calls, and `Out.print`.

use denim_syntax::Span;
use denim_syntax::ast::{CallArg, Expr, ExprKind, Ident, ParamMode, TypeExpr};

use crate::diagnostic::SemaError;
use crate::hir::{HirCallArg, HirExpr, HirExprKind, HirField, HirMethod, HirStringPart};
use crate::types::{FloatKind, FnId, IntKind, Type, TypeOwner};

use super::Checker;
use super::context::{FnContext, ParamSig};
use super::expr::hir_error;

fn is_clone_method(name: &str) -> bool {
    matches!(name, "clone" | "try_clone" | "clone_in" | "try_clone_in")
}

fn is_bytes_view_method(ty: &Type, name: &str) -> bool {
    matches!(name, "utf8" | "raw_str")
        && matches!(
            ty,
            Type::View(el) | Type::Array { elem: el, .. }
                if *el.peel_alias() == Type::Int(crate::types::IntKind::U8)
        )
}

impl<'a> Checker<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_method_call(
        &mut self,
        receiver: &Expr,
        method: &Ident,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if let Some(pkg_res) =
            self.try_check_pkg_call(receiver, method, type_args, args, span, expected, ctx)
        {
            return pkg_res;
        }
        if let Some(static_res) = self
            .try_check_static_method_call(receiver, method, type_args, args, span, expected, ctx)
        {
            return static_res;
        }

        self.emit_redundant_deref_hint(receiver);
        let hir_recv = self.check_expr(receiver, None, ctx);
        if hir_recv.ty.is_error() {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        }
        let hir_recv = self.auto_deref_ptr(hir_recv);

        let err_before = self.errors.len();
        let res = match hir_recv.ty.peel_alias().clone() {
            Type::RawPtr(inner) => self.check_raw_ptr_method_call(
                hir_recv, *inner, false, method, type_args, args, span, ctx,
            ),
            Type::RawMutPtr(inner) => self.check_raw_ptr_method_call(
                hir_recv, *inner, true, method, type_args, args, span, ctx,
            ),
            ty if matches!(method.name.as_str(), "as_ptr" | "as_mut_ptr")
                && matches!(
                    ty,
                    Type::View(_) | Type::List(_) | Type::Array { .. } | Type::String
                ) =>
            {
                self.check_as_ptr_method_call(
                    hir_recv,
                    method.name == "as_mut_ptr",
                    method,
                    type_args,
                    args,
                    span,
                    ctx,
                )
            }
            Type::TypeParam { id, name, .. } => self.check_type_param_method_call(
                id,
                &name,
                hir_recv,
                receiver.span,
                method,
                args,
                span,
                ctx,
            ),
            ty if method.name == "hash"
                && !matches!(ty, Type::Struct(_) | Type::Enum(_) | Type::Distinct(_)) =>
            {
                self.check_key_hash_method_call(hir_recv, method, args, span, ctx)
            }
            ty if is_bytes_view_method(&ty, &method.name) => {
                self.check_bytes_method_call(hir_recv, method, args, span, ctx)
            }
            Type::String => self.check_string_method_call(hir_recv, method, args, span, ctx),
            Type::Int(kind) => self.check_int_method_call(hir_recv, kind, method, args, span, ctx),
            Type::Float(kind) => {
                self.check_float_method_call(hir_recv, kind, method, args, span, ctx)
            }
            Type::List(elem) => {
                self.check_list_method_call(hir_recv, *elem, method, args, span, ctx)
            }
            Type::View(elem) if method.name == "swap" => {
                self.check_list_mut_method(hir_recv, *elem, method, args, span, ctx)
            }
            Type::View(_) | Type::Array { .. }
                if matches!(
                    method.name.as_str(),
                    "sort"
                        | "sort_by"
                        | "try_sort"
                        | "try_sort_by"
                        | "sort_unstable"
                        | "sort_unstable_by"
                        | "binary_search"
                        | "lower_bound"
                ) =>
            {
                self.report_sort_search_method_rewrite(&hir_recv, method, args, span, ctx)
            }
            Type::Option(_) => self.check_option_method_call(hir_recv, method, args, span, ctx),
            Type::Result { .. } => self.check_result_method_call(hir_recv, method, args, span, ctx),
            Type::Ref(inner) => {
                self.check_ref_method_call(hir_recv, *inner, receiver.span, method, args, span, ctx)
            }
            Type::Weak(inner) => {
                self.check_weak_method_call(hir_recv, *inner, method, args, span, ctx)
            }
            Type::Atomic(inner) => {
                self.check_atomic_method_call(hir_recv, *inner, method, args, span, ctx)
            }
            Type::Lock(inner) => {
                self.check_lock_method_call(hir_recv, *inner, method, args, span, ctx)
            }
            Type::Cap(crate::types::CapKind::Alloc) => {
                self.check_alloc_method_call(hir_recv, receiver.span, method, args, span, ctx)
            }
            Type::Struct(sid) => self.check_struct_method_call(
                sid,
                hir_recv,
                receiver.span,
                method,
                type_args,
                args,
                span,
                ctx,
            ),
            Type::Enum(eid) => self.check_enum_method_call(
                eid,
                hir_recv,
                receiver.span,
                method,
                type_args,
                args,
                span,
                ctx,
            ),
            Type::Distinct(did) => self.check_distinct_method_call(
                did,
                hir_recv,
                receiver.span,
                method,
                args,
                span,
                ctx,
            ),
            _ => {
                if is_clone_method(&method.name) {
                    return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
                }
                self.mark_call_args_used(args, ctx);
                self.report_missing_method(&hir_recv, receiver.span, method, args);
                hir_error(span)
            }
        };
        self.maybe_annotate_hidden_pkg(err_before, receiver, method.span, "has no method", ctx);
        res
    }

    /// The methods of `Alloc` are written in std.mem, as a `builtin Alloc` block.
    #[allow(clippy::too_many_arguments)]
    fn check_alloc_method_call(
        &mut self,
        hir_recv: HirExpr,
        recv_span: Span,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        self.ensure_mem_loaded();
        if method.name == "alloc" {
            self.mark_call_args_used(args, ctx);
            self.errors.push(
                SemaError::new(
                    "an `Alloc` has no method `alloc`: `x.alloc()` gives an `Alloc`, and this is one already",
                    method.span,
                )
                .with_fix("for memory call `a.allocate(len, align)` inside `unsafe`"),
            );
            return hir_error(span);
        }
        let owner = TypeOwner::BuiltinAlloc;
        if self.method_map.contains_key(&(owner, method.name.clone())) {
            return self.check_owner_method_call(
                owner, "Alloc", hir_recv, recv_span, method, args, span, ctx,
            );
        }
        if is_clone_method(&method.name) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        self.mark_call_args_used(args, ctx);
        self.report_missing_method(&hir_recv, recv_span, method, args);
        hir_error(span)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_struct_method_call(
        &mut self,
        sid: crate::types::StructId,
        hir_recv: HirExpr,
        recv_span: Span,
        method: &Ident,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if method.name == "drop" && self.struct_defs[sid.0].drop_fn.is_some() {
            self.mark_call_args_used(args, ctx);
            let sname = self.struct_names[sid.0].clone();
            self.errors.push(
                SemaError::new(
                    format!("`{sname}.drop` cannot be called directly"),
                    method.span,
                )
                .with_fix("let the value go out of scope or overwrite it to run `drop`"),
            );
            return hir_error(span);
        }
        let owner = TypeOwner::Struct(sid);
        if !self.struct_defs[sid.0].is_cursor && is_clone_method(&method.name) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        if method.name == "hash" {
            let lookup_owner = self
                .owner_type_bindings(owner)
                .map(|(o, _)| o)
                .unwrap_or(owner);
            if !self
                .method_map
                .contains_key(&(lookup_owner, "hash".to_string()))
            {
                return self.check_key_hash_method_call(hir_recv, method, args, span, ctx);
            }
        }
        let sname = self.struct_names[sid.0].clone();
        self.check_owner_method_call_generic(
            owner, &sname, hir_recv, recv_span, method, type_args, args, span, ctx,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_type_param_method_call(
        &mut self,
        tp_id: crate::types::TypeParamId,
        tp_name: &str,
        hir_recv: HirExpr,
        recv_span: Span,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if is_clone_method(&method.name) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        if method.name == "hash"
            && matches!(
                self.type_param_bound(tp_id),
                Some(
                    crate::types::ConceptBound::Key
                        | crate::types::ConceptBound::Ordered
                        | crate::types::ConceptBound::Int
                )
            )
        {
            return self.check_key_hash_method_call(hir_recv, method, args, span, ctx);
        }
        if let Some(crate::types::ConceptBound::User(cid)) = self.type_param_bound(tp_id)
            && let Some(m_idx) = self.concept_defs[cid.0]
                .methods
                .iter()
                .position(|m| m.name == method.name)
        {
            let mdef = self.concept_defs[cid.0].methods[m_idx].clone();
            self.record_def(method.span, mdef.span);
            if mdef.is_unsafe {
                self.require_unsafe(&format!("calling `unsafe fn {}`", mdef.name), span, ctx);
            }
            if mdef.receiver_mode.is_mut()
                && let Err(err) = self.check_place_mutability(&hir_recv, ctx)
            {
                self.errors.push(*err);
            }
            if mdef.receiver_mode.is_mut() {
                self.mark_capture_mutated(&hir_recv, ctx);
            }
            let param_sigs: Vec<ParamSig> = mdef
                .params
                .iter()
                .map(|(pname, pmode, pty)| {
                    ParamSig::plain(*pmode, pname.clone(), pty.clone(), mdef.span)
                })
                .collect();
            let hir_args = self.check_writer_interp_arg(
                &mdef.name,
                true,
                &param_sigs,
                &mdef.return_type,
                args,
                span,
                ctx,
            );
            return HirExpr {
                kind: HirExprKind::ConceptMethodCall {
                    receiver: Box::new(hir_recv),
                    concept: cid,
                    method_idx: m_idx,
                    args: hir_args,
                },
                ty: mdef.return_type,
                span,
            };
        }
        self.mark_call_args_used(args, ctx);
        self.errors.push(
            SemaError::new(
                format!("type parameter `{tp_name}` has no method `{}`", method.name),
                method.span,
            )
            .with_fix(format!(
                "bound `{tp_name}` with a `concept` declaring `fn {}(...)`",
                method.name
            )),
        );
        let _ = recv_span;
        hir_error(span)
    }

    /// Dispatches methods on a `distinct` type: own methods first, then
    /// built-in methods of the underlying representation (never the methods of a user base).
    #[allow(clippy::too_many_arguments)]
    fn check_distinct_method_call(
        &mut self,
        did: crate::types::DistinctId,
        hir_recv: HirExpr,
        recv_span: Span,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let owner = TypeOwner::Distinct(did);
        if self.method_map.contains_key(&(owner, method.name.clone())) {
            let dname = self.distinct_names[did.0].clone();
            return self.check_owner_method_call(
                owner, &dname, hir_recv, recv_span, method, args, span, ctx,
            );
        }
        if method.name == "hash" {
            return self.check_key_hash_method_call(hir_recv, method, args, span, ctx);
        }
        let repr = self.distinct_defs[did.0].repr_ty.clone();
        match repr {
            ty if is_bytes_view_method(&ty, &method.name) => {
                self.check_bytes_method_call(hir_recv, method, args, span, ctx)
            }
            Type::String => self.check_string_method_call(hir_recv, method, args, span, ctx),
            Type::Int(kind) => self.check_int_method_call(hir_recv, kind, method, args, span, ctx),
            Type::Float(kind) => {
                self.check_float_method_call(hir_recv, kind, method, args, span, ctx)
            }
            Type::List(elem) => {
                self.check_list_method_call(hir_recv, *elem, method, args, span, ctx)
            }
            Type::Option(_) => self.check_option_method_call(hir_recv, method, args, span, ctx),
            Type::Result { .. } => self.check_result_method_call(hir_recv, method, args, span, ctx),
            Type::Ref(inner) => {
                self.check_ref_method_call(hir_recv, *inner, recv_span, method, args, span, ctx)
            }
            Type::Weak(inner) => {
                self.check_weak_method_call(hir_recv, *inner, method, args, span, ctx)
            }
            Type::Atomic(inner) => {
                self.check_atomic_method_call(hir_recv, *inner, method, args, span, ctx)
            }
            Type::Lock(inner) => {
                self.check_lock_method_call(hir_recv, *inner, method, args, span, ctx)
            }
            _ => {
                if is_clone_method(&method.name) {
                    return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
                }
                self.mark_call_args_used(args, ctx);
                self.report_missing_method(&hir_recv, recv_span, method, args);
                hir_error(span)
            }
        }
    }

    /// Returns true if a method signature matches the structural writer concept:
    /// `fn write(self|mut self, s: string|[]u8) -> void | Result[void|int, E]` (or `try_write`).
    pub(super) fn is_writer_method_sig(
        &self,
        name: &str,
        has_recv: bool,
        params: &[ParamSig],
        return_type: &Type,
    ) -> bool {
        if !has_recv || !matches!(name, "write" | "try_write") || params.len() != 1 {
            return false;
        }
        if params[0].mode != ParamMode::Read {
            return false;
        }
        let arg_ok = match params[0].ty.peel_alias() {
            Type::String => true,
            Type::View(el) => *el.peel_alias() == Type::Int(IntKind::U8),
            _ => false,
        };
        if !arg_ok {
            return false;
        }
        match return_type.peel_alias() {
            Type::Void => true,
            Type::Result { ok, .. } => {
                *ok.peel_alias() == Type::Void || ok.peel_alias().as_int().is_some()
            }
            _ => false,
        }
    }

    pub(super) fn is_writer_fn_id(&self, fid: FnId) -> bool {
        let sig = &self.fn_sigs[fid.0];
        self.is_writer_method_sig(
            &sig.name,
            sig.receiver.is_some(),
            &sig.params,
            &sig.return_type,
        )
    }

    pub(super) fn streaming_writer_interp<'e>(
        &self,
        expr: &'e HirExpr,
    ) -> Option<(FnId, &'e [HirStringPart])> {
        let HirExprKind::MethodCall { method, args, .. } = &expr.kind else {
            return None;
        };
        let (HirMethod::User(fid) | HirMethod::ConceptDispatched(fid)) = *method else {
            return None;
        };
        if !self.is_writer_fn_id(fid) || args.len() != 1 {
            return None;
        }
        if let HirExprKind::StringInterp(parts) = &args[0].value.kind {
            Some((fid, parts.as_slice()))
        } else {
            None
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_writer_interp_arg(
        &mut self,
        name: &str,
        has_recv: bool,
        params: &[ParamSig],
        return_type: &Type,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Vec<HirCallArg> {
        if self.is_writer_method_sig(name, has_recv, params, return_type)
            && args.len() == 1
            && !args[0].mutable
            && args[0].mode == ParamMode::Read
            && let ExprKind::StringInterp(parts) = &args[0].value.kind
        {
            let interp = self.check_string_interp_expr(parts, args[0].value.span, ctx);
            return vec![HirCallArg {
                mutable: false,
                mode: ParamMode::Read,
                value: interp,
                span: args[0].span,
            }];
        }
        self.check_call_args(name, params, args, span, ctx)
    }

    #[allow(clippy::too_many_arguments)]
    fn try_check_pkg_call(
        &mut self,
        receiver: &Expr,
        method: &Ident,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        match &receiver.kind {
            ExprKind::Ident(pkg_ident) => {
                self.try_check_pkg_fn_call(pkg_ident, method, type_args, args, span, ctx)
            }
            ExprKind::Field { object, field } => {
                let ExprKind::Ident(pkg_ident) = &object.kind else {
                    return None;
                };
                self.try_check_pkg_type_call(pkg_ident, field, method, args, span, expected, ctx)
            }
            _ => None,
        }
    }

    fn try_check_pkg_fn_call(
        &mut self,
        pkg_ident: &Ident,
        method: &Ident,
        type_args: &[TypeExpr],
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
            if exports.is_error {
                return Some(hir_error(span));
            }
            self.mark_pkg_used_at(&pkg_ident.name, pkg_ident.span);
            if exports.is_std && pkg_ident.name == "mem" && method.name == "replace" {
                return Some(self.check_mem_replace_call(args, span, ctx));
            }
            if !exports.fns.contains_key(&method.name)
                && let Some(td) = exports.types.get(&method.name)
            {
                self.record_def(method.span, td.span);
                return Some(self.check_type_def_conversion(&method.name, td, args, span, ctx));
            }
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
                            format!(
                                "package `{}` has no function `{}`",
                                pkg_ident.name, method.name
                            ),
                            method.span,
                        )
                        .with_fix(format!("check the functions exported by `{pkg_label}`")),
                    );
                }
                self.mark_call_args_used(args, ctx);
                return Some(hir_error(span));
            };
            let sig = self.fn_sigs[fid.0].clone();
            self.record_def(method.span, sig.span);
            if sig.is_generic_template {
                let explicit: Vec<Type> = type_args.iter().map(|t| self.resolve_type(t)).collect();
                if explicit.iter().any(Type::is_error) {
                    self.mark_call_args_used(args, ctx);
                    return Some(hir_error(span));
                }
                return Some(self.check_generic_free_call(fid, &explicit, args, span, ctx));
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
        if self.report_unimported_pkg(&pkg_ident.name, pkg_ident.span) {
            self.mark_call_args_used(args, ctx);
            return Some(hir_error(span));
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn try_check_pkg_type_call(
        &mut self,
        pkg_ident: &Ident,
        type_ident: &Ident,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        if ctx.lookup(&pkg_ident.name).is_some() || ctx.outer_locals.contains_key(&pkg_ident.name) {
            return None;
        }
        if let Some(exports) = self.pkg_exports.get(&pkg_ident.name).cloned() {
            if exports.is_error {
                return Some(hir_error(span));
            }
            self.mark_pkg_used_at(&pkg_ident.name, pkg_ident.span);
            // `mem.heap` is a value, so a call on it is an ordinary method call.
            if exports.is_std
                && crate::std_lib::StdValueIntrinsic::ALL.iter().any(|v| {
                    v.pkg == crate::std_lib::StdPkg::Mem
                        && pkg_ident.name == "mem"
                        && v.name == type_ident.name
                })
            {
                return None;
            }
            let qual_span = pkg_ident.span.merge(type_ident.span);
            if let Some(&eid) = exports.enums.get(&type_ident.name) {
                self.record_def(type_ident.span, self.enum_defs[eid.0].span);
                if let Some(v_idx) = self.enum_defs[eid.0]
                    .variants
                    .iter()
                    .position(|v| v.name == method.name)
                {
                    let vspan = self.enum_defs[eid.0].variants[v_idx].span;
                    self.record_def(method.span, vspan);
                    let res = self.check_enum_variant_ctor(eid, v_idx, args, span, ctx);
                    if !res.ty.is_error() {
                        self.maybe_hint_redundant_enum_name(eid, qual_span, method, expected);
                    }
                    return Some(res);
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
                self.record_def(type_ident.span, self.struct_defs[sid.0].span);
                return Some(self.check_associated_fn_call(
                    &format!("{}.{}", pkg_ident.name, type_ident.name),
                    method,
                    fid,
                    args,
                    span,
                    ctx,
                ));
            }
            if let Some(td) = exports.types.get(&type_ident.name) {
                self.record_def(type_ident.span, td.span);
                let target_owner = if let Some(did) = td.distinct_id {
                    Some(TypeOwner::Distinct(did))
                } else {
                    match td.base_ty.peel_alias() {
                        Type::Struct(sid) => Some(TypeOwner::Struct(*sid)),
                        Type::Enum(eid) => Some(TypeOwner::Enum(*eid)),
                        Type::Distinct(did) => Some(TypeOwner::Distinct(*did)),
                        _ => None,
                    }
                };
                if let Some(TypeOwner::Enum(eid)) = target_owner
                    && let Some(v_idx) = self.enum_defs[eid.0]
                        .variants
                        .iter()
                        .position(|v| v.name == method.name)
                {
                    let vspan = self.enum_defs[eid.0].variants[v_idx].span;
                    self.record_def(method.span, vspan);
                    let res = self.check_enum_variant_ctor(eid, v_idx, args, span, ctx);
                    if !res.ty.is_error() {
                        self.maybe_hint_redundant_enum_name(eid, qual_span, method, expected);
                    }
                    return Some(res);
                }
                if let Some(owner) = target_owner
                    && let Some(&fid) = self.method_map.get(&(owner, method.name.clone()))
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
            self.mark_call_args_used(args, ctx);
            return Some(hir_error(span));
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn check_enum_method_call(
        &mut self,
        eid: crate::EnumId,
        hir_recv: HirExpr,
        recv_span: Span,
        method: &Ident,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if method.name == "drop" && self.enum_defs[eid.0].drop_fn.is_some() {
            self.mark_call_args_used(args, ctx);
            let ename = self.enum_names[eid.0].clone();
            self.errors.push(
                SemaError::new(
                    format!("`{ename}.drop` cannot be called directly"),
                    method.span,
                )
                .with_fix("let the value go out of scope or overwrite it to run `drop`"),
            );
            return hir_error(span);
        }
        let owner = TypeOwner::Enum(eid);
        if is_clone_method(&method.name) {
            return self.check_generic_clone_method(hir_recv, method, args, span, ctx);
        }
        if method.name == "hash" {
            let lookup_owner = self
                .owner_type_bindings(owner)
                .map(|(o, _)| o)
                .unwrap_or(owner);
            if !self
                .method_map
                .contains_key(&(lookup_owner, "hash".to_string()))
            {
                return self.check_key_hash_method_call(hir_recv, method, args, span, ctx);
            }
        }
        let ename = self.enum_names[eid.0].clone();
        self.check_owner_method_call_generic(
            owner, &ename, hir_recv, recv_span, method, type_args, args, span, ctx,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn try_check_static_method_call(
        &mut self,
        receiver: &Expr,
        method: &Ident,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        if let ExprKind::GenericTypeRef(ty_expr) = &receiver.kind {
            if self
                .try_reparse_generic_type_ref_as_index(ty_expr, ctx)
                .is_some()
            {
                return None;
            }
            return Some(self.check_generic_type_ref_call(
                ty_expr,
                receiver.span,
                method,
                type_args,
                args,
                span,
                expected,
                ctx,
            ));
        }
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

        if let Some(res) =
            self.try_check_builtin_static_call(&type_ident.name, &method.name, args, span, ctx)
        {
            return Some(res);
        }
        if let Some(&eid) = self.enum_map.get(&type_ident.name) {
            self.record_def(type_ident.span, self.enum_defs[eid.0].span);
            if let Some(v_idx) = self.enum_defs[eid.0]
                .variants
                .iter()
                .position(|v| v.name == method.name)
            {
                let vspan = self.enum_defs[eid.0].variants[v_idx].span;
                self.record_def(method.span, vspan);
                let res = self.check_enum_variant_ctor(eid, v_idx, args, span, ctx);
                if !res.ty.is_error() {
                    self.maybe_hint_redundant_enum_name(eid, type_ident.span, method, expected);
                }
                return Some(res);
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
            return Some(self.check_struct_static_call(type_ident, sid, method, args, span, ctx));
        }
        if let Some(td) = self.type_map.get(&type_ident.name).cloned() {
            self.record_def(type_ident.span, td.span);
            return self.try_check_type_def_static_call(
                &type_ident.name,
                type_ident.span,
                &td,
                method,
                args,
                span,
                expected,
                ctx,
            );
        }
        if let Some(core) = self.core_exports() {
            if let Some(&sid) = core.structs.get(&type_ident.name) {
                return Some(
                    self.check_struct_static_call(type_ident, sid, method, args, span, ctx),
                );
            }
            if let Some(td) = core.types.get(&type_ident.name).cloned() {
                self.record_def(type_ident.span, td.span);
                return self.try_check_type_def_static_call(
                    &type_ident.name,
                    type_ident.span,
                    &td,
                    method,
                    args,
                    span,
                    expected,
                    ctx,
                );
            }
        }
        None
    }

    fn try_check_builtin_static_call(
        &mut self,
        type_name: &str,
        method_name: &str,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        match (type_name, method_name) {
            ("ref", "same") => Some(self.check_ref_same_call(args, span, ctx)),
            ("Ptr", "same") => Some(self.check_ptr_same_call(args, span, ctx)),
            ("ref", "new") => Some(self.check_ref_new_call(false, args, span, ctx)),
            ("ref", "try_new") => Some(self.check_ref_new_call(true, args, span, ctx)),
            ("Atomic", "new") => Some(self.check_atomic_new_call(args, span, ctx)),
            ("Lock", "new") => Some(self.check_lock_new_call(args, span, ctx)),
            ("f64", "from_bits") => {
                Some(self.check_float_from_bits_call(FloatKind::F64, args, span, ctx))
            }
            ("f32", "from_bits") => {
                Some(self.check_float_from_bits_call(FloatKind::F32, args, span, ctx))
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn try_check_type_def_static_call(
        &mut self,
        type_name: &str,
        qual_span: Span,
        td: &super::context::TypeDefInfo,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> Option<HirExpr> {
        let target_owner = if let Some(did) = td.distinct_id {
            Some(TypeOwner::Distinct(did))
        } else {
            match td.base_ty.peel_alias() {
                Type::Struct(sid) => Some(TypeOwner::Struct(*sid)),
                Type::Enum(eid) => Some(TypeOwner::Enum(*eid)),
                Type::Distinct(did) => Some(TypeOwner::Distinct(*did)),
                _ => None,
            }
        };
        if let Some(TypeOwner::Enum(eid)) = target_owner
            && let Some(v_idx) = self.enum_defs[eid.0]
                .variants
                .iter()
                .position(|v| v.name == method.name)
        {
            let vspan = self.enum_defs[eid.0].variants[v_idx].span;
            self.record_def(method.span, vspan);
            let res = self.check_enum_variant_ctor(eid, v_idx, args, span, ctx);
            if !res.ty.is_error() {
                self.maybe_hint_redundant_enum_name(eid, qual_span, method, expected);
            }
            return Some(res);
        }
        let owner = target_owner?;
        let Some(&fid) = self.method_map.get(&(owner, method.name.clone())) else {
            self.errors.push(
                SemaError::new(
                    format!("`{type_name}` has no function named `{}`", method.name),
                    method.span,
                )
                .with_fix(format!(
                    "define `fn {}(...)` inside `impl {type_name}`",
                    method.name
                )),
            );
            self.mark_call_args_used(args, ctx);
            return Some(hir_error(span));
        };
        Some(self.check_associated_fn_call(type_name, method, fid, args, span, ctx))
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
        self.record_def(method.span, sig.span);
        if sig.pkg != self.active_pkg_prefix() && sig.vis != denim_syntax::ast::Visibility::Pub {
            self.errors.push(
                SemaError::new(
                    format!("function `{type_name}.{}` is private", method.name),
                    method.span,
                )
                .with_fix(format!(
                    "mark `fn {}` as `pub fn` in its package",
                    method.name
                )),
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
        if sig.is_generic_template {
            // `Pair.new(1, 2)`: the arguments decide what `Pair[...]` would have said.
            return self.check_generic_associated_fn_call(
                type_name,
                method,
                fid,
                &[],
                &[],
                args,
                span,
                ctx,
            );
        }
        if sig.is_unsafe {
            self.require_unsafe(&format!("calling `unsafe fn {}`", sig.name), span, ctx);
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

    fn check_struct_static_call(
        &mut self,
        type_ident: &Ident,
        sid: crate::StructId,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        self.record_def(type_ident.span, self.struct_defs[sid.0].span);
        let Some(&fid) = self
            .method_map
            .get(&(TypeOwner::Struct(sid), method.name.clone()))
        else {
            let define = format!(
                "define `fn {}(...)` inside `struct {}`",
                method.name, type_ident.name
            );
            let hint = if method.name == "new" {
                self.how_to_make(&Type::Struct(sid)).unwrap_or(define)
            } else {
                define
            };
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` has no function named `{}`",
                        type_ident.name, method.name
                    ),
                    method.span,
                )
                .with_fix(hint),
            );
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        };
        self.check_associated_fn_call(&type_ident.name, method, fid, args, span, ctx)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_generic_type_ref_call(
        &mut self,
        ty_expr: &TypeExpr,
        qual_span: Span,
        method: &Ident,
        fn_type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&Type>,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let resolved = self.resolve_type(ty_expr);
        if resolved.is_error() {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        }
        let type_name = self.type_name(&resolved);
        match resolved.peel_alias().clone() {
            Type::Enum(eid) => {
                if let Some(v_idx) = self.enum_defs[eid.0]
                    .variants
                    .iter()
                    .position(|v| v.name == method.name)
                {
                    let vspan = self.enum_defs[eid.0].variants[v_idx].span;
                    self.record_def(method.span, vspan);
                    let res = self.check_enum_variant_ctor(eid, v_idx, args, span, ctx);
                    if !res.ty.is_error() {
                        self.maybe_hint_redundant_enum_name(eid, qual_span, method, expected);
                    }
                    return res;
                }
                let owner = TypeOwner::Enum(eid);
                if let Some((tmpl_owner, owner_bindings)) = self.owner_type_bindings(owner)
                    && let Some(&fid) = self.method_map.get(&(tmpl_owner, method.name.clone()))
                {
                    return self.check_generic_associated_fn_call(
                        &type_name,
                        method,
                        fid,
                        &owner_bindings,
                        fn_type_args,
                        args,
                        span,
                        ctx,
                    );
                }
            }
            Type::Struct(sid) => {
                let owner = TypeOwner::Struct(sid);
                if let Some((tmpl_owner, owner_bindings)) = self.owner_type_bindings(owner)
                    && let Some(&fid) = self.method_map.get(&(tmpl_owner, method.name.clone()))
                {
                    return self.check_generic_associated_fn_call(
                        &type_name,
                        method,
                        fid,
                        &owner_bindings,
                        fn_type_args,
                        args,
                        span,
                        ctx,
                    );
                }
            }
            _ => {}
        }
        self.mark_call_args_used(args, ctx);
        let mut err = SemaError::new(
            format!("`{type_name}` has no associated function `{}`", method.name),
            method.span,
        );
        if method.name == "new" {
            let head = type_name.split('[').next().unwrap_or_default();
            if matches!(resolved, Type::Lock(_) | Type::Atomic(_))
                && let [arg] = args
            {
                let text = self.argument_text(&arg.value);
                err = err.with_fix(format!(
                    "drop the type arguments: write `{head}.new({text})`"
                ));
            } else if let Some(hint) = self.how_to_call(head, Some(&resolved), args) {
                err = err.with_fix(hint);
            }
        }
        self.errors.push(err);
        hir_error(span)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_generic_associated_fn_call(
        &mut self,
        type_name: &str,
        method: &Ident,
        fid: FnId,
        owner_bindings: &[(crate::types::TypeParamId, Type)],
        explicit_fn_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let sig = self.fn_sigs[fid.0].clone();
        self.record_def(method.span, sig.span);
        if sig.pkg != self.active_pkg_prefix() && sig.vis != denim_syntax::ast::Visibility::Pub {
            self.errors.push(
                SemaError::new(
                    format!("function `{type_name}.{}` is private", method.name),
                    method.span,
                )
                .with_fix(format!(
                    "mark `fn {}` as `pub fn` in its package",
                    method.name
                )),
            );
            return hir_error(span);
        }
        if sig.receiver.is_some() {
            self.errors.push(SemaError::new(
                format!(
                    "`{type_name}.{}` needs a `{type_name}` value to run on",
                    method.name
                ),
                method.span,
            ));
            return hir_error(span);
        }
        let explicit: Vec<Type> = explicit_fn_args
            .iter()
            .map(|t| self.resolve_type(t))
            .collect();
        if explicit.iter().any(Type::is_error) {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        }
        if sig.is_unsafe {
            self.require_unsafe(&format!("calling `unsafe fn {}`", sig.name), span, ctx);
        }
        let mut type_params = sig.type_params.clone();
        let mut owner_bindings = owner_bindings.to_vec();
        let mut callee_name = sig.name.clone();
        if owner_bindings.is_empty()
            && let Some((_, owner_params)) =
                sig.owner.and_then(|owner| self.owner_type_bindings(owner))
        {
            let owner_params: Vec<_> = owner_params.into_iter().map(|(id, _)| id).collect();
            callee_name = format!("{type_name}.{}", method.name);
            let mut all_params = owner_params.clone();
            all_params.extend(&type_params);
            let Some(from_args) = self.type_args_from_call_args(
                &callee_name,
                &all_params,
                &[],
                &sig.params,
                args,
                span,
                ctx,
            ) else {
                self.mark_call_args_used(args, ctx);
                return hir_error(span);
            };
            if owner_params.iter().all(|id| from_args.contains_key(id)) {
                type_params = all_params;
            } else if let Some(bindings) =
                self.type_args_from_first_use(&callee_name, span, &owner_params, from_args)
            {
                owner_bindings = bindings;
            } else {
                self.mark_call_args_used(args, ctx);
                return hir_error(span);
            }
        }
        let err_before = self.errors.len();
        let resolved = self.resolve_generic_call_sig(
            &callee_name,
            &type_params,
            &owner_bindings,
            &explicit,
            &sig.params,
            &sig.return_type,
            args,
            span,
            ctx,
        );
        self.note_first_use_in_refused_call(err_before, span);
        let Some((subst, subst_params, ret_ty)) = resolved else {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        };
        let prev_suppress = self.suppress_lit_conv_hint;
        if explicit.is_empty() {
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

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_owner_method_call_generic(
        &mut self,
        owner: TypeOwner,
        owner_name: &str,
        hir_recv: HirExpr,
        recv_span: Span,
        method: &Ident,
        explicit_fn_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let (lookup_owner, owner_bindings) = self
            .owner_type_bindings(owner)
            .unwrap_or((owner, Vec::new()));
        if let Some(&fid) = self.method_map.get(&(lookup_owner, method.name.clone())) {
            let sig = self.fn_sigs[fid.0].clone();
            if sig.is_generic_template || !owner_bindings.is_empty() {
                self.record_def(method.span, sig.span);
                if sig.pkg != self.active_pkg_prefix()
                    && sig.vis != denim_syntax::ast::Visibility::Pub
                {
                    self.errors.push(
                        SemaError::new(
                            format!("method `{}` on `{owner_name}` is private", method.name),
                            method.span,
                        )
                        .with_fix(format!(
                            "mark `fn {}` as `pub fn` in its package",
                            method.name
                        )),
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
                    self.errors.push(*err);
                }
                if recv.mutable {
                    self.mark_capture_mutated(&hir_recv, ctx);
                }
                if sig.is_unsafe {
                    self.require_unsafe(&format!("calling `unsafe fn {}`", sig.name), span, ctx);
                }
                let explicit: Vec<Type> = explicit_fn_args
                    .iter()
                    .map(|t| self.resolve_type(t))
                    .collect();
                if explicit.iter().any(Type::is_error) {
                    self.mark_call_args_used(args, ctx);
                    return hir_error(span);
                }
                let Some((subst, subst_params, ret_ty)) = self.resolve_generic_call_sig(
                    &sig.name,
                    &sig.type_params,
                    &owner_bindings,
                    &explicit,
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
                if explicit.is_empty() {
                    self.suppress_lit_conv_hint = true;
                }
                let err_before = self.errors.len();
                let mut hir_args = self.check_writer_interp_arg(
                    &sig.name,
                    true,
                    &subst_params,
                    &ret_ty,
                    args,
                    span,
                    ctx,
                );
                let owner_params: Vec<_> = owner_bindings.iter().map(|(id, _)| *id).collect();
                self.note_first_use_of_type_args(
                    err_before,
                    &hir_recv,
                    &owner_params,
                    &sig.params,
                    args,
                    ctx,
                );
                self.suppress_lit_conv_hint = prev_suppress;
                self.mark_closures_returning_type_param(&sig.params, &mut hir_args);
                let type_args: Vec<Type> = subst.into_iter().map(|(_, t)| t).collect();
                return HirExpr {
                    kind: HirExprKind::MethodCall {
                        receiver: Box::new(hir_recv),
                        method: HirMethod::UserGeneric {
                            fn_id: fid,
                            type_args,
                        },
                        args: hir_args,
                    },
                    ty: ret_ty,
                    span,
                };
            }
        }
        self.check_owner_method_call(
            owner, owner_name, hir_recv, recv_span, method, args, span, ctx,
        )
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
            self.record_def(method.span, sig.span);
            if sig.pkg != self.active_pkg_prefix() && sig.vis != denim_syntax::ast::Visibility::Pub
            {
                self.errors.push(
                    SemaError::new(
                        format!("method `{}` on `{owner_name}` is private", method.name),
                        method.span,
                    )
                    .with_fix(format!(
                        "mark `fn {}` as `pub fn` in its package",
                        method.name
                    )),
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
                let mut err = *err;
                if err.hint.is_none() {
                    err = err.with_hint(format!(
                        "method `{}` changes `self` and needs `mut self`",
                        method.name
                    ));
                }
                self.errors.push(err);
            }
            if recv.mutable {
                self.mark_capture_mutated(&hir_recv, ctx);
            }
            if sig.is_unsafe {
                self.require_unsafe(&format!("calling `unsafe fn {}`", sig.name), span, ctx);
            }

            let hir_args = self.check_writer_interp_arg(
                &sig.name,
                true,
                &sig.params,
                &sig.return_type,
                args,
                span,
                ctx,
            );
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
                .map(|(i, p)| ParamSig::plain(p.mode, format!("arg{i}"), p.ty.clone(), field_span))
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
            self.mark_call_args_used(args, ctx);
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
            let err = SemaError::new(
                format!("`{ty_name}` has no method `{}`", method.name),
                method.span,
            );
            let err = match (&hir_recv.ty, method.name.as_str()) {
                (Type::List(_), "extend") => err
                    .with_code_fix(method.span, "append")
                    .with_hint("`append` adds every element of another list or view"),
                (Type::String, "raw_str" | "utf8") => err.with_hint(format!(
                    "`{}` is for bytes (`[]u8`); a `string` already is text, so use it as it is",
                    method.name
                )),
                _ => err,
            };
            self.errors.push(err);
        }
    }
}
