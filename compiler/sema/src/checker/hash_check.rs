//! Custom `fn hash(self, mut h: Hasher)` lookup, signature validation, purity, and `Key` hash dispatch.

use std::collections::HashSet;

use denim_syntax::Span;
use denim_syntax::ast::{CallArg, Ident, ParamMode};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirFn, HirMethod};
use crate::types::{DistinctId, EnumId, FnId, StructId, Type, TypeOwner};

use super::Checker;
use super::context::{FnContext, FnSigInfo, ParamSig};
use super::expr::hir_error;
use super::purity::PureMethodPolicy;

const HASH_PURITY_POLICY: PureMethodPolicy = PureMethodPolicy {
    reject_fn_calls: true,
    cap_desc: "a capability or I/O",
    direct_prefix: "`hash` must be pure and cannot use",
    direct_fix: "remove capabilities, I/O, globals, `Lock`, `Atomic`, and `fn(...)` calls from `hash`",
    callee_prefix: "`hash` must be pure and cannot call",
    callee_fix: "call only pure functions inside `hash`",
};

impl<'a> Checker<'a> {
    pub(super) fn is_hasher_type(&self, ty: &Type) -> bool {
        matches!(
            ty.peel_alias(),
            Type::Struct(sid)
                if self.struct_defs.get(sid.0).is_some_and(|s| {
                    s.pkg.as_deref() == Some("std_core") && s.name == "Hasher"
                })
        )
    }

    pub(super) fn is_hash_fn_sig(&self, sig: &FnSigInfo) -> bool {
        let Some(owner) = sig.owner else {
            return false;
        };
        if !matches!(
            owner,
            TypeOwner::Struct(_) | TypeOwner::Enum(_) | TypeOwner::Distinct(_)
        ) {
            return false;
        }
        sig.name == "hash"
            && sig.type_params.is_empty()
            && sig.receiver.is_some_and(|r| r.mode == ParamMode::Read)
            && sig.params.len() == 1
            && sig.params[0].mode == ParamMode::Mut
            && self.is_hasher_type(&sig.params[0].ty)
            && *sig.return_type.peel_alias() == Type::Void
    }

    /// Populates `hash_fn` on `struct_defs`, `enum_defs`, and `distinct_defs` from resolved methods.
    pub(super) fn populate_hash_fns(&mut self) {
        for idx in 0..self.struct_defs.len() {
            if self.struct_defs[idx].template.is_some() {
                continue;
            }
            let sid = StructId(idx);
            if let Some(&fid) = self
                .method_map
                .get(&(TypeOwner::Struct(sid), "hash".to_string()))
                && self.is_hash_fn_sig(&self.fn_sigs[fid.0])
            {
                self.struct_defs[idx].hash_fn = Some(fid);
            }
        }
        for idx in 0..self.struct_defs.len() {
            if self.struct_defs[idx].hash_fn.is_none()
                && let Some((tmpl_sid, _)) = self.struct_defs[idx].template
            {
                self.struct_defs[idx].hash_fn = self.struct_defs[tmpl_sid.0].hash_fn;
            }
        }
        for idx in 0..self.enum_defs.len() {
            if self.enum_defs[idx].template.is_some() {
                continue;
            }
            let eid = EnumId(idx);
            if let Some(&fid) = self
                .method_map
                .get(&(TypeOwner::Enum(eid), "hash".to_string()))
                && self.is_hash_fn_sig(&self.fn_sigs[fid.0])
            {
                self.enum_defs[idx].hash_fn = Some(fid);
            }
        }
        for idx in 0..self.enum_defs.len() {
            if self.enum_defs[idx].hash_fn.is_none()
                && let Some((tmpl_eid, _)) = self.enum_defs[idx].template
            {
                self.enum_defs[idx].hash_fn = self.enum_defs[tmpl_eid.0].hash_fn;
            }
        }
        for idx in 0..self.distinct_defs.len() {
            let did = DistinctId(idx);
            if let Some(&fid) = self
                .method_map
                .get(&(TypeOwner::Distinct(did), "hash".to_string()))
                && self.is_hash_fn_sig(&self.fn_sigs[fid.0])
            {
                self.distinct_defs[idx].hash_fn = Some(fid);
            }
        }
    }

    /// Returns the custom `hash` method for `ty` if one is defined directly on `ty`
    /// (or on its template / base distinct type).
    pub(super) fn find_user_hash_fn(&self, ty: &Type) -> Option<FnId> {
        let mut cur = ty.peel_alias();
        loop {
            match cur {
                Type::Struct(sid) => {
                    let s = self.struct_defs.get(sid.0)?;
                    if let Some(fid) = s.hash_fn {
                        return Some(fid);
                    }
                    if let Some((tid, _)) = s.template {
                        return self.struct_defs.get(tid.0).and_then(|t| t.hash_fn);
                    }
                    return None;
                }
                Type::Enum(eid) => {
                    let e = self.enum_defs.get(eid.0)?;
                    if let Some(fid) = e.hash_fn {
                        return Some(fid);
                    }
                    if let Some((tid, _)) = e.template {
                        return self.enum_defs.get(tid.0).and_then(|t| t.hash_fn);
                    }
                    return None;
                }
                Type::Distinct(did) => {
                    let d = self.distinct_defs.get(did.0)?;
                    if let Some(fid) = d.hash_fn {
                        return Some(fid);
                    }
                    cur = d.base_ty.peel_alias();
                }
                _ => return None,
            }
        }
    }

    /// Collects every custom `hash` function that calling `x.hash(mut h)` on `ty` can invoke.
    pub(super) fn collect_hash_fns_in_type(&self, ty: &Type, out: &mut Vec<FnId>) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.collect_hash_fns_in_type_inner(ty, &mut vs, &mut ve, out);
    }

    fn collect_hash_fns_in_type_inner(
        &self,
        ty: &Type,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
        out: &mut Vec<FnId>,
    ) {
        match ty.peel_alias() {
            Type::Struct(sid) => {
                if !vs.insert(*sid) {
                    return;
                }
                if let Some(fid) = self.find_user_hash_fn(ty) {
                    out.push(fid);
                    return;
                }
                if let Some(s) = self.struct_defs.get(sid.0) {
                    for f in &s.fields {
                        self.collect_hash_fns_in_type_inner(&f.ty, vs, ve, out);
                    }
                }
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) {
                    return;
                }
                if let Some(fid) = self.find_user_hash_fn(ty) {
                    out.push(fid);
                    return;
                }
                if let Some(e) = self.enum_defs.get(eid.0) {
                    for v in &e.variants {
                        for f in &v.fields {
                            self.collect_hash_fns_in_type_inner(&f.ty, vs, ve, out);
                        }
                    }
                }
            }
            Type::Distinct(did) => {
                if let Some(d) = self.distinct_defs.get(did.0) {
                    if let Some(fid) = d.hash_fn {
                        out.push(fid);
                        return;
                    }
                    self.collect_hash_fns_in_type_inner(&d.base_ty, vs, ve, out);
                }
            }
            Type::Option(inner)
            | Type::List(inner)
            | Type::View(inner)
            | Type::Array { elem: inner, .. }
            | Type::Ref(inner)
            | Type::Ptr(inner)
            | Type::MutPtr(inner) => {
                self.collect_hash_fns_in_type_inner(inner, vs, ve, out);
            }
            Type::Result { ok, err } => {
                self.collect_hash_fns_in_type_inner(ok, vs, ve, out);
                self.collect_hash_fns_in_type_inner(err, vs, ve, out);
            }
            _ => {}
        }
    }

    fn owner_display_for_hash(&self, owner: TypeOwner) -> String {
        match owner {
            TypeOwner::Struct(sid) => {
                let s = &self.struct_defs[sid.0];
                if s.type_params.is_empty() {
                    s.name.clone()
                } else {
                    let tps: Vec<&str> = s
                        .type_params
                        .iter()
                        .map(|tp| self.type_params[tp.0].name.as_str())
                        .collect();
                    format!("{}[{}]", s.name, tps.join(", "))
                }
            }
            TypeOwner::Enum(eid) => {
                let e = &self.enum_defs[eid.0];
                if e.type_params.is_empty() {
                    e.name.clone()
                } else {
                    let tps: Vec<&str> = e
                        .type_params
                        .iter()
                        .map(|tp| self.type_params[tp.0].name.as_str())
                        .collect();
                    format!("{}[{}]", e.name, tps.join(", "))
                }
            }
            TypeOwner::Distinct(did) => self.distinct_defs[did.0].name.clone(),
            _ => self.type_name(&Self::owner_type(owner)),
        }
    }

    /// Validates signatures and purity of all user-defined `fn hash(...)` methods.
    pub(super) fn check_hash_methods(&mut self, hir_fns: &[HirFn]) {
        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_"))
                || f.instantiated_from.is_some()
            {
                continue;
            }
            let sig = &self.fn_sigs[f.id.0];
            let Some(owner @ (TypeOwner::Struct(_) | TypeOwner::Enum(_) | TypeOwner::Distinct(_))) =
                sig.owner
            else {
                continue;
            };
            if sig.name != "hash" || self.is_hash_fn_sig(sig) {
                continue;
            }
            let owner_name = self.owner_display_for_hash(owner);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`hash` on `{owner_name}` must have signature `fn hash(self, mut h: Hasher)`"
                    ),
                    f.span,
                )
                .with_fix(
                    "write `fn hash(self, mut h: Hasher)` returning `void` without extra type parameters",
                ),
            );
        }

        self.check_pure_methods(hir_fns, &HASH_PURITY_POLICY, |checker, fid| {
            checker.is_hash_fn_sig(&checker.fn_sigs[fid.0])
        });
    }

    /// Rejects any user-defined `fn hash(self, mut h: Hasher)` that allocates.
    pub(super) fn check_hash_no_alloc(
        &mut self,
        hir_fns: &[HirFn],
        allocating_fns: &HashSet<FnId>,
    ) {
        let mut reported = HashSet::new();
        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
                continue;
            }
            if !self.is_hash_fn_sig(&self.fn_sigs[f.id.0]) {
                continue;
            }
            if allocating_fns.contains(&f.id) && reported.insert((f.span.start, f.span.end)) {
                self.errors.push(
                    SemaError::new("`hash` must be pure and cannot allocate", f.span)
                        .with_fix("remove heap allocations and allocating calls from `hash`"),
                );
            }
        }
    }

    /// Type-checks `k.hash(mut h)` for any `Key` type or `Key`-bounded type parameter.
    pub(super) fn check_key_hash_method_call(
        &mut self,
        hir_recv: HirExpr,
        method: &Ident,
        args: &[CallArg],
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        if !self.check_key_bound(&hir_recv.ty, method.span) {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        }
        // Inside std.core there are no core exports yet, and `Hasher` is one of its own structs.
        // Without it `Map` would hash nothing and put every key in one chain.
        let hasher_sid = match self.core_exports() {
            Some(core) => core.structs.get("Hasher").copied(),
            None => self.struct_map.get("Hasher").copied(),
        };
        let Some(hasher_sid) = hasher_sid else {
            self.mark_call_args_used(args, ctx);
            return hir_error(span);
        };
        let params = [ParamSig::plain(
            ParamMode::Mut,
            "h".to_string(),
            Type::Struct(hasher_sid),
            method.span,
        )];
        let hir_args = self.check_call_args("hash", &params, args, span, ctx);
        HirExpr {
            kind: HirExprKind::MethodCall {
                receiver: Box::new(hir_recv),
                method: HirMethod::KeyHash,
                args: hir_args,
            },
            ty: Type::Void,
            span,
        }
    }
}
