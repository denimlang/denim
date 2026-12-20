//! Custom `fn eq(self, other: Self) -> bool` lookup, signature validation, and purity checks.

use std::collections::HashSet;

use denim_syntax::ast::ParamMode;

use crate::diagnostic::SemaError;
use crate::hir::HirFn;
use crate::types::{EnumId, FnId, StructId, Type, TypeOwner};

use super::Checker;
use super::context::FnSigInfo;
use super::purity::PureMethodPolicy;

const EQ_PURITY_POLICY: PureMethodPolicy = PureMethodPolicy {
    reject_fn_calls: true,
    cap_desc: "a capability or I/O",
    direct_prefix: "`eq` must be pure and cannot use",
    direct_fix: "remove capabilities, I/O, globals, `Lock`, `Atomic`, and `fn(...)` calls from `eq`",
    callee_prefix: "`eq` must be pure and cannot call",
    callee_fix: "call only pure functions inside `eq`",
};

impl<'a> Checker<'a> {
    fn param_matches_eq_owner(&self, owner: TypeOwner, param_ty: &Type) -> bool {
        let peeled = param_ty.peel_alias();
        if *peeled == Self::owner_type(owner) {
            return true;
        }
        match (owner, peeled) {
            (TypeOwner::Struct(tmpl_sid), Type::Struct(param_sid)) => {
                let tps = &self.struct_defs[tmpl_sid.0].type_params;
                if tps.is_empty() {
                    return false;
                }
                let Some((tid, args)) = &self.struct_defs[param_sid.0].template else {
                    return false;
                };
                *tid == tmpl_sid
                    && args.len() == tps.len()
                    && args.iter().zip(tps.iter()).all(
                        |(arg, tp)| matches!(arg.peel_alias(), Type::TypeParam { id, .. } if id == tp),
                    )
            }
            (TypeOwner::Enum(tmpl_eid), Type::Enum(param_eid)) => {
                let tps = &self.enum_defs[tmpl_eid.0].type_params;
                if tps.is_empty() {
                    return false;
                }
                let Some((tid, args)) = &self.enum_defs[param_eid.0].template else {
                    return false;
                };
                *tid == tmpl_eid
                    && args.len() == tps.len()
                    && args.iter().zip(tps.iter()).all(
                        |(arg, tp)| matches!(arg.peel_alias(), Type::TypeParam { id, .. } if id == tp),
                    )
            }
            _ => false,
        }
    }

    pub(super) fn is_eq_fn_sig(&self, sig: &FnSigInfo) -> bool {
        let Some(owner) = sig.owner else {
            return false;
        };
        if !matches!(
            owner,
            TypeOwner::Struct(_) | TypeOwner::Enum(_) | TypeOwner::Distinct(_)
        ) {
            return false;
        }
        sig.name == "eq"
            && sig.type_params.is_empty()
            && sig.receiver.is_some_and(|r| r.mode == ParamMode::Read)
            && sig.params.len() == 1
            && sig.params[0].mode == ParamMode::Read
            && self.param_matches_eq_owner(owner, &sig.params[0].ty)
            && *sig.return_type.peel_alias() == Type::Bool
    }

    /// Populates `eq_fn` on `struct_defs`, `enum_defs`, and `distinct_defs` from resolved `impl` methods.
    pub(super) fn populate_eq_fns(&mut self) {
        for idx in 0..self.struct_defs.len() {
            if self.struct_defs[idx].template.is_some() {
                continue;
            }
            let sid = StructId(idx);
            if let Some(&fid) = self
                .method_map
                .get(&(TypeOwner::Struct(sid), "eq".to_string()))
                && self.is_eq_fn_sig(&self.fn_sigs[fid.0])
            {
                self.struct_defs[idx].eq_fn = Some(fid);
            }
        }
        for idx in 0..self.struct_defs.len() {
            if self.struct_defs[idx].eq_fn.is_none()
                && let Some((tmpl_sid, _)) = self.struct_defs[idx].template
            {
                self.struct_defs[idx].eq_fn = self.struct_defs[tmpl_sid.0].eq_fn;
            }
        }
        for idx in 0..self.enum_defs.len() {
            if self.enum_defs[idx].template.is_some() {
                continue;
            }
            let eid = EnumId(idx);
            if let Some(&fid) = self
                .method_map
                .get(&(TypeOwner::Enum(eid), "eq".to_string()))
                && self.is_eq_fn_sig(&self.fn_sigs[fid.0])
            {
                self.enum_defs[idx].eq_fn = Some(fid);
            }
        }
        for idx in 0..self.enum_defs.len() {
            if self.enum_defs[idx].eq_fn.is_none()
                && let Some((tmpl_eid, _)) = self.enum_defs[idx].template
            {
                self.enum_defs[idx].eq_fn = self.enum_defs[tmpl_eid.0].eq_fn;
            }
        }
        for idx in 0..self.distinct_defs.len() {
            let did = crate::types::DistinctId(idx);
            if let Some(&fid) = self
                .method_map
                .get(&(TypeOwner::Distinct(did), "eq".to_string()))
                && self.is_eq_fn_sig(&self.fn_sigs[fid.0])
            {
                self.distinct_defs[idx].eq_fn = Some(fid);
            }
        }
    }

    /// Returns the custom `eq` method for `ty` if one is defined directly on `ty`
    /// (or on its template / base distinct type).
    pub(super) fn find_user_eq_fn(&self, ty: &Type) -> Option<FnId> {
        let mut cur = ty.peel_alias();
        loop {
            match cur {
                Type::Struct(sid) => {
                    let s = self.struct_defs.get(sid.0)?;
                    if let Some(fid) = s.eq_fn {
                        return Some(fid);
                    }
                    if let Some((tid, _)) = s.template {
                        return self.struct_defs.get(tid.0).and_then(|t| t.eq_fn);
                    }
                    return None;
                }
                Type::Enum(eid) => {
                    let e = self.enum_defs.get(eid.0)?;
                    if let Some(fid) = e.eq_fn {
                        return Some(fid);
                    }
                    if let Some((tid, _)) = e.template {
                        return self.enum_defs.get(tid.0).and_then(|t| t.eq_fn);
                    }
                    return None;
                }
                Type::Distinct(did) => {
                    let d = self.distinct_defs.get(did.0)?;
                    if let Some(fid) = d.eq_fn {
                        return Some(fid);
                    }
                    cur = d.base_ty.peel_alias();
                }
                _ => return None,
            }
        }
    }

    /// Collects every custom `eq` function that comparing two values of `ty` with `==` can invoke.
    pub(super) fn collect_eq_fns_in_type(&self, ty: &Type, out: &mut Vec<FnId>) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.collect_eq_fns_in_type_inner(ty, &mut vs, &mut ve, out);
    }

    fn collect_eq_fns_in_type_inner(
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
                if let Some(fid) = self.find_user_eq_fn(ty) {
                    out.push(fid);
                    return;
                }
                if let Some(s) = self.struct_defs.get(sid.0) {
                    for f in &s.fields {
                        self.collect_eq_fns_in_type_inner(&f.ty, vs, ve, out);
                    }
                }
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) {
                    return;
                }
                if let Some(fid) = self.find_user_eq_fn(ty) {
                    out.push(fid);
                    return;
                }
                if let Some(e) = self.enum_defs.get(eid.0) {
                    for v in &e.variants {
                        for f in &v.fields {
                            self.collect_eq_fns_in_type_inner(&f.ty, vs, ve, out);
                        }
                    }
                }
            }
            Type::Distinct(did) => {
                if let Some(d) = self.distinct_defs.get(did.0) {
                    if let Some(fid) = d.eq_fn {
                        out.push(fid);
                        return;
                    }
                    self.collect_eq_fns_in_type_inner(&d.base_ty, vs, ve, out);
                }
            }
            Type::Option(inner)
            | Type::List(inner)
            | Type::View(inner)
            | Type::Array { elem: inner, .. }
            | Type::Ref(inner)
            | Type::Ptr(inner)
            | Type::MutPtr(inner) => {
                self.collect_eq_fns_in_type_inner(inner, vs, ve, out);
            }
            Type::Result { ok, err } => {
                self.collect_eq_fns_in_type_inner(ok, vs, ve, out);
                self.collect_eq_fns_in_type_inner(err, vs, ve, out);
            }
            _ => {}
        }
    }

    fn owner_display_for_eq(&self, owner: TypeOwner) -> String {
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

    /// Validates signatures and purity of all user-defined `fn eq(...)` methods.
    pub(super) fn check_eq_methods(&mut self, hir_fns: &[HirFn]) {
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
            if sig.name != "eq" || self.is_eq_fn_sig(sig) {
                continue;
            }
            let owner_name = self.owner_display_for_eq(owner);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`eq` on `{owner_name}` must have signature `fn eq(self, other: {owner_name}) -> bool`"
                    ),
                    f.span,
                )
                .with_fix(format!(
                    "write `fn eq(self, other: {owner_name}) -> bool` without extra type parameters or `mut`/`own`"
                )),
            );
        }

        self.check_pure_methods(hir_fns, &EQ_PURITY_POLICY, |checker, fid| {
            checker.is_eq_fn_sig(&checker.fn_sigs[fid.0])
        });
    }
}
