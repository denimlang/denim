//! Custom `drop`, `clone`, and `try_clone` lookup, signature validation, and clonability checks.

use std::collections::HashSet;

use denim_syntax::Span;
use denim_syntax::ast::ParamMode;

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirFn, HirMethod};
use crate::types::{EnumId, FnId, StructId, Type, TypeOwner};

use super::Checker;
use super::context::FnSigInfo;

impl<'a> Checker<'a> {
    fn type_matches_drop_clone_owner(&self, owner: TypeOwner, ty: &Type) -> bool {
        let peeled = ty.peel_alias();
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

    fn is_alloc_error_ty(&self, ty: &Type) -> bool {
        matches!(
            ty.peel_alias(),
            Type::Enum(eid)
                if self.enum_defs[eid.0].name == "AllocError"
                    && self.enum_defs[eid.0].pkg.is_none()
        )
    }

    pub(super) fn is_drop_fn_sig(&self, sig: &FnSigInfo) -> bool {
        let Some(owner) = sig.owner else {
            return false;
        };
        if !matches!(owner, TypeOwner::Struct(_) | TypeOwner::Enum(_)) {
            return false;
        }
        sig.name == "drop"
            && sig.type_params.is_empty()
            && sig.receiver.is_some_and(|r| r.mode == ParamMode::Mut)
            && sig.params.is_empty()
            && *sig.return_type.peel_alias() == Type::Void
    }

    pub(super) fn is_clone_fn_sig(&self, sig: &FnSigInfo) -> bool {
        let Some(owner) = sig.owner else {
            return false;
        };
        if !matches!(owner, TypeOwner::Struct(_) | TypeOwner::Enum(_)) {
            return false;
        }
        sig.name == "clone"
            && sig.type_params.is_empty()
            && sig.receiver.is_some_and(|r| r.mode == ParamMode::Read)
            && sig.params.is_empty()
            && self.type_matches_drop_clone_owner(owner, &sig.return_type)
    }

    pub(super) fn is_try_clone_fn_sig(&self, sig: &FnSigInfo) -> bool {
        let Some(owner) = sig.owner else {
            return false;
        };
        if !matches!(owner, TypeOwner::Struct(_) | TypeOwner::Enum(_)) {
            return false;
        }
        if sig.name != "try_clone"
            || !sig.type_params.is_empty()
            || !sig.receiver.is_some_and(|r| r.mode == ParamMode::Read)
            || !sig.params.is_empty()
        {
            return false;
        }
        let Type::Result { ok, err } = sig.return_type.peel_alias() else {
            return false;
        };
        self.type_matches_drop_clone_owner(owner, ok) && self.is_alloc_error_ty(err)
    }

    pub(super) fn is_drop_or_clone_fn_sig(&self, sig: &FnSigInfo) -> bool {
        self.is_drop_fn_sig(sig) || self.is_clone_fn_sig(sig) || self.is_try_clone_fn_sig(sig)
    }

    /// Populates `drop_fn`, `clone_fn`, `try_clone_fn`, and `is_resource` from resolved methods.
    pub(super) fn populate_drop_and_clone_fns(&mut self) {
        for idx in 0..self.struct_defs.len() {
            if self.struct_defs[idx].template.is_some() {
                continue;
            }
            let owner = TypeOwner::Struct(StructId(idx));
            if let Some(&fid) = self.method_map.get(&(owner, "drop".to_string()))
                && self.is_drop_fn_sig(&self.fn_sigs[fid.0])
            {
                self.struct_defs[idx].drop_fn = Some(fid);
                self.struct_defs[idx].is_resource = true;
            }
            if let Some(&fid) = self.method_map.get(&(owner, "clone".to_string()))
                && self.is_clone_fn_sig(&self.fn_sigs[fid.0])
            {
                self.struct_defs[idx].clone_fn = Some(fid);
            }
            if let Some(&fid) = self.method_map.get(&(owner, "try_clone".to_string()))
                && self.is_try_clone_fn_sig(&self.fn_sigs[fid.0])
            {
                self.struct_defs[idx].try_clone_fn = Some(fid);
            }
        }
        for idx in 0..self.struct_defs.len() {
            if let Some((tmpl_sid, _)) = self.struct_defs[idx].template {
                if self.struct_defs[idx].drop_fn.is_none() {
                    self.struct_defs[idx].drop_fn = self.struct_defs[tmpl_sid.0].drop_fn;
                }
                if self.struct_defs[tmpl_sid.0].is_resource {
                    self.struct_defs[idx].is_resource = true;
                }
                if self.struct_defs[idx].clone_fn.is_none() {
                    self.struct_defs[idx].clone_fn = self.struct_defs[tmpl_sid.0].clone_fn;
                }
                if self.struct_defs[idx].try_clone_fn.is_none() {
                    self.struct_defs[idx].try_clone_fn = self.struct_defs[tmpl_sid.0].try_clone_fn;
                }
            }
        }
        for idx in 0..self.enum_defs.len() {
            if self.enum_defs[idx].template.is_some() {
                continue;
            }
            let owner = TypeOwner::Enum(EnumId(idx));
            if let Some(&fid) = self.method_map.get(&(owner, "drop".to_string()))
                && self.is_drop_fn_sig(&self.fn_sigs[fid.0])
            {
                self.enum_defs[idx].drop_fn = Some(fid);
            }
            if let Some(&fid) = self.method_map.get(&(owner, "clone".to_string()))
                && self.is_clone_fn_sig(&self.fn_sigs[fid.0])
            {
                self.enum_defs[idx].clone_fn = Some(fid);
            }
            if let Some(&fid) = self.method_map.get(&(owner, "try_clone".to_string()))
                && self.is_try_clone_fn_sig(&self.fn_sigs[fid.0])
            {
                self.enum_defs[idx].try_clone_fn = Some(fid);
            }
        }
        for idx in 0..self.enum_defs.len() {
            if let Some((tmpl_eid, _)) = self.enum_defs[idx].template {
                if self.enum_defs[idx].drop_fn.is_none() {
                    self.enum_defs[idx].drop_fn = self.enum_defs[tmpl_eid.0].drop_fn;
                }
                if self.enum_defs[idx].clone_fn.is_none() {
                    self.enum_defs[idx].clone_fn = self.enum_defs[tmpl_eid.0].clone_fn;
                }
                if self.enum_defs[idx].try_clone_fn.is_none() {
                    self.enum_defs[idx].try_clone_fn = self.enum_defs[tmpl_eid.0].try_clone_fn;
                }
            }
        }
    }

    fn owner_display_for_special(&self, owner: TypeOwner) -> String {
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

    /// Validates signatures of all user-defined `drop`, `clone`, and `try_clone` methods.
    pub(super) fn check_drop_and_clone_methods(&mut self, hir_fns: &[HirFn]) {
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
            let owner_name = self.owner_display_for_special(owner);
            // A drop or a clone of a containing value runs these with nothing written.
            if sig.is_unsafe && matches!(sig.name.as_str(), "drop" | "clone" | "try_clone") {
                self.errors.push(
                    SemaError::new(
                        format!("`{}` on `{owner_name}` cannot be `unsafe`", sig.name),
                        f.span,
                    )
                    .with_fix("make it a safe `fn` with an `unsafe` block inside"),
                );
            }
            match sig.name.as_str() {
                "drop" if !self.is_drop_fn_sig(sig) => {
                    let msg = if matches!(owner, TypeOwner::Distinct(_)) {
                        format!("`drop` cannot be defined on distinct type `{owner_name}`")
                    } else {
                        format!("`drop` on `{owner_name}` must have signature `fn drop(mut self)`")
                    };
                    self.errors.push(
                        SemaError::new(msg, f.span).with_fix(
                            "write `fn drop(mut self)` with no parameters, type parameters, or return type",
                        ),
                    );
                }
                "clone" if !self.is_clone_fn_sig(sig) => {
                    let msg = if matches!(owner, TypeOwner::Distinct(_)) {
                        format!("`clone` cannot be defined on distinct type `{owner_name}`")
                    } else {
                        format!(
                            "`clone` on `{owner_name}` must have signature `fn clone(self) -> {owner_name}`"
                        )
                    };
                    self.errors.push(
                        SemaError::new(msg, f.span).with_fix(format!(
                            "write `fn clone(self) -> {owner_name}` without extra parameters or `mut`/`own`"
                        )),
                    );
                }
                "try_clone" if !self.is_try_clone_fn_sig(sig) => {
                    let msg = if matches!(owner, TypeOwner::Distinct(_)) {
                        format!("`try_clone` cannot be defined on distinct type `{owner_name}`")
                    } else {
                        format!(
                            "`try_clone` on `{owner_name}` must have signature `fn try_clone(self) -> Result[{owner_name}, AllocError]`"
                        )
                    };
                    self.errors.push(
                        SemaError::new(msg, f.span).with_fix(format!(
                            "write `fn try_clone(self) -> Result[{owner_name}, AllocError]` without extra parameters or `mut`/`own`"
                        )),
                    );
                }
                // `.clone_in(a)` always means the built-in copy, so a method of this name is dead.
                "clone_in" | "try_clone_in" if sig.receiver.is_some() => {
                    let msg = format!(
                        "a method named `{}` on `{owner_name}` is never called: `.{}()` is built in",
                        sig.name, sig.name
                    );
                    let fix = if matches!(owner, TypeOwner::Distinct(_)) {
                        "rename the method".to_string()
                    } else {
                        format!(
                            "write `fn clone(self) -> {owner_name}` to choose how it copies, which `clone_in` and the `try_` forms use, or rename the method"
                        )
                    };
                    self.errors.push(SemaError::new(msg, f.span).with_fix(fix));
                }
                _ => {}
            }
        }
    }

    /// Returns the name of a non-clonable type inside `ty` if `ty` cannot be cloned.
    pub(super) fn find_non_clonable_type(
        &self,
        ty: &Type,
        allow_ref_shallow: bool,
    ) -> Option<String> {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.find_non_clonable_inner(ty, allow_ref_shallow, &mut vs, &mut ve)
    }

    fn find_non_clonable_inner(
        &self,
        ty: &Type,
        allow_ref_shallow: bool,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> Option<String> {
        match ty.peel_alias() {
            Type::Struct(sid) => {
                if !vs.insert(*sid) {
                    return None;
                }
                let s = self.struct_defs.get(sid.0)?;
                if s.clone_fn.is_some() || s.try_clone_fn.is_some() {
                    return None;
                }
                if s.is_resource || s.drop_fn.is_some() {
                    return Some(self.type_name(ty));
                }
                for f in &s.fields {
                    if let Some(name) =
                        self.find_non_clonable_inner(&f.ty, allow_ref_shallow, vs, ve)
                    {
                        return Some(name);
                    }
                }
                None
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) {
                    return None;
                }
                let e = self.enum_defs.get(eid.0)?;
                if e.clone_fn.is_some() || e.try_clone_fn.is_some() {
                    return None;
                }
                if e.drop_fn.is_some() {
                    return Some(self.type_name(ty));
                }
                for v in &e.variants {
                    for f in &v.fields {
                        if let Some(name) =
                            self.find_non_clonable_inner(&f.ty, allow_ref_shallow, vs, ve)
                        {
                            return Some(name);
                        }
                    }
                }
                None
            }
            Type::Distinct(did) => {
                let d = self.distinct_defs.get(did.0)?;
                self.find_non_clonable_inner(&d.base_ty, allow_ref_shallow, vs, ve)
            }
            Type::Array { elem, .. }
            | Type::List(elem)
            | Type::View(elem)
            | Type::Option(elem)
            | Type::Lock(elem) => self.find_non_clonable_inner(elem, allow_ref_shallow, vs, ve),
            Type::Ref(elem) => {
                if allow_ref_shallow {
                    None
                } else {
                    self.find_non_clonable_inner(elem, false, vs, ve)
                }
            }
            Type::Result { ok, err } => self
                .find_non_clonable_inner(ok, allow_ref_shallow, vs, ve)
                .or_else(|| self.find_non_clonable_inner(err, allow_ref_shallow, vs, ve)),
            _ => None,
        }
    }

    pub(super) fn check_type_is_clonable(
        &mut self,
        ty: &Type,
        allow_ref_shallow: bool,
        span: Span,
    ) {
        let Some(non_clonable) = self.find_non_clonable_type(ty, allow_ref_shallow) else {
            return;
        };
        let outer = self.type_name(ty);
        let msg = if outer == non_clonable {
            format!(
                "cannot clone `{outer}` because it defines `drop` and has no custom `clone` method"
            )
        } else {
            format!(
                "cannot clone `{outer}` because `{non_clonable}` defines `drop` and has no custom `clone` method"
            )
        };
        // Only the package that declares a type can give it a method.
        let is_imported = non_clonable
            .split('[')
            .next()
            .is_some_and(|n| n.contains('.'));
        let fix = if is_imported {
            "pass it with `mut` or move it with `own` instead of copying it".to_string()
        } else {
            format!(
                "define `fn clone(self) -> {non_clonable}` on `{non_clonable}` or avoid cloning it"
            )
        };
        self.errors.push(SemaError::new(msg, span).with_fix(fix));
    }

    /// Collects every custom `clone` / `try_clone` function that a built-in clone method can invoke.
    pub(super) fn collect_method_clone_fns(
        &self,
        receiver: &HirExpr,
        method: &HirMethod,
        out: &mut Vec<FnId>,
    ) {
        let info = match method {
            HirMethod::ValueClone => Some((receiver.ty.clone(), false, true)),
            HirMethod::ValueTryClone => Some((receiver.ty.clone(), true, true)),
            HirMethod::CloneIn => Some((receiver.ty.clone(), false, false)),
            HirMethod::TryCloneIn => Some((receiver.ty.clone(), true, false)),
            HirMethod::ListClone
            | HirMethod::ListAppend
            | HirMethod::ListTryClone
            | HirMethod::ListTryAppend => match self.peel_distinct(&receiver.ty) {
                Type::List(el) => Some(((**el).clone(), true, true)),
                _ => None,
            },
            HirMethod::RefMakeMut => match self.peel_distinct(&receiver.ty) {
                Type::Ref(inner) => Some(((**inner).clone(), false, true)),
                _ => None,
            },
            HirMethod::RefTryMakeMut => match self.peel_distinct(&receiver.ty) {
                Type::Ref(inner) => Some(((**inner).clone(), true, true)),
                _ => None,
            },
            _ => None,
        };
        if let Some((ty, fallible, allow_ref_shallow)) = info {
            self.collect_clone_fns_in_type(&ty, fallible, allow_ref_shallow, out);
        }
    }

    /// Collects every custom `clone` / `try_clone` function that cloning `ty` can invoke.
    pub(super) fn collect_clone_fns_in_type(
        &self,
        ty: &Type,
        fallible: bool,
        allow_ref_shallow: bool,
        out: &mut Vec<FnId>,
    ) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.collect_clone_fns_inner(ty, fallible, true, allow_ref_shallow, &mut vs, &mut ve, out);
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_clone_fns_inner(
        &self,
        ty: &Type,
        fallible: bool,
        at_root: bool,
        allow_ref_shallow: bool,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
        out: &mut Vec<FnId>,
    ) {
        let prefer_try = fallible || !at_root;
        match ty.peel_alias() {
            Type::Struct(sid) => {
                if !vs.insert(*sid) {
                    return;
                }
                let Some(s) = self.struct_defs.get(sid.0) else {
                    return;
                };
                let chosen = if prefer_try {
                    s.try_clone_fn.or(s.clone_fn)
                } else {
                    s.clone_fn.or(s.try_clone_fn)
                };
                if let Some(fid) = chosen {
                    out.push(fid);
                    return;
                }
                for f in &s.fields {
                    self.collect_clone_fns_inner(
                        &f.ty,
                        fallible,
                        false,
                        allow_ref_shallow,
                        vs,
                        ve,
                        out,
                    );
                }
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) {
                    return;
                }
                let Some(e) = self.enum_defs.get(eid.0) else {
                    return;
                };
                let chosen = if prefer_try {
                    e.try_clone_fn.or(e.clone_fn)
                } else {
                    e.clone_fn.or(e.try_clone_fn)
                };
                if let Some(fid) = chosen {
                    out.push(fid);
                    return;
                }
                for v in &e.variants {
                    for f in &v.fields {
                        self.collect_clone_fns_inner(
                            &f.ty,
                            fallible,
                            false,
                            allow_ref_shallow,
                            vs,
                            ve,
                            out,
                        );
                    }
                }
            }
            Type::Distinct(did) => {
                if let Some(d) = self.distinct_defs.get(did.0) {
                    self.collect_clone_fns_inner(
                        &d.base_ty,
                        fallible,
                        at_root,
                        allow_ref_shallow,
                        vs,
                        ve,
                        out,
                    );
                }
            }
            Type::Array { elem, .. } | Type::List(elem) | Type::View(elem) | Type::Option(elem) => {
                self.collect_clone_fns_inner(elem, fallible, false, allow_ref_shallow, vs, ve, out);
            }
            Type::Ref(elem) if !allow_ref_shallow => {
                self.collect_clone_fns_inner(elem, fallible, false, false, vs, ve, out);
            }
            Type::Result { ok, err } => {
                self.collect_clone_fns_inner(ok, fallible, false, allow_ref_shallow, vs, ve, out);
                self.collect_clone_fns_inner(err, fallible, false, allow_ref_shallow, vs, ve, out);
            }
            _ => {}
        }
    }

    /// Returns `true` if cloning `ty` allocates (or calls a custom clone fn for which `fn_pred` is true).
    pub(super) fn clone_type_may_alloc(
        &self,
        ty: &Type,
        fallible: bool,
        allow_ref_shallow: bool,
        treat_try_clone_as_alloc_for_infallible: bool,
        fn_pred: &impl Fn(FnId) -> bool,
    ) -> bool {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.clone_type_may_alloc_inner(
            ty,
            fallible,
            true,
            allow_ref_shallow,
            treat_try_clone_as_alloc_for_infallible,
            fn_pred,
            &mut vs,
            &mut ve,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn clone_type_may_alloc_inner(
        &self,
        ty: &Type,
        fallible: bool,
        at_root: bool,
        allow_ref_shallow: bool,
        treat_try_clone_as_alloc_for_infallible: bool,
        fn_pred: &impl Fn(FnId) -> bool,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> bool {
        let prefer_try = fallible || !at_root;
        match ty.peel_alias() {
            Type::String | Type::List(_) | Type::View(_) | Type::Fn { .. } => true,
            Type::Ref(_) => !allow_ref_shallow,
            Type::TypeParam { is_copy, .. } => !*is_copy,
            Type::Array { elem, .. } | Type::Option(elem) => self.clone_type_may_alloc_inner(
                elem,
                fallible,
                false,
                allow_ref_shallow,
                treat_try_clone_as_alloc_for_infallible,
                fn_pred,
                vs,
                ve,
            ),
            Type::Result { ok, err } => {
                self.clone_type_may_alloc_inner(
                    ok,
                    fallible,
                    false,
                    allow_ref_shallow,
                    treat_try_clone_as_alloc_for_infallible,
                    fn_pred,
                    vs,
                    ve,
                ) || self.clone_type_may_alloc_inner(
                    err,
                    fallible,
                    false,
                    allow_ref_shallow,
                    treat_try_clone_as_alloc_for_infallible,
                    fn_pred,
                    vs,
                    ve,
                )
            }
            Type::Distinct(did) => self.distinct_defs.get(did.0).is_some_and(|d| {
                self.clone_type_may_alloc_inner(
                    &d.base_ty,
                    fallible,
                    at_root,
                    allow_ref_shallow,
                    treat_try_clone_as_alloc_for_infallible,
                    fn_pred,
                    vs,
                    ve,
                )
            }),
            Type::Struct(sid) => {
                if !vs.insert(*sid) {
                    return false;
                }
                let Some(s) = self.struct_defs.get(sid.0) else {
                    return false;
                };
                if s.clone_fn.is_some() || s.try_clone_fn.is_some() {
                    let chosen = if prefer_try {
                        s.try_clone_fn.or(s.clone_fn)
                    } else {
                        s.clone_fn.or(s.try_clone_fn)
                    };
                    if !fallible
                        && chosen == s.try_clone_fn
                        && s.try_clone_fn.is_some()
                        && treat_try_clone_as_alloc_for_infallible
                    {
                        return true;
                    }
                    return chosen.is_some_and(fn_pred);
                }
                s.fields.iter().any(|f| {
                    self.clone_type_may_alloc_inner(
                        &f.ty,
                        fallible,
                        false,
                        allow_ref_shallow,
                        treat_try_clone_as_alloc_for_infallible,
                        fn_pred,
                        vs,
                        ve,
                    )
                })
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) {
                    return false;
                }
                let Some(e) = self.enum_defs.get(eid.0) else {
                    return false;
                };
                if e.clone_fn.is_some() || e.try_clone_fn.is_some() {
                    let chosen = if prefer_try {
                        e.try_clone_fn.or(e.clone_fn)
                    } else {
                        e.clone_fn.or(e.try_clone_fn)
                    };
                    if !fallible
                        && chosen == e.try_clone_fn
                        && e.try_clone_fn.is_some()
                        && treat_try_clone_as_alloc_for_infallible
                    {
                        return true;
                    }
                    return chosen.is_some_and(fn_pred);
                }
                e.variants.iter().any(|v| {
                    v.fields.iter().any(|f| {
                        self.clone_type_may_alloc_inner(
                            &f.ty,
                            fallible,
                            false,
                            allow_ref_shallow,
                            treat_try_clone_as_alloc_for_infallible,
                            fn_pred,
                            vs,
                            ve,
                        )
                    })
                })
            }
            _ => false,
        }
    }

    /// Collects every user-defined `drop` function that dropping a value of type `ty` can invoke.
    pub(super) fn collect_drop_fns_in_type(&self, ty: &Type, out: &mut Vec<FnId>) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.collect_drop_fns_inner(ty, &mut vs, &mut ve, false, out);
    }

    /// Whether dropping a value of type `ty` runs any `drop` method, the standard library's too.
    pub(super) fn type_runs_a_drop(&self, ty: &Type) -> bool {
        let mut out = Vec::new();
        self.collect_drop_fns_inner(ty, &mut HashSet::new(), &mut HashSet::new(), true, &mut out);
        !out.is_empty()
    }

    fn collect_drop_fns_inner(
        &self,
        ty: &Type,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
        with_std: bool,
        out: &mut Vec<FnId>,
    ) {
        match ty.peel_alias() {
            Type::Struct(sid) => {
                if !vs.insert(*sid) {
                    return;
                }
                let Some(s) = self.struct_defs.get(sid.0) else {
                    return;
                };
                if let Some(fid) = s.drop_fn
                    && (with_std || !s.pkg.as_deref().is_some_and(|p| p.starts_with("std_")))
                {
                    out.push(fid);
                }
                for f in &s.fields {
                    self.collect_drop_fns_inner(&f.ty, vs, ve, with_std, out);
                }
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) {
                    return;
                }
                let Some(e) = self.enum_defs.get(eid.0) else {
                    return;
                };
                if let Some(fid) = e.drop_fn
                    && (with_std || !e.pkg.as_deref().is_some_and(|p| p.starts_with("std_")))
                {
                    out.push(fid);
                }
                for v in &e.variants {
                    for f in &v.fields {
                        self.collect_drop_fns_inner(&f.ty, vs, ve, with_std, out);
                    }
                }
            }
            Type::Distinct(did) => {
                if let Some(d) = self.distinct_defs.get(did.0) {
                    self.collect_drop_fns_inner(&d.base_ty, vs, ve, with_std, out);
                }
            }
            Type::Array { elem, .. }
            | Type::List(elem)
            | Type::Option(elem)
            | Type::Ref(elem)
            | Type::Lock(elem) => {
                self.collect_drop_fns_inner(elem, vs, ve, with_std, out);
            }
            Type::Result { ok, err } => {
                self.collect_drop_fns_inner(ok, vs, ve, with_std, out);
                self.collect_drop_fns_inner(err, vs, ve, with_std, out);
            }
            _ => {}
        }
    }

    /// Collects custom `drop` functions that evaluating `expr` (or dropping its temporary / cleared elements) can invoke.
    pub(super) fn collect_expr_drop_fns(&self, expr: &HirExpr, out: &mut Vec<FnId>) {
        if matches!(
            expr.kind,
            HirExprKind::StructLit { .. }
                | HirExprKind::EnumVariant { .. }
                | HirExprKind::ArrayLit(_)
                | HirExprKind::ListLit { .. }
                | HirExprKind::Call { .. }
                | HirExprKind::CallIndirect { .. }
                | HirExprKind::MethodCall { .. }
                | HirExprKind::OptionSome(_)
                | HirExprKind::ResultOk(_)
                | HirExprKind::ResultErr(_)
                | HirExprKind::Ref(_)
                | HirExprKind::RefTryNew(_)
                | HirExprKind::LockNew(_)
        ) {
            self.collect_drop_fns_in_type(&expr.ty, out);
        }
        if let HirExprKind::MethodCall {
            receiver,
            method: HirMethod::ListClear | HirMethod::ListTruncate | HirMethod::LockSet,
            ..
        } = &expr.kind
        {
            self.collect_drop_fns_in_type(&receiver.ty, out);
        }
    }
}
