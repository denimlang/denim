//! Custom `fn ==(self, other: T) -> bool` validation, lookup, and purity checks.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{BinaryOp, FnDecl, ParamMode};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirFn, HirMethod, HirStmtKind};
use crate::hir_walk::{HirNode, walk_block_nodes};
use crate::types::{EnumId, FnId, StdIntrinsic, StructId, Type, TypeOwner};

use super::Checker;
use super::context::FnSigInfo;

#[derive(Clone, Copy, PartialEq, Eq)]
enum EqPurityViolation {
    Cap,
    Global,
    Lock,
    Atomic,
    CallIndirect,
    MutateRef,
    ImpureCall,
}

impl EqPurityViolation {
    const fn desc(self) -> &'static str {
        match self {
            Self::Cap => "a capability or I/O",
            Self::Global => "a global variable",
            Self::Lock => "`Lock`",
            Self::Atomic => "`Atomic`",
            Self::CallIndirect => "a `fn(...)` value or closure",
            Self::MutateRef => "`ref.make_mut`",
            Self::ImpureCall => "an impure function",
        }
    }
}

impl<'a> Checker<'a> {
    pub(super) fn type_matches_eq_owner(&self, ty: &Type, owner: TypeOwner) -> bool {
        match (ty.peel_alias(), owner) {
            (Type::Struct(sid), TypeOwner::Struct(owner_sid)) => {
                if *sid == owner_sid {
                    return true;
                }
                let owner_tps = &self.struct_defs[owner_sid.0].type_params;
                !owner_tps.is_empty()
                    && self.struct_defs[sid.0]
                        .template
                        .as_ref()
                        .is_some_and(|(tid, args)| {
                            *tid == owner_sid
                                && args.len() == owner_tps.len()
                                && args.iter().zip(owner_tps).all(|(a, tp)| {
                                    matches!(a.peel_alias(), Type::TypeParam { id, .. } if id == tp)
                                })
                        })
            }
            (Type::Enum(eid), TypeOwner::Enum(owner_eid)) => {
                if *eid == owner_eid {
                    return true;
                }
                let owner_tps = &self.enum_defs[owner_eid.0].type_params;
                !owner_tps.is_empty()
                    && self.enum_defs[eid.0]
                        .template
                        .as_ref()
                        .is_some_and(|(tid, args)| {
                            *tid == owner_eid
                                && args.len() == owner_tps.len()
                                && args.iter().zip(owner_tps).all(|(a, tp)| {
                                    matches!(a.peel_alias(), Type::TypeParam { id, .. } if id == tp)
                                })
                        })
            }
            (Type::Distinct(did), TypeOwner::Distinct(owner_did)) => *did == owner_did,
            _ => false,
        }
    }

    pub(super) fn is_custom_eq_sig(&self, sig: &FnSigInfo) -> bool {
        let Some(owner) = sig.owner else {
            return false;
        };
        if !matches!(
            owner,
            TypeOwner::Struct(_) | TypeOwner::Enum(_) | TypeOwner::Distinct(_)
        ) {
            return false;
        }
        sig.name == "=="
            && sig.type_params.is_empty()
            && sig.receiver.is_some_and(|r| r.mode == ParamMode::Read)
            && sig.params.len() == 1
            && sig.params[0].mode == ParamMode::Read
            && self.type_matches_eq_owner(&sig.params[0].ty, owner)
            && *sig.return_type.peel_alias() == Type::Bool
    }

    pub(super) fn validate_custom_eq_signature(
        &mut self,
        fid: FnId,
        owner: TypeOwner,
        owner_name: &str,
        method: &FnDecl,
    ) {
        let sig = self.fn_sigs[fid.0].clone();
        if !matches!(
            owner,
            TypeOwner::Struct(_) | TypeOwner::Enum(_) | TypeOwner::Distinct(_)
        ) {
            self.errors.push(
                SemaError::new(
                    format!("cannot define custom `==` on built-in type `{owner_name}`"),
                    method.name.span,
                )
                .with_fix("define `fn ==` on a `struct`, `enum`, or `distinct` type instead"),
            );
            return;
        }
        if !method.type_params.is_empty() {
            self.errors.push(
                SemaError::new(
                    "custom `==` cannot declare its own type parameters",
                    method.name.span,
                )
                .with_fix(format!(
                    "put type parameters on `{owner_name}` and its `impl` block instead"
                )),
            );
        }
        match sig.receiver {
            None => {
                self.errors.push(
                    SemaError::new("custom `==` must take `self`", method.name.span)
                        .with_fix(format!("write `fn ==(self, other: {owner_name}) -> bool`")),
                );
            }
            Some(r) if r.mode == ParamMode::Mut => {
                self.errors.push(
                    SemaError::new("custom `==` cannot take `mut self`", r.span)
                        .with_fix("use read-only `self`"),
                );
            }
            Some(r) if r.mode == ParamMode::Own => {
                self.errors.push(
                    SemaError::new("custom `==` cannot take `own self`", r.span)
                        .with_fix("use read-only `self`"),
                );
            }
            Some(_) => {}
        }
        if sig.params.len() != 1 {
            self.errors.push(
                SemaError::new(
                    format!(
                        "custom `==` must take one parameter of type `{owner_name}`, got {}",
                        sig.params.len()
                    ),
                    method.name.span,
                )
                .with_fix(format!("write `fn ==(self, other: {owner_name}) -> bool`")),
            );
        } else {
            let p = &sig.params[0];
            if p.mode != ParamMode::Read {
                self.errors.push(
                    SemaError::new("custom `==` parameter must be read-only", p.span)
                        .with_fix("remove `mut` or `own` from the parameter"),
                );
            }
            if !p.ty.is_error() && !self.type_matches_eq_owner(&p.ty, owner) {
                let got = self.type_name(&p.ty);
                self.errors.push(
                    SemaError::new(
                        format!("custom `==` parameter must have type `{owner_name}`, got `{got}`"),
                        p.span,
                    )
                    .with_fix(format!("change the parameter type to `{owner_name}`")),
                );
            }
        }
        if !sig.return_type.is_error() && *sig.return_type.peel_alias() != Type::Bool {
            let got = self.type_name(&sig.return_type);
            let msg = if sig.return_type == Type::Void {
                "custom `==` must return `bool`".to_string()
            } else {
                format!("custom `==` must return `bool`, got `{got}`")
            };
            self.errors.push(
                SemaError::new(msg, method.name.span)
                    .with_fix("change the return type to `-> bool`"),
            );
        }
    }

    pub(super) fn find_direct_custom_eq_fn(&self, ty: &Type) -> Option<FnId> {
        match ty.peel_alias() {
            Type::Struct(sid) => {
                if let Some(&fid) = self
                    .method_map
                    .get(&(TypeOwner::Struct(*sid), "==".to_string()))
                    && self.is_custom_eq_sig(&self.fn_sigs[fid.0])
                {
                    return Some(fid);
                }
                if let Some((tid, _)) = self.struct_defs[sid.0].template
                    && let Some(&fid) = self
                        .method_map
                        .get(&(TypeOwner::Struct(tid), "==".to_string()))
                    && self.is_custom_eq_sig(&self.fn_sigs[fid.0])
                {
                    return Some(fid);
                }
                None
            }
            Type::Enum(eid) => {
                if let Some(&fid) = self
                    .method_map
                    .get(&(TypeOwner::Enum(*eid), "==".to_string()))
                    && self.is_custom_eq_sig(&self.fn_sigs[fid.0])
                {
                    return Some(fid);
                }
                if let Some((tid, _)) = self.enum_defs[eid.0].template
                    && let Some(&fid) = self
                        .method_map
                        .get(&(TypeOwner::Enum(tid), "==".to_string()))
                    && self.is_custom_eq_sig(&self.fn_sigs[fid.0])
                {
                    return Some(fid);
                }
                None
            }
            Type::Distinct(did) => self
                .method_map
                .get(&(TypeOwner::Distinct(*did), "==".to_string()))
                .copied()
                .filter(|&fid| self.is_custom_eq_sig(&self.fn_sigs[fid.0])),
            _ => None,
        }
    }

    pub(super) fn find_custom_eq_fn(&self, ty: &Type) -> Option<FnId> {
        let mut cur = ty.peel_alias();
        loop {
            if let Some(fid) = self.find_direct_custom_eq_fn(cur) {
                return Some(fid);
            }
            if let Type::Distinct(did) = cur {
                cur = self.distinct_defs[did.0].base_ty.peel_alias();
                continue;
            }
            return None;
        }
    }

    pub(super) fn collect_custom_eq_fns_in_type(&self, ty: &Type, out: &mut Vec<FnId>) {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.collect_custom_eq_fns_inner(ty, &mut vs, &mut ve, out);
    }

    fn collect_custom_eq_fns_inner(
        &self,
        ty: &Type,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
        out: &mut Vec<FnId>,
    ) {
        if let Some(fid) = self.find_direct_custom_eq_fn(ty) {
            out.push(fid);
            return;
        }
        match ty.peel_alias() {
            Type::Array { elem, .. }
            | Type::View(elem)
            | Type::List(elem)
            | Type::Option(elem)
            | Type::Ref(elem)
            | Type::Ptr(elem)
            | Type::MutPtr(elem) => self.collect_custom_eq_fns_inner(elem, vs, ve, out),
            Type::Result { ok, err } => {
                self.collect_custom_eq_fns_inner(ok, vs, ve, out);
                self.collect_custom_eq_fns_inner(err, vs, ve, out);
            }
            Type::Struct(sid) => {
                if !vs.insert(*sid) {
                    return;
                }
                let fields: Vec<Type> = self.struct_defs[sid.0]
                    .fields
                    .iter()
                    .map(|f| f.ty.clone())
                    .collect();
                for fty in &fields {
                    self.collect_custom_eq_fns_inner(fty, vs, ve, out);
                }
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) {
                    return;
                }
                let field_tys: Vec<Type> = self.enum_defs[eid.0]
                    .variants
                    .iter()
                    .flat_map(|v| v.fields.iter().map(|f| f.ty.clone()))
                    .collect();
                for fty in &field_tys {
                    self.collect_custom_eq_fns_inner(fty, vs, ve, out);
                }
            }
            Type::Distinct(did) => {
                let base = self.distinct_defs[did.0].base_ty.clone();
                self.collect_custom_eq_fns_inner(&base, vs, ve, out);
            }
            _ => {}
        }
    }

    pub(super) fn type_contains_custom_eq(&self, ty: &Type) -> bool {
        let mut fns = Vec::new();
        self.collect_custom_eq_fns_in_type(ty, &mut fns);
        !fns.is_empty()
    }

    pub(super) fn contains_fn_or_sync_ignoring_custom_eq(&self, ty: &Type) -> Option<&'static str> {
        let mut vs = HashSet::new();
        let mut ve = HashSet::new();
        self.contains_fn_or_sync_inner_eq(ty, &mut vs, &mut ve)
    }

    fn contains_fn_or_sync_inner_eq(
        &self,
        ty: &Type,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> Option<&'static str> {
        if self.find_direct_custom_eq_fn(ty).is_some() {
            return None;
        }
        match ty.peel_alias() {
            Type::Fn { .. } => Some("function or closure"),
            Type::Lock(_) => Some("`Lock`"),
            Type::Atomic(_) => Some("`Atomic`"),
            Type::Array { elem, .. }
            | Type::View(elem)
            | Type::Ptr(elem)
            | Type::MutPtr(elem)
            | Type::List(elem)
            | Type::Ref(elem)
            | Type::Weak(elem)
            | Type::Option(elem) => self.contains_fn_or_sync_inner_eq(elem, vs, ve),
            Type::Result { ok, err } => self
                .contains_fn_or_sync_inner_eq(ok, vs, ve)
                .or_else(|| self.contains_fn_or_sync_inner_eq(err, vs, ve)),
            Type::Struct(sid) => {
                if !vs.insert(*sid) {
                    return None;
                }
                for f in &self.struct_defs[sid.0].fields {
                    if let Some(k) = self.contains_fn_or_sync_inner_eq(&f.ty, vs, ve) {
                        return Some(k);
                    }
                }
                None
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) {
                    return None;
                }
                for v in &self.enum_defs[eid.0].variants {
                    for f in &v.fields {
                        if let Some(k) = self.contains_fn_or_sync_inner_eq(&f.ty, vs, ve) {
                            return Some(k);
                        }
                    }
                }
                None
            }
            Type::Distinct(did) => {
                let base = self.distinct_defs[did.0].base_ty.clone();
                self.contains_fn_or_sync_inner_eq(&base, vs, ve)
            }
            _ => None,
        }
    }

    pub(super) fn check_custom_eq_purity(&mut self, hir_fns: &[HirFn], impure_fns: &HashSet<FnId>) {
        let mut direct_bad: HashMap<FnId, (EqPurityViolation, Span)> = HashMap::new();
        let mut edges: HashMap<FnId, Vec<(FnId, Span)>> = HashMap::new();

        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
                continue;
            }
            let mut fn_edges = Vec::new();
            let mut first_bad: Option<(EqPurityViolation, Span)> = None;
            if f.receiver.is_some_and(|r| r.mutable) {
                first_bad.get_or_insert((EqPurityViolation::ImpureCall, f.span));
            }
            for p in &f.params {
                if let Some(v) = self.type_eq_purity_violation(&p.ty) {
                    first_bad.get_or_insert((v, p.span));
                } else if p.mutable {
                    first_bad.get_or_insert((EqPurityViolation::ImpureCall, p.span));
                }
            }
            walk_block_nodes(&f.body, &mut |node| match node {
                HirNode::Stmt(stmt) => {
                    if let HirStmtKind::WithContext { .. } = &stmt.kind {
                        first_bad.get_or_insert((EqPurityViolation::Cap, stmt.span));
                    }
                }
                HirNode::Expr(e) => {
                    if let Some(v) = self.expr_eq_purity_violation(e) {
                        first_bad.get_or_insert((v, e.span));
                    }
                    self.collect_eq_purity_callees(e, &mut fn_edges);
                }
            });
            if let Some(bad) = first_bad {
                direct_bad.insert(f.id, bad);
            } else if impure_fns.contains(&f.id) {
                direct_bad.insert(f.id, (EqPurityViolation::ImpureCall, f.span));
            }
            if !fn_edges.is_empty() {
                edges.insert(f.id, fn_edges);
            }
        }

        let mut trans_bad: HashMap<FnId, EqPurityViolation> =
            direct_bad.iter().map(|(&id, &(v, _))| (id, v)).collect();
        for &fid in impure_fns {
            trans_bad
                .entry(fid)
                .or_insert(EqPurityViolation::ImpureCall);
        }
        for _ in 0..=hir_fns.len() {
            let mut changed = false;
            for (&caller, callees) in &edges {
                if trans_bad.contains_key(&caller) {
                    continue;
                }
                for &(callee, _) in callees {
                    if let Some(&v) = trans_bad.get(&callee) {
                        trans_bad.insert(caller, v);
                        changed = true;
                        break;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let mut reported_templates: HashSet<FnId> = HashSet::new();
        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_"))
                || !self.is_custom_eq_sig(&self.fn_sigs[f.id.0])
            {
                continue;
            }
            if let Some(inst) = &f.instantiated_from
                && reported_templates.contains(&inst.template_fn)
            {
                continue;
            }
            let reported = self.report_custom_eq_purity_error(f, &direct_bad, &edges, &trans_bad);
            if reported && f.is_generic_template {
                reported_templates.insert(f.id);
            }
        }
    }

    fn report_custom_eq_purity_error(
        &mut self,
        f: &HirFn,
        direct_bad: &HashMap<FnId, (EqPurityViolation, Span)>,
        edges: &HashMap<FnId, Vec<(FnId, Span)>>,
        trans_bad: &HashMap<FnId, EqPurityViolation>,
    ) -> bool {
        let fix = "keep custom `==` pure: no capabilities, globals, `Lock`, `Atomic`, `fn(...)` calls, or impure functions";
        if let Some(&(v, span)) = direct_bad.get(&f.id)
            && v != EqPurityViolation::ImpureCall
        {
            let err_span = f
                .instantiated_from
                .as_ref()
                .map_or(span, |inst| inst.call_span);
            let msg = match v {
                EqPurityViolation::CallIndirect => {
                    "custom `==` must be pure and cannot call a `fn(...)` value or closure"
                        .to_string()
                }
                _ => format!("custom `==` must be pure and cannot use {}", v.desc()),
            };
            self.errors
                .push(SemaError::new(msg, err_span).with_fix(fix));
            return true;
        }
        if let Some(callees) = edges.get(&f.id) {
            let mut seen = HashSet::new();
            let mut any = false;
            for &(callee, span) in callees {
                if let Some(&v) = trans_bad.get(&callee)
                    && seen.insert((v as u8, span.start))
                {
                    let err_span = f
                        .instantiated_from
                        .as_ref()
                        .map_or(span, |inst| inst.call_span);
                    let callee_name = &self.fn_sigs[callee.0].name;
                    let msg = if v == EqPurityViolation::ImpureCall {
                        format!(
                            "custom `==` must be pure and cannot call impure function `{callee_name}`"
                        )
                    } else {
                        format!(
                            "custom `==` must be pure and cannot call `{callee_name}` because it uses {}",
                            v.desc()
                        )
                    };
                    self.errors
                        .push(SemaError::new(msg, err_span).with_fix(fix));
                    any = true;
                }
            }
            if any {
                return true;
            }
        }
        if direct_bad.contains_key(&f.id) {
            let err_span = f
                .instantiated_from
                .as_ref()
                .map_or(f.span, |inst| inst.call_span);
            self.errors
                .push(SemaError::new("custom `==` must be pure", err_span).with_fix(fix));
            return true;
        }
        false
    }

    fn type_eq_purity_violation(&self, ty: &Type) -> Option<EqPurityViolation> {
        match ty.peel_alias() {
            Type::Cap(_) => Some(EqPurityViolation::Cap),
            Type::Lock(_) => Some(EqPurityViolation::Lock),
            Type::Atomic(_) => Some(EqPurityViolation::Atomic),
            _ => None,
        }
    }

    fn expr_eq_purity_violation(&self, e: &HirExpr) -> Option<EqPurityViolation> {
        match &e.kind {
            HirExprKind::Global(_) => Some(EqPurityViolation::Global),
            HirExprKind::LockNew(_) => Some(EqPurityViolation::Lock),
            HirExprKind::AtomicNew(_) => Some(EqPurityViolation::Atomic),
            HirExprKind::Print { .. } => Some(EqPurityViolation::Cap),
            HirExprKind::CallIndirect { .. } => Some(EqPurityViolation::CallIndirect),
            HirExprKind::MethodCall { method, args, .. } => {
                if args.iter().any(|a| a.mutable) {
                    return Some(EqPurityViolation::ImpureCall);
                }
                match method {
                    HirMethod::LockGet | HirMethod::LockSet | HirMethod::LockReplace => {
                        Some(EqPurityViolation::Lock)
                    }
                    HirMethod::AtomicLoad | HirMethod::AtomicStore | HirMethod::AtomicAdd => {
                        Some(EqPurityViolation::Atomic)
                    }
                    HirMethod::RefMakeMut | HirMethod::RefTryMakeMut => {
                        Some(EqPurityViolation::MutateRef)
                    }
                    HirMethod::User(fid) | HirMethod::ConceptDispatched(fid) => {
                        self.std_callee_eq_violation(*fid)
                    }
                    _ => None,
                }
            }
            HirExprKind::Call { callee, args } => {
                if args.iter().any(|a| a.mutable) {
                    return Some(EqPurityViolation::ImpureCall);
                }
                self.std_callee_eq_violation(*callee)
            }
            HirExprKind::StdIntrinsic { kind, .. } => {
                if matches!(kind, StdIntrinsic::BytesToStr | StdIntrinsic::ListCap)
                    || kind.is_pure_int_op()
                {
                    None
                } else {
                    Some(EqPurityViolation::Cap)
                }
            }
            _ => self.type_eq_purity_violation(&e.ty),
        }
    }

    fn std_callee_eq_violation(&self, fid: FnId) -> Option<EqPurityViolation> {
        let pkg = self.fn_sigs[fid.0].pkg.as_deref()?;
        if matches!(
            pkg,
            "std_io" | "std_os" | "std_fs" | "std_proc" | "std_sim" | "std_rand"
        ) {
            Some(EqPurityViolation::Cap)
        } else {
            None
        }
    }

    fn collect_eq_purity_callees(&self, e: &HirExpr, out: &mut Vec<(FnId, Span)>) {
        match &e.kind {
            HirExprKind::Call { callee, .. } | HirExprKind::GenericCall { callee, .. } => {
                out.push((*callee, e.span));
            }
            HirExprKind::MethodCall {
                method:
                    HirMethod::User(fid)
                    | HirMethod::UserGeneric { fn_id: fid, .. }
                    | HirMethod::ConceptDispatched(fid),
                ..
            } => {
                out.push((*fid, e.span));
            }
            HirExprKind::Binary {
                op: BinaryOp::Eq | BinaryOp::NotEq,
                lhs,
                rhs,
            } => {
                let mut eqs = Vec::new();
                self.collect_custom_eq_fns_in_type(&lhs.ty, &mut eqs);
                self.collect_custom_eq_fns_in_type(&rhs.ty, &mut eqs);
                for fid in eqs {
                    out.push((fid, e.span));
                }
            }
            _ => {}
        }
    }

    pub(super) fn collect_custom_eq_map(&self, hir_fns: &[HirFn]) -> HashMap<TypeOwner, FnId> {
        let mut map = HashMap::new();
        for f in hir_fns {
            if f.is_generic_template {
                continue;
            }
            if let Some(owner) = f.owner
                && self.is_custom_eq_sig(&self.fn_sigs[f.id.0])
            {
                map.insert(owner, f.id);
            }
        }
        map
    }
}
