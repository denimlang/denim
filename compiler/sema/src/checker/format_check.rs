//! Custom `fn format(self, mut w: fmt.Writer)` lookup and purity/restriction checks.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::ParamMode;

use crate::diagnostic::SemaError;
use crate::hir::{HirExprKind, HirFn, HirMethod, HirStmtKind, HirStringPart};
use crate::hir_walk::{HirNode, walk_block_nodes};
use crate::types::{ConceptBound, FnId, StdIntrinsic, Type, TypeOwner, TypeParamId};

use super::Checker;

#[derive(Clone, Copy, PartialEq, Eq)]
enum FormatViolation {
    Cap,
    Global,
    Lock,
    Atomic,
}

impl FormatViolation {
    const fn desc(self) -> &'static str {
        match self {
            Self::Cap => "a capability",
            Self::Global => "a global variable",
            Self::Lock => "`Lock`",
            Self::Atomic => "`Atomic`",
        }
    }
}

impl<'a> Checker<'a> {
    pub(super) fn is_format_fn_sig(&self, sig: &super::context::FnSigInfo) -> bool {
        sig.name == "format"
            && sig.receiver.is_some_and(|r| r.mode == ParamMode::Read)
            && sig.params.len() == 1
            && sig.params[0].mode == ParamMode::Mut
            && self.is_fmt_writer_type(&sig.params[0].ty)
            && *sig.return_type.peel_alias() == Type::Void
    }

    pub(super) fn find_user_format_fn(&self, ty: &Type) -> Option<FnId> {
        let mut cur = ty.peel_alias();
        loop {
            let owner = match cur {
                Type::Struct(sid) => {
                    if let Some((tid, _)) = self.struct_defs[sid.0].template {
                        if let Some(&fid) = self
                            .method_map
                            .get(&(TypeOwner::Struct(*sid), "format".to_string()))
                            && self.is_format_fn_sig(&self.fn_sigs[fid.0])
                        {
                            return Some(fid);
                        }
                        TypeOwner::Struct(tid)
                    } else {
                        TypeOwner::Struct(*sid)
                    }
                }
                Type::Enum(eid) => {
                    if let Some((tid, _)) = self.enum_defs[eid.0].template {
                        if let Some(&fid) = self
                            .method_map
                            .get(&(TypeOwner::Enum(*eid), "format".to_string()))
                            && self.is_format_fn_sig(&self.fn_sigs[fid.0])
                        {
                            return Some(fid);
                        }
                        TypeOwner::Enum(tid)
                    } else {
                        TypeOwner::Enum(*eid)
                    }
                }
                Type::Distinct(did) => {
                    if let Some(&fid) = self
                        .method_map
                        .get(&(TypeOwner::Distinct(*did), "format".to_string()))
                        && self.is_format_fn_sig(&self.fn_sigs[fid.0])
                    {
                        return Some(fid);
                    }
                    cur = self.distinct_defs[did.0].repr_ty.peel_alias();
                    continue;
                }
                _ => return None,
            };
            if let Some(&fid) = self.method_map.get(&(owner, "format".to_string()))
                && self.is_format_fn_sig(&self.fn_sigs[fid.0])
            {
                return Some(fid);
            }
            return None;
        }
    }

    pub(super) fn type_param_has_format_bound(&self, tp_id: TypeParamId) -> bool {
        let Some(ConceptBound::User(cid)) = self.type_params[tp_id.0].bound else {
            return false;
        };
        self.concept_defs[cid.0].methods.iter().any(|m| {
            m.name == "format"
                && m.receiver_mode == ParamMode::Read
                && m.params.len() == 1
                && m.params[0].1 == ParamMode::Mut
                && self.is_fmt_writer_type(&m.params[0].2)
                && *m.return_type.peel_alias() == Type::Void
        })
    }

    pub(super) fn check_format_method_restrictions(&mut self, hir_fns: &[HirFn]) {
        let mut direct_bad: HashMap<FnId, (FormatViolation, Span)> = HashMap::new();
        let mut edges: HashMap<FnId, Vec<(FnId, Span)>> = HashMap::new();

        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
                continue;
            }
            let mut fn_edges = Vec::new();
            let mut first_bad: Option<(FormatViolation, Span)> = None;
            for p in &f.params {
                if let Some(v) = self.type_format_violation(&p.ty) {
                    first_bad.get_or_insert((v, p.span));
                }
            }
            walk_block_nodes(&f.body, &mut |node| match node {
                HirNode::Stmt(stmt) => {
                    if let HirStmtKind::WithContext { .. } = &stmt.kind {
                        first_bad.get_or_insert((FormatViolation::Cap, stmt.span));
                    }
                }
                HirNode::Expr(e) => {
                    if let Some(v) = self.expr_format_violation(e) {
                        first_bad.get_or_insert((v, e.span));
                    }
                    self.collect_format_callees(e, &mut fn_edges);
                }
            });
            if let Some(bad) = first_bad {
                direct_bad.insert(f.id, bad);
            }
            if !fn_edges.is_empty() {
                edges.insert(f.id, fn_edges);
            }
        }

        // Propagate violations transitively through call edges.
        let mut trans_bad: HashMap<FnId, FormatViolation> =
            direct_bad.iter().map(|(&id, &(v, _))| (id, v)).collect();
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

        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_"))
                || f.instantiated_from.is_some()
                || !self.is_format_fn_sig(&self.fn_sigs[f.id.0])
            {
                continue;
            }
            if let Some(&(v, span)) = direct_bad.get(&f.id) {
                self.errors.push(
                    SemaError::new(format!("`format` cannot use {}", v.desc()), span).with_fix(
                        "write only to `w` without capabilities, globals, `Lock`, or `Atomic`",
                    ),
                );
                continue;
            }
            if let Some(callees) = edges.get(&f.id) {
                let mut seen = HashSet::new();
                for &(callee, span) in callees {
                    if let Some(&v) = trans_bad.get(&callee)
                        && seen.insert((v as u8, span.start))
                    {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "`format` cannot call `{}` because it uses {}",
                                    self.fn_sigs[callee.0].name,
                                    v.desc()
                                ),
                                span,
                            )
                            .with_fix("write only to `w` without capabilities, globals, `Lock`, or `Atomic`"),
                        );
                    }
                }
            }
        }
    }

    fn type_format_violation(&self, ty: &Type) -> Option<FormatViolation> {
        match ty.peel_alias() {
            Type::Cap(_) => Some(FormatViolation::Cap),
            Type::Lock(_) => Some(FormatViolation::Lock),
            Type::Atomic(_) => Some(FormatViolation::Atomic),
            _ => None,
        }
    }

    fn expr_format_violation(&self, e: &crate::hir::HirExpr) -> Option<FormatViolation> {
        match &e.kind {
            HirExprKind::Global(_) => Some(FormatViolation::Global),
            HirExprKind::LockNew(_) => Some(FormatViolation::Lock),
            HirExprKind::AtomicNew(_) => Some(FormatViolation::Atomic),
            HirExprKind::Print { .. } | HirExprKind::StreamWriteFmt { .. } => {
                Some(FormatViolation::Cap)
            }
            HirExprKind::MethodCall { method, .. } => match method {
                HirMethod::LockGet | HirMethod::LockSet | HirMethod::LockReplace => {
                    Some(FormatViolation::Lock)
                }
                HirMethod::AtomicLoad | HirMethod::AtomicStore | HirMethod::AtomicAdd => {
                    Some(FormatViolation::Atomic)
                }
                HirMethod::User(fid) | HirMethod::ConceptDispatched(fid) => {
                    self.std_callee_format_violation(*fid)
                }
                _ => None,
            },
            HirExprKind::Call { callee, .. } => self.std_callee_format_violation(*callee),
            HirExprKind::StdIntrinsic { kind, .. } => {
                if matches!(
                    kind,
                    StdIntrinsic::BytesToStr
                        | StdIntrinsic::ListCap
                        | StdIntrinsic::BytesIntoStr
                        | StdIntrinsic::IntSatAdd
                        | StdIntrinsic::IntSatSub
                        | StdIntrinsic::IntSatMul
                        | StdIntrinsic::IntCheckedAdd
                        | StdIntrinsic::IntCheckedSub
                        | StdIntrinsic::IntCheckedMul
                        | StdIntrinsic::ParseF64
                        | StdIntrinsic::FmtWriterWriteStr
                        | StdIntrinsic::FmtWriterWriteBytes
                        | StdIntrinsic::FmtWriterWriteByte
                ) {
                    None
                } else {
                    Some(FormatViolation::Cap)
                }
            }
            _ => self.type_format_violation(&e.ty),
        }
    }

    fn std_callee_format_violation(&self, fid: FnId) -> Option<FormatViolation> {
        let pkg = self.fn_sigs[fid.0].pkg.as_deref()?;
        if matches!(
            pkg,
            "std_io" | "std_os" | "std_fs" | "std_proc" | "std_sim" | "std_rand"
        ) {
            Some(FormatViolation::Cap)
        } else {
            None
        }
    }

    fn collect_format_callees(&self, e: &crate::hir::HirExpr, out: &mut Vec<(FnId, Span)>) {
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
            HirExprKind::StringInterp(parts)
            | HirExprKind::Print { parts, .. }
            | HirExprKind::StreamWriteFmt { parts, .. }
            | HirExprKind::BuilderWriteFmt { parts, .. }
            | HirExprKind::FmtWriterWriteFmt { parts, .. } => {
                for p in parts {
                    if let HirStringPart::Expr {
                        format_fn: Some(fid),
                        expr,
                        ..
                    } = p
                    {
                        out.push((*fid, expr.span));
                    }
                }
            }
            _ => {}
        }
    }
}
