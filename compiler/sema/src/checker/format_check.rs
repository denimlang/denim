//! Custom `fn format(self, mut w: fmt.Writer)` lookup and purity/restriction checks.

use denim_syntax::ast::ParamMode;

use crate::hir::HirFn;
use crate::types::{ConceptBound, FnId, Type, TypeOwner, TypeParamId};

use super::Checker;
use super::purity::PureMethodPolicy;

const FORMAT_PURITY_POLICY: PureMethodPolicy = PureMethodPolicy {
    reject_fn_calls: false,
    cap_desc: "a capability",
    direct_prefix: "`format` cannot use",
    direct_fix: "write only to `w` without capabilities, globals, `Lock`, or `Atomic`",
    callee_prefix: "`format` cannot call",
    callee_fix: "write only to `w` without capabilities, globals, `Lock`, or `Atomic`",
};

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
                && !m.is_unsafe
                && m.receiver_mode == ParamMode::Read
                && m.params.len() == 1
                && m.params[0].1 == ParamMode::Mut
                && self.is_fmt_writer_type(&m.params[0].2)
                && *m.return_type.peel_alias() == Type::Void
        })
    }

    pub(super) fn check_format_method_restrictions(&mut self, hir_fns: &[HirFn]) {
        self.check_pure_methods(hir_fns, &FORMAT_PURITY_POLICY, |checker, fid| {
            checker.is_format_fn_sig(&checker.fn_sigs[fid.0])
        });
    }
}
