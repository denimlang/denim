//! Function summaries: what a call may write and what holds on return, each checked against the function body.

use std::collections::{BTreeMap, BTreeSet};

use denim_mir::{
    MirFn, MirModule, MirStmt, MirType, Operand, Place, PlaceBase, Projection, Rvalue,
};

use super::facts::{Affine, Fact, FactBank, Ineq, LinExpr, VarSnapshot};
use super::goals::operand_affine;
use super::recipe::{FactProof, Recipe, check_dead, check_guarded_fact};
use super::vars::{BaseVar, PlacePath, Var, VarLeaf, deref_mir_type};

pub struct SummaryLookup<'a> {
    pub group: &'a BTreeMap<usize, &'a LinearSummary>,
    pub certified: &'a BTreeMap<usize, &'a LinearSummary>,
}

impl<'a> SummaryLookup<'a> {
    #[must_use]
    pub fn get(&self, fn_id: usize) -> Option<&'a LinearSummary> {
        if let Some(&sum) = self.group.get(&fn_id) {
            return Some(sum);
        }
        self.certified.get(&fn_id).copied()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SummaryVar {
    MaxInt,
    MinInt,
    ParamPre {
        param_idx: usize,
        fields: Vec<usize>,
        leaf: VarLeaf,
    },
    ParamPost {
        param_idx: usize,
        fields: Vec<usize>,
        leaf: VarLeaf,
    },
    Ret {
        fields: Vec<usize>,
        leaf: VarLeaf,
    },
    RetPayload {
        tag: i128,
        field_idx: usize,
        subfields: Vec<usize>,
        leaf: VarLeaf,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SummaryIneq {
    pub terms: BTreeMap<SummaryVar, i128>,
    pub rhs: i128,
}

impl SummaryIneq {
    #[must_use]
    pub fn new(terms: impl IntoIterator<Item = (SummaryVar, i128)>, rhs: i128) -> Self {
        let mut map = BTreeMap::new();
        for (v, c) in terms {
            if c != 0 {
                let next = map.get(&v).copied().unwrap_or(0) + c;
                if next == 0 {
                    map.remove(&v);
                } else {
                    map.insert(v, next);
                }
            }
        }
        Self { terms: map, rhs }
    }

    #[must_use]
    pub fn instantiate(
        &self,
        mut map_var: impl FnMut(&SummaryVar) -> Option<Affine>,
    ) -> Option<Ineq> {
        let mut lhs = LinExpr::zero();
        let mut rhs = self.rhs;
        for (svar, &coeff) in &self.terms {
            let aff = map_var(svar)?;
            lhs.add_scaled(&aff.expr, coeff)?;
            let const_part = coeff.checked_mul(aff.constant)?;
            rhs = rhs.checked_sub(const_part)?;
        }
        Some(Ineq::new(lhs, rhs))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SummaryFact {
    pub guards: Vec<SummaryIneq>,
    pub body: SummaryIneq,
    pub is_eq: bool,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WriteEffect {
    pub full: bool,
    pub fields: BTreeSet<Vec<usize>>,
    pub len_or_tag: bool,
}

impl WriteEffect {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        !self.full && self.fields.is_empty() && !self.len_or_tag
    }

    #[must_use]
    pub fn allows_field(&self, field_path: &[usize]) -> bool {
        if self.full {
            return true;
        }
        self.fields
            .iter()
            .any(|allowed| field_path.starts_with(allowed))
    }

    #[must_use]
    pub fn allows_len_or_tag(&self, field_path: &[usize]) -> bool {
        if self.full || self.allows_field(field_path) {
            return true;
        }
        field_path.is_empty() && self.len_or_tag
    }

    #[must_use]
    pub fn covers_shifted(&self, prefix: &[usize], callee: &Self) -> bool {
        if callee.is_empty() || self.full || self.allows_field(prefix) {
            return true;
        }
        if callee.full {
            return false;
        }
        if callee.len_or_tag && !self.allows_len_or_tag(prefix) {
            return false;
        }
        for sub in &callee.fields {
            let mut full_path = prefix.to_vec();
            full_path.extend_from_slice(sub);
            if !self.allows_field(&full_path) {
                return false;
            }
        }
        true
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinearSummary {
    Dead,
    Live {
        writes: Vec<WriteEffect>,
        post: Vec<SummaryFact>,
    },
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ReturnCert {
    pub dead_proof: Option<Recipe>,
    pub post_proofs: Vec<FactProof>,
}

#[must_use]
pub fn verify_write_effects(
    func: &MirFn,
    writes: &[WriteEffect],
    sums: &SummaryLookup<'_>,
) -> bool {
    if writes.len() != func.params.len() {
        return false;
    }
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if !stmt_respects_writes(func, stmt, writes, sums) {
                return false;
            }
        }
    }
    true
}

fn stmt_respects_writes(
    func: &MirFn,
    stmt: &MirStmt,
    writes: &[WriteEffect],
    sums: &SummaryLookup<'_>,
) -> bool {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            if !place_write_allowed(func, place, writes) {
                return false;
            }
            rvalue_side_effects_allowed(func, rvalue, writes)
        }
        MirStmt::ListPush { place, .. }
        | MirStmt::ListInsert { place, .. }
        | MirStmt::ListClear { place, .. }
        | MirStmt::ListTruncate { place, .. } => len_write_allowed(func, place, writes),
        MirStmt::Call {
            dest, callee, args, ..
        } => {
            if let Some(d) = dest
                && !place_write_allowed(func, d, writes)
            {
                return false;
            }
            call_args_respect_writes(func, callee.0, args, writes, sums)
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            if let Some(d) = dest
                && !place_write_allowed(func, d, writes)
            {
                return false;
            }
            for arg in args {
                if let Operand::AddrOf(p) = arg
                    && !place_write_allowed(func, p, writes)
                {
                    return false;
                }
            }
            if is_mut_fn_operand(func, callee) {
                for (p_idx, &local_id) in func.params.iter().enumerate() {
                    if matches!(func.locals[local_id.0].ty, MirType::Ptr(_)) && !writes[p_idx].full
                    {
                        return false;
                    }
                }
            }
            true
        }
        _ => true,
    }
}

fn mut_param_prefix(func: &MirFn, place: &Place) -> Option<(usize, Vec<usize>)> {
    let PlaceBase::Deref(id) = place.base else {
        return None;
    };
    let p_idx = func.params.iter().position(|&pid| pid == id)?;
    let mut fields = Vec::new();
    for proj in &place.projections {
        match proj {
            Projection::Field { field_idx, .. } => fields.push(*field_idx),
            Projection::Index { .. }
            | Projection::RefDeref { .. }
            | Projection::PtrDeref { .. } => return None,
        }
    }
    Some((p_idx, fields))
}

fn place_write_allowed(func: &MirFn, place: &Place, writes: &[WriteEffect]) -> bool {
    let Some((p_idx, fields)) = mut_param_prefix(func, place) else {
        return true;
    };
    writes[p_idx].allows_field(&fields)
}

fn len_write_allowed(func: &MirFn, place: &Place, writes: &[WriteEffect]) -> bool {
    let Some((p_idx, fields)) = mut_param_prefix(func, place) else {
        return true;
    };
    writes[p_idx].allows_len_or_tag(&fields)
}

fn rvalue_side_effects_allowed(func: &MirFn, rvalue: &Rvalue, writes: &[WriteEffect]) -> bool {
    match rvalue {
        Rvalue::ListPop { place, .. }
        | Rvalue::Replace { place, .. }
        | Rvalue::ListTryPush { place, .. }
        | Rvalue::ListTryInsert { place, .. } => len_write_allowed(func, place, writes),
        Rvalue::Use(Operand::AddrOf(place))
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ViewAddrOf { place, .. }
        | Rvalue::RefMakeMut { place, .. }
        | Rvalue::RefTryMakeMut { place, .. } => place_write_allowed(func, place, writes),
        Rvalue::MakeClosure { captures, .. } => captures.iter().all(|c| match &c.operand {
            Operand::AddrOf(p) => place_write_allowed(func, p, writes),
            _ => true,
        }),
        _ => true,
    }
}

fn call_args_respect_writes(
    func: &MirFn,
    callee_id: usize,
    args: &[Operand],
    writes: &[WriteEffect],
    sums: &SummaryLookup<'_>,
) -> bool {
    let callee_sum = sums.get(callee_id);
    for (arg_idx, arg) in args.iter().enumerate() {
        let Operand::AddrOf(place) = arg else {
            continue;
        };
        let Some((p_idx, prefix)) = mut_param_prefix(func, place) else {
            continue;
        };
        match callee_sum {
            Some(LinearSummary::Dead) => {}
            Some(LinearSummary::Live {
                writes: callee_writes,
                ..
            }) => {
                let Some(cw) = callee_writes.get(arg_idx) else {
                    return false;
                };
                if !writes[p_idx].covers_shifted(&prefix, cw) {
                    return false;
                }
            }
            None => {
                if !writes[p_idx].allows_field(&prefix) {
                    return false;
                }
            }
        }
    }
    true
}

#[must_use]
pub fn is_mut_fn_operand(func: &MirFn, callee: &Operand) -> bool {
    match callee {
        Operand::Copy(p) | Operand::Move(p) => matches!(p.ty, MirType::Fn { is_mut: true, .. }),
        Operand::AddrOf(p) => matches!(deref_mir_type(&p.ty), MirType::Fn { is_mut: true, .. }),
        _ => {
            let _ = func;
            false
        }
    }
}

#[must_use]
pub fn verify_return_summary(
    bank: &mut FactBank,
    func: &MirFn,
    ret_op: Option<&Operand>,
    summary: &LinearSummary,
    cert: &ReturnCert,
    mir: &MirModule,
) -> bool {
    match summary {
        LinearSummary::Dead => cert
            .dead_proof
            .as_ref()
            .is_some_and(|r| check_dead(bank, r)),
        LinearSummary::Live { post, .. } => {
            if cert.post_proofs.len() != post.len() {
                return false;
            }
            for (sfact, proof) in post.iter().zip(cert.post_proofs.iter()) {
                let Some(guards) = sfact
                    .guards
                    .iter()
                    .map(|g| g.instantiate(|sv| resolve_return_var(bank, func, ret_op, sv, mir)))
                    .collect::<Option<Vec<_>>>()
                else {
                    return false;
                };
                let Some(body) = sfact
                    .body
                    .instantiate(|sv| resolve_return_var(bank, func, ret_op, sv, mir))
                else {
                    return false;
                };
                if !check_guarded_fact(bank, &guards, &body, sfact.is_eq, proof) {
                    return false;
                }
            }
            true
        }
    }
}

#[must_use]
pub fn resolve_return_var(
    bank: &FactBank,
    func: &MirFn,
    ret_op: Option<&Operand>,
    svar: &SummaryVar,
    mir: &MirModule,
) -> Option<Affine> {
    match svar {
        SummaryVar::MaxInt => Some(Affine::var(Var::max_int())),
        SummaryVar::MinInt => Some(Affine::var(Var::min_int())),
        SummaryVar::ParamPre {
            param_idx,
            fields,
            leaf,
        } => Some(Affine::var(Var::new(
            BaseVar::EntryParam {
                param_idx: *param_idx,
                fields: fields.clone(),
                leaf: *leaf,
            },
            0,
        ))),
        SummaryVar::ParamPost {
            param_idx,
            fields,
            leaf,
        } => {
            let local_id = *func.params.get(*param_idx)?;
            let loc = func.locals.get(local_id.0)?;
            let deref = matches!(loc.ty, MirType::Ptr(_));
            let path = PlacePath {
                deref,
                local: local_id.0,
                fields: fields.clone(),
            };
            Some(Affine::var(
                bank.current_var(&BaseVar::Place { path, leaf: *leaf }),
            ))
        }
        SummaryVar::Ret { fields, leaf } => resolve_operand_leaf(bank, ret_op?, fields, *leaf, mir),
        SummaryVar::RetPayload {
            tag,
            field_idx,
            subfields,
            leaf,
        } => {
            let place = match ret_op? {
                Operand::Copy(p) | Operand::Move(p) => p,
                _ => return None,
            };
            let path = PlacePath::from_place(place)?;
            Some(Affine::var(bank.current_var(&BaseVar::Payload {
                path,
                tag: *tag,
                field_idx: *field_idx,
                subfields: subfields.clone(),
                leaf: *leaf,
            })))
        }
    }
}

#[must_use]
pub fn resolve_operand_leaf(
    bank: &FactBank,
    op: &Operand,
    fields: &[usize],
    leaf: VarLeaf,
    mir: &MirModule,
) -> Option<Affine> {
    if fields.is_empty() && leaf == VarLeaf::Value {
        if let Operand::AddrOf(p) = op {
            if !matches!(p.ty, MirType::Int(_) | MirType::Bool) {
                return None;
            }
            let path = PlacePath::from_place(p)?;
            return Some(Affine::var(bank.current_var(&BaseVar::place_val(path))));
        }
        return operand_affine(bank, op, mir);
    }
    if fields.is_empty() && leaf == VarLeaf::Len {
        match op {
            Operand::ConstString(s) => return i128::try_from(s.len()).ok().map(Affine::constant),
            Operand::ConstRef(cid) => match &mir.consts.get(cid.0)?.init {
                denim_mir::MirConstInit::String(s) => {
                    return i128::try_from(s.len()).ok().map(Affine::constant);
                }
                denim_mir::MirConstInit::Array { elems, .. } => {
                    return i128::try_from(elems.len()).ok().map(Affine::constant);
                }
                denim_mir::MirConstInit::ArrayZero { len, .. } => {
                    return i128::try_from(*len).ok().map(Affine::constant);
                }
                _ => {}
            },
            _ => {}
        }
    }
    let place = match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => p,
        _ => return None,
    };
    let mut path = PlacePath::from_place(place)?;
    path.fields.extend_from_slice(fields);
    Some(Affine::var(
        bank.current_var(&BaseVar::Place { path, leaf }),
    ))
}

fn resolve_operand_leaf_snapshot(
    snap: &VarSnapshot,
    op: &Operand,
    fields: &[usize],
    leaf: VarLeaf,
    mir: &MirModule,
) -> Option<Affine> {
    if fields.is_empty() && leaf == VarLeaf::Value {
        return match op {
            Operand::ConstInt(v, _) => Some(Affine::constant(*v)),
            Operand::ConstIntLimit { is_max, .. } => Some(Affine::var(if *is_max {
                Var::max_int()
            } else {
                Var::min_int()
            })),
            Operand::ConstBool(b) => Some(Affine::constant(i128::from(*b))),
            Operand::ConstRef(cid) => match &mir.consts.get(cid.0)?.init {
                denim_mir::MirConstInit::Int(v, _) => Some(Affine::constant(*v)),
                denim_mir::MirConstInit::Bool(b) => Some(Affine::constant(i128::from(*b))),
                _ => None,
            },
            Operand::Copy(p) | Operand::Move(p) => {
                if !matches!(p.ty, MirType::Int(_) | MirType::Bool) {
                    return None;
                }
                let path = PlacePath::from_place(p)?;
                Some(Affine::var(snap.var(&BaseVar::place_val(path))))
            }
            Operand::AddrOf(p) => {
                if !matches!(p.ty, MirType::Int(_) | MirType::Bool) {
                    return None;
                }
                let path = PlacePath::from_place(p)?;
                Some(Affine::var(snap.var(&BaseVar::place_val(path))))
            }
            Operand::ConstString(_) | Operand::FnRef(_) => None,
        };
    }
    if fields.is_empty() && leaf == VarLeaf::Len {
        match op {
            Operand::ConstString(s) => return i128::try_from(s.len()).ok().map(Affine::constant),
            Operand::ConstRef(cid) => match &mir.consts.get(cid.0)?.init {
                denim_mir::MirConstInit::String(s) => {
                    return i128::try_from(s.len()).ok().map(Affine::constant);
                }
                denim_mir::MirConstInit::Array { elems, .. } => {
                    return i128::try_from(elems.len()).ok().map(Affine::constant);
                }
                denim_mir::MirConstInit::ArrayZero { len, .. } => {
                    return i128::try_from(*len).ok().map(Affine::constant);
                }
                _ => {}
            },
            _ => {}
        }
    }
    let place = match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => p,
        _ => return None,
    };
    let mut path = PlacePath::from_place(place)?;
    path.fields.extend_from_slice(fields);
    Some(Affine::var(snap.var(&BaseVar::Place { path, leaf })))
}

pub fn apply_call(
    bank: &mut FactBank,
    dest: Option<&Place>,
    callee_id: usize,
    args: &[Operand],
    sums: &SummaryLookup<'_>,
    mir: &MirModule,
) {
    let dest_path = dest.and_then(PlacePath::from_place);

    let Some(summary) = sums.get(callee_id) else {
        if let (Some(d), Some(dp)) = (dest, &dest_path) {
            bank.forget_path(dp);
            bank.add_type_bounds(dp, &d.ty, mir);
        }
        for arg in args {
            if let Operand::AddrOf(p) = arg
                && let Some(path) = PlacePath::from_place(p)
            {
                bank.forget_path(&path);
                bank.add_type_bounds(&path, &p.ty, mir);
            }
        }
        return;
    };

    let pre_versions = bank.snapshot_versions();
    if let (Some(d), Some(dp)) = (dest, &dest_path) {
        bank.forget_path(dp);
        bank.add_type_bounds(dp, &d.ty, mir);
    }

    match summary {
        LinearSummary::Dead => {
            bank.add_contradiction();
        }
        LinearSummary::Live { writes, post } => {
            forget_written_args(bank, args, writes, mir);
            for sfact in post {
                let mut resolve_var = |sv: &SummaryVar| {
                    resolve_call_var(&pre_versions, bank, dest_path.as_ref(), args, sv, mir)
                };
                let Some(guards) = sfact
                    .guards
                    .iter()
                    .map(|g| g.instantiate(&mut resolve_var))
                    .collect::<Option<Vec<_>>>()
                else {
                    continue;
                };
                let Some(body) = sfact.body.instantiate(&mut resolve_var) else {
                    continue;
                };
                bank.add_fact(Fact {
                    guards,
                    body,
                    is_eq: sfact.is_eq,
                });
            }
        }
    }
}

fn forget_written_args(
    bank: &mut FactBank,
    args: &[Operand],
    writes: &[WriteEffect],
    mir: &MirModule,
) {
    for (idx, arg) in args.iter().enumerate() {
        let Operand::AddrOf(p) = arg else {
            continue;
        };
        let Some(base_path) = PlacePath::from_place(p) else {
            continue;
        };
        let Some(eff) = writes.get(idx) else {
            bank.forget_path(&base_path);
            bank.add_type_bounds(&base_path, &p.ty, mir);
            continue;
        };
        if eff.full {
            bank.forget_path(&base_path);
            bank.add_type_bounds(&base_path, &p.ty, mir);
            continue;
        }
        if eff.len_or_tag {
            let len_v = bank.bump_var(&BaseVar::place_len(base_path.clone()));
            bank.add_var_leaf_bounds(len_v, VarLeaf::Len, &p.ty, mir);
            let tag_v = bank.bump_var(&BaseVar::place_tag(base_path.clone()));
            bank.add_var_leaf_bounds(tag_v, VarLeaf::Tag, &p.ty, mir);
        }
        for field_chain in &eff.fields {
            let mut fpath = base_path.clone();
            fpath.fields.extend_from_slice(field_chain);
            bank.forget_path(&fpath);
            if let Some(fty) = resolve_field_ty(&p.ty, field_chain, mir) {
                bank.add_type_bounds(&fpath, fty, mir);
            }
        }
    }
}

fn resolve_call_var(
    pre_versions: &VarSnapshot,
    post_bank: &FactBank,
    dest_path: Option<&PlacePath>,
    args: &[Operand],
    svar: &SummaryVar,
    mir: &MirModule,
) -> Option<Affine> {
    match svar {
        SummaryVar::MaxInt => Some(Affine::var(Var::max_int())),
        SummaryVar::MinInt => Some(Affine::var(Var::min_int())),
        SummaryVar::ParamPre {
            param_idx,
            fields,
            leaf,
        } => resolve_operand_leaf_snapshot(pre_versions, args.get(*param_idx)?, fields, *leaf, mir),
        SummaryVar::ParamPost {
            param_idx,
            fields,
            leaf,
        } => resolve_operand_leaf(post_bank, args.get(*param_idx)?, fields, *leaf, mir),
        SummaryVar::Ret { fields, leaf } => {
            let mut path = dest_path?.clone();
            path.fields.extend_from_slice(fields);
            Some(Affine::var(
                post_bank.current_var(&BaseVar::Place { path, leaf: *leaf }),
            ))
        }
        SummaryVar::RetPayload {
            tag,
            field_idx,
            subfields,
            leaf,
        } => Some(Affine::var(post_bank.current_var(&BaseVar::Payload {
            path: dest_path?.clone(),
            tag: *tag,
            field_idx: *field_idx,
            subfields: subfields.clone(),
            leaf: *leaf,
        }))),
    }
}

fn resolve_field_ty<'a>(
    mut cur: &'a MirType,
    fields: &[usize],
    mir: &'a MirModule,
) -> Option<&'a MirType> {
    for &f_idx in fields {
        let MirType::Struct(sid) = cur else {
            return None;
        };
        cur = &mir.structs.get(sid.0)?.fields.get(f_idx)?.ty;
    }
    Some(cur)
}
