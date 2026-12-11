//! Entry snapshots, `mut` parameter write effects, and inferred parameter needs.

use std::collections::{BTreeMap, BTreeSet};

use proto_mir::{
    CheckFact, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, Place, PlaceBase,
    Projection, Rvalue,
};

use crate::check::eval_operand;
use crate::domain::{AbsState, CoreState, FnEnv, PlaceBaseKey, PlaceKey, Sym, SymLeaf};

use super::{
    FnSummary, MAX_ENTRY_SNAPSHOTS, ParamNeed, ParamWriteEffect, SumSym, collect_type_leaves,
};

/// Returns which non-`mut` parameters are ever written or addr-taken inside `func`.
#[must_use]
pub fn find_mutated_value_params(func: &MirFn, env: &FnEnv<'_>) -> BTreeSet<MirLocalId> {
    let mut mutated = BTreeSet::new();
    for &pid in &func.params {
        if !matches!(func.locals[pid.0].ty, MirType::Ptr(_)) && env.addr_taken_locals.contains(&pid)
        {
            mutated.insert(pid);
        }
    }
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            let written = match stmt {
                MirStmt::Assign { place, .. }
                | MirStmt::ListPush { place, .. }
                | MirStmt::ListClear { place, .. }
                | MirStmt::ListTruncate { place, .. }
                | MirStmt::ListReserve { place, .. } => Some(place),
                MirStmt::Call { dest, .. }
                | MirStmt::CallIndirect { dest, .. }
                | MirStmt::ConceptCall { dest, .. } => dest.as_ref(),
                MirStmt::Check { .. }
                | MirStmt::Print { .. }
                | MirStmt::AtomicStore { .. }
                | MirStmt::LockSet { .. }
                | MirStmt::LoanStart { .. }
                | MirStmt::LoanEnd(_)
                | MirStmt::LiveEnd { .. }
                | MirStmt::ContextPush { .. }
                | MirStmt::ContextPop { .. }
                | MirStmt::Drop { .. } => None,
            };
            if let Some(p) = written
                && let PlaceBase::Local(lid) = p.base
                && func.params.contains(&lid)
            {
                mutated.insert(lid);
            }
        }
    }
    mutated
}

/// Builds the entry `AbsState` for `func`, binding `Sym::EntryParam` ghost snapshots
/// to every `mut` parameter (and any written/addr-taken value parameter) so postconditions
/// can relate post-call and return values to pre-call values.
#[must_use]
pub fn build_entry_state(func: &MirFn, env: &FnEnv<'_>) -> AbsState {
    let mut core = CoreState::new();
    let mutated_val_params = find_mutated_value_params(func, env);
    let mut total_snaps = 0usize;

    for (param_idx, &pid) in func.params.iter().enumerate() {
        if total_snaps >= MAX_ENTRY_SNAPSHOTS {
            break;
        }
        let loc = &func.locals[pid.0];
        let (base, pointee_ty) = match &loc.ty {
            MirType::Ptr(inner) => (PlaceBaseKey::Deref(pid.0), inner.as_ref()),
            other if mutated_val_params.contains(&pid) => (PlaceBaseKey::Local(pid.0), other),
            _ => continue,
        };
        let mut leaves = Vec::new();
        let mut prefix = Vec::new();
        collect_type_leaves(pointee_ty, env.module, &mut prefix, 0, &mut leaves);
        for (fields, leaf) in leaves {
            if total_snaps >= MAX_ENTRY_SNAPSHOTS {
                break;
            }
            let live_sym = Sym::from_place_leaf(
                PlaceKey {
                    base,
                    fields: fields.clone(),
                },
                leaf,
            );
            let entry_sym = Sym::EntryParam {
                param_idx,
                fields,
                leaf,
            };
            let _ = core.add_eq_offset(live_sym, entry_sym, 0, env);
            total_snaps += 1;
        }
    }

    AbsState::Live {
        core,
        bools: BTreeMap::new(),
        variants: BTreeMap::new(),
    }
}

fn split_place_field_prefix(place: &Place) -> (Vec<usize>, bool) {
    let mut prefix = Vec::new();
    for proj in &place.projections {
        match proj {
            Projection::Field { field_idx, .. } => prefix.push(*field_idx),
            Projection::Index { .. } | Projection::RefDeref { .. } => return (prefix, true),
        }
    }
    (prefix, false)
}

fn record_deref_place_write(
    effects: &mut [ParamWriteEffect],
    place: &Place,
    param_index_of: &BTreeMap<MirLocalId, usize>,
    module: &MirModule,
) {
    if let PlaceBase::Deref(pid) = place.base
        && let Some(&pidx) = param_index_of.get(&pid)
    {
        let (prefix, has_index) = split_place_field_prefix(place);
        if has_index {
            effects[pidx].record_elem_write(place.ty.clone(), &prefix, module);
        } else {
            effects[pidx].record_field(prefix);
        }
    }
}

fn record_call_arg_mut_writes(
    effects: &mut [ParamWriteEffect],
    args: &[Operand],
    callee_sum: Option<&FnSummary>,
    param_index_of: &BTreeMap<MirLocalId, usize>,
    module: &MirModule,
) {
    for (arg_idx, arg) in args.iter().enumerate() {
        let callee_eff = match callee_sum {
            Some(FnSummary::Bottom) => ParamWriteEffect::Unchanged,
            Some(FnSummary::Reachable(rs)) => rs
                .mut_writes
                .get(arg_idx)
                .cloned()
                .unwrap_or(ParamWriteEffect::Full),
            None => ParamWriteEffect::Full,
        };
        match arg {
            Operand::AddrOf(place) => {
                if let PlaceBase::Deref(pid) = place.base
                    && let Some(&pidx) = param_index_of.get(&pid)
                {
                    let (prefix, has_index) = split_place_field_prefix(place);
                    if has_index {
                        if callee_eff != ParamWriteEffect::Unchanged {
                            effects[pidx].record_elem_write(place.ty.clone(), &prefix, module);
                        }
                    } else {
                        let composed = callee_eff.compose_with_prefix(&prefix);
                        effects[pidx] = effects[pidx].join(&composed);
                    }
                }
            }
            Operand::Copy(place) if matches!(place.ty, MirType::Ptr(_)) => {
                if let PlaceBase::Local(pid) = place.base
                    && let Some(&pidx) = param_index_of.get(&pid)
                {
                    effects[pidx] = effects[pidx].join(&callee_eff);
                }
            }
            _ => {}
        }
    }
}

/// Computes sound per-parameter write effects for `func` by scanning direct writes
/// and composing transitive effects of callees.
#[must_use]
pub(super) fn compute_mut_writes(
    func: &MirFn,
    module: &MirModule,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<ParamWriteEffect> {
    let mut effects: Vec<ParamWriteEffect> = vec![ParamWriteEffect::Unchanged; func.params.len()];
    let param_index_of: BTreeMap<MirLocalId, usize> = func
        .params
        .iter()
        .enumerate()
        .map(|(i, &lid)| (lid, i))
        .collect();

    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. } => {
                    record_deref_place_write(&mut effects, place, &param_index_of, module);
                    if let Rvalue::RefMakeMut { place: rp, .. }
                    | Rvalue::RefTryMakeMut { place: rp, .. } = rvalue.as_ref()
                    {
                        record_deref_place_write(&mut effects, rp, &param_index_of, module);
                    }
                    // Conservatively mark a `mut` param `Full` if its pointer escapes into a local.
                    if let Rvalue::Use(op) = rvalue.as_ref() {
                        match op {
                            Operand::AddrOf(p) => {
                                if let PlaceBase::Deref(pid) = p.base
                                    && let Some(&pidx) = param_index_of.get(&pid)
                                {
                                    effects[pidx] = ParamWriteEffect::Full;
                                }
                            }
                            Operand::Copy(p) if matches!(p.ty, MirType::Ptr(_)) => {
                                if let PlaceBase::Local(pid) = p.base
                                    && let Some(&pidx) = param_index_of.get(&pid)
                                {
                                    effects[pidx] = ParamWriteEffect::Full;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                MirStmt::Call {
                    dest, callee, args, ..
                } => {
                    if let Some(d) = dest {
                        record_deref_place_write(&mut effects, d, &param_index_of, module);
                    }
                    record_call_arg_mut_writes(
                        &mut effects,
                        args,
                        summaries.get(&callee.0),
                        &param_index_of,
                        module,
                    );
                }
                MirStmt::CallIndirect { dest, .. } | MirStmt::ConceptCall { dest, .. } => {
                    if let Some(d) = dest {
                        record_deref_place_write(&mut effects, d, &param_index_of, module);
                    }
                    for (pidx, &pid) in func.params.iter().enumerate() {
                        if matches!(func.locals[pid.0].ty, MirType::Ptr(_)) {
                            effects[pidx] = ParamWriteEffect::Full;
                        }
                    }
                }
                MirStmt::ListPush { place, .. }
                | MirStmt::ListClear { place, .. }
                | MirStmt::ListTruncate { place, .. }
                | MirStmt::ListReserve { place, .. } => {
                    record_deref_place_write(&mut effects, place, &param_index_of, module);
                }
                MirStmt::Check { .. }
                | MirStmt::Print { .. }
                | MirStmt::AtomicStore { .. }
                | MirStmt::LockSet { .. }
                | MirStmt::LoanStart { .. }
                | MirStmt::LoanEnd(_)
                | MirStmt::LiveEnd { .. }
                | MirStmt::ContextPush { .. }
                | MirStmt::ContextPop { .. }
                | MirStmt::Drop { .. } => {}
            }
        }
    }

    effects
}

fn direct_param_pre(
    sym: &Sym,
    param_idx_of: &BTreeMap<MirLocalId, usize>,
    mutated_val_params: &BTreeSet<MirLocalId>,
    env: &FnEnv<'_>,
) -> Option<SumSym> {
    match sym {
        Sym::EntryParam {
            param_idx,
            fields,
            leaf,
        } => Some(SumSym::ParamPre {
            param_idx: *param_idx,
            fields: fields.clone(),
            leaf: *leaf,
        }),
        Sym::Place(pk) | Sym::Len(pk) | Sym::Tag(pk) => {
            let PlaceBaseKey::Local(id) = pk.base else {
                return None;
            };
            let lid = MirLocalId(id);
            let &pidx = param_idx_of.get(&lid)?;
            if mutated_val_params.contains(&lid)
                || matches!(env.func.locals[id].ty, MirType::Ptr(_))
            {
                return None;
            }
            let leaf = match sym {
                Sym::Place(_) => SymLeaf::Value,
                Sym::Len(_) => SymLeaf::Len,
                Sym::Tag(_) => SymLeaf::Tag,
                _ => unreachable!(),
            };
            Some(SumSym::ParamPre {
                param_idx: pidx,
                fields: pk.fields.clone(),
                leaf,
            })
        }
        Sym::Payload { .. } | Sym::CallPre { .. } => None,
    }
}

fn sym_to_param_pre(
    sym: &Sym,
    core: &CoreState,
    param_idx_of: &BTreeMap<MirLocalId, usize>,
    mutated_val_params: &BTreeSet<MirLocalId>,
    env: &FnEnv<'_>,
) -> Option<SumSym> {
    if let Some(direct) = direct_param_pre(sym, param_idx_of, mutated_val_params, env) {
        return Some(direct);
    }
    if matches!(sym, Sym::Payload { .. } | Sym::CallPre { .. }) {
        return None;
    }
    for ((u, v), &c) in &core.diffs {
        if u == sym
            && c == 0
            && core.diffs.get(&(v.clone(), sym.clone())) == Some(&0)
            && let Some(found) = direct_param_pre(v, param_idx_of, mutated_val_params, env)
        {
            return Some(found);
        }
    }
    None
}

/// Infers parameter-only `ParamNeed`s from an unproved check inside `func`.
pub fn collect_param_needs_for_check(
    fact: &CheckFact,
    core: &CoreState,
    env: &FnEnv<'_>,
    mutated_val_params: &BTreeSet<MirLocalId>,
    out: &mut BTreeSet<ParamNeed>,
) {
    let param_idx_of: BTreeMap<MirLocalId, usize> = env
        .func
        .params
        .iter()
        .enumerate()
        .map(|(i, &lid)| (lid, i))
        .collect();
    let to_pre = |s: &Sym| sym_to_param_pre(s, core, &param_idx_of, mutated_val_params, env);

    match fact {
        CheckFact::InBounds { index, len } => {
            let idx = eval_operand(core, index, env);
            let len_v = eval_operand(core, len, env);
            if let Some(isym) = idx.sym.as_ref().and_then(to_pre) {
                if !idx.iv.lo.is_some_and(|l| l >= 0) {
                    out.insert(ParamNeed::LowerBound {
                        sym: isym.clone(),
                        min: 0,
                    });
                }
                if let Some(lsym) = len_v.sym.as_ref().and_then(to_pre) {
                    out.insert(ParamNeed::Diff {
                        lhs: isym,
                        rhs: lsym,
                        bound: -1,
                    });
                } else if let Some(l_exact) = len_v.iv.as_exact()
                    && let Some(max_i) = l_exact.checked_sub(1)
                {
                    out.insert(ParamNeed::UpperBound {
                        sym: isym,
                        max: max_i,
                    });
                }
            }
        }
        CheckFact::NonZero { divisor, .. } => {
            let d = eval_operand(core, divisor, env);
            if let Some(dsym) = d.sym.as_ref().and_then(to_pre) {
                out.insert(ParamNeed::NonZero { sym: dsym });
            }
        }
        CheckFact::ShiftInRange { kind, shift } => {
            let s = eval_operand(core, shift, env);
            if let Some(ssym) = s.sym.as_ref().and_then(to_pre) {
                if !s.iv.lo.is_some_and(|l| l >= 0) {
                    out.insert(ParamNeed::LowerBound {
                        sym: ssym.clone(),
                        min: 0,
                    });
                }
                let max_s = i128::from(kind.bit_width()) - 1;
                if !s.iv.hi.is_some_and(|h| h <= max_s) {
                    out.insert(ParamNeed::UpperBound {
                        sym: ssym,
                        max: max_s,
                    });
                }
            }
        }
        CheckFact::InIntRange { value, to, .. } if !to.is_wrapping() => {
            let v = eval_operand(core, value, env);
            if let Some(vsym) = v.sym.as_ref().and_then(to_pre) {
                if !v.iv.lo.is_some_and(|l| l >= to.min_value()) {
                    out.insert(ParamNeed::LowerBound {
                        sym: vsym.clone(),
                        min: to.min_value(),
                    });
                }
                if !v.iv.hi.is_some_and(|h| h <= to.max_value()) {
                    out.insert(ParamNeed::UpperBound {
                        sym: vsym,
                        max: to.max_value(),
                    });
                }
            }
        }
        _ => {}
    }
}
