//! Entry snapshots, `mut` parameter write effects, and inferred parameter needs.

use std::collections::{BTreeMap, BTreeSet};

use denim_mir::{
    AssertOrigin, BinaryOp, CheckFact, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand,
    Place, PlaceBase, Projection, Rvalue,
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
                | MirStmt::ListInsert { place, .. }
                | MirStmt::ListClear { place, .. }
                | MirStmt::ListTruncate { place, .. }
                | MirStmt::ListReserve { place, .. } => Some(place),
                MirStmt::Swap { a, .. } => Some(a),
                MirStmt::Call { dest, .. }
                | MirStmt::CallIndirect { dest, .. }
                | MirStmt::ConceptCall { dest, .. } => dest.as_ref(),
                MirStmt::Check { .. }
                | MirStmt::Print { .. }
                | MirStmt::AtomicStore { .. }
                | MirStmt::LockSet { .. }
                | MirStmt::LoanStart { .. }
                | MirStmt::LoanEnd(_)
                | MirStmt::RefMakeMutEnd { .. }
                | MirStmt::LiveEnd { .. }
                | MirStmt::ContextPush { .. }
                | MirStmt::ContextPop { .. }
                | MirStmt::Drop { .. }
                | MirStmt::RawWrite { .. } => None,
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
            Projection::Index { .. }
            | Projection::RefDeref { .. }
            | Projection::PtrDeref { .. } => return (prefix, true),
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
                    | Rvalue::RefTryMakeMut { place: rp, .. }
                    | Rvalue::ListPop { place: rp, .. }
                    | Rvalue::Replace { place: rp, .. }
                    | Rvalue::ListTryPush { place: rp, .. }
                    | Rvalue::ListTryInsert { place: rp, .. }
                    | Rvalue::AddrOfPayload { place: rp, .. }
                    // A pointer made here may be written through later, by this function or a callee.
                    | Rvalue::ViewAddrOf { place: rp, .. } = rvalue.as_ref()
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
                | MirStmt::ListInsert { place, .. }
                | MirStmt::ListClear { place, .. }
                | MirStmt::ListTruncate { place, .. }
                | MirStmt::ListReserve { place, .. } => {
                    record_deref_place_write(&mut effects, place, &param_index_of, module);
                }
                MirStmt::Swap { a, b, .. } => {
                    record_deref_place_write(&mut effects, a, &param_index_of, module);
                    record_deref_place_write(&mut effects, b, &param_index_of, module);
                }
                MirStmt::Check { .. }
                | MirStmt::Print { .. }
                | MirStmt::AtomicStore { .. }
                | MirStmt::LockSet { .. }
                | MirStmt::LoanStart { .. }
                | MirStmt::LoanEnd(_)
                | MirStmt::RefMakeMutEnd { .. }
                | MirStmt::LiveEnd { .. }
                | MirStmt::ContextPush { .. }
                | MirStmt::ContextPop { .. }
                | MirStmt::Drop { .. }
                | MirStmt::RawWrite { .. } => {}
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
        Sym::Payload { .. }
        | Sym::ElemLen { .. }
        | Sym::CallPre { .. }
        | Sym::MaxInt
        | Sym::MinInt => None,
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

fn push_unique_need(out: &mut Vec<ParamNeed>, need: ParamNeed) {
    if !out.contains(&need) {
        out.push(need);
    }
}

/// Infers parameter-only `ParamNeed`s from an unproved check inside `func`.
pub fn collect_param_needs_for_check(
    fact: &CheckFact,
    core: &CoreState,
    env: &FnEnv<'_>,
    mutated_val_params: &BTreeSet<MirLocalId>,
    out: &mut Vec<ParamNeed>,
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
            collect_in_bounds_needs(index, len, core, env, &to_pre, out);
        }
        CheckFact::SliceInBounds {
            start,
            end,
            len,
            inclusive,
        } => {
            collect_slice_needs(start, end, len, *inclusive, core, env, &to_pre, out);
        }
        CheckFact::NonZero { divisor, .. } => {
            if let Some((dsym, 0)) = resolve_affine_param(divisor, core, env, &to_pre) {
                push_unique_need(out, ParamNeed::NonZero { sym: dsym });
            }
        }
        CheckFact::ShiftInRange { kind, shift } => {
            let s = eval_operand(core, shift, env);
            if let Some((ssym, off)) = resolve_affine_param(shift, core, env, &to_pre) {
                if !s.iv.lo.is_some_and(|l| l >= 0)
                    && let Some(min) = 0i128.checked_sub(off)
                {
                    push_unique_need(
                        out,
                        ParamNeed::LowerBound {
                            sym: ssym.clone(),
                            min,
                        },
                    );
                }
                let max_s = i128::from(env.int_bit_width(*kind)) - 1;
                if !s.iv.hi.is_some_and(|h| h <= max_s)
                    && let Some(max) = max_s.checked_sub(off)
                {
                    push_unique_need(out, ParamNeed::UpperBound { sym: ssym, max });
                }
            }
        }
        CheckFact::InIntRange { value, to, .. } if !to.is_wrapping() => {
            let v = eval_operand(core, value, env);
            if let Some((vsym, off)) = resolve_affine_param(value, core, env, &to_pre) {
                let to_min = env.int_min(*to);
                let to_max = env.int_max(*to);
                if !v.iv.lo.is_some_and(|l| l >= to_min)
                    && let Some(min) = to_min.checked_sub(off)
                {
                    push_unique_need(
                        out,
                        ParamNeed::LowerBound {
                            sym: vsym.clone(),
                            min,
                        },
                    );
                }
                if !v.iv.hi.is_some_and(|h| h <= to_max)
                    && let Some(max) = to_max.checked_sub(off)
                {
                    push_unique_need(out, ParamNeed::UpperBound { sym: vsym, max });
                }
            }
        }
        CheckFact::Assert {
            cond,
            origin: AssertOrigin::CallerReq { .. },
            ..
        } => {
            collect_caller_req_needs(cond, core, env, &to_pre, out);
        }
        CheckFact::Assert {
            cond,
            origin: AssertOrigin::StructInvariant { .. },
            ..
        } if env.func.rule_check_struct.is_some() => {
            collect_caller_req_needs(cond, core, env, &to_pre, out);
        }
        CheckFact::Assert {
            cond,
            origin: AssertOrigin::ElemRule { .. },
            ..
        } if env.func.rule_check_elem.is_some() => {
            collect_caller_req_needs(cond, core, env, &to_pre, out);
        }
        _ => {}
    }
}

fn collect_in_bounds_needs(
    index: &Operand,
    len: &Operand,
    core: &CoreState,
    env: &FnEnv<'_>,
    to_pre: &impl Fn(&Sym) -> Option<SumSym>,
    out: &mut Vec<ParamNeed>,
) {
    let idx = eval_operand(core, index, env);
    let len_v = eval_operand(core, len, env);
    if let Some((isym, off)) = resolve_affine_param(index, core, env, to_pre) {
        if !idx.iv.lo.is_some_and(|l| l >= 0)
            && let Some(min) = 0i128.checked_sub(off)
        {
            push_unique_need(
                out,
                ParamNeed::LowerBound {
                    sym: isym.clone(),
                    min,
                },
            );
        }
        if let Some((lsym, loff)) = resolve_affine_param(len, core, env, to_pre)
            && let Some(bound) = loff.checked_sub(off).and_then(|d| d.checked_sub(1))
        {
            push_unique_need(
                out,
                ParamNeed::Diff {
                    lhs: isym,
                    rhs: lsym,
                    bound,
                },
            );
        } else if let Some(l_exact) = len_v.iv.as_exact()
            && let Some(max_i) = l_exact.checked_sub(1).and_then(|m| m.checked_sub(off))
        {
            push_unique_need(
                out,
                ParamNeed::UpperBound {
                    sym: isym,
                    max: max_i,
                },
            );
        }
    } else if let Some(c) = idx.iv.as_exact()
        && c >= 0
        && let Some((lsym, loff)) = resolve_affine_param(len, core, env, to_pre)
        && let Some(min) = c.checked_add(1).and_then(|m| m.checked_sub(loff))
    {
        push_unique_need(out, ParamNeed::LowerBound { sym: lsym, min });
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_slice_needs(
    start: &Operand,
    end: &Operand,
    len: &Operand,
    inclusive: bool,
    core: &CoreState,
    env: &FnEnv<'_>,
    to_pre: &impl Fn(&Sym) -> Option<SumSym>,
    out: &mut Vec<ParamNeed>,
) {
    let s_val = eval_operand(core, start, env);
    let e_val = eval_operand(core, end, env);
    let l_val = eval_operand(core, len, env);
    let s_aff = resolve_affine_param(start, core, env, to_pre);
    let e_aff = resolve_affine_param(end, core, env, to_pre);
    let l_aff = resolve_affine_param(len, core, env, to_pre);
    if let Some((ssym, soff)) = s_aff.as_ref()
        && !s_val.iv.lo.is_some_and(|l| l >= 0)
        && let Some(min) = 0i128.checked_sub(*soff)
    {
        push_unique_need(
            out,
            ParamNeed::LowerBound {
                sym: ssym.clone(),
                min,
            },
        );
    }
    emit_le_need(
        s_aff.as_ref(),
        s_val.iv.as_exact(),
        e_aff.as_ref(),
        e_val.iv.as_exact(),
        0,
        out,
    );
    let hi_bias = if inclusive { -1 } else { 0 };
    emit_le_need(
        e_aff.as_ref(),
        e_val.iv.as_exact(),
        l_aff.as_ref(),
        l_val.iv.as_exact(),
        hi_bias,
        out,
    );
}

fn collect_caller_req_needs(
    cond: &Operand,
    core: &CoreState,
    env: &FnEnv<'_>,
    to_pre: &impl Fn(&Sym) -> Option<SumSym>,
    out: &mut Vec<ParamNeed>,
) {
    let (Operand::Copy(p) | Operand::Move(p)) = cond else {
        return;
    };
    if !p.projections.is_empty() {
        return;
    }
    let PlaceBase::Local(cond_lid) = p.base else {
        return;
    };
    let Some((op, lhs, rhs)) = find_unique_binary_def(env.func, cond_lid) else {
        return;
    };
    if op == BinaryOp::And {
        collect_caller_req_needs(lhs, core, env, to_pre, out);
        collect_caller_req_needs(rhs, core, env, to_pre, out);
        return;
    }
    let l_val = eval_operand(core, lhs, env);
    let r_val = eval_operand(core, rhs, env);
    let l_aff = resolve_affine_param(lhs, core, env, to_pre);
    let r_aff = resolve_affine_param(rhs, core, env, to_pre);
    match op {
        BinaryOp::Eq => {
            emit_le_need(
                l_aff.as_ref(),
                l_val.iv.as_exact(),
                r_aff.as_ref(),
                r_val.iv.as_exact(),
                0,
                out,
            );
            emit_le_need(
                r_aff.as_ref(),
                r_val.iv.as_exact(),
                l_aff.as_ref(),
                l_val.iv.as_exact(),
                0,
                out,
            );
        }
        BinaryOp::Lt => emit_le_need(
            l_aff.as_ref(),
            l_val.iv.as_exact(),
            r_aff.as_ref(),
            r_val.iv.as_exact(),
            -1,
            out,
        ),
        BinaryOp::LtEq => emit_le_need(
            l_aff.as_ref(),
            l_val.iv.as_exact(),
            r_aff.as_ref(),
            r_val.iv.as_exact(),
            0,
            out,
        ),
        BinaryOp::Gt => emit_le_need(
            r_aff.as_ref(),
            r_val.iv.as_exact(),
            l_aff.as_ref(),
            l_val.iv.as_exact(),
            -1,
            out,
        ),
        BinaryOp::GtEq => emit_le_need(
            r_aff.as_ref(),
            r_val.iv.as_exact(),
            l_aff.as_ref(),
            l_val.iv.as_exact(),
            0,
            out,
        ),
        BinaryOp::NotEq => {
            if r_val.iv.as_exact() == Some(0)
                && let Some((sym, 0)) = l_aff
            {
                push_unique_need(out, ParamNeed::NonZero { sym });
            } else if l_val.iv.as_exact() == Some(0)
                && let Some((sym, 0)) = r_aff
            {
                push_unique_need(out, ParamNeed::NonZero { sym });
            }
        }
        _ => {}
    }
}

/// Emits a `ParamNeed` for `lhs <= rhs + bias`.
fn emit_le_need(
    lhs_aff: Option<&(SumSym, i128)>,
    lhs_const: Option<i128>,
    rhs_aff: Option<&(SumSym, i128)>,
    rhs_const: Option<i128>,
    bias: i128,
    out: &mut Vec<ParamNeed>,
) {
    match (lhs_aff, lhs_const, rhs_aff, rhs_const) {
        (Some((lsym, loff)), _, Some((rsym, roff)), _) => {
            if lsym != rsym
                && let Some(bound) = roff.checked_add(bias).and_then(|v| v.checked_sub(*loff))
            {
                push_unique_need(
                    out,
                    ParamNeed::Diff {
                        lhs: lsym.clone(),
                        rhs: rsym.clone(),
                        bound,
                    },
                );
            }
        }
        (Some((lsym, loff)), _, None, Some(rc)) => {
            if let Some(max) = rc.checked_add(bias).and_then(|v| v.checked_sub(*loff)) {
                push_unique_need(
                    out,
                    ParamNeed::UpperBound {
                        sym: lsym.clone(),
                        max,
                    },
                );
            }
        }
        (None, Some(lc), Some((rsym, roff)), _) => {
            if let Some(min) = lc.checked_sub(bias).and_then(|v| v.checked_sub(*roff)) {
                push_unique_need(
                    out,
                    ParamNeed::LowerBound {
                        sym: rsym.clone(),
                        min,
                    },
                );
            }
        }
        _ => {}
    }
}

/// Resolves `op` to `(SumSym, offset)` representing `sym + offset`.
fn resolve_affine_param(
    op: &Operand,
    core: &CoreState,
    env: &FnEnv<'_>,
    to_pre: &impl Fn(&Sym) -> Option<SumSym>,
) -> Option<(SumSym, i128)> {
    let v = eval_operand(core, op, env);
    if let Some(sym) = v.sym.as_ref().and_then(to_pre) {
        return Some((sym, 0));
    }
    let (Operand::Copy(p) | Operand::Move(p)) = op else {
        return None;
    };
    if !p.projections.is_empty() {
        return None;
    }
    let PlaceBase::Local(lid) = p.base else {
        return None;
    };
    let (bop, lhs, rhs) = find_unique_binary_def(env.func, lid)?;
    match bop {
        BinaryOp::Add => {
            let lv = eval_operand(core, lhs, env);
            let rv = eval_operand(core, rhs, env);
            if let (Some(sym), Some(c)) = (lv.sym.as_ref().and_then(to_pre), rv.iv.as_exact()) {
                return Some((sym, c));
            }
            if let (Some(c), Some(sym)) = (lv.iv.as_exact(), rv.sym.as_ref().and_then(to_pre)) {
                return Some((sym, c));
            }
            None
        }
        BinaryOp::Sub => {
            let lv = eval_operand(core, lhs, env);
            let rv = eval_operand(core, rhs, env);
            if let (Some(sym), Some(c)) = (lv.sym.as_ref().and_then(to_pre), rv.iv.as_exact()) {
                return c.checked_neg().map(|neg| (sym, neg));
            }
            None
        }
        _ => None,
    }
}

fn find_unique_binary_def(func: &MirFn, lid: MirLocalId) -> Option<(BinaryOp, &Operand, &Operand)> {
    let mut found = None;
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && place.base == PlaceBase::Local(lid)
            {
                if found.is_some() {
                    return None;
                }
                if let Rvalue::Binary { op, lhs, rhs, .. } = rvalue.as_ref() {
                    found = Some((*op, lhs, rhs));
                } else {
                    return None;
                }
            }
        }
    }
    found
}
