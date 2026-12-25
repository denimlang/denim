//! Loop-specific inferences beyond basic widening:
//! 1. Loop-stepped counters and constant-per-pass additive growth (`lin_bounds`),
//!    verified inductively via Houdini + Tarski post-fixpoint.
//! 2. Bounded small fixed-pass loop unrolling (<= 32 passes), emitting monotone
//!    prefix-guarded bounds (`idx <= k => v in [L[k], U[k]]`) that `certify/`
//!    verifies inductively with zero `certify/` edits.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use denim_mir::{
    BinaryOp, BlockId, MirFn, MirLocalId, MirStmt, MirType, Operand, PlaceBase, Rvalue, Terminator,
};

fn term_succs(term: &Terminator) -> Vec<BlockId> {
    match *term {
        Terminator::Goto(t) => vec![t],
        Terminator::Branch {
            then_bb, else_bb, ..
        } => vec![then_bb, else_bb],
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

use crate::check::eval_operand;
use crate::domain::{AbsState, CoreState, FnEnv, Interval, PlaceBaseKey, PlaceKey, Sym};
use crate::summary::FnSummary;

use super::invariants::{is_post_fixpoint, settle_under_pinned_headers};
use super::{BlockLiveness, step_synchronous, transfer_stmt, transfer_terminator};

const MAX_HOUDINI_ROUNDS: usize = 16;
const MAX_UNROLL_PASSES: i128 = 32;

type LinCandidate = (Vec<(Sym, i128)>, i128);

struct NaturalLoop {
    header: BlockId,
    blocks: BTreeSet<BlockId>,
    pre_preds: Vec<BlockId>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn refine_with_loop_inferences(
    func: &MirFn,
    entry_state: &AbsState,
    in_states: Vec<AbsState>,
    loop_headers: &HashSet<BlockId>,
    rpo_blocks: &[BlockId],
    rpo_idx: &BTreeMap<BlockId, usize>,
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    if loop_headers.is_empty() {
        return in_states;
    }
    let loops = collect_natural_loops(func, loop_headers, rpo_idx);
    let in_states = refine_with_loop_lin_bounds(
        func,
        entry_state,
        in_states,
        &loops,
        rpo_blocks,
        rpo_idx,
        live,
        env,
        summaries,
    );
    let in_states = refine_with_loop_lin_bounds(
        func,
        entry_state,
        in_states,
        &loops,
        rpo_blocks,
        rpo_idx,
        live,
        env,
        summaries,
    );
    refine_with_loop_unroll(
        func,
        entry_state,
        in_states,
        &loops,
        rpo_blocks,
        rpo_idx,
        live,
        env,
        summaries,
    )
}

pub(crate) fn collect_loop_exiting_blocks(func: &MirFn) -> BTreeSet<BlockId> {
    if func.blocks.is_empty() {
        return BTreeSet::new();
    }
    let (_, rpo_idx, loop_headers) = super::compute_rpo_and_headers(func);
    if loop_headers.is_empty() {
        return BTreeSet::new();
    }
    let loops = collect_natural_loops(func, &loop_headers, &rpo_idx);
    let mut exiting = BTreeSet::new();
    for lp in &loops {
        for &bb in &lp.blocks {
            if let Terminator::Branch {
                then_bb, else_bb, ..
            } = func.blocks[bb.0].terminator
                && (bb == lp.header
                    || !lp.blocks.contains(&then_bb)
                    || !lp.blocks.contains(&else_bb))
            {
                exiting.insert(bb);
            }
        }
    }
    exiting
}

fn collect_natural_loops(
    func: &MirFn,
    loop_headers: &HashSet<BlockId>,
    rpo_idx: &BTreeMap<BlockId, usize>,
) -> Vec<NaturalLoop> {
    let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); func.blocks.len()];
    for (bi, bb) in func.blocks.iter().enumerate() {
        for succ in term_succs(&bb.terminator) {
            preds[succ.0].push(BlockId(bi));
        }
    }

    let mut headers: Vec<BlockId> = loop_headers.iter().copied().collect();
    headers.sort_by_key(|h| rpo_idx.get(h).copied().unwrap_or(usize::MAX));

    let mut out = Vec::new();
    for header in headers {
        let Some(&h_rpo) = rpo_idx.get(&header) else {
            continue;
        };
        let mut pre_preds = Vec::new();
        let mut back_preds = Vec::new();
        for &p in &preds[header.0] {
            if let Some(&p_rpo) = rpo_idx.get(&p) {
                if p_rpo >= h_rpo {
                    back_preds.push(p);
                } else {
                    pre_preds.push(p);
                }
            }
        }
        if back_preds.is_empty() || pre_preds.is_empty() {
            continue;
        }
        let mut blocks = BTreeSet::new();
        blocks.insert(header);
        let mut stack = back_preds.clone();
        while let Some(cur) = stack.pop() {
            if blocks.insert(cur) {
                for &p in &preds[cur.0] {
                    if !blocks.contains(&p) {
                        stack.push(p);
                    }
                }
            }
        }
        out.push(NaturalLoop {
            header,
            blocks,
            pre_preds,
        });
    }
    out
}

fn compute_loop_entry_state(
    func: &MirFn,
    lp: &NaturalLoop,
    in_states: &[AbsState],
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> AbsState {
    let mut acc = AbsState::Bottom;
    for &pred in &lp.pre_preds {
        let mut st = in_states[pred.0].clone();
        if st.is_bottom() {
            continue;
        }
        let bb = &func.blocks[pred.0];
        for stmt in &bb.stmts {
            transfer_stmt(&mut st, stmt, env, summaries);
            if st.is_bottom() {
                break;
            }
        }
        for (succ, mut edge_st) in transfer_terminator(st, &bb.terminator, env) {
            if succ != lp.header || edge_st.is_bottom() {
                continue;
            }
            edge_st.prune_dead_temps(&live.locals_in[succ.0], &live.bools_in[succ.0], env);
            acc = if acc.is_bottom() {
                edge_st
            } else {
                acc.join(&edge_st, env)
            };
        }
    }
    acc
}

struct LoopMutations {
    val_mutated: HashSet<MirLocalId>,
    len_mutated: HashSet<MirLocalId>,
}

fn find_mutated_locals(func: &MirFn, blocks: &BTreeSet<BlockId>) -> LoopMutations {
    let mut val_mutated = HashSet::new();
    let mut len_mutated = HashSet::new();
    for &bb_id in blocks {
        for stmt in &func.blocks[bb_id.0].stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. } => {
                    let is_elem_write = place
                        .projections
                        .iter()
                        .any(|p| matches!(p, denim_mir::Projection::Index { .. }));
                    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base {
                        val_mutated.insert(id);
                        if !is_elem_write {
                            len_mutated.insert(id);
                        }
                    }
                    if let Rvalue::ListPop { place: lp, .. }
                    | Rvalue::Replace { place: lp, .. }
                    | Rvalue::ListTryPush { place: lp, .. }
                    | Rvalue::ListTryInsert { place: lp, .. } = rvalue.as_ref()
                        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = lp.base
                    {
                        val_mutated.insert(id);
                        len_mutated.insert(id);
                    }
                }
                MirStmt::ListPush { place, .. }
                | MirStmt::ListInsert { place, .. }
                | MirStmt::ListClear { place, .. }
                | MirStmt::ListTruncate { place, .. } => {
                    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base {
                        val_mutated.insert(id);
                        len_mutated.insert(id);
                    }
                }
                MirStmt::Swap { a, .. } => {
                    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = a.base {
                        val_mutated.insert(id);
                    }
                }
                MirStmt::Call { dest, args, .. } | MirStmt::CallIndirect { dest, args, .. } => {
                    if let Some(d) = dest
                        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = d.base
                    {
                        val_mutated.insert(id);
                        len_mutated.insert(id);
                    }
                    for a in args {
                        if let Operand::AddrOf(p) = a
                            && let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
                        {
                            val_mutated.insert(id);
                            len_mutated.insert(id);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    LoopMutations {
        val_mutated,
        len_mutated,
    }
}

fn sym_is_loop_invariant(sym: &Sym, mutated: &LoopMutations) -> bool {
    match sym {
        Sym::Len(pk) => !mutated.len_mutated.contains(&pk.base_local_id()),
        Sym::ElemLen { .. } => false,
        _ => match sym.base_local_id() {
            Some(lid) => !mutated.val_mutated.contains(&lid),
            None => true,
        },
    }
}

/// Finds non-temp integer locals that are mutated ONLY by `v = v + 1` in `blocks`.
fn find_unit_stepped_locals(func: &MirFn, blocks: &BTreeSet<BlockId>) -> Vec<MirLocalId> {
    let mut stepped: BTreeSet<MirLocalId> = BTreeSet::new();
    let mut disqualified: HashSet<MirLocalId> = HashSet::new();
    for &bb_id in blocks {
        for stmt in &func.blocks[bb_id.0].stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. } => {
                    let PlaceBase::Local(id) = place.base else {
                        continue;
                    };
                    if !place.projections.is_empty() {
                        disqualified.insert(id);
                        continue;
                    }
                    let loc = &func.locals[id.0];
                    let Some(k) = loc.ty.as_int() else {
                        continue;
                    };
                    if loc.is_temp || k.is_wrapping() {
                        continue;
                    }
                    if is_unit_increment_of(id, rvalue) {
                        stepped.insert(id);
                    } else {
                        disqualified.insert(id);
                    }
                }
                MirStmt::Call { dest, args, .. } | MirStmt::CallIndirect { dest, args, .. } => {
                    if let Some(d) = dest
                        && let PlaceBase::Local(id) = d.base
                    {
                        disqualified.insert(id);
                    }
                    for a in args {
                        if let Operand::AddrOf(p) = a
                            && let PlaceBase::Local(id) = p.base
                        {
                            disqualified.insert(id);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    stepped
        .into_iter()
        .filter(|id| !disqualified.contains(id))
        .collect()
}

fn is_unit_increment_of(id: MirLocalId, rvalue: &Rvalue) -> bool {
    let Rvalue::Binary {
        op: BinaryOp::Add,
        lhs,
        rhs,
        ..
    } = rvalue
    else {
        return false;
    };
    let is_self = |op: &Operand| {
        matches!(
            op,
            Operand::Copy(p) | Operand::Move(p)
                if p.projections.is_empty() && p.base == PlaceBase::Local(id)
        )
    };
    let is_one = |op: &Operand| matches!(op, Operand::ConstInt(1, _));
    (is_self(lhs) && is_one(rhs)) || (is_self(rhs) && is_one(lhs))
}

#[allow(clippy::too_many_arguments)]
fn refine_with_loop_lin_bounds(
    func: &MirFn,
    entry_state: &AbsState,
    in_states: Vec<AbsState>,
    loops: &[NaturalLoop],
    rpo_blocks: &[BlockId],
    rpo_idx: &BTreeMap<BlockId, usize>,
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    let mut active: BTreeMap<BlockId, Vec<LinCandidate>> = BTreeMap::new();
    for lp in loops {
        let cands = collect_loop_lin_candidates(func, lp, &in_states, live, env, summaries);
        if !cands.is_empty() {
            active.insert(lp.header, cands);
        }
    }
    if active.is_empty() {
        return in_states;
    }

    for _ in 0..MAX_HOUDINI_ROUNDS {
        let pinned = build_pinned_lin_headers(&in_states, &mut active, env);
        if pinned.is_empty() {
            return in_states;
        }
        let propagated = settle_under_pinned_headers(
            func,
            entry_state,
            &pinned,
            rpo_blocks,
            rpo_idx,
            live,
            env,
            summaries,
        );
        let stepped = step_synchronous(func, entry_state, &propagated, live, env, summaries);

        let mut dropped_any = false;
        for (&header_bb, cands) in &mut active {
            let before = cands.len();
            cands
                .retain(|(terms, rhs)| lin_bound_holds_in(&stepped[header_bb.0], terms, *rhs, env));
            if cands.len() < before {
                dropped_any = true;
            }
        }
        active.retain(|_, cands| !cands.is_empty());

        if dropped_any {
            if active.is_empty() {
                return in_states;
            }
            continue;
        }
        if is_post_fixpoint(&stepped, &propagated, env) {
            return propagated;
        }
        return in_states;
    }
    in_states
}

fn collect_loop_lin_candidates(
    func: &MirFn,
    lp: &NaturalLoop,
    in_states: &[AbsState],
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<LinCandidate> {
    let entry = compute_loop_entry_state(func, lp, in_states, live, env, summaries);
    let AbsState::Live {
        core: entry_core, ..
    } = entry
    else {
        return Vec::new();
    };
    let mutated = find_mutated_locals(func, &lp.blocks);
    let unit_stepped = find_unit_stepped_locals(func, &lp.blocks);
    if unit_stepped.is_empty() {
        return Vec::new();
    }

    let mut out = Vec::new();
    let unit_set: HashSet<MirLocalId> = unit_stepped.iter().copied().collect();
    collect_counter_candidates(
        &entry_core,
        &unit_stepped,
        &unit_set,
        &mutated,
        env,
        &mut out,
    );
    collect_growth_candidates(
        func,
        lp,
        &entry_core,
        &unit_stepped,
        &mutated,
        in_states,
        env,
        summaries,
        &mut out,
    );
    out.sort();
    out.dedup();
    out
}

fn collect_counter_candidates(
    entry_core: &CoreState,
    unit_stepped: &[MirLocalId],
    unit_set: &HashSet<MirLocalId>,
    mutated: &LoopMutations,
    env: &FnEnv<'_>,
    out: &mut Vec<LinCandidate>,
) {
    for &k_id in unit_stepped {
        let k_sym = Sym::Place(PlaceKey {
            base: PlaceBaseKey::Local(k_id.0),
            fields: Vec::new(),
        });
        let k_exact = entry_core.interval_of(&k_sym, env).as_exact();
        let k_eq_invs = find_equal_invariant_syms(entry_core, &k_sym, mutated);

        for ((a, b, c), &rhs) in &entry_core.sum_bounds {
            let a_unit = a
                .base_local_id()
                .is_some_and(|id| id != k_id && unit_set.contains(&id));
            let b_unit = b
                .base_local_id()
                .is_some_and(|id| id != k_id && unit_set.contains(&id));
            let valid =
                (a_unit && sym_is_loop_invariant(b, mutated) && sym_is_loop_invariant(c, mutated))
                    || (b_unit
                        && sym_is_loop_invariant(a, mutated)
                        && sym_is_loop_invariant(c, mutated));
            if !valid {
                continue;
            }
            if let Some(c0) = k_exact
                && let Some(new_rhs) = rhs.checked_sub(c0)
            {
                push_canonical_lin(
                    vec![
                        (a.clone(), 1),
                        (b.clone(), 1),
                        (k_sym.clone(), -1),
                        (c.clone(), -1),
                    ],
                    new_rhs,
                    out,
                );
            }
            for k0 in &k_eq_invs {
                push_canonical_lin(
                    vec![
                        (a.clone(), 1),
                        (b.clone(), 1),
                        (k_sym.clone(), -1),
                        (k0.clone(), 1),
                        (c.clone(), -1),
                    ],
                    rhs,
                    out,
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_growth_candidates(
    func: &MirFn,
    lp: &NaturalLoop,
    entry_core: &CoreState,
    unit_stepped: &[MirLocalId],
    mutated: &LoopMutations,
    in_states: &[AbsState],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
    out: &mut Vec<LinCandidate>,
) {
    let steps = find_bounded_step_accumulators(func, lp, in_states, env, summaries);
    if steps.is_empty() {
        return;
    }
    for &k_id in unit_stepped {
        let k_sym = Sym::Place(PlaceKey {
            base: PlaceBaseKey::Local(k_id.0),
            fields: Vec::new(),
        });
        let k_exact = entry_core.interval_of(&k_sym, env).as_exact();
        let k_eq_invs = find_equal_invariant_syms(entry_core, &k_sym, mutated);

        for (&acc_id, &(up_step, down_step)) in &steps {
            if acc_id == k_id {
                continue;
            }
            let acc_sym = Sym::Place(PlaceKey {
                base: PlaceBaseKey::Local(acc_id.0),
                fields: Vec::new(),
            });
            let acc_iv = entry_core.interval_of(&acc_sym, env);
            if let (Some(step), Some(hi)) = (up_step, acc_iv.hi)
                && step > 0
            {
                if let Some(c0) = k_exact
                    && let Some(prod) = step.checked_mul(c0)
                    && let Some(rhs) = hi.checked_sub(prod)
                {
                    push_canonical_lin(
                        vec![(acc_sym.clone(), 1), (k_sym.clone(), -step)],
                        rhs,
                        out,
                    );
                }
                for k0 in &k_eq_invs {
                    push_canonical_lin(
                        vec![
                            (acc_sym.clone(), 1),
                            (k_sym.clone(), -step),
                            (k0.clone(), step),
                        ],
                        hi,
                        out,
                    );
                }
            }
            if let (Some(step), Some(lo)) = (down_step, acc_iv.lo)
                && step > 0
                && let Some(neg_lo) = lo.checked_neg()
            {
                if let Some(c0) = k_exact
                    && let Some(prod) = step.checked_mul(c0)
                    && let Some(rhs) = neg_lo.checked_sub(prod)
                {
                    push_canonical_lin(
                        vec![(acc_sym.clone(), -1), (k_sym.clone(), -step)],
                        rhs,
                        out,
                    );
                }
                for k0 in &k_eq_invs {
                    push_canonical_lin(
                        vec![
                            (acc_sym.clone(), -1),
                            (k_sym.clone(), -step),
                            (k0.clone(), step),
                        ],
                        neg_lo,
                        out,
                    );
                }
            }
        }
    }
}

/// Maps each accumulator local `a` updated only by `a = a + x` / `a = a - x` inside `lp`
/// to `(max_increase_per_pass, max_decrease_per_pass)`.
fn find_bounded_step_accumulators(
    func: &MirFn,
    lp: &NaturalLoop,
    in_states: &[AbsState],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> BTreeMap<MirLocalId, (Option<i128>, Option<i128>)> {
    let mut acc_up: BTreeMap<MirLocalId, Option<i128>> = BTreeMap::new();
    let mut acc_down: BTreeMap<MirLocalId, Option<i128>> = BTreeMap::new();
    let mut disqualified: HashSet<MirLocalId> = HashSet::new();

    for &bb_id in &lp.blocks {
        let mut st = in_states[bb_id.0].clone();
        if st.is_bottom() {
            continue;
        }
        for stmt in &func.blocks[bb_id.0].stmts {
            record_stmt_step_accumulator(
                stmt,
                &st,
                env,
                &mut acc_up,
                &mut acc_down,
                &mut disqualified,
            );
            transfer_stmt(&mut st, stmt, env, summaries);
            if st.is_bottom() {
                break;
            }
        }
    }

    let mut out = BTreeMap::new();
    for (id, up) in acc_up {
        if !disqualified.contains(&id) {
            let down = acc_down.get(&id).copied().flatten();
            if up.is_some() || down.is_some() {
                out.insert(id, (up, down));
            }
        }
    }
    for (id, down) in acc_down {
        if !disqualified.contains(&id) && !out.contains_key(&id) && down.is_some() {
            out.insert(id, (None, down));
        }
    }
    out
}

fn record_stmt_step_accumulator(
    stmt: &MirStmt,
    st: &AbsState,
    env: &FnEnv<'_>,
    acc_up: &mut BTreeMap<MirLocalId, Option<i128>>,
    acc_down: &mut BTreeMap<MirLocalId, Option<i128>>,
    disqualified: &mut HashSet<MirLocalId>,
) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            let PlaceBase::Local(id) = place.base else {
                return;
            };
            if !place.projections.is_empty() {
                disqualified.insert(id);
                return;
            }
            let loc = &env.func.locals[id.0];
            let Some(k) = loc.ty.as_int() else {
                return;
            };
            if loc.is_temp || k.is_wrapping() {
                return;
            }
            let AbsState::Live { core, .. } = st else {
                return;
            };
            let dest_sym = Sym::Place(PlaceKey {
                base: PlaceBaseKey::Local(id.0),
                fields: Vec::new(),
            });
            let Some((up, down)) = extract_in_place_step(core, &dest_sym, rvalue, env) else {
                disqualified.insert(id);
                return;
            };
            merge_step_bound(acc_up, id, up);
            merge_step_bound(acc_down, id, down);
        }
        MirStmt::Call { dest, args, .. } | MirStmt::CallIndirect { dest, args, .. } => {
            if let Some(d) = dest
                && let PlaceBase::Local(id) = d.base
            {
                disqualified.insert(id);
            }
            for a in args {
                if let Operand::AddrOf(p) = a
                    && let PlaceBase::Local(id) = p.base
                {
                    disqualified.insert(id);
                }
            }
        }
        _ => {}
    }
}

fn extract_in_place_step(
    core: &CoreState,
    dest_sym: &Sym,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) -> Option<(Option<i128>, Option<i128>)> {
    let Rvalue::Binary { op, lhs, rhs, .. } = rvalue else {
        return None;
    };
    if !matches!(op, BinaryOp::Add | BinaryOp::Sub) {
        return None;
    }
    let a = eval_operand(core, lhs, env);
    let b = eval_operand(core, rhs, env);
    let delta_iv = match op {
        BinaryOp::Add if a.sym.as_ref() == Some(dest_sym) => b.iv,
        BinaryOp::Add if b.sym.as_ref() == Some(dest_sym) => a.iv,
        BinaryOp::Sub if a.sym.as_ref() == Some(dest_sym) => b.iv.neg(),
        _ => return None,
    };
    let up = delta_iv.hi.filter(|&h| h >= 0);
    let down = delta_iv.lo.and_then(|l| (-l).checked_max_zero());
    Some((up, down))
}

trait CheckedMaxZero {
    fn checked_max_zero(self) -> Option<i128>;
}

impl CheckedMaxZero for i128 {
    fn checked_max_zero(self) -> Option<i128> {
        (self >= 0).then_some(self)
    }
}

fn merge_step_bound(
    map: &mut BTreeMap<MirLocalId, Option<i128>>,
    id: MirLocalId,
    delta: Option<i128>,
) {
    map.entry(id)
        .and_modify(|cur| {
            *cur = match (*cur, delta) {
                (Some(a), Some(b)) => a.checked_add(b),
                _ => None,
            };
        })
        .or_insert(delta);
}

fn find_equal_invariant_syms(core: &CoreState, sym: &Sym, mutated: &LoopMutations) -> Vec<Sym> {
    let mut out = Vec::new();
    for ((u, v), &d) in &core.diffs {
        if d == 0
            && u == sym
            && sym_is_loop_invariant(v, mutated)
            && core.diffs.get(&(v.clone(), u.clone())) == Some(&0)
        {
            out.push(v.clone());
        }
    }
    out
}

fn push_canonical_lin(terms: Vec<(Sym, i128)>, rhs: i128, out: &mut Vec<LinCandidate>) {
    let mut merged: BTreeMap<Sym, i128> = BTreeMap::new();
    for (s, c) in terms {
        if c == 0 {
            continue;
        }
        let Some(next) = merged.get(&s).copied().unwrap_or(0).checked_add(c) else {
            return;
        };
        if next == 0 {
            merged.remove(&s);
        } else {
            merged.insert(s, next);
        }
    }
    if !merged.is_empty() && merged.len() <= 5 {
        out.push((merged.into_iter().collect(), rhs));
    }
}

fn build_pinned_lin_headers(
    in_states: &[AbsState],
    active: &mut BTreeMap<BlockId, Vec<LinCandidate>>,
    env: &FnEnv<'_>,
) -> BTreeMap<BlockId, AbsState> {
    let mut pinned = BTreeMap::new();
    let mut drop_headers = Vec::new();
    for (&header_bb, cands) in active.iter() {
        let mut st = in_states[header_bb.0].clone();
        if let AbsState::Live { ref mut core, .. } = st {
            for (terms, rhs) in cands {
                core.add_lin_bound(terms.clone(), *rhs);
            }
            if !core.derive_from_lin_bounds(env) {
                drop_headers.push(header_bb);
                continue;
            }
            pinned.insert(header_bb, st);
        } else {
            drop_headers.push(header_bb);
        }
    }
    for h in drop_headers {
        active.remove(&h);
    }
    pinned
}

fn lin_bound_holds_in(state: &AbsState, terms: &[(Sym, i128)], rhs: i128, env: &FnEnv<'_>) -> bool {
    match state {
        AbsState::Bottom => true,
        AbsState::Live { core, .. } => core
            .implied_lin_bound(terms, env)
            .is_some_and(|bound| bound <= rhs),
    }
}

// ---- Bounded fixed-pass loop unrolling (prefix-guarded envelopes) ----------

#[allow(clippy::too_many_arguments)]
fn refine_with_loop_unroll(
    func: &MirFn,
    entry_state: &AbsState,
    mut in_states: Vec<AbsState>,
    loops: &[NaturalLoop],
    rpo_blocks: &[BlockId],
    rpo_idx: &BTreeMap<BlockId, usize>,
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    let mut updated_any = false;
    for lp in loops {
        if loop_has_inner_back_edge(func, lp, rpo_idx) {
            continue;
        }
        let Some((idx_id, start, max_k)) =
            detect_small_const_loop(func, lp, &in_states, live, env, summaries)
        else {
            continue;
        };
        if apply_small_loop_unroll(
            func,
            lp,
            idx_id,
            start,
            max_k,
            &mut in_states,
            rpo_blocks,
            live,
            env,
            summaries,
        ) {
            updated_any = true;
        }
    }
    if updated_any {
        // Propagate tightened loop-exit bounds into post-loop blocks without losing prefix bounds.
        let stepped = step_synchronous(func, entry_state, &in_states, live, env, summaries);
        let loop_set: HashSet<BlockId> = loops
            .iter()
            .flat_map(|l| l.blocks.iter().copied())
            .collect();
        for &bb in rpo_blocks {
            if !loop_set.contains(&bb) && !stepped[bb.0].is_bottom() {
                in_states[bb.0] = stepped[bb.0].clone();
            }
        }
    }
    in_states
}

fn loop_has_inner_back_edge(
    func: &MirFn,
    lp: &NaturalLoop,
    rpo_idx: &BTreeMap<BlockId, usize>,
) -> bool {
    for &bb_id in &lp.blocks {
        let Some(&b_rpo) = rpo_idx.get(&bb_id) else {
            continue;
        };
        for succ in term_succs(&func.blocks[bb_id.0].terminator) {
            if succ != lp.header
                && lp.blocks.contains(&succ)
                && rpo_idx.get(&succ).is_some_and(|&s_rpo| s_rpo <= b_rpo)
            {
                return true;
            }
        }
    }
    false
}

fn detect_small_const_loop(
    func: &MirFn,
    lp: &NaturalLoop,
    in_states: &[AbsState],
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Option<(MirLocalId, i128, i128)> {
    let entry = compute_loop_entry_state(func, lp, in_states, live, env, summaries);
    let AbsState::Live {
        core: entry_core, ..
    } = entry
    else {
        return None;
    };
    let AbsState::Live {
        core: header_core, ..
    } = &in_states[lp.header.0]
    else {
        return None;
    };
    let unit_stepped = find_unit_stepped_locals(func, &lp.blocks);
    for idx_id in unit_stepped {
        let idx_sym = Sym::Place(PlaceKey {
            base: PlaceBaseKey::Local(idx_id.0),
            fields: Vec::new(),
        });
        let Some(start) = entry_core.interval_of(&idx_sym, env).as_exact() else {
            continue;
        };
        let Some(max_k) = header_core.interval_of(&idx_sym, env).hi else {
            continue;
        };
        let span = max_k.checked_sub(start)?;
        if (0..=MAX_UNROLL_PASSES).contains(&span) {
            return Some((idx_id, start, max_k));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn apply_small_loop_unroll(
    func: &MirFn,
    lp: &NaturalLoop,
    idx_id: MirLocalId,
    start: i128,
    max_k: i128,
    in_states: &mut [AbsState],
    rpo_blocks: &[BlockId],
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> bool {
    let idx_sym = Sym::Place(PlaceKey {
        base: PlaceBaseKey::Local(idx_id.0),
        fields: Vec::new(),
    });
    let loop_rpo: Vec<BlockId> = rpo_blocks
        .iter()
        .copied()
        .filter(|b| lp.blocks.contains(b))
        .collect();

    let mut cur_header = compute_loop_entry_state(func, lp, in_states, live, env, summaries);
    let mut per_bb: BTreeMap<BlockId, BTreeMap<i128, AbsState>> = BTreeMap::new();
    let max_iters = usize::try_from(max_k - start + 2).unwrap_or(0);

    for _ in 0..max_iters {
        if cur_header.is_bottom() {
            break;
        }
        let mut pass_states: BTreeMap<BlockId, AbsState> = BTreeMap::new();
        pass_states.insert(lp.header, cur_header);
        let mut next_header = AbsState::Bottom;

        for &bb_id in &loop_rpo {
            let Some(mut st) = pass_states.get(&bb_id).cloned() else {
                continue;
            };
            if st.is_bottom() {
                continue;
            }
            let k_here = match &st {
                AbsState::Live { core, .. } => core.interval_of(&idx_sym, env).as_exact(),
                AbsState::Bottom => None,
            };
            let Some(kv) = k_here else {
                return false;
            };
            per_bb
                .entry(bb_id)
                .or_default()
                .entry(kv)
                .and_modify(|old| *old = old.join(&st, env))
                .or_insert_with(|| st.clone());

            let bb = &func.blocks[bb_id.0];
            for stmt in &bb.stmts {
                transfer_stmt(&mut st, stmt, env, summaries);
                if st.is_bottom() {
                    break;
                }
            }
            for (succ, mut edge_st) in transfer_terminator(st, &bb.terminator, env) {
                if edge_st.is_bottom() {
                    continue;
                }
                edge_st.prune_dead_temps(&live.locals_in[succ.0], &live.bools_in[succ.0], env);
                if succ == lp.header {
                    next_header = if next_header.is_bottom() {
                        edge_st
                    } else {
                        next_header.join(&edge_st, env)
                    };
                } else if lp.blocks.contains(&succ) {
                    pass_states
                        .entry(succ)
                        .and_modify(|old| *old = old.join(&edge_st, env))
                        .or_insert(edge_st);
                }
            }
        }
        cur_header = next_header;
    }

    // Only apply if every reachable pass terminated within the bound.
    if !cur_header.is_bottom() {
        return false;
    }

    let candidate_locals = collect_unroll_candidates(func, idx_id);
    let mut any = false;
    for (&bb_id, passes) in &per_bb {
        if !passes.is_empty()
            && install_prefix_envelopes(
                &mut in_states[bb_id.0],
                &idx_sym,
                passes,
                &candidate_locals,
                env,
            )
        {
            any = true;
        }
    }
    any
}

fn collect_unroll_candidates(func: &MirFn, idx_id: MirLocalId) -> Vec<(MirLocalId, Sym)> {
    func.locals
        .iter()
        .filter(|l| {
            !l.is_temp && l.id != idx_id && matches!(l.ty, MirType::Int(k) if !k.is_wrapping())
        })
        .map(|l| {
            (
                l.id,
                Sym::Place(PlaceKey {
                    base: PlaceBaseKey::Local(l.id.0),
                    fields: Vec::new(),
                }),
            )
        })
        .collect()
}

fn install_prefix_envelopes(
    target: &mut AbsState,
    idx_sym: &Sym,
    passes: &BTreeMap<i128, AbsState>,
    candidate_locals: &[(MirLocalId, Sym)],
    env: &FnEnv<'_>,
) -> bool {
    let AbsState::Live { core, .. } = target else {
        return false;
    };
    let Some(&last_k) = passes.keys().next_back() else {
        return false;
    };
    let cur_idx_hi = core.interval_of(idx_sym, env).hi;
    let mut updated = false;

    for (_, v_sym) in candidate_locals {
        let cur_iv = core.interval_of(v_sym, env);
        let mut run_lo: Option<i128> = None;
        let mut run_hi: Option<i128> = None;
        let mut lo_valid = true;
        let mut hi_valid = true;
        let mut env_lo: Vec<(i128, i128)> = Vec::with_capacity(passes.len());
        let mut env_hi: Vec<(i128, i128)> = Vec::with_capacity(passes.len());

        for (&k, st) in passes {
            let AbsState::Live { core: pcore, .. } = st else {
                continue;
            };
            let piv = pcore.interval_of(v_sym, env);
            if lo_valid {
                if let Some(l) = piv.lo {
                    let next = run_lo.map_or(l, |r| r.min(l));
                    run_lo = Some(next);
                    env_lo.push((k, next));
                } else {
                    lo_valid = false;
                }
            }
            if hi_valid {
                if let Some(h) = piv.hi {
                    let next = run_hi.map_or(h, |r| r.max(h));
                    run_hi = Some(next);
                    env_hi.push((k, next));
                } else {
                    hi_valid = false;
                }
            }
        }

        let tighter_lo =
            lo_valid && run_lo.is_some_and(|l| cur_iv.lo.is_none_or(|cur_l| l > cur_l));
        let tighter_hi =
            hi_valid && run_hi.is_some_and(|h| cur_iv.hi.is_none_or(|cur_h| h < cur_h));
        if !tighter_lo && !tighter_hi {
            continue;
        }
        updated = true;

        if tighter_lo {
            for &(k, l) in &env_lo {
                core.prefix_bounds
                    .entry((idx_sym.clone(), k, v_sym.clone()))
                    .and_modify(|iv| iv.lo = Some(iv.lo.map_or(l, |o| o.max(l))))
                    .or_insert(Interval::at_least(l));
            }
        }
        if tighter_hi {
            for &(k, h) in &env_hi {
                core.prefix_bounds
                    .entry((idx_sym.clone(), k, v_sym.clone()))
                    .and_modify(|iv| iv.hi = Some(iv.hi.map_or(h, |o| o.min(h))))
                    .or_insert(Interval::at_most(h));
            }
        }

        if cur_idx_hi.is_some_and(|h| h <= last_k) {
            let tight = Interval {
                lo: if tighter_lo { run_lo } else { None },
                hi: if tighter_hi { run_hi } else { None },
            };
            let _ = core.tighten_interval(v_sym, tight, env);
        }
    }
    updated
}
