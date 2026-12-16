//! Inductive verification of loop-top `assert(...)` invariants.
//!
//! Uses Houdini-style conjunct weakening with Tarski's fixed-point theorem over the MIR CFG:
//! 1. Splits `BoolFacts::if_true` from each leading `LoopInvariant { header_bb }` check into
//!    individual atomic conjuncts.
//! 2. Pins each invariant header to `in_states[header] ⊓ active_conjuncts` and settles the
//!    loop body (and exits) to a local fixpoint in RPO order so multi-block loop bodies
//!    (containing `if`, `?`, `switch`, or inner loops) propagate the assumed header facts
//!    all the way to every back-edge before testing them.
//! 3. Steps once with `step_synchronous` and drops only the conjuncts that fail to hold at
//!    their header, repeating until the surviving conjunct set stabilizes.
//! 4. Accepts the refined states ONLY if `F(propagated) ⊑ propagated` holds globally across
//!    every block (proving both the base case and every inductive back-edge).

use std::collections::{BTreeMap, BTreeSet};

use denim_mir::{AssertOrigin, BlockId, CheckFact, MirFn, MirStmt, Operand, PlaceBase};

use crate::domain::{AbsState, CoreState, FnEnv, Interval, Sym};
use crate::summary::FnSummary;

use super::{
    BlockLiveness, merge_edge_state, step_synchronous, transfer_stmt, transfer_terminator,
};

const MAX_HOUDINI_ROUNDS: usize = 32;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum HeaderAtom {
    Lower(Sym, i128),
    Upper(Sym, i128),
    Diff(Sym, Sym, i128),
    NeqConst(Sym, i128),
    NeqSym(Sym, Sym),
    SumBound(Sym, Sym, Sym, i128),
    ProdBound(Sym, Sym, Option<Sym>, bool, i128),
}

#[allow(clippy::too_many_arguments)]
pub(super) fn refine_with_loop_invariants(
    func: &MirFn,
    entry_state: &AbsState,
    in_states: Vec<AbsState>,
    rpo_blocks: &[BlockId],
    rpo_idx: &BTreeMap<BlockId, usize>,
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    let inv_headers = collect_invariant_headers(func);
    if inv_headers.is_empty() {
        return in_states;
    }

    let mut active_atoms: BTreeMap<BlockId, Vec<HeaderAtom>> = BTreeMap::new();
    for (&header_bb, body_bbs) in &inv_headers {
        let atoms = extract_header_atoms(func, header_bb, body_bbs, &in_states, env, summaries);
        if !atoms.is_empty() {
            active_atoms.insert(header_bb, atoms);
        }
    }
    if active_atoms.is_empty() {
        return in_states;
    }

    for _ in 0..MAX_HOUDINI_ROUNDS {
        let pinned = build_pinned_headers(&in_states, &mut active_atoms, env);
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
        for (&header_bb, atoms) in &mut active_atoms {
            let before = atoms.len();
            atoms.retain(|atom| atom_holds_in(&stepped[header_bb.0], atom, env));
            if atoms.len() < before {
                dropped_any = true;
            }
        }
        active_atoms.retain(|_, atoms| !atoms.is_empty());

        if dropped_any {
            if active_atoms.is_empty() {
                return in_states;
            }
            continue;
        }

        if is_post_fixpoint(&stepped, &propagated, env) {
            return propagated;
        }
        // If every surviving atom holds at its header but another block/header fact drifted
        // slightly, perform a short synchronous stabilization and re-verify globally.
        if let Some(verified) =
            finish_tarski_verify(func, entry_state, propagated, &pinned, live, env, summaries)
        {
            return verified;
        }
        return in_states;
    }

    in_states
}

fn build_pinned_headers(
    in_states: &[AbsState],
    active_atoms: &mut BTreeMap<BlockId, Vec<HeaderAtom>>,
    env: &FnEnv<'_>,
) -> BTreeMap<BlockId, AbsState> {
    let mut pinned = BTreeMap::new();
    for (&header_bb, atoms) in active_atoms.iter_mut() {
        let AbsState::Live {
            core,
            bools,
            variants,
        } = &in_states[header_bb.0]
        else {
            atoms.clear();
            continue;
        };
        let mut next_core = core.clone();
        let mut kept = Vec::with_capacity(atoms.len());
        for atom in atoms.drain(..) {
            let mut trial = next_core.clone();
            if apply_atom(&mut trial, &atom, env) {
                next_core = trial;
                kept.push(atom);
            }
        }
        *atoms = kept;
        if !atoms.is_empty() && next_core != *core {
            pinned.insert(
                header_bb,
                AbsState::Live {
                    core: next_core,
                    bools: bools.clone(),
                    variants: variants.clone(),
                },
            );
        }
    }
    active_atoms.retain(|_, atoms| !atoms.is_empty());
    pinned
}

#[allow(clippy::too_many_arguments)]
pub(super) fn settle_under_pinned_headers(
    func: &MirFn,
    entry_state: &AbsState,
    pinned: &BTreeMap<BlockId, AbsState>,
    rpo_blocks: &[BlockId],
    rpo_idx: &BTreeMap<BlockId, usize>,
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    let num_blocks = func.blocks.len();
    let mut states: Vec<AbsState> = vec![AbsState::Bottom; num_blocks];
    states[0] = entry_state.clone();
    for (&h, st) in pinned {
        states[h.0] = st.clone();
    }

    let mut visits: Vec<u32> = vec![0; num_blocks];
    let mut worklist: BTreeSet<usize> = BTreeSet::new();
    if let Some(&entry_rpo) = rpo_idx.get(&BlockId(0)) {
        worklist.insert(entry_rpo);
    }
    for &h in pinned.keys() {
        if let Some(&h_rpo) = rpo_idx.get(&h) {
            worklist.insert(h_rpo);
        }
    }

    while let Some(rpo_pos) = worklist.pop_first() {
        let bb_id = rpo_blocks[rpo_pos];
        let mut state = states[bb_id.0].clone();
        if state.is_bottom() {
            continue;
        }
        visits[bb_id.0] = visits[bb_id.0].saturating_add(1);

        let bb = &func.blocks[bb_id.0];
        for stmt in &bb.stmts {
            transfer_stmt(&mut state, stmt, env, summaries);
            if state.is_bottom() {
                break;
            }
        }

        for (succ, mut edge_state) in transfer_terminator(state, &bb.terminator, env) {
            if edge_state.is_bottom() || pinned.contains_key(&succ) {
                continue;
            }
            edge_state.prune_dead_temps(&live.locals_in[succ.0], &live.bools_in[succ.0], env);
            let is_back_edge = rpo_idx.get(&succ).is_some_and(|&s_rpo| s_rpo <= rpo_pos);
            if merge_edge_state(
                &mut states[succ.0],
                edge_state,
                visits[succ.0],
                is_back_edge,
                env,
            ) && let Some(&succ_rpo) = rpo_idx.get(&succ)
            {
                worklist.insert(succ_rpo);
            }
        }
    }
    states
}

fn finish_tarski_verify(
    func: &MirFn,
    entry_state: &AbsState,
    mut propagated: Vec<AbsState>,
    pinned: &BTreeMap<BlockId, AbsState>,
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Option<Vec<AbsState>> {
    for _ in 0..3 {
        let stepped = step_synchronous(func, entry_state, &propagated, live, env, summaries);
        if is_post_fixpoint(&stepped, &propagated, env) {
            return Some(propagated);
        }
        for bb_idx in 0..func.blocks.len() {
            if pinned.contains_key(&BlockId(bb_idx)) {
                if !stepped[bb_idx].is_subset_of(&propagated[bb_idx], env) {
                    return None;
                }
            } else {
                propagated[bb_idx] = propagated[bb_idx].join(&stepped[bb_idx], env);
            }
        }
    }
    let verified = step_synchronous(func, entry_state, &propagated, live, env, summaries);
    is_post_fixpoint(&verified, &propagated, env).then_some(propagated)
}

pub(super) fn is_post_fixpoint(
    stepped: &[AbsState],
    propagated: &[AbsState],
    env: &FnEnv<'_>,
) -> bool {
    stepped
        .iter()
        .zip(propagated.iter())
        .all(|(s, p)| s.is_subset_of(p, env))
}

fn collect_invariant_headers(func: &MirFn) -> BTreeMap<BlockId, BTreeSet<BlockId>> {
    let mut map: BTreeMap<BlockId, BTreeSet<BlockId>> = BTreeMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Check { fact, .. } = stmt
                && let CheckFact::Assert {
                    origin: AssertOrigin::LoopInvariant { header_bb },
                    is_test: false,
                    ..
                } = fact.as_ref()
            {
                map.entry(*header_bb).or_default().insert(bb.id);
            }
        }
    }
    map
}

fn extract_header_atoms(
    func: &MirFn,
    header_bb: BlockId,
    body_bbs: &BTreeSet<BlockId>,
    in_states: &[AbsState],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<HeaderAtom> {
    let mut atom_set: BTreeSet<HeaderAtom> = BTreeSet::new();
    let header_state = &in_states[header_bb.0];
    if header_state.is_bottom() {
        return Vec::new();
    }
    for &body_bb in body_bbs {
        let mut state = in_states[body_bb.0].clone();
        if state.is_bottom() {
            continue;
        }
        for stmt in &func.blocks[body_bb.0].stmts {
            if let MirStmt::Check { fact, .. } = stmt
                && let CheckFact::Assert {
                    cond,
                    origin: AssertOrigin::LoopInvariant { header_bb: h },
                    is_test: false,
                    ..
                } = fact.as_ref()
                && *h == header_bb
                && let AbsState::Live { bools, .. } = &state
                && let Operand::Copy(p) | Operand::Move(p) = cond
                && p.projections.is_empty()
                && let PlaceBase::Local(lid) = p.base
                && let Some(bf) = bools.get(&lid)
                && let Some(ref tc) = bf.if_true
            {
                collect_core_atoms(tc, header_state, env, &mut atom_set);
            }
            transfer_stmt(&mut state, stmt, env, summaries);
            if state.is_bottom() {
                break;
            }
        }
    }
    atom_set.into_iter().collect()
}

fn collect_core_atoms(
    tc: &CoreState,
    header_state: &AbsState,
    env: &FnEnv<'_>,
    out: &mut BTreeSet<HeaderAtom>,
) {
    let mut push_if_new = |atom: HeaderAtom| {
        if !atom_holds_in(header_state, &atom, env) {
            out.insert(atom);
        }
    };
    for (sym, &iv) in &tc.intervals {
        if let Some(lo) = iv.lo {
            push_if_new(HeaderAtom::Lower(sym.clone(), lo));
        }
        if let Some(hi) = iv.hi {
            push_if_new(HeaderAtom::Upper(sym.clone(), hi));
        }
    }
    for ((u, v), &c) in &tc.diffs {
        push_if_new(HeaderAtom::Diff(u.clone(), v.clone(), c));
    }
    for (sym, c) in &tc.diseqs_const {
        push_if_new(HeaderAtom::NeqConst(sym.clone(), *c));
    }
    for (u, v) in &tc.diseqs_sym {
        push_if_new(HeaderAtom::NeqSym(u.clone(), v.clone()));
    }
    for ((a, b, c), &bound) in &tc.sum_bounds {
        push_if_new(HeaderAtom::SumBound(a.clone(), b.clone(), c.clone(), bound));
    }
    for ((a, b, c, is_lower), &bound) in &tc.prod_bounds {
        push_if_new(HeaderAtom::ProdBound(
            a.clone(),
            b.clone(),
            c.clone(),
            *is_lower,
            bound,
        ));
    }
}

fn apply_atom(core: &mut CoreState, atom: &HeaderAtom, env: &FnEnv<'_>) -> bool {
    match atom {
        HeaderAtom::Lower(sym, lo) => core.tighten_interval(sym, Interval::at_least(*lo), env),
        HeaderAtom::Upper(sym, hi) => core.tighten_interval(sym, Interval::at_most(*hi), env),
        HeaderAtom::Diff(u, v, c) => core.add_diff(u.clone(), v.clone(), *c, env),
        HeaderAtom::NeqConst(sym, c) => core.add_neq_const(sym.clone(), *c, env),
        HeaderAtom::NeqSym(u, v) => core.add_neq_sym(u.clone(), v.clone(), env),
        HeaderAtom::SumBound(a, b, c, bound) => {
            core.add_sum_bound(a.clone(), b.clone(), c.clone(), *bound);
            true
        }
        HeaderAtom::ProdBound(a, b, c, is_lower, bound) => {
            core.add_prod_limit_bound(a.clone(), b.clone(), c.clone(), *is_lower, *bound);
            true
        }
    }
}

fn atom_holds_in(state: &AbsState, atom: &HeaderAtom, env: &FnEnv<'_>) -> bool {
    let AbsState::Live { core, .. } = state else {
        return true;
    };
    match atom {
        HeaderAtom::Lower(sym, lo) => core.interval_of(sym, env).lo.is_some_and(|l| l >= *lo),
        HeaderAtom::Upper(sym, hi) => core.interval_of(sym, env).hi.is_some_and(|h| h <= *hi),
        HeaderAtom::Diff(u, v, c) => core.diff_bound(u, v, env).is_some_and(|d| d <= *c),
        HeaderAtom::NeqConst(sym, c) => core.knows_neq_const(sym, *c, env),
        HeaderAtom::NeqSym(u, v) => core.knows_neq_sym(u, v, env),
        HeaderAtom::SumBound(a, b, c, bound) => core
            .sum_bounds
            .get(&(a.clone(), b.clone(), c.clone()))
            .is_some_and(|d| d <= bound),
        HeaderAtom::ProdBound(a, b, c, is_lower, bound) => core
            .prod_bounds
            .get(&(a.clone(), b.clone(), c.clone(), *is_lower))
            .is_some_and(|d| d <= bound),
    }
}
