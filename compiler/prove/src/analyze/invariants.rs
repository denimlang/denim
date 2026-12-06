//! Inductive verification of loop-top `assert(...)` invariants (`CNT-09`).
//!
//! Uses Tarski's fixed-point theorem directly over the MIR CFG:
//! 1. Collects `BoolFacts::if_true` for each leading `LoopInvariant { header_bb }` check.
//! 2. Intersects `candidate[header_bb]` with that invariant state and propagates through
//!    the CFG with 2 synchronous passes.
//! 3. Verifies `F(candidate) ⊑ candidate` across every block. This holds iff BOTH
//!    the base case (pre-header entry) AND the inductive step (every back-edge) satisfy
//!    the invariant! If verification fails, the original sound `in_states` is kept unchanged.

use std::collections::{BTreeMap, BTreeSet};

use proto_mir::{AssertOrigin, BlockId, CheckFact, MirFn, MirStmt, Operand, PlaceBase};

use crate::domain::{AbsState, CoreState, FnEnv};
use crate::summary::FnSummary;

use super::{BlockLiveness, step_synchronous, transfer_stmt};

pub(super) fn refine_with_loop_invariants(
    func: &MirFn,
    entry_state: &AbsState,
    in_states: Vec<AbsState>,
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    let inv_headers = collect_invariant_headers(func);
    if inv_headers.is_empty() {
        return in_states;
    }

    let mut candidate = in_states.clone();
    let mut changed = false;

    for (header_bb, body_bbs) in &inv_headers {
        let Some(inv_core) =
            extract_header_invariant(func, *header_bb, body_bbs, &candidate, env, summaries)
        else {
            continue;
        };
        if let AbsState::Live { core, .. } = &mut candidate[header_bb.0] {
            let before = core.clone();
            if core.meet_with(&inv_core, env) && *core != before {
                changed = true;
            }
        }
    }

    if !changed {
        return in_states;
    }

    // Propagate strengthened header states into loop bodies and exits, keeping header invariants.
    let mut propagated = candidate.clone();
    for _ in 0..3 {
        let stepped = step_synchronous(func, entry_state, &propagated, live, env, summaries);
        // Check if `stepped` is already a post-fixpoint of `propagated`!
        let is_pfp = (0..func.blocks.len()).all(|i| stepped[i].is_subset_of(&propagated[i], env));
        if is_pfp {
            return propagated;
        }
        // Keep header states intersected with the invariant while letting body/exit states converge.
        for bb_idx in 0..func.blocks.len() {
            if inv_headers.contains_key(&BlockId(bb_idx)) {
                // Only widen/join header back to `stepped` if it stays within `candidate[header]`;
                // if `stepped[header]` escaped `candidate[header]`, the invariant is NOT inductive!
                if !stepped[bb_idx].is_subset_of(&candidate[bb_idx], env) {
                    return in_states;
                }
            } else {
                propagated[bb_idx] = stepped[bb_idx].clone();
            }
        }
    }

    let verified = step_synchronous(func, entry_state, &propagated, live, env, summaries);
    let is_post_fixpoint =
        (0..func.blocks.len()).all(|i| verified[i].is_subset_of(&propagated[i], env));
    if is_post_fixpoint {
        propagated
    } else {
        in_states
    }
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

fn extract_header_invariant(
    func: &MirFn,
    header_bb: BlockId,
    body_bbs: &BTreeSet<BlockId>,
    in_states: &[AbsState],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Option<CoreState> {
    let mut combined = CoreState::new();
    let mut any = false;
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
                if !combined.meet_with(tc, env) {
                    return None;
                }
                any = true;
            }
            transfer_stmt(&mut state, stmt, env, summaries);
            if state.is_bottom() {
                break;
            }
        }
    }
    any.then_some(combined)
}
