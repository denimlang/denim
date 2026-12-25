//! Finds functions whose written requirements contradict each other, so that no caller
//! can ever meet them.

use std::collections::{BTreeMap, HashSet};

use denim_mir::{
    AssertOrigin, BlockId, CheckFact, MirFn, MirModule, MirStmt, Operand, Span, Terminator,
};

use super::branch::transfer_terminator;
use super::env::build_fn_env;
use super::transfer::transfer_stmt;
use crate::domain::FnEnv;
use crate::summary::build_entry_state;

/// Blocks followed before giving up. Every `||` in a requirement doubles the paths.
const MAX_STEPS: usize = 512;

/// The written requirements of `func` that cannot hold together, as few of them as possible,
/// or `None` when some caller may meet them all (or the prover cannot tell).
pub(crate) fn impossible_requirements(module: &MirModule, func: &MirFn) -> Option<Vec<Span>> {
    let can_reach_req = blocks_reaching_a_requirement(func);
    if !can_reach_req.contains(&true) {
        return None;
    }
    let env = build_fn_env(module, func);
    let mut left_out: HashSet<Span> = HashSet::new();
    if some_call_gets_in(func, &env, &can_reach_req, &left_out) {
        return None;
    }
    // Leave out every requirement that the contradiction does not need.
    for &span in &func.written_reqs {
        left_out.insert(span);
        if some_call_gets_in(func, &env, &can_reach_req, &left_out) {
            left_out.remove(&span);
        }
    }
    let needed: Vec<Span> = func
        .written_reqs
        .iter()
        .copied()
        .filter(|s| !left_out.contains(s))
        .collect();
    (!needed.is_empty()).then_some(needed)
}

/// The span of a written requirement that `stmt` assumes.
fn written_req_span(func: &MirFn, stmt: &MirStmt) -> Option<Span> {
    let MirStmt::Check { fact, span, .. } = stmt else {
        return None;
    };
    let is_assume = matches!(
        fact.as_ref(),
        CheckFact::Assert {
            origin: AssertOrigin::EntryAssume,
            ..
        }
    );
    (is_assume && func.written_reqs.contains(span)).then_some(*span)
}

/// A literal `assert(false)` is the programmer's own way to say "never call this".
fn is_literal(stmt: &MirStmt) -> bool {
    matches!(stmt, MirStmt::Check { fact, .. }
        if matches!(fact.as_ref(), CheckFact::Assert { cond: Operand::ConstBool(_), .. }))
}

/// For each block, whether a written requirement is assumed in it or after it.
fn blocks_reaching_a_requirement(func: &MirFn) -> Vec<bool> {
    let mut reaches: Vec<bool> = func
        .blocks
        .iter()
        .map(|b| b.stmts.iter().any(|s| written_req_span(func, s).is_some()))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for (i, block) in func.blocks.iter().enumerate() {
            let next = match block.terminator {
                Terminator::Goto(t) => reaches[t.0],
                Terminator::Branch {
                    then_bb, else_bb, ..
                } => reaches[then_bb.0] || reaches[else_bb.0],
                Terminator::Return(_) | Terminator::Unreachable => false,
            };
            if next && !reaches[i] {
                reaches[i] = true;
                changed = true;
            }
        }
    }
    reaches
}

/// Follows each path from the entry through the requirements, except those in `left_out`.
/// `false` only when every path ends at a requirement that cannot hold there.
fn some_call_gets_in(
    func: &MirFn,
    env: &FnEnv<'_>,
    can_reach_req: &[bool],
    left_out: &HashSet<Span>,
) -> bool {
    let summaries = BTreeMap::new();
    let mut paths = vec![(BlockId(0), build_entry_state(func, env))];
    let mut steps = 0;
    while let Some((bb, mut state)) = paths.pop() {
        steps += 1;
        if steps > MAX_STEPS || !can_reach_req[bb.0] {
            return true;
        }
        let block = &func.blocks[bb.0];
        for stmt in &block.stmts {
            let req = written_req_span(func, stmt);
            if req.is_some_and(|s| left_out.contains(&s)) {
                continue;
            }
            transfer_stmt(&mut state, stmt, env, &summaries);
            if state.is_bottom() {
                if req.is_none() || is_literal(stmt) {
                    return true;
                }
                break;
            }
        }
        let ends_here = matches!(
            block.terminator,
            Terminator::Return(_) | Terminator::Unreachable
        );
        if ends_here && !state.is_bottom() {
            return true;
        }
        paths.extend(transfer_terminator(state, &block.terminator, env));
    }
    false
}
