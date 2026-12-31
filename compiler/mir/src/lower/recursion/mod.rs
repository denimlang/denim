//! Termination of recursive calls under `[checks] unproved = "error"`.
//!
//! This runs on the finished module, where every call is written out. For each set of
//! functions that call each other it finds one thing that gets smaller on every call:
//!
//! - a part of a parameter, such as a child of a tree (`parts`), which needs no proof;
//! - an integer, a length or a cursor (`measure`), which the prover must show to move toward
//!   its bound, with the same ghost checks a `for` loop gets (`emit`);
//! - the gap `hi - lo` between two integers (`gap`), shown the same way to shrink.
//!
//! When neither is found, or a call gives nothing to measure, the check that is emitted can
//! never be proved. Accepting a program that does not end is the worst outcome, so every
//! doubt refuses.
//!
//! Recursion inside std is not checked, also when std's loops are: `fs.remove_all` ends
//! because a folder tree does, and `mem` walks lists through raw pointers, which none of
//! the measures can show. `unproved_std_recursion` names those a program reaches, for
//! `denim report`.

pub(crate) mod calls;
mod depth;
mod emit;
mod frames;
mod gap;
mod measure;
mod parts;
mod quantity;
mod writes;

use std::collections::HashSet;

use crate::FnId;
use crate::ir::{MirModule, compute_sccs};

use self::calls::{Call, CallKind};

pub use self::frames::stack_needs;

/// Adds the termination checks of every recursive call to the module.
pub(super) fn add_recursion_checks(module: &mut MirModule) {
    let calls = calls::all_calls(module);
    let mut plan = emit::Plan::default();
    for members in cycles(module, &calls) {
        if members.iter().all(|&f| module.functions[f].is_std) {
            continue;
        }
        plan_cycle(module, &members, &inside(&calls, &members), &mut plan);
    }
    plan.apply(module);
}

/// The sets of functions that call each other, a function that calls itself included.
pub(crate) fn cycles(module: &MirModule, calls: &[Call]) -> Vec<Vec<usize>> {
    let mut callees: Vec<Vec<usize>> = vec![Vec::new(); module.functions.len()];
    for call in calls {
        callees[call.caller].push(call.callee);
    }
    for list in &mut callees {
        list.sort_unstable();
        list.dedup();
    }
    compute_sccs(&callees)
        .into_iter()
        .filter(|scc| scc.is_cyclic)
        .map(|scc| scc.members)
        .collect()
}

/// The calls from one of `members`, which are sorted, to another.
fn inside<'a>(calls: &'a [Call], members: &[usize]) -> Vec<&'a Call> {
    calls
        .iter()
        .filter(|c| {
            members.binary_search(&c.caller).is_ok() && members.binary_search(&c.callee).is_ok()
        })
        .collect()
}

/// The std functions a program reaches that call themselves, directly or through each other,
/// and are not proved to end. Only a walk into the parts of a value is proved without the
/// prover, and std's integers are never put to it.
#[must_use]
pub fn unproved_std_recursion(module: &MirModule) -> Vec<FnId> {
    let mut roots: Vec<FnId> = match module.entry_fn {
        Some(entry) => vec![entry],
        None => module
            .functions
            .iter()
            .filter(|f| !f.is_std && !f.is_closure)
            .map(|f| f.id)
            .collect(),
    };
    roots.extend(module.tests.iter().map(|t| t.fn_id));
    let reached: HashSet<FnId> = module.collect_reachable_fns(&roots);
    let calls = calls::all_calls(module);
    let mut unproved = Vec::new();
    for members in cycles(module, &calls) {
        let std_only = members.iter().all(|&f| module.functions[f].is_std);
        let is_reached = members.iter().any(|&f| reached.contains(&FnId(f)));
        if !std_only || !is_reached {
            continue;
        }
        let inside = inside(&calls, &members);
        let through_a_value = inside.iter().any(|c| matches!(c.kind, CallKind::Hidden));
        if through_a_value || !parts::every_call_takes_a_part(module, &members, &inside) {
            unproved.extend(members.into_iter().map(FnId));
        }
    }
    unproved
}

/// Decides how the calls between `members` are shown to end.
fn plan_cycle(module: &MirModule, members: &[usize], inside: &[&Call], plan: &mut emit::Plan) {
    let checked: Vec<&Call> = inside
        .iter()
        .copied()
        .filter(|c| !module.functions[c.caller].is_std)
        .collect();
    // A function of std in the cycle of a user's function has calls nothing checks.
    let mixed = members.iter().any(|&f| module.functions[f].is_std);
    if inside.iter().any(|c| matches!(c.kind, CallKind::Hidden)) {
        for &call in &checked {
            plan.refuse(call, emit::THROUGH_A_VALUE);
        }
        return;
    }
    if !mixed {
        if parts::every_call_takes_a_part(module, members, inside) {
            return;
        }
        if let Some(measures) = measure::find(module, members, inside) {
            plan.measure(measures);
            return;
        }
    }
    for &call in &checked {
        plan.refuse(call, emit::NO_MEASURE);
    }
}

/// Which of the edges that need not get smaller lie on a cycle of such edges. A cycle of
/// them could go round for ever, so those calls must get smaller after all.
fn on_a_cycle(function_count: usize, edges: &[(usize, usize)]) -> Vec<bool> {
    let mut adjacent: Vec<Vec<usize>> = vec![Vec::new(); function_count];
    for &(from, to) in edges {
        adjacent[from].push(to);
    }
    for list in &mut adjacent {
        list.sort_unstable();
        list.dedup();
    }
    let mut scc_of = vec![0; function_count];
    let mut cyclic = Vec::new();
    for (number, scc) in compute_sccs(&adjacent).into_iter().enumerate() {
        for f in scc.members {
            scc_of[f] = number;
        }
        cyclic.push(scc.is_cyclic);
    }
    edges
        .iter()
        .map(|&(from, to)| scc_of[from] == scc_of[to] && cyclic[scc_of[from]])
        .collect()
}
