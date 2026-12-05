//! Layer 1 Prover (`proto-prove`): fast, deterministic, target-independent
//! abstract interpretation over MIR (no Z3).
//!
//! Proves safety obligations (`MirStmt::Check`) using integer intervals, closed
//! difference bounds (`x - y <= c`), disequalities, and per-boolean branch facts.
//! Every proof holds for **every** target `int` width >= 32 bits (`plan.md` §1,
//! `contracts.md` §4).

#![forbid(unsafe_code)]

mod analyze;
mod check;
mod domain;
mod summary;

use std::collections::{BTreeMap, HashSet};

use proto_mir::{CheckFact, CheckKind, MirModule, Span};
use proto_sema::FnId;

pub use domain::{CoreState, Interval, PlaceBaseKey, PlaceKey, Provenance, Sym};
pub use summary::{FnSummary, ParamNeed, ParamWriteEffect, ReachableSummary};

/// Aggregated check counts (proved vs runtime, plus expensive list-walking checks).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ProofCounts {
    pub total_checks: usize,
    pub proved_checks: usize,
    pub runtime_checks: usize,
    /// Unproved runtime checks that walk a list / call a looping predicate (`CNT-06`).
    pub runtime_walks_list: usize,
}

/// CNT-08: Missing requirement info when a `pub fn` leaves an unchecked untouched-param obligation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PubMissingReq {
    pub missing_fact: String,
    pub require_code: String,
    pub handle_code: String,
}

/// Evaluated numeric facts for one operand of an unproved check (data only).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OperandFact {
    pub sym: Option<Sym>,
    pub interval: Interval,
    pub type_bounds: Interval,
}

/// Pure numeric evidence captured at an unproved check site (report wording lives in `driver`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnprovedEvidence {
    pub core: CoreState,
    pub operands: Vec<OperandFact>,
    pub diffs: Vec<(usize, usize, i128)>,
}

impl UnprovedEvidence {
    /// Returns the proven upper bound `c` on `operands[i] - operands[j] <= c`, if any.
    #[must_use]
    pub fn diff_bound(&self, i: usize, j: usize) -> Option<i128> {
        self.diffs
            .iter()
            .find_map(|&(a, b, c)| (a == i && b == j).then_some(c))
    }
}

/// One proof obligation entry reported by the Layer 1 prover (data only, no report sentences).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckReportEntry {
    pub fn_id: FnId,
    pub fn_name: String,
    pub line: u32,
    pub span: Span,
    pub kind: CheckKind,
    pub proved: bool,
    pub fact: CheckFact,
    /// `Some(...)` when `!proved` and the check is reachable; `None` when proved or unreachable.
    pub evidence: Option<UnprovedEvidence>,
    /// True if this check walks a list / calls a looping predicate (`CNT-06`).
    pub walks_list: bool,
    /// True if a contract check (`CalleePromise` / `CallerReq` / `StructInvariant` / `ElemRule`)
    /// is statically refuted (provably always false on a reachable path).
    pub statically_refuted: bool,
    /// `Some(...)` when this unproved check triggers the `CNT-08` `pub fn` requirement error.
    pub pub_missing_req: Option<PubMissingReq>,
}

/// Module-wide summary returned by [`prove_module`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofSummary {
    pub total_checks: usize,
    pub proved_checks: usize,
    pub runtime_checks: usize,
    pub runtime_walks_list: usize,
    pub entries: Vec<CheckReportEntry>,
}

impl ProofSummary {
    /// Returns counts over all functions in the module.
    #[must_use]
    pub const fn all_counts(&self) -> ProofCounts {
        ProofCounts {
            total_checks: self.total_checks,
            proved_checks: self.proved_checks,
            runtime_checks: self.runtime_checks,
            runtime_walks_list: self.runtime_walks_list,
        }
    }

    /// Returns counts restricted to functions in `reachable`.
    #[must_use]
    pub fn counts_for_fns(&self, reachable: &HashSet<FnId>) -> ProofCounts {
        let mut counts = ProofCounts::default();
        for entry in &self.entries {
            if reachable.contains(&entry.fn_id) {
                counts.total_checks += 1;
                if entry.proved {
                    counts.proved_checks += 1;
                } else {
                    counts.runtime_checks += 1;
                    if entry.walks_list {
                        counts.runtime_walks_list += 1;
                    }
                }
            }
        }
        counts
    }

    /// Returns counts restricted to functions reachable from `mir.entry_fn`
    /// (matching what `proto-cgen` emits), or all functions if `entry_fn` is `None`.
    #[must_use]
    pub fn reachable_counts(&self, mir: &MirModule) -> ProofCounts {
        match mir.entry_fn {
            Some(entry) => self.counts_for_fns(&mir.collect_reachable_fns(&[entry])),
            None => self.all_counts(),
        }
    }

    /// Returns report entries restricted to functions reachable from `mir.entry_fn`
    /// (or all entries if `entry_fn` is `None`).
    #[must_use]
    pub fn reachable_entries(&self, mir: &MirModule) -> Vec<&CheckReportEntry> {
        match mir.entry_fn {
            Some(entry) => {
                let reachable = mir.collect_reachable_fns(&[entry]);
                self.entries
                    .iter()
                    .filter(|e| reachable.contains(&e.fn_id))
                    .collect()
            }
            None => self.entries.iter().collect(),
        }
    }
}

/// Runs the Layer 1 prover over every function in `mir` in bottom-up SCC order
/// (CHK-13 private function summaries), marking provably safe `MirStmt::Check`
/// nodes as `proved = true` in place.
pub fn prove_module(mir: &mut MirModule) -> ProofSummary {
    prove_module_with_summaries(mir).0
}

/// Runs the Layer 1 prover over `mir` and returns both the [`ProofSummary`] and
/// the computed per-function Layer 1 [`FnSummary`] map (for inspection & testing).
pub fn prove_module_with_summaries(
    mir: &mut MirModule,
) -> (ProofSummary, BTreeMap<usize, FnSummary>) {
    let fn_names: Vec<String> = mir
        .functions
        .iter()
        .map(|f| f.display_name(&mir.structs, &mir.enums))
        .collect();

    // Split borrow by temporarily taking `functions` out of `mir` while `analyze` reads
    // `structs`, `enums`, `consts`, and `entry_fn` from `mir`.
    let mut functions = std::mem::take(&mut mir.functions);
    let sccs = summary::compute_call_sccs(&functions);
    let mut summaries: BTreeMap<usize, FnSummary> = BTreeMap::new();
    let mut entries_by_fn: Vec<Vec<CheckReportEntry>> = vec![Vec::new(); functions.len()];
    let entry_fn = mir.entry_fn;

    for scc in sccs {
        if !scc.is_cyclic {
            let idx = scc.members[0];
            let (in_states, fn_sum) = analyze::analyze_fn(mir, &functions[idx], &summaries);
            entries_by_fn[idx] = analyze::discharge_fn(
                mir,
                fn_names[idx].clone(),
                &mut functions[idx],
                &in_states,
                &summaries,
            );
            if entry_fn != Some(functions[idx].id) {
                summaries.insert(functions[idx].id.0, fn_sum);
            }
            continue;
        }

        prove_cyclic_scc(
            mir,
            &mut functions,
            &fn_names,
            &scc.members,
            &mut summaries,
            &mut entries_by_fn,
        );

        if let Some(eid) = entry_fn {
            summaries.remove(&eid.0);
        }
    }

    mir.functions = functions;

    let mut entries = Vec::new();
    for fn_entries in entries_by_fn {
        entries.extend(fn_entries);
    }

    let total_checks = entries.len();
    let proved_checks = entries.iter().filter(|e| e.proved).count();
    let runtime_checks = total_checks - proved_checks;
    let runtime_walks_list = entries.iter().filter(|e| !e.proved && e.walks_list).count();

    (
        ProofSummary {
            total_checks,
            proved_checks,
            runtime_checks,
            runtime_walks_list,
            entries,
        },
        summaries,
    )
}

fn prove_cyclic_scc(
    mir: &MirModule,
    functions: &mut [proto_mir::MirFn],
    fn_names: &[String],
    members: &[usize],
    summaries: &mut BTreeMap<usize, FnSummary>,
    entries_by_fn: &mut [Vec<CheckReportEntry>],
) {
    // Pass 1 (S_0 = Bottom): discover base-case summaries.
    for &idx in members {
        summaries.insert(functions[idx].id.0, FnSummary::Bottom);
    }
    let s1: Vec<FnSummary> = members
        .iter()
        .map(|&idx| analyze::analyze_fn(mir, &functions[idx], summaries).1)
        .collect();

    // Pass 2 (evaluate with S_1, then apply 1 round of widening S_w = S_1 ∇ S_2).
    for (&idx, sum) in members.iter().zip(&s1) {
        summaries.insert(functions[idx].id.0, sum.clone());
    }
    let s2: Vec<FnSummary> = members
        .iter()
        .map(|&idx| analyze::analyze_fn(mir, &functions[idx], summaries).1)
        .collect();
    let sw: Vec<FnSummary> = members
        .iter()
        .zip(s1.iter().zip(&s2))
        .map(|(&idx, (a, b))| a.widen(b, &functions[idx], mir))
        .collect();
    for (&idx, sum) in members.iter().zip(&sw) {
        summaries.insert(functions[idx].id.0, sum.clone());
    }

    // Pass 3 (inductive post-fixpoint verification: F(S_w) ⊑ S_w for all SCC members).
    let pass3: Vec<(Vec<domain::AbsState>, FnSummary)> = members
        .iter()
        .map(|&idx| analyze::analyze_fn(mir, &functions[idx], summaries))
        .collect();
    let all_verified = members
        .iter()
        .zip(pass3.iter().zip(&sw))
        .all(|(&idx, ((_, s_check), s_widen))| {
            s_check.is_subset_of(s_widen, &functions[idx], mir)
        });

    if all_verified {
        for (&idx, (in_states, _)) in members.iter().zip(&pass3) {
            entries_by_fn[idx] = analyze::discharge_fn(
                mir,
                fn_names[idx].clone(),
                &mut functions[idx],
                in_states,
                summaries,
            );
        }
    } else {
        // Did not stabilize soundly in 1 widening round: fall back to unconstrained `Top`.
        for &idx in members {
            summaries.insert(functions[idx].id.0, FnSummary::top(&functions[idx]));
        }
        for &idx in members {
            let (in_states, _) = analyze::analyze_fn(mir, &functions[idx], summaries);
            entries_by_fn[idx] = analyze::discharge_fn(
                mir,
                fn_names[idx].clone(),
                &mut functions[idx],
                &in_states,
                summaries,
            );
        }
    }
}

#[cfg(test)]
mod tests;
