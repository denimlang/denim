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

use proto_mir::{CheckKind, MirModule, MirStmt, Span, TypeOwner};
use proto_sema::FnId;

pub use summary::{FnSummary, ParamNeed, ParamWriteEffect, ReachableSummary};

/// Aggregated check counts (proved vs runtime).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ProofCounts {
    pub total_checks: usize,
    pub proved_checks: usize,
    pub runtime_checks: usize,
}

/// A single fact known by the prover at a check site, with its 1-based source line (if any).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KnownFact {
    pub text: String,
    pub line: Option<u32>,
}

/// One proof obligation entry reported by the Layer 1 prover.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckReportEntry {
    pub fn_id: FnId,
    pub fn_name: String,
    pub line: u32,
    pub span: Span,
    pub kind: CheckKind,
    pub proved: bool,
    pub fact_desc: String,
    /// Short plain-English explanation for caret label and `--short` mode.
    pub reason: Option<String>,
    /// Real facts known to the prover at this check (with origin lines).
    pub known: Vec<KnownFact>,
    /// Exact missing fact(s) that would prove this check.
    pub missing: Option<String>,
    /// Concrete fix suggestion(s), best first (empty if none is obvious).
    pub fixes: Vec<String>,
}

/// Module-wide summary returned by [`prove_module`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofSummary {
    pub total_checks: usize,
    pub proved_checks: usize,
    pub runtime_checks: usize,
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
            Some(entry) => self.counts_for_fns(&collect_reachable_fns(mir, entry)),
            None => self.all_counts(),
        }
    }

    /// Returns report entries restricted to functions reachable from `mir.entry_fn`
    /// (or all entries if `entry_fn` is `None`).
    #[must_use]
    pub fn reachable_entries(&self, mir: &MirModule) -> Vec<&CheckReportEntry> {
        match mir.entry_fn {
            Some(entry) => {
                let reachable = collect_reachable_fns(mir, entry);
                self.entries
                    .iter()
                    .filter(|e| reachable.contains(&e.fn_id))
                    .collect()
            }
            None => self.entries.iter().collect(),
        }
    }
}

/// Collects all functions transitively called or referenced from `entry` and globals (matching `proto-cgen`).
#[must_use]
pub fn collect_reachable_fns(mir: &MirModule, entry: FnId) -> HashSet<FnId> {
    let mut reachable = HashSet::new();
    let mut stack = vec![entry];
    for g in &mir.globals {
        stack.push(g.init_fn);
    }
    let push_op = |op: &proto_mir::Operand, stack: &mut Vec<FnId>, reachable: &HashSet<FnId>| {
        if let proto_mir::Operand::FnRef(fid) = op
            && !reachable.contains(fid)
        {
            stack.push(*fid);
        }
    };
    while let Some(fid) = stack.pop() {
        if !reachable.insert(fid) {
            continue;
        }
        let Some(f) = mir.functions.get(fid.0) else {
            continue;
        };
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Call { callee, args, .. } => {
                        if !reachable.contains(callee) {
                            stack.push(*callee);
                        }
                        for a in args {
                            push_op(a, &mut stack, &reachable);
                        }
                    }
                    MirStmt::CallIndirect { callee, args, .. } => {
                        push_op(callee, &mut stack, &reachable);
                        for a in args {
                            push_op(a, &mut stack, &reachable);
                        }
                    }
                    MirStmt::Assign { rvalue, .. } => match rvalue.as_ref() {
                        proto_mir::Rvalue::MakeClosure { fn_id, .. } => {
                            if !reachable.contains(fn_id) {
                                stack.push(*fn_id);
                            }
                        }
                        proto_mir::Rvalue::Use(op)
                        | proto_mir::Rvalue::OptionSome(op)
                        | proto_mir::Rvalue::ResultErr(op)
                        | proto_mir::Rvalue::RefNew { value: op, .. }
                        | proto_mir::Rvalue::LockNew { value: op, .. }
                        | proto_mir::Rvalue::LockReplace { value: op, .. }
                        | proto_mir::Rvalue::ListTryPush { value: op, .. } => {
                            push_op(op, &mut stack, &reachable);
                        }
                        proto_mir::Rvalue::ResultOk(Some(op)) => {
                            push_op(op, &mut stack, &reachable);
                        }
                        proto_mir::Rvalue::StructLit { fields, .. } => {
                            for (_, op) in fields {
                                push_op(op, &mut stack, &reachable);
                            }
                        }
                        proto_mir::Rvalue::EnumLit { args, .. }
                        | proto_mir::Rvalue::ArrayLit { elems: args, .. } => {
                            for op in args {
                                push_op(op, &mut stack, &reachable);
                            }
                        }
                        _ => {}
                    },
                    MirStmt::ListPush { value, .. } | MirStmt::LockSet { value, .. } => {
                        push_op(value, &mut stack, &reachable);
                    }
                    _ => {}
                }
            }
            if let proto_mir::Terminator::Return(Some(op)) = &bb.terminator {
                push_op(op, &mut stack, &reachable);
            }
        }
    }
    reachable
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
        .map(|f| match f.owner {
            Some(TypeOwner::Struct(sid)) => format!("{}.{}", mir.structs[sid.0].name, f.name),
            Some(TypeOwner::Enum(eid)) => format!("{}.{}", mir.enums[eid.0].name, f.name),
            None => f.name.clone(),
        })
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

    (
        ProofSummary {
            total_checks,
            proved_checks,
            runtime_checks,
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
