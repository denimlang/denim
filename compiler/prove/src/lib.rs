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

use std::collections::HashSet;

use proto_mir::{CheckKind, MirModule, MirStmt, Span, TypeOwner};
use proto_sema::FnId;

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

/// Collects all functions transitively called from `entry` (matching `proto-cgen`).
#[must_use]
pub fn collect_reachable_fns(mir: &MirModule, entry: FnId) -> HashSet<FnId> {
    let mut reachable = HashSet::new();
    let mut stack = vec![entry];
    while let Some(fid) = stack.pop() {
        if !reachable.insert(fid) {
            continue;
        }
        let Some(f) = mir.functions.get(fid.0) else {
            continue;
        };
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Call { callee, .. } = stmt
                    && !reachable.contains(callee)
                {
                    stack.push(*callee);
                }
            }
        }
    }
    reachable
}

/// Runs the Layer 1 prover over every function in `mir`, marking provably safe
/// `MirStmt::Check` nodes as `proved = true` in place.
pub fn prove_module(mir: &mut MirModule) -> ProofSummary {
    let fn_names: Vec<String> = mir
        .functions
        .iter()
        .map(|f| match f.owner {
            Some(TypeOwner::Struct(sid)) => format!("{}.{}", mir.structs[sid.0].name, f.name),
            Some(TypeOwner::Enum(eid)) => format!("{}.{}", mir.enums[eid.0].name, f.name),
            None => f.name.clone(),
        })
        .collect();

    // Clone lightweight metadata snapshot? Actually `analyze::prove_fn` only reads
    // `structs`, `enums`, `consts` from `MirModule`, while mutating one `MirFn` at a time.
    // Split borrow by temporarily taking `functions` out of `mir`.
    let mut functions = std::mem::take(&mut mir.functions);
    let mut entries = Vec::new();
    for (func, fn_name) in functions.iter_mut().zip(fn_names) {
        let fn_entries = analyze::prove_fn(mir, fn_name, func);
        entries.extend(fn_entries);
    }
    mir.functions = functions;

    let total_checks = entries.len();
    let proved_checks = entries.iter().filter(|e| e.proved).count();
    let runtime_checks = total_checks - proved_checks;

    ProofSummary {
        total_checks,
        proved_checks,
        runtime_checks,
        entries,
    }
}

#[cfg(test)]
mod tests;
