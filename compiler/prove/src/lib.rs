//! Layer 1 Prover (`denim-prove`): fast, deterministic, target-independent
//! abstract interpretation over MIR (no Z3).
//!
//! Proves safety obligations (`MirStmt::Check`) using integer intervals, closed
//! difference bounds (`x - y <= c`), disequalities, and per-boolean branch facts.
//! Every proof holds for every target `int` width >= 32 bits (`plan.md`).

#![forbid(unsafe_code)]

mod analyze;
mod cert;
mod check;
mod domain;
mod infer_reqs;
mod recipe;
pub mod store;
mod summary;

use std::collections::{BTreeMap, BTreeSet, HashSet};

use denim_certify::linear::{
    LinearBlockCert, LinearFnCert, LinearModuleCert, LinearSummary, SummaryLookup,
};
use denim_mir::{
    AssertOrigin, CheckFact, CheckKind, MirModule, MirStmt, Span, TemplateCheckKey,
    collect_template_check_keys, int_bound_type_params, int_kind_specializations,
    specialize_fn_for_int_kinds,
};
use denim_sema::{FnId, IntKind, TypeParamId};

pub use analyze::{CheckHistory, HeldQuery, check_histories, core_state_at_point};
pub use domain::{CoreState, Interval, PlaceBaseKey, PlaceKey, Provenance, Sym};
pub use store::{ProofStore, ProofStoreStats};
pub use summary::{FnSummary, InferredNeed, ParamNeed, ParamWriteEffect, ReachableSummary};

/// Aggregated check counts (proved vs runtime, plus expensive list-walking checks).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ProofCounts {
    pub total_checks: usize,
    pub proved_checks: usize,
    pub runtime_checks: usize,
    /// Unproved runtime checks that walk a list / call a looping predicate.
    pub runtime_walks_list: usize,
}

/// Missing requirement info when a `pub fn` leaves an unchecked untouched-param obligation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PubMissingReq {
    pub missing_fact: String,
    pub require_code: Option<String>,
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
    /// True when the prover held as many ordering facts about this function as it keeps, and
    /// dropped further ones: the missing fact may be one of those.
    pub fact_limit_reached: bool,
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
    /// True if this check walks a list / calls a looping predicate.
    pub walks_list: bool,
    /// True if a contract check (`CalleePromise` / `CallerReq` / `StructInvariant` / `ElemRule`)
    /// is statically refuted (provably always false on a reachable path).
    pub statically_refuted: bool,
    /// True if the prover shows this check fails every time it is reached (`xs[5]` with
    /// `xs.len == 2`); it is a compile error under every `unproved` setting. A written `panic`
    /// is never marked.
    pub always_fails: bool,
    /// `Some(...)` when this unproved check triggers a `pub fn` missing-requirement error.
    pub pub_missing_req: Option<PubMissingReq>,
    /// `Some("when T is i8")` when a `[T: Int]` template check fails for a specific integer type.
    pub when_type: Option<String>,
    /// True for monomorphized copy checks already represented on their generic template.
    pub report_hidden: bool,
}

/// What the prover is about to work on, for a caller that shows progress.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProveStep<'a> {
    /// The next function, or `None` once every function is finished.
    pub name: Option<&'a str>,
    /// How many more functions are proved together with it (mutual recursion).
    pub others: usize,
    pub done: usize,
    pub total: usize,
}

/// Module-wide summary returned by [`prove_module`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofSummary {
    pub total_checks: usize,
    pub proved_checks: usize,
    pub runtime_checks: usize,
    pub runtime_walks_list: usize,
    pub entries: Vec<CheckReportEntry>,
    /// Functions no caller can call: the spans of the written requirements that contradict
    /// each other.
    pub impossible_reqs: Vec<(FnId, Vec<Span>)>,
    pub fn_times: Vec<(String, std::time::Duration)>,
    pub cached_fns: usize,
    pub total_fns: usize,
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
            if !entry.report_hidden && reachable.contains(&entry.fn_id) {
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

    /// Returns counts restricted to non-`std` functions reachable from `mir.entry_fn`
    /// (matching what `denim-cgen` emits), or all non-`std` functions if `entry_fn` is `None`.
    #[must_use]
    pub fn reachable_counts(&self, mir: &MirModule) -> ProofCounts {
        let mut counts = ProofCounts::default();
        for entry in self.reachable_entries(mir) {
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
        counts
    }

    /// Returns report entries restricted to non-`std` functions reachable from `mir.entry_fn`
    /// (or all non-`std` entries if `entry_fn` is `None`).
    #[must_use]
    pub fn reachable_entries(&self, mir: &MirModule) -> Vec<&CheckReportEntry> {
        let is_user = |e: &&CheckReportEntry| {
            !e.report_hidden && !mir.functions.get(e.fn_id.0).is_some_and(|f| f.is_std)
        };
        let expand_templates = |mut reachable: HashSet<FnId>| {
            let templates: Vec<FnId> = reachable
                .iter()
                .filter_map(|id| {
                    mir.functions
                        .get(id.0)
                        .and_then(|f| f.instantiated_from.as_ref().map(|i| i.template_fn))
                })
                .collect();
            reachable.extend(templates);
            reachable
        };
        if mir.test_harness {
            let mut roots: Vec<FnId> = mir.tests.iter().map(|t| t.fn_id).collect();
            if let Some(entry) = mir.entry_fn {
                roots.push(entry);
            }
            if roots.is_empty() {
                return self.entries.iter().filter(is_user).collect();
            }
            let reachable = expand_templates(mir.collect_reachable_fns(&roots));
            return self
                .entries
                .iter()
                .filter(|e| is_user(e) && reachable.contains(&e.fn_id))
                .collect();
        }
        match mir.entry_fn {
            Some(entry) => {
                let reachable = expand_templates(mir.collect_reachable_fns(&[entry]));
                self.entries
                    .iter()
                    .filter(|e| is_user(e) && reachable.contains(&e.fn_id))
                    .collect()
            }
            None => self.entries.iter().filter(is_user).collect(),
        }
    }

    /// Synchronizes `entry.proved` and summary totals with actual `MirStmt::Check.certified`
    /// flags after `denim_certify::certify_module` has run, so rejected checks are always
    /// reported as runtime checks.
    pub fn sync_certified(&mut self, mir: &MirModule) {
        let mut idx = 0usize;
        let mut missing_by_fn: BTreeMap<usize, Vec<(usize, usize, usize)>> = BTreeMap::new();
        for (fi, func) in mir.functions.iter().enumerate() {
            for (bi, bb) in func.blocks.iter().enumerate() {
                for (si, stmt) in bb.stmts.iter().enumerate() {
                    if let MirStmt::Check {
                        certified, fact, ..
                    } = stmt
                    {
                        if matches!(
                            fact.as_ref(),
                            CheckFact::Assert {
                                origin: AssertOrigin::EntryAssume,
                                ..
                            }
                        ) {
                            continue;
                        }
                        if let Some(entry) = self.entries.get_mut(idx) {
                            entry.proved = *certified;
                            if !entry.proved && !entry.report_hidden && entry.evidence.is_none() {
                                missing_by_fn.entry(fi).or_default().push((bi, si, idx));
                            }
                        }
                        idx += 1;
                    }
                }
            }
        }
        for (fi, sites) in missing_by_fn {
            analyze::fill_missing_evidence_for_fn(
                mir,
                &mir.functions[fi],
                &sites,
                &mut self.entries,
            );
        }
        self.total_checks = self.entries.iter().filter(|e| !e.report_hidden).count();
        self.proved_checks = self
            .entries
            .iter()
            .filter(|e| !e.report_hidden && e.proved)
            .count();
        self.runtime_checks = self.total_checks - self.proved_checks;
        self.runtime_walks_list = self
            .entries
            .iter()
            .filter(|e| !e.report_hidden && !e.proved && e.walks_list)
            .count();
    }

    /// Stamps each non-`EntryAssume` `MirStmt::Check` with its 1-based index into
    /// `self.entries` so runtime traps identify the exact check that failed.
    pub fn assign_check_ids(&self, mir: &mut MirModule) {
        let mut idx = 0usize;
        for func in &mut mir.functions {
            for bb in &mut func.blocks {
                for stmt in &mut bb.stmts {
                    if let MirStmt::Check { fact, check_id, .. } = stmt {
                        if matches!(
                            fact.as_ref(),
                            CheckFact::Assert {
                                origin: AssertOrigin::EntryAssume,
                                ..
                            }
                        ) {
                            *check_id = 0;
                            continue;
                        }
                        idx += 1;
                        *check_id = u32::try_from(idx).unwrap_or(0);
                    }
                }
            }
        }
    }
}

/// Runs the Layer 1 prover over every function in `mir` in bottom-up SCC order
/// (private function summaries), marking provably safe `MirStmt::Check`
/// nodes as `proved = true` in place (`certified` stays `false` until `denim-certify` runs).
pub fn prove_module(mir: &mut MirModule) -> ProofSummary {
    prove_module_inner(mir, false, None, true, &mut |_| {}).0
}

/// Runs the Layer 1 prover over `mir` and returns both the [`ProofSummary`] and
/// the unverified [`LinearModuleCert`] to be checked by `denim-certify`.
pub fn prove_module_with_cert(mir: &mut MirModule) -> (ProofSummary, LinearModuleCert) {
    let (summary, _, module_cert) = prove_module_inner(mir, true, None, true, &mut |_| {});
    (summary, module_cert)
}

/// Runs the Layer 1 prover over `mir` backed by `store` (proof store).
///
/// Cached certificates skip prover search only; callers must still pass the returned
/// [`LinearModuleCert`] to `denim-certify::certify_module`. When `need_evidence` is `false`,
/// cache hits also skip Layer 1 evidence gathering for runtime checks.
pub fn prove_module_with_store(
    mir: &mut MirModule,
    store: &mut ProofStore,
    need_evidence: bool,
) -> (ProofSummary, LinearModuleCert) {
    prove_module_with_progress(mir, store, need_evidence, &mut |_| {})
}

/// [`prove_module_with_store`], telling `on_step` which functions come next. The calls only
/// observe: they change neither the results nor the order of the work.
pub fn prove_module_with_progress(
    mir: &mut MirModule,
    store: &mut ProofStore,
    need_evidence: bool,
    on_step: &mut dyn FnMut(&ProveStep<'_>),
) -> (ProofSummary, LinearModuleCert) {
    let (summary, _, module_cert) =
        prove_module_inner(mir, true, Some(&mut *store), need_evidence, on_step);
    store.trim();
    (summary, module_cert)
}

/// Runs the Layer 1 prover over `mir` and returns both the [`ProofSummary`] and
/// the computed per-function Layer 1 [`FnSummary`] map (for inspection & testing).
pub fn prove_module_with_summaries(
    mir: &mut MirModule,
) -> (ProofSummary, BTreeMap<usize, FnSummary>) {
    let (summary, summaries, _) = prove_module_inner(mir, false, None, true, &mut |_| {});
    (summary, summaries)
}

const MAX_CONST_SPECS_PER_FN: usize = 16;
const MAX_SUMMARY_WIDEN_ROUNDS: usize = 6;

struct ProveState<'a> {
    mir: &'a MirModule,
    fn_names: Vec<String>,
    sccs: Vec<summary::CallScc>,
    fn_to_scc: BTreeMap<usize, usize>,
    analyzed_sccs: Vec<bool>,
    /// Functions whose stored summary came from a full analysis of their current body, so an
    /// empty `needs` list means "none" rather than "not computed" (cached proofs omit needs).
    needs_known: Vec<bool>,
    const_call_sites: BTreeMap<usize, Vec<Vec<(usize, i128)>>>,
    loop_cond_fields: BTreeSet<(usize, Vec<usize>)>,
    static_barriers: Vec<bool>,
    fn_blocks_req: Vec<bool>,
    inferred_reqs: BTreeMap<usize, Vec<summary::InferredNeed>>,
    summaries: BTreeMap<usize, FnSummary>,
    linear_sums: BTreeMap<usize, LinearSummary>,
    entries_by_fn: Vec<Vec<CheckReportEntry>>,
    fn_certs: BTreeMap<usize, LinearFnCert>,
    int_specializations: BTreeMap<usize, denim_certify::linear::IntSpecCerts>,
    build_certs: bool,
    need_evidence: bool,
}

fn init_prove_state<'a>(
    mir: &'a MirModule,
    functions: &[denim_mir::MirFn],
    static_barriers: Vec<bool>,
    fn_names: Vec<String>,
    build_certs: bool,
    need_evidence: bool,
) -> (ProveState<'a>, Vec<Vec<usize>>) {
    let sccs = summary::compute_call_sccs(functions);
    let scc_order: Vec<Vec<usize>> = sccs.iter().map(|s| s.members.clone()).collect();
    let mut fn_to_scc = BTreeMap::new();
    for (scc_i, scc) in sccs.iter().enumerate() {
        for &idx in &scc.members {
            fn_to_scc.insert(functions[idx].id.0, scc_i);
        }
    }
    let analyzed_sccs = vec![false; sccs.len()];
    let const_call_sites = collect_private_const_call_sites(mir, functions);
    let loop_cond_fields = collect_loop_cond_fields(functions);
    // Start every callee as blocking (`true`) until its SCC finishes with no barriers
    // and no remaining runtime checks; unknown callees count as blocking.
    let fn_blocks_req = vec![true; functions.len()];
    let ps = ProveState {
        mir,
        fn_names,
        sccs,
        fn_to_scc,
        analyzed_sccs,
        needs_known: vec![false; functions.len()],
        const_call_sites,
        loop_cond_fields,
        static_barriers,
        fn_blocks_req,
        inferred_reqs: BTreeMap::new(),
        summaries: BTreeMap::new(),
        linear_sums: BTreeMap::new(),
        entries_by_fn: vec![Vec::new(); functions.len()],
        fn_certs: BTreeMap::new(),
        int_specializations: BTreeMap::new(),
        build_certs,
        need_evidence,
    };
    (ps, scc_order)
}

fn prove_module_inner(
    mir: &mut MirModule,
    build_certs: bool,
    mut store: Option<&mut ProofStore>,
    need_evidence: bool,
    on_step: &mut dyn FnMut(&ProveStep<'_>),
) -> (ProofSummary, BTreeMap<usize, FnSummary>, LinearModuleCert) {
    let static_barriers = analyze::qualify::compute_barrier_fns(mir);
    let fn_names: Vec<String> = mir
        .functions
        .iter()
        .map(|f| f.display_name_with_distincts(&mir.structs, &mir.enums, &mir.distincts))
        .collect();
    let mut functions = std::mem::take(&mut mir.functions);
    let impossible_reqs = functions
        .iter()
        .filter(|f| f.instantiated_from.is_none())
        .filter_map(|f| Some((f.id, impossible_requirements(mir, f)?)))
        .collect();
    let (mut ps, scc_order) = init_prove_state(
        mir,
        &functions,
        static_barriers,
        fn_names,
        build_certs,
        need_evidence,
    );

    let mut fn_times: Vec<(String, std::time::Duration)> = Vec::with_capacity(functions.len());
    let mut cached_fns = 0usize;
    let total_fns = functions.len();
    let mut done = 0usize;
    for scc_i in 0..ps.sccs.len() {
        let members = &ps.sccs[scc_i].members;
        on_step(&ProveStep {
            name: Some(&ps.fn_names[members[0]]),
            others: members.len() - 1,
            done,
            total: total_fns,
        });
        done += members.len();
        if !ps.sccs[scc_i].is_cyclic {
            let idx = ps.sccs[scc_i].members[0];
            if let Some(elapsed) = prove_single_scc_with_inference(
                &mut ps,
                &mut functions,
                scc_i,
                store.as_deref_mut(),
            ) {
                fn_times.push((ps.fn_names[idx].clone(), elapsed));
            } else {
                cached_fns += 1;
            }
            if !ps.static_barriers[idx]
                && !analyze::qualify::fn_has_remaining_check_or_barrier(
                    &functions[idx],
                    &ps.fn_blocks_req,
                )
            {
                ps.fn_blocks_req[idx] = false;
            }
        } else if let Some(elapsed) =
            prove_cyclic_scc_with_inference(&mut ps, &mut functions, scc_i, store.as_deref_mut())
        {
            let members = &ps.sccs[scc_i].members;
            let divisor = u32::try_from(members.len().max(1)).unwrap_or(1);
            let share = elapsed / divisor;
            for &idx in members {
                fn_times.push((ps.fn_names[idx].clone(), share));
            }
        } else {
            cached_fns += ps.sccs[scc_i].members.len();
        }
    }
    on_step(&ProveStep {
        name: None,
        others: 0,
        done,
        total: total_fns,
    });

    let ProveState {
        mut entries_by_fn,
        summaries,
        fn_certs,
        int_specializations,
        fn_names,
        inferred_reqs,
        ..
    } = ps;
    populate_copy_check_entries(&mut functions, &fn_names, &mut entries_by_fn);
    infer_reqs::wrap_inferred_fn_refs(mir, &mut functions, &inferred_reqs);
    mir.functions = functions;
    let entries = collect_final_report_entries(mir, entries_by_fn);
    let total_checks = entries.iter().filter(|e| !e.report_hidden).count();
    let proved_checks = entries
        .iter()
        .filter(|e| !e.report_hidden && e.proved)
        .count();
    let runtime_checks = total_checks - proved_checks;
    let runtime_walks_list = entries
        .iter()
        .filter(|e| !e.report_hidden && !e.proved && e.walks_list)
        .count();

    (
        ProofSummary {
            total_checks,
            proved_checks,
            runtime_checks,
            runtime_walks_list,
            entries,
            impossible_reqs,
            fn_times,
            cached_fns,
            total_fns,
        },
        summaries,
        LinearModuleCert {
            scc_order,
            functions: fn_certs,
            int_specializations,
        },
    )
}

fn collect_final_report_entries(
    mir: &MirModule,
    entries_by_fn: Vec<Vec<CheckReportEntry>>,
) -> Vec<CheckReportEntry> {
    let mut called_rule_fns: HashSet<FnId> = HashSet::new();
    for f in &mir.functions {
        if f.blocks.is_empty() || f.is_generic_template {
            continue;
        }
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Call { callee, .. } = stmt
                    && let Some(cf) = mir.functions.get(callee.0)
                    && cf.is_rule_check_fn()
                {
                    called_rule_fns.insert(*callee);
                    if let Some(inst) = &cf.instantiated_from {
                        called_rule_fns.insert(inst.template_fn);
                    }
                }
            }
        }
    }
    let mut entries = Vec::new();
    for fn_entries in entries_by_fn {
        for mut entry in fn_entries {
            if mir
                .functions
                .get(entry.fn_id.0)
                .is_some_and(|f| f.is_rule_check_fn())
                && (entry.proved || !called_rule_fns.contains(&entry.fn_id))
            {
                entry.report_hidden = true;
            }
            entries.push(entry);
        }
    }
    entries
}

fn collect_new_needs_for_fn(
    ps: &mut ProveState<'_>,
    functions: &[denim_mir::MirFn],
    scc_i: usize,
    idx: usize,
) -> Vec<summary::InferredNeed> {
    if !infer_reqs::fn_can_infer_reqs(&functions[idx], ps.mir.entry_fn) {
        return Vec::new();
    }
    if !ps.entries_by_fn[idx].iter().any(|e| !e.proved) {
        return Vec::new();
    }
    let fn_id = functions[idx].id.0;
    let raw_needs = match ps.summaries.get(&fn_id) {
        Some(FnSummary::Reachable(r)) if !r.needs.is_empty() => r.needs.clone(),
        Some(_) if ps.needs_known[idx] => return Vec::new(),
        _ => {
            ensure_prereq_summaries(ps, functions, scc_i);
            let (_, fn_sum) = analyze::analyze_fn_with_barriers(
                ps.mir,
                &functions[idx],
                &ps.summaries,
                &ps.fn_blocks_req,
            );
            match fn_sum {
                FnSummary::Reachable(r) => r.needs,
                FnSummary::Bottom => Vec::new(),
            }
        }
    };
    let materializable =
        infer_reqs::filter_materializable_needs(ps.mir, idx, functions, &raw_needs);
    let already = ps.inferred_reqs.get(&idx);
    materializable
        .into_iter()
        .filter(|n| already.is_none_or(|list| !list.iter().any(|a| a.need == n.need)))
        .collect()
}

fn prove_single_scc_with_inference(
    ps: &mut ProveState<'_>,
    functions: &mut [denim_mir::MirFn],
    scc_i: usize,
    mut store: Option<&mut ProofStore>,
) -> Option<std::time::Duration> {
    let mut total_elapsed = prove_single_scc(ps, functions, scc_i, store.as_deref_mut());
    let idx = ps.sccs[scc_i].members[0];
    for _ in 0..infer_reqs::MAX_INFER_ROUNDS {
        let new_needs = collect_new_needs_for_fn(ps, functions, scc_i, idx);
        if new_needs.is_empty() {
            break;
        }
        infer_reqs::apply_inferred_needs(ps.mir, idx, &new_needs, functions);
        ps.inferred_reqs.entry(idx).or_default().extend(new_needs);
        if let Some(dt) = prove_single_scc(ps, functions, scc_i, store.as_deref_mut()) {
            total_elapsed = Some(total_elapsed.unwrap_or_default() + dt);
        }
    }
    total_elapsed
}

fn prove_cyclic_scc_with_inference(
    ps: &mut ProveState<'_>,
    functions: &mut [denim_mir::MirFn],
    scc_i: usize,
    mut store: Option<&mut ProofStore>,
) -> Option<std::time::Duration> {
    let mut total_elapsed = prove_cyclic_scc_with_store(ps, functions, scc_i, store.as_deref_mut());
    let members = ps.sccs[scc_i].members.clone();

    // Round 0: base requirements from the SCC's own checks and lower-SCC calls.
    let mut r0_applied = false;
    for &idx in &members {
        let new_needs = collect_new_needs_for_fn(ps, functions, scc_i, idx);
        if !new_needs.is_empty() {
            infer_reqs::apply_inferred_needs(ps.mir, idx, &new_needs, functions);
            ps.inferred_reqs.entry(idx).or_default().extend(new_needs);
            r0_applied = true;
        }
    }
    if !r0_applied {
        return total_elapsed;
    }
    if let Some(dt) = prove_cyclic_scc_with_store(ps, functions, scc_i, store.as_deref_mut()) {
        total_elapsed = Some(total_elapsed.unwrap_or_default() + dt);
    }

    // Subsequent rounds: propagate intra-SCC call-site requirements up to the round cap.
    // If the SCC does not settle by the cap, revert to the post-Round-0 snapshot so
    // oscillating requirements stay as runtime checks at their call sites.
    let snapshot_fns = functions.to_vec();
    let snapshot_inferred: BTreeMap<usize, Vec<summary::InferredNeed>> = members
        .iter()
        .filter_map(|&idx| ps.inferred_reqs.get(&idx).map(|s| (idx, s.clone())))
        .collect();

    for round in 1..infer_reqs::MAX_INFER_ROUNDS {
        let mut pending: Vec<(usize, Vec<summary::InferredNeed>)> = Vec::new();
        for &idx in &members {
            let new_needs = collect_new_needs_for_fn(ps, functions, scc_i, idx);
            if !new_needs.is_empty() {
                pending.push((idx, new_needs));
            }
        }
        if pending.is_empty() {
            return total_elapsed;
        }
        if round + 1 == infer_reqs::MAX_INFER_ROUNDS {
            functions.clone_from_slice(&snapshot_fns);
            for &idx in &members {
                if let Some(orig) = snapshot_inferred.get(&idx) {
                    ps.inferred_reqs.insert(idx, orig.clone());
                } else {
                    ps.inferred_reqs.remove(&idx);
                }
            }
            if let Some(dt) =
                prove_cyclic_scc_with_store(ps, functions, scc_i, store.as_deref_mut())
            {
                total_elapsed = Some(total_elapsed.unwrap_or_default() + dt);
            }
            return total_elapsed;
        }
        for (idx, new_needs) in pending {
            infer_reqs::apply_inferred_needs(ps.mir, idx, &new_needs, functions);
            ps.inferred_reqs.entry(idx).or_default().extend(new_needs);
        }
        if let Some(dt) = prove_cyclic_scc_with_store(ps, functions, scc_i, store.as_deref_mut()) {
            total_elapsed = Some(total_elapsed.unwrap_or_default() + dt);
        }
    }
    total_elapsed
}

fn collect_type_param_bindings(
    tpl: &denim_mir::MirType,
    inst: &denim_mir::MirType,
    out: &mut BTreeMap<usize, denim_mir::MirType>,
) {
    use denim_mir::MirType;
    match (tpl, inst) {
        (MirType::TypeParam { id, .. }, concrete) => {
            out.entry(id.0).or_insert_with(|| concrete.clone());
        }
        (MirType::Ptr(a), MirType::Ptr(b))
        | (MirType::ViewPtr { inner: a, .. }, MirType::ViewPtr { inner: b, .. })
        | (MirType::RawPtr(a), MirType::RawPtr(b))
        | (MirType::RawMutPtr(a), MirType::RawMutPtr(b))
        | (MirType::View { elem: a }, MirType::View { elem: b })
        | (MirType::List { elem: a }, MirType::List { elem: b })
        | (MirType::Array { elem: a, .. }, MirType::Array { elem: b, .. })
        | (MirType::Option(a), MirType::Option(b))
        | (MirType::Ref { inner: a }, MirType::Ref { inner: b })
        | (MirType::Weak { inner: a }, MirType::Weak { inner: b })
        | (MirType::Atomic { inner: a }, MirType::Atomic { inner: b })
        | (MirType::Lock { inner: a }, MirType::Lock { inner: b }) => {
            collect_type_param_bindings(a, b, out);
        }
        (MirType::Result { ok: a1, err: a2 }, MirType::Result { ok: b1, err: b2 }) => {
            collect_type_param_bindings(a1, b1, out);
            collect_type_param_bindings(a2, b2, out);
        }
        (
            MirType::Fn {
                params: pa,
                ret: ra,
                ..
            },
            MirType::Fn {
                params: pb,
                ret: rb,
                ..
            },
        ) => {
            for (a, b) in pa.iter().zip(pb.iter()) {
                collect_type_param_bindings(&a.ty, &b.ty, out);
            }
            collect_type_param_bindings(ra, rb, out);
        }
        _ => {}
    }
}

fn subst_mir_type_params(
    ty: &denim_mir::MirType,
    bindings: &BTreeMap<usize, denim_mir::MirType>,
) -> Option<denim_mir::MirType> {
    use denim_mir::MirType;
    Some(match ty {
        MirType::TypeParam { id, .. } => bindings.get(&id.0)?.clone(),
        MirType::Ptr(inner) => MirType::Ptr(Box::new(subst_mir_type_params(inner, bindings)?)),
        MirType::ViewPtr { inner, mutable } => MirType::ViewPtr {
            inner: Box::new(subst_mir_type_params(inner, bindings)?),
            mutable: *mutable,
        },
        MirType::RawPtr(inner) => {
            MirType::RawPtr(Box::new(subst_mir_type_params(inner, bindings)?))
        }
        MirType::RawMutPtr(inner) => {
            MirType::RawMutPtr(Box::new(subst_mir_type_params(inner, bindings)?))
        }
        MirType::View { elem } => MirType::View {
            elem: Box::new(subst_mir_type_params(elem, bindings)?),
        },
        MirType::List { elem } => MirType::List {
            elem: Box::new(subst_mir_type_params(elem, bindings)?),
        },
        MirType::Array { len, elem } => MirType::Array {
            len: *len,
            elem: Box::new(subst_mir_type_params(elem, bindings)?),
        },
        MirType::Option(inner) => {
            MirType::Option(Box::new(subst_mir_type_params(inner, bindings)?))
        }
        MirType::Result { ok, err } => MirType::Result {
            ok: Box::new(subst_mir_type_params(ok, bindings)?),
            err: Box::new(subst_mir_type_params(err, bindings)?),
        },
        MirType::Ref { inner } => MirType::Ref {
            inner: Box::new(subst_mir_type_params(inner, bindings)?),
        },
        MirType::Weak { inner } => MirType::Weak {
            inner: Box::new(subst_mir_type_params(inner, bindings)?),
        },
        MirType::Atomic { inner } => MirType::Atomic {
            inner: Box::new(subst_mir_type_params(inner, bindings)?),
        },
        MirType::Lock { inner } => MirType::Lock {
            inner: Box::new(subst_mir_type_params(inner, bindings)?),
        },
        MirType::Fn {
            params,
            ret,
            is_mut,
        } => {
            let mut new_params = Vec::with_capacity(params.len());
            for p in params {
                new_params.push(denim_mir::MirFnParamType {
                    mode: p.mode,
                    ty: subst_mir_type_params(&p.ty, bindings)?,
                });
            }
            MirType::Fn {
                params: new_params,
                ret: Box::new(subst_mir_type_params(ret, bindings)?),
                is_mut: *is_mut,
            }
        }
        other => other.clone(),
    })
}

/// The SCC of the generic function `func` is a copy of, if it is one.
fn template_scc(ps: &ProveState<'_>, func: &denim_mir::MirFn) -> Option<usize> {
    let inst = func.instantiated_from.as_ref()?;
    ps.fn_to_scc.get(&inst.template_fn.0).copied()
}

/// Whether the generic function `func` is a copy of has a summary to forward. It has none yet
/// when its proof came from the store: `ensure_prereq_summaries` then makes it for a caller.
fn template_is_analyzed(ps: &ProveState<'_>, func: &denim_mir::MirFn) -> bool {
    template_scc(ps, func).is_none_or(|scc| ps.analyzed_sccs[scc])
}

fn forward_template_summary(
    ps: &mut ProveState<'_>,
    func: &denim_mir::MirFn,
    functions: &[denim_mir::MirFn],
) {
    let Some(inst) = &func.instantiated_from else {
        return;
    };
    let tpl_id = inst.template_fn.0;
    if let Some(mut sum) = ps.summaries.get(&tpl_id).cloned() {
        if let FnSummary::Reachable(rs) = &mut sum
            && let Some(tpl_fn) = functions.get(tpl_id)
        {
            let mut bindings = BTreeMap::new();
            for (tp, ip) in tpl_fn.params.iter().zip(func.params.iter()) {
                collect_type_param_bindings(
                    &tpl_fn.locals[tp.0].ty,
                    &func.locals[ip.0].ty,
                    &mut bindings,
                );
            }
            collect_type_param_bindings(&tpl_fn.return_type, &func.return_type, &mut bindings);
            for eff in &mut rs.mut_writes {
                if let ParamWriteEffect::Partial {
                    elem_written_types, ..
                } = eff
                {
                    let mut mapped = Vec::with_capacity(elem_written_types.len());
                    let mut all_ok = true;
                    for ty in elem_written_types.iter() {
                        if let Some(m) = subst_mir_type_params(ty, &bindings) {
                            mapped.push(m);
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if all_ok {
                        *elem_written_types = mapped;
                    } else {
                        *eff = ParamWriteEffect::Full;
                    }
                }
            }
        }
        ps.summaries.insert(func.id.0, sum);
    }
    if let Some(ls) = ps.linear_sums.get(&tpl_id).cloned() {
        ps.linear_sums.insert(func.id.0, ls);
    }
}

fn prove_single_scc(
    ps: &mut ProveState<'_>,
    functions: &mut [denim_mir::MirFn],
    scc_i: usize,
    mut store: Option<&mut ProofStore>,
) -> Option<std::time::Duration> {
    let idx = ps.sccs[scc_i].members[0];
    if functions[idx].instantiated_from.is_some()
        && !has_non_template_checks(&functions[idx], functions)
    {
        forward_template_summary(ps, &functions[idx], functions);
        ps.analyzed_sccs[scc_i] = template_is_analyzed(ps, &functions[idx]);
        return Some(std::time::Duration::ZERO);
    }
    if functions[idx].is_generic_template {
        let int_params = int_bound_type_params(&functions[idx]);
        if !int_params.is_empty() {
            let start = std::time::Instant::now();
            ensure_prereq_summaries(ps, functions, scc_i);
            prove_int_template_fn(ps, &mut functions[idx], idx, &int_params);
            ps.analyzed_sccs[scc_i] = true;
            return Some(start.elapsed());
        }
    }
    let entry_fn = ps.mir.entry_fn;
    let fn_specs: Vec<Vec<(usize, i128)>> = ps
        .const_call_sites
        .get(&functions[idx].id.0)
        .cloned()
        .unwrap_or_default();
    let fn_shrink_hints = fn_loop_cond_hints(&functions[idx], &ps.loop_cond_fields);
    let store_key = store.as_deref().map(|s| {
        store::key::compute_fn_key(
            ps.mir,
            &functions[idx],
            functions,
            entry_fn,
            &ps.linear_sums,
            &fn_specs,
            &fn_shrink_hints,
            s.prover_version(),
        )
    });

    if let (Some(key), Some(s)) = (&store_key, store.as_deref_mut())
        && let Some(mut certs) = s.load(key)
        && certs.len() == 1
    {
        let fc = certs.remove(0);
        ps.needs_known[idx] = false;
        apply_cached_single_fn(ps, functions, scc_i, idx, fc);
        return None;
    }

    let start = std::time::Instant::now();
    ensure_prereq_summaries(ps, functions, scc_i);
    let (in_states, mut fn_sum) = analyze::analyze_fn_with_barriers(
        ps.mir,
        &functions[idx],
        &ps.summaries,
        &ps.fn_blocks_req,
    );
    let mut spec_states = if entry_fn != Some(functions[idx].id) {
        populate_const_specs(
            ps.mir,
            &functions[idx],
            &ps.summaries,
            &fn_specs,
            &mut fn_sum,
        )
    } else {
        Vec::new()
    };
    if entry_fn != Some(functions[idx].id) {
        spec_states.extend(populate_guarded_shrinks(
            ps.mir,
            &functions[idx],
            &ps.summaries,
            &ps.loop_cond_fields,
            &mut fn_sum,
        ));
    }
    ps.entries_by_fn[idx] = analyze::discharge_fn_with_barriers(
        ps.mir,
        ps.fn_names[idx].clone(),
        &mut functions[idx],
        &in_states,
        &ps.summaries,
        &ps.fn_blocks_req,
    );
    ps.analyzed_sccs[scc_i] = true;
    let has_summary = entry_fn != Some(functions[idx].id);
    if has_summary {
        ps.summaries.insert(functions[idx].id.0, fn_sum);
        ps.needs_known[idx] = true;
    }
    if ps.build_certs {
        build_single_fn_cert(
            ps,
            &functions[idx],
            idx,
            has_summary,
            &in_states,
            &spec_states,
        );
    }
    let elapsed = start.elapsed();
    if let (Some(key), Some(s), Some(fc)) = (&store_key, store, ps.fn_certs.get(&idx))
        && !has_contract_errors(&ps.entries_by_fn[idx])
    {
        s.save(key, std::slice::from_ref(fc));
    }
    Some(elapsed)
}

fn build_single_fn_cert(
    ps: &mut ProveState<'_>,
    func: &denim_mir::MirFn,
    idx: usize,
    has_summary: bool,
    in_states: &[domain::AbsState],
    spec_states: &[cert::ConstSpecStates],
) {
    let cand = has_summary
        .then(|| ps.summaries.get(&func.id.0))
        .flatten()
        .and_then(|s| cert::conv_linear_summary(func, s));
    let empty_group = BTreeMap::new();
    let cert_refs = borrow_linear_sums(&ps.linear_sums);
    let lookup = SummaryLookup {
        group: &empty_group,
        certified: &cert_refs,
    };
    let (fc, _) = cert::build_linear_fn_cert(ps.mir, func, in_states, spec_states, cand, &lookup);
    if let Some(ls) = &fc.summary {
        ps.linear_sums.insert(func.id.0, ls.clone());
    }
    if let Some(fn_sum) = ps.summaries.get_mut(&func.id.0) {
        cert::filter_const_specs_to_certified(fn_sum, fc.summary.as_ref());
    }
    ps.fn_certs.insert(idx, fc);
}

fn apply_cached_single_fn(
    ps: &mut ProveState<'_>,
    functions: &mut [denim_mir::MirFn],
    scc_i: usize,
    idx: usize,
    fc: LinearFnCert,
) {
    let has_unproved = fn_has_unproved_checks(&functions[idx], &fc);
    if !ps.need_evidence || !has_unproved {
        ps.entries_by_fn[idx] =
            apply_cert_to_fn_without_analysis(&mut functions[idx], &ps.fn_names[idx], &fc);
    } else {
        ensure_prereq_summaries(ps, functions, scc_i);
        let (in_states, fn_sum) = analyze::analyze_fn_with_barriers(
            ps.mir,
            &functions[idx],
            &ps.summaries,
            &ps.fn_blocks_req,
        );
        let mut entries = analyze::discharge_fn_with_barriers(
            ps.mir,
            ps.fn_names[idx].clone(),
            &mut functions[idx],
            &in_states,
            &ps.summaries,
            &ps.fn_blocks_req,
        );
        sync_fn_and_entries_to_cert(&mut functions[idx], &mut entries, &fc);
        ps.entries_by_fn[idx] = entries;
        if ps.mir.entry_fn != Some(functions[idx].id) {
            ps.summaries.insert(functions[idx].id.0, fn_sum);
        }
        ps.analyzed_sccs[scc_i] = true;
    }
    if ps.mir.entry_fn != Some(functions[idx].id)
        && let Some(ls) = &fc.summary
    {
        ps.linear_sums.insert(functions[idx].id.0, ls.clone());
    }
    ps.fn_certs.insert(idx, fc);
}

fn prove_int_template_scc(
    ps: &mut ProveState<'_>,
    functions: &mut [denim_mir::MirFn],
    scc_i: usize,
    members: &[usize],
) -> std::time::Duration {
    let start = std::time::Instant::now();
    ensure_prereq_summaries(ps, functions, scc_i);
    for &idx in members {
        if functions[idx].instantiated_from.is_some()
            && !has_non_template_checks(&functions[idx], functions)
        {
            forward_template_summary(ps, &functions[idx], functions);
            continue;
        }
        let int_params = int_bound_type_params(&functions[idx]);
        if functions[idx].is_generic_template && !int_params.is_empty() {
            prove_int_template_fn(ps, &mut functions[idx], idx, &int_params);
        } else {
            let (in_states, _) = analyze::analyze_fn_with_barriers(
                ps.mir,
                &functions[idx],
                &ps.summaries,
                &ps.fn_blocks_req,
            );
            ps.entries_by_fn[idx] = analyze::discharge_fn_with_barriers(
                ps.mir,
                ps.fn_names[idx].clone(),
                &mut functions[idx],
                &in_states,
                &ps.summaries,
                &ps.fn_blocks_req,
            );
            if ps.build_certs {
                let empty_group = BTreeMap::new();
                let cert_refs = borrow_linear_sums(&ps.linear_sums);
                let lookup = SummaryLookup {
                    group: &empty_group,
                    certified: &cert_refs,
                };
                let (fc, _) = cert::build_linear_fn_cert(
                    ps.mir,
                    &functions[idx],
                    &in_states,
                    &[],
                    None,
                    &lookup,
                );
                ps.fn_certs.insert(idx, fc);
            }
        }
    }
    ps.analyzed_sccs[scc_i] = true;
    start.elapsed()
}

fn prove_cyclic_scc_with_store(
    ps: &mut ProveState<'_>,
    functions: &mut [denim_mir::MirFn],
    scc_i: usize,
    mut store: Option<&mut ProofStore>,
) -> Option<std::time::Duration> {
    let members = ps.sccs[scc_i].members.clone();
    if members.iter().all(|&idx| {
        functions[idx].instantiated_from.is_some()
            && !has_non_template_checks(&functions[idx], functions)
    }) {
        for &idx in &members {
            forward_template_summary(ps, &functions[idx], functions);
        }
        ps.analyzed_sccs[scc_i] = members
            .iter()
            .all(|&idx| template_is_analyzed(ps, &functions[idx]));
        return Some(std::time::Duration::ZERO);
    }
    if members.iter().any(|&idx| {
        functions[idx].is_generic_template && !int_bound_type_params(&functions[idx]).is_empty()
    }) {
        return Some(prove_int_template_scc(ps, functions, scc_i, &members));
    }
    let entry_fn = ps.mir.entry_fn;
    let store_key = store.as_deref().map(|s| {
        store::key::compute_scc_key(
            ps.mir,
            &members,
            functions,
            entry_fn,
            &ps.linear_sums,
            s.prover_version(),
        )
    });

    if let (Some(key), Some(s)) = (&store_key, store.as_deref_mut())
        && let Some(certs) = s.load(key)
        && certs.len() == members.len()
    {
        apply_cached_cyclic_scc(ps, functions, scc_i, &members, certs);
        return None;
    }

    let start = std::time::Instant::now();
    ensure_prereq_summaries(ps, functions, scc_i);
    prove_cyclic_scc(
        ps.mir,
        functions,
        &ps.fn_names,
        &members,
        entry_fn,
        ps.build_certs,
        &ps.fn_blocks_req,
        &mut ps.summaries,
        &mut ps.linear_sums,
        &mut ps.entries_by_fn,
        &mut ps.fn_certs,
    );
    ps.analyzed_sccs[scc_i] = true;
    if let Some(eid) = entry_fn {
        ps.summaries.remove(&eid.0);
    }
    let elapsed = start.elapsed();
    if let (Some(key), Some(s)) = (&store_key, store)
        && members
            .iter()
            .all(|&idx| !has_contract_errors(&ps.entries_by_fn[idx]))
    {
        let bundle: Vec<LinearFnCert> = members
            .iter()
            .filter_map(|&idx| ps.fn_certs.get(&idx).cloned())
            .collect();
        if bundle.len() == members.len() {
            s.save(key, &bundle);
        }
    }
    Some(elapsed)
}

fn apply_cached_cyclic_scc(
    ps: &mut ProveState<'_>,
    functions: &mut [denim_mir::MirFn],
    scc_i: usize,
    members: &[usize],
    certs: Vec<LinearFnCert>,
) {
    let any_unproved = members
        .iter()
        .zip(&certs)
        .any(|(&idx, fc)| fn_has_unproved_checks(&functions[idx], fc));
    if ps.need_evidence && any_unproved {
        ensure_prereq_summaries(ps, functions, scc_i);
        let mut dummy_sums = BTreeMap::new();
        let mut dummy_certs = BTreeMap::new();
        prove_cyclic_scc(
            ps.mir,
            functions,
            &ps.fn_names,
            members,
            ps.mir.entry_fn,
            false,
            &ps.fn_blocks_req,
            &mut ps.summaries,
            &mut dummy_sums,
            &mut ps.entries_by_fn,
            &mut dummy_certs,
        );
        ps.analyzed_sccs[scc_i] = true;
        if let Some(eid) = ps.mir.entry_fn {
            ps.summaries.remove(&eid.0);
        }
        for (&idx, fc) in members.iter().zip(certs) {
            sync_fn_and_entries_to_cert(&mut functions[idx], &mut ps.entries_by_fn[idx], &fc);
            if ps.mir.entry_fn != Some(functions[idx].id)
                && let Some(ls) = &fc.summary
            {
                ps.linear_sums.insert(functions[idx].id.0, ls.clone());
            }
            ps.fn_certs.insert(idx, fc);
        }
        return;
    }

    for (&idx, fc) in members.iter().zip(certs) {
        ps.entries_by_fn[idx] =
            apply_cert_to_fn_without_analysis(&mut functions[idx], &ps.fn_names[idx], &fc);
        if ps.mir.entry_fn != Some(functions[idx].id)
            && let Some(ls) = &fc.summary
        {
            ps.linear_sums.insert(functions[idx].id.0, ls.clone());
        }
        ps.fn_certs.insert(idx, fc);
    }
}

fn ensure_prereq_summaries(ps: &mut ProveState<'_>, functions: &[denim_mir::MirFn], scc_i: usize) {
    let mut needed = Vec::new();
    let mut stack = vec![scc_i];
    let mut visited = HashSet::new();
    visited.insert(scc_i);
    while let Some(cur) = stack.pop() {
        for &idx in &ps.sccs[cur].members {
            if let Some(dep) = template_scc(ps, &functions[idx])
                && dep < scc_i
                && !ps.analyzed_sccs[dep]
                && visited.insert(dep)
            {
                needed.push(dep);
                stack.push(dep);
            }
            for bb in &functions[idx].blocks {
                for stmt in &bb.stmts {
                    if let MirStmt::Call { callee, .. } = stmt
                        && let Some(&dep) = ps.fn_to_scc.get(&callee.0)
                        && dep < scc_i
                        && !ps.analyzed_sccs[dep]
                        && visited.insert(dep)
                    {
                        needed.push(dep);
                        stack.push(dep);
                    }
                }
            }
        }
    }
    needed.sort_unstable();
    for dep in needed {
        if ps.analyzed_sccs[dep] {
            continue;
        }
        let members = ps.sccs[dep].members.clone();
        if !ps.sccs[dep].is_cyclic {
            let idx = members[0];
            if functions[idx].instantiated_from.is_some()
                && !has_non_template_checks(&functions[idx], functions)
            {
                forward_template_summary(ps, &functions[idx], functions);
                ps.analyzed_sccs[dep] = true;
                continue;
            }
            let (_, mut fn_sum) = analyze::analyze_fn(ps.mir, &functions[idx], &ps.summaries);
            if ps.mir.entry_fn != Some(functions[idx].id) {
                let specs = ps
                    .const_call_sites
                    .get(&functions[idx].id.0)
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let _ = populate_const_specs(
                    ps.mir,
                    &functions[idx],
                    &ps.summaries,
                    specs,
                    &mut fn_sum,
                );
                let _ = populate_guarded_shrinks(
                    ps.mir,
                    &functions[idx],
                    &ps.summaries,
                    &ps.loop_cond_fields,
                    &mut fn_sum,
                );
                if ps.build_certs {
                    cert::filter_const_specs_to_certified(
                        &mut fn_sum,
                        ps.linear_sums.get(&functions[idx].id.0),
                    );
                }
                ps.summaries.insert(functions[idx].id.0, fn_sum);
            }
        } else {
            compute_cyclic_summaries_only(ps.mir, functions, &members, &mut ps.summaries);
            if let Some(eid) = ps.mir.entry_fn {
                ps.summaries.remove(&eid.0);
            }
        }
        ps.analyzed_sccs[dep] = true;
    }
}

fn compute_cyclic_summaries_only(
    mir: &MirModule,
    functions: &[denim_mir::MirFn],
    members: &[usize],
    summaries: &mut BTreeMap<usize, FnSummary>,
) {
    for &idx in members {
        summaries.insert(functions[idx].id.0, FnSummary::Bottom);
    }
    let mut cur: Vec<FnSummary> = members
        .iter()
        .map(|&idx| analyze::analyze_fn(mir, &functions[idx], summaries).1)
        .collect();
    if cur.iter().all(|s| matches!(s, FnSummary::Bottom)) {
        return;
    }
    for (&idx, sum) in members.iter().zip(&cur) {
        summaries.insert(functions[idx].id.0, sum.clone());
    }
    for _ in 0..MAX_SUMMARY_WIDEN_ROUNDS {
        let next: Vec<FnSummary> = members
            .iter()
            .map(|&idx| analyze::analyze_fn(mir, &functions[idx], summaries).1)
            .collect();
        let stabilized = members
            .iter()
            .zip(next.iter().zip(&cur))
            .all(|(&idx, (n, c))| n.is_subset_of(c, &functions[idx], mir));
        if stabilized {
            return;
        }
        cur = members
            .iter()
            .zip(cur.iter().zip(&next))
            .map(|(&idx, (a, b))| a.widen(b, &functions[idx], mir))
            .collect();
        for (&idx, sum) in members.iter().zip(&cur) {
            summaries.insert(functions[idx].id.0, sum.clone());
        }
    }
    let all_verified = members.iter().zip(&cur).all(|(&idx, s_widen)| {
        let (_, s_check) = analyze::analyze_fn(mir, &functions[idx], summaries);
        s_check.is_subset_of(s_widen, &functions[idx], mir)
    });
    if !all_verified {
        for &idx in members {
            summaries.insert(functions[idx].id.0, FnSummary::top(&functions[idx]));
        }
    }
}

fn populate_const_specs(
    mir: &MirModule,
    func: &denim_mir::MirFn,
    summaries: &BTreeMap<usize, FnSummary>,
    specs: &[Vec<(usize, i128)>],
    fn_sum: &mut FnSummary,
) -> Vec<cert::ConstSpecStates> {
    if specs.is_empty() || func.vis_pub || func.is_std {
        return Vec::new();
    }
    let FnSummary::Reachable(rs) = fn_sum else {
        return Vec::new();
    };
    let mut spec_states = Vec::with_capacity(specs.len());
    for spec_args in specs {
        let (states, spec_sum) =
            analyze::analyze_fn_with_const_args(mir, func, summaries, spec_args);
        rs.const_specs.insert(spec_args.clone(), spec_sum);
        spec_states.push((cert::EntrySpecGuard::ConstArgs(spec_args.clone()), states));
    }
    spec_states
}

fn populate_guarded_shrinks(
    mir: &MirModule,
    func: &denim_mir::MirFn,
    summaries: &BTreeMap<usize, FnSummary>,
    loop_cond_fields: &BTreeSet<(usize, Vec<usize>)>,
    fn_sum: &mut FnSummary,
) -> Vec<cert::ConstSpecStates> {
    if func.blocks.len() <= 1 || func.is_std {
        return Vec::new();
    }
    let FnSummary::Reachable(rs) = fn_sum else {
        return Vec::new();
    };
    let mut candidates: Vec<(bool, usize, Vec<usize>, domain::SymLeaf)> = Vec::new();
    for (param_idx, &pid) in func.params.iter().enumerate() {
        if !rs.param_is_mut.get(param_idx).copied().unwrap_or(false) {
            continue;
        }
        let denim_mir::MirType::Ptr(inner_ty) = &func.locals[pid.0].ty else {
            continue;
        };
        let struct_id = match inner_ty.as_ref() {
            denim_mir::MirType::Struct(sid) => Some(sid.0),
            _ => None,
        };
        let mut push_cand = |fields: Vec<usize>| {
            let leaf = domain::SymLeaf::Value;
            let pre_sum = summary::SumSym::ParamPre {
                param_idx,
                fields: fields.clone(),
                leaf,
            };
            let post_sum = summary::SumSym::ParamPost {
                param_idx,
                fields: fields.clone(),
                leaf,
            };
            if rs
                .post_facts
                .diffs
                .get(&(post_sum, pre_sum))
                .is_some_and(|&d| d <= -1)
            {
                return;
            }
            let in_loop_cond = struct_id.is_some_and(|sid| {
                !fields.is_empty() && loop_cond_fields.contains(&(sid, fields.clone()))
            });
            candidates.push((in_loop_cond, param_idx, fields, leaf));
        };
        match rs.mut_writes.get(param_idx) {
            Some(ParamWriteEffect::Partial { written_fields, .. }) => {
                for fpath in written_fields {
                    if field_path_is_int(mir, inner_ty, fpath) {
                        push_cand(fpath.clone());
                    }
                }
            }
            Some(ParamWriteEffect::Full) => {
                if matches!(inner_ty.as_ref(), denim_mir::MirType::Int(_)) {
                    push_cand(Vec::new());
                } else if let denim_mir::MirType::Struct(sid) = inner_ty.as_ref()
                    && let Some(sdef) = mir.structs.get(sid.0)
                {
                    for (fi, fdef) in sdef.fields.iter().enumerate() {
                        if matches!(fdef.ty, denim_mir::MirType::Int(_)) {
                            push_cand(vec![fi]);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    // Prioritise struct fields read in loop exit conditions so the cap of 4
    // does not drop a loop's termination measure when a method writes 5+ int fields.
    candidates.sort_by_key(|(in_loop_cond, _, _, _)| !*in_loop_cond);
    candidates.truncate(4);
    let mut spec_states = Vec::new();
    for (_, param_idx, fields, leaf) in candidates {
        let pre_sum = summary::SumSym::ParamPre {
            param_idx,
            fields: fields.clone(),
            leaf,
        };
        let post_sum = summary::SumSym::ParamPost {
            param_idx,
            fields: fields.clone(),
            leaf,
        };
        let (states, spec_sum) = analyze::analyze_fn_with_entry_lower_bound(
            mir, func, summaries, param_idx, &fields, leaf, 1,
        );
        if let FnSummary::Reachable(spec_r) = &spec_sum
            && spec_r
                .post_facts
                .diffs
                .get(&(post_sum, pre_sum))
                .is_some_and(|&d| d <= -1)
        {
            rs.guarded_shrinks.insert((param_idx, fields.clone(), leaf));
            let vleaf = match leaf {
                domain::SymLeaf::Value => denim_certify::linear::VarLeaf::Value,
                domain::SymLeaf::Len => denim_certify::linear::VarLeaf::Len,
                domain::SymLeaf::Tag => denim_certify::linear::VarLeaf::Tag,
            };
            spec_states.push((
                cert::EntrySpecGuard::ParamGe {
                    param_idx,
                    fields,
                    leaf: vleaf,
                    min: 1,
                },
                states,
            ));
        }
    }
    spec_states
}

fn fn_loop_cond_hints(
    func: &denim_mir::MirFn,
    loop_cond_fields: &BTreeSet<(usize, Vec<usize>)>,
) -> Vec<(usize, Vec<usize>)> {
    if func.blocks.len() <= 1 || func.is_std || loop_cond_fields.is_empty() {
        return Vec::new();
    }
    let mut hints = Vec::new();
    for (param_idx, &pid) in func.params.iter().enumerate() {
        if let denim_mir::MirType::Ptr(inner) = &func.locals[pid.0].ty
            && let denim_mir::MirType::Struct(sid) = inner.as_ref()
        {
            for (cand_sid, fields) in loop_cond_fields {
                if *cand_sid == sid.0 {
                    hints.push((param_idx, fields.clone()));
                }
            }
        }
    }
    hints
}

fn collect_loop_cond_fields(functions: &[denim_mir::MirFn]) -> BTreeSet<(usize, Vec<usize>)> {
    let mut found = BTreeSet::new();
    for func in functions {
        let exiting = analyze::collect_loop_exiting_blocks(func);
        if exiting.is_empty() {
            continue;
        }
        for bb_id in exiting {
            let bb = &func.blocks[bb_id.0];
            let mut local_fields: BTreeMap<usize, Vec<(usize, Vec<usize>)>> = BTreeMap::new();
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Assign { place, rvalue, .. } => {
                        if place.projections.is_empty()
                            && let denim_mir::PlaceBase::Local(lid) = place.base
                        {
                            let mut deps = Vec::new();
                            match rvalue.as_ref() {
                                denim_mir::Rvalue::Use(op)
                                | denim_mir::Rvalue::Unary { operand: op, .. }
                                | denim_mir::Rvalue::Widen { operand: op, .. }
                                | denim_mir::Rvalue::Convert { operand: op, .. } => {
                                    collect_operand_struct_fields(op, &local_fields, &mut deps);
                                }
                                denim_mir::Rvalue::Binary { lhs, rhs, .. } => {
                                    collect_operand_struct_fields(lhs, &local_fields, &mut deps);
                                    collect_operand_struct_fields(rhs, &local_fields, &mut deps);
                                }
                                _ => {}
                            }
                            if deps.is_empty() {
                                local_fields.remove(&lid.0);
                            } else {
                                local_fields.insert(lid.0, deps);
                            }
                        }
                    }
                    MirStmt::Call { dest: Some(d), .. } => {
                        if d.projections.is_empty()
                            && let denim_mir::PlaceBase::Local(lid) = d.base
                        {
                            local_fields.remove(&lid.0);
                        }
                    }
                    _ => {}
                }
            }
            if let denim_mir::Terminator::Branch { cond, .. } = &bb.terminator {
                let mut deps = Vec::new();
                collect_operand_struct_fields(cond, &local_fields, &mut deps);
                for sf in deps {
                    found.insert(sf);
                }
            }
        }
    }
    found
}

fn collect_place_struct_fields(place: &denim_mir::Place, out: &mut Vec<(usize, Vec<usize>)>) {
    if !matches!(
        place.base,
        denim_mir::PlaceBase::Local(_) | denim_mir::PlaceBase::Deref(_)
    ) {
        return;
    }
    let mut chain: Vec<(usize, usize)> = Vec::new();
    for proj in &place.projections {
        match proj {
            denim_mir::Projection::Field {
                struct_id,
                field_idx,
                ..
            } => {
                chain.push((struct_id.0, *field_idx));
            }
            _ => return,
        }
    }
    for start in 0..chain.len() {
        let sid = chain[start].0;
        let path: Vec<usize> = chain[start..].iter().map(|&(_, fi)| fi).collect();
        out.push((sid, path));
    }
}

fn collect_operand_struct_fields(
    op: &denim_mir::Operand,
    local_fields: &BTreeMap<usize, Vec<(usize, Vec<usize>)>>,
    out: &mut Vec<(usize, Vec<usize>)>,
) {
    let place = match op {
        denim_mir::Operand::Copy(p) | denim_mir::Operand::Move(p) => p,
        _ => return,
    };
    if place.projections.is_empty() {
        if let denim_mir::PlaceBase::Local(lid) = place.base
            && let Some(deps) = local_fields.get(&lid.0)
        {
            out.extend(deps.iter().cloned());
        }
    } else {
        collect_place_struct_fields(place, out);
    }
}

fn field_path_is_int<'a>(
    mir: &'a MirModule,
    mut ty: &'a denim_mir::MirType,
    path: &[usize],
) -> bool {
    for &fi in path {
        let denim_mir::MirType::Struct(sid) = ty else {
            return false;
        };
        let Some(fdef) = mir.structs.get(sid.0).and_then(|s| s.fields.get(fi)) else {
            return false;
        };
        ty = &fdef.ty;
    }
    matches!(ty, denim_mir::MirType::Int(_))
}

fn collect_private_const_call_sites(
    mir: &MirModule,
    functions: &[denim_mir::MirFn],
) -> BTreeMap<usize, Vec<Vec<(usize, i128)>>> {
    let mut by_id: BTreeMap<usize, &denim_mir::MirFn> = BTreeMap::new();
    for f in functions {
        if !f.vis_pub && !f.is_std && mir.entry_fn != Some(f.id) && !f.blocks.is_empty() {
            by_id.insert(f.id.0, f);
        }
    }
    let mut sets: BTreeMap<usize, std::collections::BTreeSet<Vec<(usize, i128)>>> = BTreeMap::new();
    for caller in functions {
        for bb in &caller.blocks {
            let mut local_consts: BTreeMap<usize, i128> = BTreeMap::new();
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Assign { place, rvalue, .. } => {
                        if place.projections.is_empty()
                            && let denim_mir::PlaceBase::Local(lid) = place.base
                        {
                            if let denim_mir::Rvalue::Use(op) = rvalue.as_ref()
                                && let Some(v) = eval_const_int_op(mir, op, &local_consts)
                            {
                                local_consts.insert(lid.0, v);
                            } else {
                                local_consts.remove(&lid.0);
                            }
                        }
                    }
                    MirStmt::Call {
                        dest, callee, args, ..
                    } => {
                        if let Some(&callee_fn) = by_id.get(&callee.0) {
                            let mut spec = Vec::new();
                            for (i, arg) in args.iter().enumerate() {
                                if callee_fn.param_modes.get(i)
                                    == Some(&denim_sema::ParamMode::Read)
                                    && let Some(v) = eval_const_int_op(mir, arg, &local_consts)
                                {
                                    spec.push((i, v));
                                }
                            }
                            if !spec.is_empty() {
                                let entry = sets.entry(callee.0).or_default();
                                if entry.len() < MAX_CONST_SPECS_PER_FN {
                                    entry.insert(spec);
                                }
                            }
                        }
                        if let Some(d) = dest
                            && d.projections.is_empty()
                            && let denim_mir::PlaceBase::Local(lid) = d.base
                        {
                            local_consts.remove(&lid.0);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    sets.into_iter()
        .map(|(k, v)| (k, v.into_iter().collect()))
        .collect()
}

fn eval_const_int_op(
    mir: &MirModule,
    op: &denim_mir::Operand,
    local_consts: &BTreeMap<usize, i128>,
) -> Option<i128> {
    match op {
        denim_mir::Operand::ConstInt(v, _) => Some(*v),
        denim_mir::Operand::ConstRef(cid) => match &mir.consts.get(cid.0)?.init {
            denim_mir::MirConstInit::Int(v, _) => Some(*v),
            _ => None,
        },
        denim_mir::Operand::Copy(p) | denim_mir::Operand::Move(p) if p.projections.is_empty() => {
            match p.base {
                denim_mir::PlaceBase::Local(lid) => local_consts.get(&lid.0).copied(),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A template over integer types is impossible only when it is so for every integer type.
fn impossible_requirements(mir: &MirModule, func: &denim_mir::MirFn) -> Option<Vec<Span>> {
    let int_params = int_bound_type_params(func);
    if !func.is_generic_template || int_params.is_empty() {
        return analyze::impossible_requirements(mir, func);
    }
    let mut found = None;
    for mapping in int_kind_specializations(&int_params) {
        let one_kind = specialize_fn_for_int_kinds(func, &mapping);
        found = Some(analyze::impossible_requirements(mir, &one_kind)?);
    }
    found
}

fn has_contract_errors(entries: &[CheckReportEntry]) -> bool {
    entries
        .iter()
        .any(|e| e.statically_refuted || e.always_fails || e.pub_missing_req.is_some())
}

fn is_entry_assume(fact: &CheckFact) -> bool {
    matches!(
        fact,
        CheckFact::Assert {
            origin: AssertOrigin::EntryAssume,
            ..
        }
    )
}

fn cert_proves_check(fc: &LinearFnCert, bi: usize, si: usize) -> bool {
    matches!(fc.blocks.get(bi), Some(LinearBlockCert::Dead)) || fc.checks.contains_key(&(bi, si))
}

fn fn_has_unproved_checks(func: &denim_mir::MirFn, fc: &LinearFnCert) -> bool {
    for (bi, bb) in func.blocks.iter().enumerate() {
        for (si, stmt) in bb.stmts.iter().enumerate() {
            if let MirStmt::Check { fact, .. } = stmt
                && !is_entry_assume(fact)
                && !cert_proves_check(fc, bi, si)
            {
                return true;
            }
        }
    }
    false
}

fn apply_cert_to_fn_without_analysis(
    func: &mut denim_mir::MirFn,
    fn_name: &str,
    fc: &LinearFnCert,
) -> Vec<CheckReportEntry> {
    let mut entries = Vec::new();
    for (bi, bb) in func.blocks.iter_mut().enumerate() {
        for (si, stmt) in bb.stmts.iter_mut().enumerate() {
            let MirStmt::Check {
                kind,
                span,
                line,
                fact,
                proved,
                ..
            } = stmt
            else {
                continue;
            };
            if is_entry_assume(fact) {
                *proved = true;
                continue;
            }
            let is_proved = cert_proves_check(fc, bi, si);
            *proved = is_proved;
            let walks_list = matches!(
                fact.as_ref(),
                CheckFact::Assert {
                    is_test: false,
                    walks_list: true,
                    ..
                }
            );
            entries.push(CheckReportEntry {
                fn_id: func.id,
                fn_name: fn_name.to_string(),
                line: *line,
                span: *span,
                kind: *kind,
                proved: is_proved,
                fact: (**fact).clone(),
                evidence: None,
                walks_list,
                statically_refuted: false,
                always_fails: false,
                pub_missing_req: None,
                when_type: None,
                report_hidden: false,
            });
        }
    }
    entries
}

fn prove_int_template_fn(
    ps: &mut ProveState<'_>,
    func: &mut denim_mir::MirFn,
    idx: usize,
    int_params: &[(TypeParamId, String)],
) {
    let mappings = int_kind_specializations(int_params);
    let mut merged: Option<Vec<CheckReportEntry>> = None;
    let mut spec_certs: Vec<(Vec<(TypeParamId, IntKind)>, LinearFnCert)> =
        Vec::with_capacity(mappings.len());

    for mapping in mappings {
        let mut spec_fn = specialize_fn_for_int_kinds(func, &mapping);
        let (in_states, _) =
            analyze::analyze_fn_with_barriers(ps.mir, &spec_fn, &ps.summaries, &ps.fn_blocks_req);
        let spec_entries = analyze::discharge_fn_with_barriers(
            ps.mir,
            ps.fn_names[idx].clone(),
            &mut spec_fn,
            &in_states,
            &ps.summaries,
            &ps.fn_blocks_req,
        );
        let label = format_int_mapping(int_params, &mapping);
        match &mut merged {
            None => {
                let mut init = spec_entries;
                for e in &mut init {
                    if !e.proved {
                        e.when_type = Some(label.clone());
                    }
                }
                merged = Some(init);
            }
            Some(acc) => {
                for (a, s) in acc.iter_mut().zip(spec_entries) {
                    if a.proved && !s.proved {
                        a.proved = false;
                        a.evidence = s.evidence;
                        a.fact = s.fact;
                        a.when_type = Some(label.clone());
                    }
                    a.statically_refuted |= s.statically_refuted;
                    a.always_fails &= s.always_fails;
                }
            }
        }
        if ps.build_certs {
            let empty_group = BTreeMap::new();
            let cert_refs = borrow_linear_sums(&ps.linear_sums);
            let lookup = SummaryLookup {
                group: &empty_group,
                certified: &cert_refs,
            };
            let (fc, _) =
                cert::build_linear_fn_cert(ps.mir, &spec_fn, &in_states, &[], None, &lookup);
            spec_certs.push((mapping, fc));
        }
    }

    let entries = merged.unwrap_or_default();
    let mut entry_idx = 0usize;
    for bb in &mut func.blocks {
        for stmt in &mut bb.stmts {
            if let MirStmt::Check { fact, proved, .. } = stmt {
                if is_entry_assume(fact) {
                    *proved = true;
                    continue;
                }
                if let Some(e) = entries.get(entry_idx) {
                    *proved = e.proved;
                }
                entry_idx += 1;
            }
        }
    }
    ps.entries_by_fn[idx] = entries;
    if ps.build_certs {
        ps.int_specializations.insert(idx, spec_certs);
    }
}

fn format_int_mapping(
    int_params: &[(TypeParamId, String)],
    mapping: &[(TypeParamId, IntKind)],
) -> String {
    let parts: Vec<String> = int_params
        .iter()
        .filter_map(|(id, name)| {
            mapping
                .iter()
                .find_map(|&(mid, k)| (mid == *id).then(|| format!("{name} is {}", k.name())))
        })
        .collect();
    format!("when {}", parts.join(", "))
}

fn has_non_template_checks(func: &denim_mir::MirFn, functions: &[denim_mir::MirFn]) -> bool {
    let tpl_keys: HashSet<TemplateCheckKey> = func
        .instantiated_from
        .as_ref()
        .and_then(|inst| functions.get(inst.template_fn.0))
        .map(|tpl| {
            collect_template_check_keys(tpl)
                .into_iter()
                .map(|(_, _, k)| k)
                .collect()
        })
        .unwrap_or_default();
    let copy_keys: BTreeMap<(usize, usize), TemplateCheckKey> = collect_template_check_keys(func)
        .into_iter()
        .map(|(bi, si, k)| ((bi, si), k))
        .collect();
    for (bi, bb) in func.blocks.iter().enumerate() {
        for (si, stmt) in bb.stmts.iter().enumerate() {
            if let MirStmt::Check { fact, .. } = stmt
                && !is_entry_assume(fact)
                && !copy_keys
                    .get(&(bi, si))
                    .is_some_and(|k| tpl_keys.contains(k))
            {
                return true;
            }
        }
    }
    false
}

fn populate_copy_check_entries(
    functions: &mut [denim_mir::MirFn],
    fn_names: &[String],
    entries_by_fn: &mut [Vec<CheckReportEntry>],
) {
    let mut template_keys: BTreeMap<usize, HashSet<TemplateCheckKey>> = BTreeMap::new();
    for tpl in functions.iter().filter(|f| f.is_generic_template) {
        let keys: HashSet<TemplateCheckKey> = collect_template_check_keys(tpl)
            .into_iter()
            .map(|(_, _, k)| k)
            .collect();
        template_keys.insert(tpl.id.0, keys);
    }

    for (idx, func) in functions.iter_mut().enumerate() {
        let Some(inst) = func.instantiated_from.clone() else {
            continue;
        };
        let tpl_keys = template_keys.get(&inst.template_fn.0);
        let copy_keys: BTreeMap<(usize, usize), TemplateCheckKey> =
            collect_template_check_keys(func)
                .into_iter()
                .map(|(bi, si, k)| ((bi, si), k))
                .collect();
        let mut existing = std::mem::take(&mut entries_by_fn[idx]).into_iter();
        let mut entries = Vec::new();
        for (bi, bb) in func.blocks.iter_mut().enumerate() {
            for (si, stmt) in bb.stmts.iter_mut().enumerate() {
                let MirStmt::Check {
                    kind,
                    span,
                    line,
                    fact,
                    proved,
                    ..
                } = stmt
                else {
                    continue;
                };
                if is_entry_assume(fact) {
                    *proved = true;
                    continue;
                }
                let from_template = copy_keys
                    .get(&(bi, si))
                    .is_some_and(|k| tpl_keys.is_some_and(|set| set.contains(k)));
                if let Some(mut entry) = existing.next() {
                    if from_template {
                        *proved = false;
                        entry.proved = false;
                        entry.report_hidden = true;
                    } else {
                        entry.span = inst.call_span;
                        entry.line = inst.call_line;
                        entry.report_hidden = false;
                    }
                    entries.push(entry);
                    continue;
                }
                *proved = false;
                let walks_list = matches!(
                    fact.as_ref(),
                    CheckFact::Assert {
                        is_test: false,
                        walks_list: true,
                        ..
                    }
                );
                let (rep_span, rep_line) = if from_template {
                    (*span, *line)
                } else {
                    (inst.call_span, inst.call_line)
                };
                entries.push(CheckReportEntry {
                    fn_id: func.id,
                    fn_name: fn_names[idx].clone(),
                    line: rep_line,
                    span: rep_span,
                    kind: *kind,
                    proved: false,
                    fact: (**fact).clone(),
                    evidence: None,
                    walks_list,
                    statically_refuted: false,
                    always_fails: false,
                    pub_missing_req: None,
                    when_type: None,
                    report_hidden: from_template,
                });
            }
        }
        entries_by_fn[idx] = entries;
    }
}

fn sync_fn_and_entries_to_cert(
    func: &mut denim_mir::MirFn,
    entries: &mut [CheckReportEntry],
    fc: &LinearFnCert,
) {
    let mut entry_idx = 0;
    for (bi, bb) in func.blocks.iter_mut().enumerate() {
        for (si, stmt) in bb.stmts.iter_mut().enumerate() {
            let MirStmt::Check { fact, proved, .. } = stmt else {
                continue;
            };
            if is_entry_assume(fact) {
                *proved = true;
                continue;
            }
            let is_proved = cert_proves_check(fc, bi, si);
            *proved = is_proved;
            if let Some(entry) = entries.get_mut(entry_idx) {
                entry.proved = is_proved;
            }
            entry_idx += 1;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_cyclic_scc(
    mir: &MirModule,
    functions: &mut [denim_mir::MirFn],
    fn_names: &[String],
    members: &[usize],
    entry_fn: Option<FnId>,
    build_certs: bool,
    fn_blocks_req: &[bool],
    summaries: &mut BTreeMap<usize, FnSummary>,
    linear_sums: &mut BTreeMap<usize, LinearSummary>,
    entries_by_fn: &mut [Vec<CheckReportEntry>],
    fn_certs: &mut BTreeMap<usize, LinearFnCert>,
) {
    // Pass 1 (S_0 = Bottom): discover base-case summaries.
    for &idx in members {
        summaries.insert(functions[idx].id.0, FnSummary::Bottom);
    }
    let pass1: Vec<(Vec<domain::AbsState>, FnSummary)> = members
        .iter()
        .map(|&idx| {
            analyze::analyze_fn_with_barriers(mir, &functions[idx], summaries, fn_blocks_req)
        })
        .collect();
    let mut verified_pass: Option<Vec<(Vec<domain::AbsState>, FnSummary)>> = None;
    if pass1.iter().all(|(_, s)| matches!(s, FnSummary::Bottom)) {
        verified_pass = Some(pass1);
    } else {
        let mut cur: Vec<FnSummary> = pass1.into_iter().map(|(_, s)| s).collect();
        for (&idx, sum) in members.iter().zip(&cur) {
            summaries.insert(functions[idx].id.0, sum.clone());
        }
        for _ in 0..MAX_SUMMARY_WIDEN_ROUNDS {
            let next_pass: Vec<(Vec<domain::AbsState>, FnSummary)> = members
                .iter()
                .map(|&idx| {
                    analyze::analyze_fn_with_barriers(
                        mir,
                        &functions[idx],
                        summaries,
                        fn_blocks_req,
                    )
                })
                .collect();
            let stabilized = members
                .iter()
                .zip(next_pass.iter().zip(&cur))
                .all(|(&idx, ((_, n), c))| n.is_subset_of(c, &functions[idx], mir));
            if stabilized {
                verified_pass = Some(next_pass);
                break;
            }
            cur = members
                .iter()
                .zip(cur.iter().zip(&next_pass))
                .map(|(&idx, (a, (_, b)))| a.widen(b, &functions[idx], mir))
                .collect();
            for (&idx, sum) in members.iter().zip(&cur) {
                summaries.insert(functions[idx].id.0, sum.clone());
            }
        }
        if verified_pass.is_none() {
            let final_pass: Vec<(Vec<domain::AbsState>, FnSummary)> = members
                .iter()
                .map(|&idx| {
                    analyze::analyze_fn_with_barriers(
                        mir,
                        &functions[idx],
                        summaries,
                        fn_blocks_req,
                    )
                })
                .collect();
            let stabilized = members
                .iter()
                .zip(final_pass.iter().zip(&cur))
                .all(|(&idx, ((_, n), c))| n.is_subset_of(c, &functions[idx], mir));
            if stabilized {
                verified_pass = Some(final_pass);
            }
        }
    }

    let member_states: Vec<Vec<domain::AbsState>> = if let Some(pass) = verified_pass {
        for (&idx, (in_states, _)) in members.iter().zip(&pass) {
            entries_by_fn[idx] = analyze::discharge_fn_with_barriers(
                mir,
                fn_names[idx].clone(),
                &mut functions[idx],
                in_states,
                summaries,
                fn_blocks_req,
            );
        }
        pass.into_iter().map(|(st, _)| st).collect()
    } else {
        // Did not stabilize soundly in 1 widening round: fall back to unconstrained `Top`.
        for &idx in members {
            summaries.insert(functions[idx].id.0, FnSummary::top(&functions[idx]));
        }
        let mut states = Vec::with_capacity(members.len());
        for &idx in members {
            let (in_states, _) =
                analyze::analyze_fn_with_barriers(mir, &functions[idx], summaries, fn_blocks_req);
            entries_by_fn[idx] = analyze::discharge_fn_with_barriers(
                mir,
                fn_names[idx].clone(),
                &mut functions[idx],
                &in_states,
                summaries,
                fn_blocks_req,
            );
            states.push(in_states);
        }
        states
    };

    if build_certs {
        build_cyclic_scc_certs(
            mir,
            functions,
            members,
            entry_fn,
            &member_states,
            summaries,
            linear_sums,
            fn_certs,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn borrow_linear_sums(sums: &BTreeMap<usize, LinearSummary>) -> BTreeMap<usize, &LinearSummary> {
    sums.iter().map(|(&id, s)| (id, s)).collect()
}

#[allow(clippy::too_many_arguments)]
fn build_cyclic_scc_certs(
    mir: &MirModule,
    functions: &[denim_mir::MirFn],
    members: &[usize],
    entry_fn: Option<FnId>,
    member_states: &[Vec<domain::AbsState>],
    summaries: &BTreeMap<usize, FnSummary>,
    linear_sums: &mut BTreeMap<usize, LinearSummary>,
    fn_certs: &mut BTreeMap<usize, LinearFnCert>,
) {
    let mut cand_sums: BTreeMap<usize, LinearSummary> = BTreeMap::new();
    for &idx in members {
        if entry_fn == Some(functions[idx].id) {
            continue;
        }
        if let Some(sum) = summaries.get(&functions[idx].id.0)
            && let Some(ls) = cert::conv_linear_summary(&functions[idx], sum)
        {
            cand_sums.insert(functions[idx].id.0, ls);
        }
    }

    loop {
        let group_refs: BTreeMap<usize, &LinearSummary> =
            cand_sums.iter().map(|(&id, s)| (id, s)).collect();
        let cert_refs = borrow_linear_sums(linear_sums);
        let lookup = SummaryLookup {
            group: &group_refs,
            certified: &cert_refs,
        };
        let mut built: Vec<(usize, LinearFnCert)> = Vec::with_capacity(members.len());
        let mut all_intact = true;
        for (&idx, states) in members.iter().zip(member_states) {
            let cand = cand_sums.get(&functions[idx].id.0).cloned();
            let (fc, intact) =
                cert::build_linear_fn_cert(mir, &functions[idx], states, &[], cand, &lookup);
            if !intact {
                all_intact = false;
            }
            built.push((idx, fc));
        }
        if all_intact {
            for (idx, fc) in built {
                if let Some(ls) = &fc.summary {
                    linear_sums.insert(functions[idx].id.0, ls.clone());
                }
                fn_certs.insert(idx, fc);
            }
            return;
        }
        // Shrink candidate summaries to only what survived return-edge verification and retry.
        let mut next_cands = BTreeMap::new();
        for (idx, fc) in built {
            if let Some(ls) = fc.summary {
                next_cands.insert(functions[idx].id.0, ls);
            }
        }
        cand_sums = next_cands;
    }
}

#[cfg(test)]
mod tests;
