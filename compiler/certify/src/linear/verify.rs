//! Module-level linear certificate verifier (`certify-linear.md`).
//!
//! Checks each function in bottom-up SCC order:
//! 1. Entry: `entry_bank` implies `blocks[0]`.
//! 2. Edges: stepping every statement and terminator meets each successor block's state.
//! 3. Deleted checks: each `MirStmt::Check { proved: true }` meets its linear goal.
//! 4. Summaries: write effects hold and each `Return` edge meets the summary's promises.
//!
//! Performance invariant: never copies or scans whole-program collections inside a
//! per-function or per-block loop. Group candidate summaries live in a small separate map
//! checked before the already-certified summary table; certified summaries are updated
//! only after the entire SCC verifies.

use std::collections::{BTreeMap, BTreeSet};

use proto_mir::{AssertOrigin, CheckFact, MirFn, MirModule, MirStmt, Terminator};
use proto_sema::FnId;

use super::facts::{FactBank, StateFact, StateNe};
use super::goals::{CheckCert, verify_check_cert};
use super::meaning::{
    build_entry_bank, collect_addr_taken_locals, step_stmt, step_terminator_edges,
};
use super::recipe::{FactProof, NeProof, Recipe, check_dead, check_guarded_fact, check_guarded_ne};
use super::summary::{
    LinearSummary, ReturnCert, SummaryLookup, verify_return_summary, verify_write_effects,
};
use super::vars::Var;

/// Block-entry invariant claimed by a function certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinearBlockCert {
    /// Block is unreachable from function entry (every incoming edge must prove `0 <= -1`).
    Dead,
    /// Block is reachable and its entry satisfies all listed guarded linear facts.
    Live(Vec<StateFact>),
}

/// Proof for one CFG edge (or function entry) meeting the target block's `LinearBlockCert`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EdgeCert {
    /// Used when target block is `Dead`: proves the edge itself is dead (`0 <= -1`).
    pub dead_proof: Option<Recipe>,
    /// Used when target block is `Live(facts)`: one `FactProof` per target `StateFact`.
    pub fact_proofs: Vec<FactProof>,
    /// Used when target block is `Live`: one `NeProof` per target `StateNe` in `block_ne`.
    pub ne_proofs: Vec<NeProof>,
}

impl EdgeCert {
    #[must_use]
    pub const fn live(fact_proofs: Vec<FactProof>) -> Self {
        Self {
            dead_proof: None,
            fact_proofs,
            ne_proofs: Vec::new(),
        }
    }

    #[must_use]
    pub const fn live_with_ne(fact_proofs: Vec<FactProof>, ne_proofs: Vec<NeProof>) -> Self {
        Self {
            dead_proof: None,
            fact_proofs,
            ne_proofs,
        }
    }

    #[must_use]
    pub const fn dead(recipe: Recipe) -> Self {
        Self {
            dead_proof: Some(recipe),
            fact_proofs: Vec::new(),
            ne_proofs: Vec::new(),
        }
    }
}

/// Linear certificate for one MIR function.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LinearFnCert {
    /// One entry state per basic block in `func.blocks`.
    pub blocks: Vec<LinearBlockCert>,
    /// Optional block-entry disequality (`StateNe`) facts keyed by basic-block index.
    pub block_ne: BTreeMap<usize, Vec<StateNe>>,
    /// Proof that function entry implies `blocks[0]`.
    pub entry_edge: EdgeCert,
    /// Proofs for every CFG edge `(src_bb, dst_bb)`.
    pub edges: BTreeMap<(usize, usize), EdgeCert>,
    /// Proofs for `Terminator::Unreachable` blocks (proving the block is dead at the terminator).
    pub unreachable_proofs: BTreeMap<usize, Recipe>,
    /// Proofs for each `MirStmt::Check { proved: true }` keyed by `(bb_idx, stmt_idx)`.
    pub checks: BTreeMap<(usize, usize), CheckCert>,
    /// Proofs for each `Terminator::Return` block against `summary`.
    pub returns: BTreeMap<usize, ReturnCert>,
    /// Optional function summary claimed by this function.
    pub summary: Option<LinearSummary>,
}

/// Linear certificate for an entire MIR module.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LinearModuleCert {
    /// Bottom-up SCC ordering of function indices in `mir.functions`.
    pub scc_order: Vec<Vec<usize>>,
    /// Per-function linear certificates keyed by index into `mir.functions`.
    pub functions: BTreeMap<usize, LinearFnCert>,
}

/// One rejection reported by [`certify_linear_module`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinearCertRejection {
    pub fn_id: FnId,
    pub fn_name: String,
    pub reason: String,
}

/// Aggregate result of [`certify_linear_module`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LinearCertReport {
    pub certified_checks: usize,
    pub rejected_checks: usize,
    pub rejections: Vec<LinearCertRejection>,
}

struct FnVerdict {
    ok_checks: BTreeSet<(usize, usize)>,
    failure: Option<String>,
    summary_ok: bool,
}

/// Independently verifies `cert` against `mir`, marking `certified = true` ONLY on verified checks.
pub fn certify_linear_module(mir: &mut MirModule, cert: &LinearModuleCert) -> LinearCertReport {
    let mut report = LinearCertReport::default();
    let mut certified_sums: BTreeMap<usize, LinearSummary> = BTreeMap::new();

    let fn_count = mir.functions.len();
    let mut seen = vec![false; fn_count];
    let mut groups: Vec<Vec<usize>> = Vec::with_capacity(cert.scc_order.len());
    for raw_group in &cert.scc_order {
        let mut members = Vec::with_capacity(raw_group.len());
        for &idx in raw_group {
            if idx < fn_count && !seen[idx] {
                seen[idx] = true;
                members.push(idx);
            }
        }
        if !members.is_empty() {
            groups.push(members);
        }
    }
    for (idx, &was_seen) in seen.iter().enumerate() {
        if !was_seen {
            groups.push(vec![idx]);
        }
    }

    let mut fns = std::mem::take(&mut mir.functions);
    for members in &groups {
        certify_group(
            mir,
            &mut fns,
            members,
            cert,
            &mut certified_sums,
            &mut report,
        );
    }
    mir.functions = fns;
    report
}

fn certify_group(
    mir: &MirModule,
    fns: &mut [MirFn],
    members: &[usize],
    cert: &LinearModuleCert,
    certified_sums: &mut BTreeMap<usize, LinearSummary>,
    report: &mut LinearCertReport,
) {
    // Keep this SCC group's candidate summaries in a small separate map.
    // Never clone `certified_sums` and never insert into `certified_sums` before the group passes.
    let mut group_sums: BTreeMap<usize, &LinearSummary> = BTreeMap::new();
    for &fn_idx in members {
        if let Some(sum) = cert
            .functions
            .get(&fn_idx)
            .and_then(|fc| fc.summary.as_ref())
        {
            group_sums.insert(fns[fn_idx].id.0, sum);
        }
    }

    let lookup = SummaryLookup {
        group: &group_sums,
        certified: certified_sums,
    };

    let mut verdicts: Vec<(usize, FnVerdict)> = Vec::with_capacity(members.len());
    let mut all_summaries_ok = !group_sums.is_empty();
    for &fn_idx in members {
        let verdict = verify_fn(mir, &fns[fn_idx], cert.functions.get(&fn_idx), &lookup);
        if !verdict.summary_ok {
            all_summaries_ok = false;
        }
        verdicts.push((fn_idx, verdict));
    }

    if !group_sums.is_empty() && !all_summaries_ok {
        // Re-verify the SCC without assuming any unverified summary from the cycle.
        let empty_group = BTreeMap::new();
        let fallback = SummaryLookup {
            group: &empty_group,
            certified: certified_sums,
        };
        verdicts.clear();
        for &fn_idx in members {
            let verdict = verify_fn(mir, &fns[fn_idx], cert.functions.get(&fn_idx), &fallback);
            verdicts.push((fn_idx, verdict));
        }
    } else if all_summaries_ok {
        for (&fn_id, &sum) in &group_sums {
            certified_sums.insert(fn_id, sum.clone());
        }
    }

    for (fn_idx, verdict) in verdicts {
        apply_verdict(mir, &mut fns[fn_idx], &verdict, report);
    }
}

fn verify_fn(
    mir: &MirModule,
    func: &MirFn,
    fn_cert: Option<&LinearFnCert>,
    sums: &SummaryLookup<'_>,
) -> FnVerdict {
    let fail = |msg: String| FnVerdict {
        ok_checks: BTreeSet::new(),
        failure: Some(msg),
        summary_ok: false,
    };
    if func.blocks.is_empty() {
        let has_summary = fn_cert.and_then(|fc| fc.summary.as_ref()).is_some();
        return FnVerdict {
            ok_checks: BTreeSet::new(),
            failure: has_summary
                .then(|| "empty-block function may not claim a summary".to_string()),
            summary_ok: !has_summary,
        };
    }
    let Some(fc) = fn_cert else {
        return fail("missing linear certificate".to_string());
    };
    if fc.blocks.len() != func.blocks.len() {
        return fail("block count mismatch".to_string());
    }

    // 1. Entry check: parameter type bounds + EntryParam snapshots must entail blocks[0].
    let mut entry_bank = build_entry_bank(func, mir);
    let entry_ne = fc.block_ne.get(&0).map_or(&[][..], Vec::as_slice);
    if entry_bank.version_overflow
        || !verify_edge(&mut entry_bank, &fc.blocks[0], entry_ne, &fc.entry_edge)
    {
        return fail("entry state rejected".to_string());
    }

    let mut summary_ok = match &fc.summary {
        Some(LinearSummary::Live { writes, .. }) => verify_write_effects(func, writes, sums),
        Some(LinearSummary::Dead) | None => true,
    };

    let addr_taken = collect_addr_taken_locals(func);
    let mut ok_checks = BTreeSet::new();

    // 2. Step each block, verify checks, edges, returns, and unreachable terminators.
    for (bi, bb) in func.blocks.iter().enumerate() {
        let mut bank = match &fc.blocks[bi] {
            LinearBlockCert::Dead => {
                // Dead block: every check inside is vacuously discharged; outgoing edges are dead.
                for (si, stmt) in bb.stmts.iter().enumerate() {
                    if is_certifiable_check(stmt) {
                        ok_checks.insert((bi, si));
                    }
                }
                continue;
            }
            LinearBlockCert::Live(state_facts) => {
                let state_ne = fc.block_ne.get(&bi).map_or(&[][..], Vec::as_slice);
                load_block_bank(state_facts, state_ne)
            }
        };

        for (si, stmt) in bb.stmts.iter().enumerate() {
            if let MirStmt::Check {
                proved: true, fact, ..
            } = stmt
                && !matches!(
                    fact.as_ref(),
                    CheckFact::Assert {
                        origin: AssertOrigin::EntryAssume,
                        ..
                    }
                )
                && let Some(cc) = fc.checks.get(&(bi, si))
                && verify_check_cert(&bank, fact, cc, mir)
            {
                ok_checks.insert((bi, si));
            }
            step_stmt(&mut bank, stmt, func, sums, &addr_taken, mir);
            if bank.version_overflow {
                return fail(format!("version counter overflow in bb{bi}"));
            }
        }

        if let Err(msg) =
            verify_block_terminator(bi, bank, &bb.terminator, func, fc, mir, &mut summary_ok)
        {
            return fail(msg);
        }
    }

    FnVerdict {
        ok_checks,
        failure: None,
        summary_ok,
    }
}

fn verify_block_terminator(
    bi: usize,
    mut bank: FactBank,
    term: &Terminator,
    func: &MirFn,
    fc: &LinearFnCert,
    mir: &MirModule,
    summary_ok: &mut bool,
) -> Result<(), String> {
    match term {
        Terminator::Return(ret_op) => {
            if let Some(sum) = &fc.summary {
                let ok = fc.returns.get(&bi).is_some_and(|rc| {
                    verify_return_summary(&mut bank, func, ret_op.as_ref(), sum, rc, mir)
                });
                if !ok {
                    *summary_ok = false;
                }
            }
        }
        Terminator::Unreachable => {
            let dead_ok = fc
                .unreachable_proofs
                .get(&bi)
                .is_some_and(|recipe| check_dead(&bank, recipe));
            if !dead_ok {
                return Err(format!("unreachable terminator in bb{bi} not proved dead"));
            }
        }
        Terminator::Goto(_) | Terminator::Branch { .. } => {
            for (succ, mut edge_bank) in step_terminator_edges(bank, term, mir) {
                let Some(target_cert) = fc.blocks.get(succ) else {
                    return Err(format!("invalid successor bb{succ} from bb{bi}"));
                };
                let Some(edge_cert) = fc.edges.get(&(bi, succ)) else {
                    return Err(format!("missing edge certificate bb{bi} -> bb{succ}"));
                };
                let target_ne = fc.block_ne.get(&succ).map_or(&[][..], Vec::as_slice);
                if !verify_edge(&mut edge_bank, target_cert, target_ne, edge_cert) {
                    return Err(format!("edge bb{bi} -> bb{succ} rejected"));
                }
            }
        }
    }
    Ok(())
}

/// Builds a fresh block-entry `FactBank` from the block's claimed state facts and `!=` facts.
#[must_use]
pub fn load_block_bank(state_facts: &[StateFact], state_ne: &[StateNe]) -> FactBank {
    let mut bank = FactBank::new();
    for sf in state_facts {
        let fact = sf.resolve(|base| Var::new(base.clone(), 0));
        bank.add_fact(fact);
    }
    for sn in state_ne {
        let nf = sn.resolve(|base| Var::new(base.clone(), 0));
        bank.add_ne(nf);
    }
    bank
}

fn verify_edge(
    bank: &mut FactBank,
    target: &LinearBlockCert,
    target_ne: &[StateNe],
    cert: &EdgeCert,
) -> bool {
    match target {
        LinearBlockCert::Dead => cert
            .dead_proof
            .as_ref()
            .is_some_and(|r| check_dead(bank, r)),
        LinearBlockCert::Live(target_facts) => {
            if cert.fact_proofs.len() != target_facts.len()
                || cert.ne_proofs.len() != target_ne.len()
            {
                return false;
            }
            for (sf, proof) in target_facts.iter().zip(cert.fact_proofs.iter()) {
                let guards: Vec<_> = sf
                    .guards
                    .iter()
                    .map(|g| g.resolve(|base| bank.current_var(base)))
                    .collect();
                let body = sf.body.resolve(|base| bank.current_var(base));
                if !check_guarded_fact(bank, &guards, &body, sf.is_eq, proof) {
                    return false;
                }
            }
            for (sn, proof) in target_ne.iter().zip(cert.ne_proofs.iter()) {
                let guards: Vec<_> = sn
                    .guards
                    .iter()
                    .map(|g| g.resolve(|base| bank.current_var(base)))
                    .collect();
                let lhs = sn.lhs.resolve(|base| bank.current_var(base));
                let rhs = sn.rhs.resolve(|base| bank.current_var(base));
                if !check_guarded_ne(bank, &guards, &lhs, &rhs, proof) {
                    return false;
                }
            }
            true
        }
    }
}

/// True if `stmt` is a prover-discharged `MirStmt::Check` that requires certification.
#[must_use]
pub fn is_certifiable_check(stmt: &MirStmt) -> bool {
    matches!(
        stmt,
        MirStmt::Check {
            proved: true,
            fact,
            ..
        } if !matches!(
            fact.as_ref(),
            CheckFact::Assert {
                origin: AssertOrigin::EntryAssume,
                ..
            }
        )
    )
}

fn apply_verdict(
    mir: &MirModule,
    func: &mut MirFn,
    verdict: &FnVerdict,
    report: &mut LinearCertReport,
) {
    let mut rejected_here = 0usize;
    for (bi, bb) in func.blocks.iter_mut().enumerate() {
        for (si, stmt) in bb.stmts.iter_mut().enumerate() {
            if let MirStmt::Check {
                proved,
                certified,
                fact,
                ..
            } = stmt
            {
                let is_assume = matches!(
                    fact.as_ref(),
                    CheckFact::Assert {
                        origin: AssertOrigin::EntryAssume,
                        ..
                    }
                );
                if !is_assume && *proved && verdict.ok_checks.contains(&(bi, si)) {
                    *certified = true;
                    report.certified_checks += 1;
                } else {
                    *certified = false;
                    if !is_assume && *proved {
                        rejected_here += 1;
                        report.rejected_checks += 1;
                    }
                }
            }
        }
    }
    if rejected_here > 0 {
        report.rejections.push(LinearCertRejection {
            fn_id: func.id,
            fn_name: func.display_name(&mir.structs, &mir.enums),
            reason: verdict
                .failure
                .clone()
                .unwrap_or_else(|| format!("{rejected_here} check(s) not certified")),
        });
    }
}

/// Test hook (`M5c` item 18): corrupts the first block-state fact in `cert` so verification rejects it.
pub fn corrupt_first_linear_fact(cert: &mut LinearModuleCert) -> bool {
    for fc in cert.functions.values_mut() {
        for blk in &mut fc.blocks {
            if let LinearBlockCert::Live(facts) = blk
                && let Some(first) = facts.first_mut()
            {
                first.body.rhs = first.body.rhs.saturating_sub(999_999);
                return true;
            }
        }
    }
    false
}
