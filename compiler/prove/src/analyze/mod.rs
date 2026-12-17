//! Per-function CFG forward abstract interpretation with RPO worklist,
//! bounded widening, certified narrowing, and check discharging.

mod aggregate;
mod branch;
mod env;
mod int_assign;
mod invariants;
mod loops;
mod pub_req;
pub(crate) mod qualify;
mod transfer;

use std::collections::{BTreeMap, BTreeSet, HashSet};

use denim_mir::{
    AssertOrigin, BlockId, CheckFact, MirFn, MirLocalId, MirModule, MirStmt, Operand, Terminator,
};

use crate::CheckReportEntry;
use crate::check::{check_fact, check_fact_always_fails, collect_unproved_evidence};
use crate::domain::{AbsState, FnEnv};
use crate::summary::{
    FnSummary, InferredNeed, ParamNeed, build_entry_state, extract_fn_summary,
    find_mutated_value_params,
};

pub(crate) use env::compute_liveness;
pub(crate) use loops::collect_loop_exiting_blocks;
pub use transfer::{
    invalidate_all_derefs_and_addr_taken, invalidate_place_key, invalidate_write, transfer_stmt,
};

use branch::transfer_terminator;
use env::build_fn_env;

/// Number of visits to a loop header before back-edge widening engages.
/// 4 visits allow exact joins so loop relations and counters (`count <= i`) settle
/// before widening, while keeping analysis linear-ish and fast.
const WIDEN_THRESHOLD: u32 = 4;

/// Hard safety cap on visits per block to guarantee fast termination in every case.
const MAX_VISITS_PER_BLOCK: u32 = 16;

struct BlockLiveness {
    locals_in: Vec<HashSet<MirLocalId>>,
    bools_in: Vec<HashSet<MirLocalId>>,
}

/// Runs Layer 1 abstract interpretation on `func` and replays `bb` up to `stmt_idx`,
/// returning the prover's `CoreState` at that exact program point (used only by `--hover`).
pub fn core_state_at_point(
    module: &MirModule,
    func: &MirFn,
    bb: BlockId,
    stmt_idx: usize,
) -> Option<crate::domain::CoreState> {
    if func.blocks.is_empty() || bb.0 >= func.blocks.len() {
        return None;
    }
    let summaries = BTreeMap::new();
    let (in_states, _) = analyze_fn(module, func, &summaries);
    let mut state = in_states.get(bb.0)?.clone();
    if matches!(state, AbsState::Bottom) {
        return None;
    }
    let env = build_fn_env(module, func);
    let stmts = &func.blocks[bb.0].stmts;
    let limit = stmt_idx.min(stmts.len());
    for stmt in &stmts[..limit] {
        transfer_stmt(&mut state, stmt, &env, &summaries);
    }
    match state {
        AbsState::Live { core, .. } => Some(core),
        AbsState::Bottom => None,
    }
}

/// Fills missing `UnprovedEvidence` for unproved checks in `func` (e.g., when
/// certification rejects a check or an instantiated generic check was kept).
pub(crate) fn fill_missing_evidence_for_fn(
    module: &MirModule,
    func: &MirFn,
    sites: &[(usize, usize, usize)],
    entries: &mut [CheckReportEntry],
) {
    if func.blocks.is_empty() || sites.is_empty() {
        return;
    }
    let summaries = BTreeMap::new();
    let (in_states, _) = analyze_fn(module, func, &summaries);
    let env = build_fn_env(module, func);
    let mut by_block: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
    for &(bi, si, entry_idx) in sites {
        by_block.entry(bi).or_default().push((si, entry_idx));
    }
    for (bi, mut block_sites) in by_block {
        let Some(mut state) = in_states.get(bi).cloned() else {
            continue;
        };
        if state.is_bottom() {
            continue;
        }
        block_sites.sort_by_key(|&(si, _)| si);
        let mut cursor = 0usize;
        let stmts = &func.blocks[bi].stmts;
        for (si, stmt) in stmts.iter().enumerate() {
            while cursor < block_sites.len() && block_sites[cursor].0 == si {
                let entry_idx = block_sites[cursor].1;
                if let MirStmt::Check { fact, .. } = stmt {
                    entries[entry_idx].evidence = collect_unproved_evidence(&state, fact, &env);
                }
                cursor += 1;
            }
            if cursor >= block_sites.len() {
                break;
            }
            transfer_stmt(&mut state, stmt, &env, &summaries);
        }
    }
}

/// Runs Layer 1 abstract interpretation on `func` using already-computed callee `summaries`,
/// returning the post-fixpoint block entry states and the extracted `FnSummary` for `func`.
pub fn analyze_fn(
    module: &MirModule,
    func: &MirFn,
    summaries: &BTreeMap<usize, FnSummary>,
) -> (Vec<AbsState>, FnSummary) {
    // Unknown callees count as blocking when no module-wide table is supplied.
    analyze_fn_inner(module, func, summaries, &[], None, &[])
}

/// Runs Layer 1 abstract interpretation using a precomputed `fn_blocks_req` table.
pub(crate) fn analyze_fn_with_barriers(
    module: &MirModule,
    func: &MirFn,
    summaries: &BTreeMap<usize, FnSummary>,
    fn_blocks_req: &[bool],
) -> (Vec<AbsState>, FnSummary) {
    analyze_fn_inner(module, func, summaries, &[], None, fn_blocks_req)
}

/// Runs Layer 1 abstract interpretation on a private `func` with specific read-only integer
/// parameters pinned to constant values, returning both block entry states and the narrowed summary.
pub fn analyze_fn_with_const_args(
    module: &MirModule,
    func: &MirFn,
    summaries: &BTreeMap<usize, FnSummary>,
    const_args: &[(usize, i128)],
) -> (Vec<AbsState>, FnSummary) {
    analyze_fn_inner(module, func, summaries, const_args, None, &[])
}

/// Runs Layer 1 abstract interpretation on `func` with one mutable parameter leaf pinned to
/// `>= min` at entry, returning both block entry states and the narrowed summary.
pub(crate) fn analyze_fn_with_entry_lower_bound(
    module: &MirModule,
    func: &MirFn,
    summaries: &BTreeMap<usize, FnSummary>,
    param_idx: usize,
    fields: &[usize],
    leaf: crate::domain::SymLeaf,
    min: i128,
) -> (Vec<AbsState>, FnSummary) {
    analyze_fn_inner(
        module,
        func,
        summaries,
        &[],
        Some((param_idx, fields, leaf, min)),
        &[],
    )
}

fn analyze_fn_inner(
    module: &MirModule,
    func: &MirFn,
    summaries: &BTreeMap<usize, FnSummary>,
    const_args: &[(usize, i128)],
    entry_lb: Option<(usize, &[usize], crate::domain::SymLeaf, i128)>,
    fn_blocks_req: &[bool],
) -> (Vec<AbsState>, FnSummary) {
    if func.blocks.is_empty() {
        return (Vec::new(), FnSummary::top(func));
    }

    let env = build_fn_env(module, func);
    let (rpo_blocks, rpo_idx, loop_headers) = compute_rpo_and_headers(func);
    let (locals_in, bools_in) = compute_liveness(func);
    let live = BlockLiveness {
        locals_in,
        bools_in,
    };
    let mut entry_state = build_entry_state(func, &env);
    if !pin_const_entry_args(&mut entry_state, func, const_args, &env)
        || !pin_entry_lower_bound(&mut entry_state, func, entry_lb, &env)
    {
        return (vec![AbsState::Bottom; func.blocks.len()], FnSummary::Bottom);
    }

    let mut in_states = run_ascending_fixpoint(
        func,
        &entry_state,
        &rpo_blocks,
        &rpo_idx,
        &live,
        &env,
        summaries,
    );

    if !loop_headers.is_empty() {
        in_states = run_certified_narrowing(func, &entry_state, in_states, &live, &env, summaries);
        in_states = invariants::refine_with_loop_invariants(
            func,
            &entry_state,
            in_states,
            &rpo_blocks,
            &rpo_idx,
            &live,
            &env,
            summaries,
        );
        in_states = loops::refine_with_loop_inferences(
            func,
            &entry_state,
            in_states,
            &loop_headers,
            &rpo_blocks,
            &rpo_idx,
            &live,
            &env,
            summaries,
        );
    }

    let qualifier = qualify::CheckQualifier::build(func, fn_blocks_req);
    let needs = collect_unproved_param_needs(func, &in_states, &env, summaries, qualifier);
    let fn_summary = extract_fn_summary(func, &in_states, &env, summaries, needs);
    (in_states, fn_summary)
}

fn pin_const_entry_args(
    entry_state: &mut AbsState,
    func: &MirFn,
    const_args: &[(usize, i128)],
    env: &FnEnv<'_>,
) -> bool {
    if const_args.is_empty() {
        return true;
    }
    let AbsState::Live { core, .. } = entry_state else {
        return false;
    };
    for &(param_idx, val) in const_args {
        let Some(&pid) = func.params.get(param_idx) else {
            continue;
        };
        let iv = crate::domain::Interval::exact(val);
        let live_sym = crate::domain::Sym::from_place_leaf(
            crate::domain::PlaceKey {
                base: crate::domain::PlaceBaseKey::Local(pid.0),
                fields: Vec::new(),
            },
            crate::domain::SymLeaf::Value,
        );
        if !core.tighten_interval(&live_sym, iv, env) {
            return false;
        }
        let entry_sym = crate::domain::Sym::EntryParam {
            param_idx,
            fields: Vec::new(),
            leaf: crate::domain::SymLeaf::Value,
        };
        if !core.tighten_interval(&entry_sym, iv, env) {
            return false;
        }
    }
    true
}

fn pin_entry_lower_bound(
    entry_state: &mut AbsState,
    func: &MirFn,
    entry_lb: Option<(usize, &[usize], crate::domain::SymLeaf, i128)>,
    env: &FnEnv<'_>,
) -> bool {
    let Some((param_idx, fields, leaf, min)) = entry_lb else {
        return true;
    };
    let AbsState::Live { core, .. } = entry_state else {
        return false;
    };
    let Some(&pid) = func.params.get(param_idx) else {
        return true;
    };
    let base = if matches!(func.locals[pid.0].ty, denim_mir::MirType::Ptr(_)) {
        crate::domain::PlaceBaseKey::Deref(pid.0)
    } else {
        crate::domain::PlaceBaseKey::Local(pid.0)
    };
    let iv = crate::domain::Interval::at_least(min);
    let live_sym = crate::domain::Sym::from_place_leaf(
        crate::domain::PlaceKey {
            base,
            fields: fields.to_vec(),
        },
        leaf,
    );
    if !core.tighten_interval(&live_sym, iv, env) {
        return false;
    }
    let entry_sym = crate::domain::Sym::EntryParam {
        param_idx,
        fields: fields.to_vec(),
        leaf,
    };
    core.tighten_interval(&entry_sym, iv, env)
}

fn run_ascending_fixpoint(
    func: &MirFn,
    entry_state: &AbsState,
    rpo_blocks: &[BlockId],
    rpo_idx: &BTreeMap<BlockId, usize>,
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    let num_blocks = func.blocks.len();
    let mut in_states: Vec<AbsState> = vec![AbsState::Bottom; num_blocks];
    in_states[0] = entry_state.clone();

    let mut visits: Vec<u32> = vec![0; num_blocks];
    let mut worklist: BTreeSet<usize> = BTreeSet::new();
    if let Some(&entry_rpo) = rpo_idx.get(&BlockId(0)) {
        worklist.insert(entry_rpo);
    }

    while let Some(rpo_pos) = worklist.pop_first() {
        let bb_id = rpo_blocks[rpo_pos];
        let mut state = in_states[bb_id.0].clone();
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
            if edge_state.is_bottom() {
                continue;
            }
            edge_state.prune_dead_temps(&live.locals_in[succ.0], &live.bools_in[succ.0], env);
            let is_back_edge = rpo_idx.get(&succ).is_some_and(|&s_rpo| s_rpo <= rpo_pos);
            if merge_edge_state(
                &mut in_states[succ.0],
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
    in_states
}

fn merge_edge_state(
    slot: &mut AbsState,
    edge_state: AbsState,
    succ_visits: u32,
    is_back_edge: bool,
    env: &FnEnv<'_>,
) -> bool {
    if slot.is_bottom() {
        *slot = edge_state;
        return true;
    }
    let joined = slot.join(&edge_state, env);
    if joined.is_subset_of(slot, env) {
        return false;
    }
    if succ_visits >= MAX_VISITS_PER_BLOCK {
        let top = AbsState::top();
        if *slot == top {
            return false;
        }
        *slot = top;
        return true;
    }
    if is_back_edge && succ_visits >= WIDEN_THRESHOLD {
        let widened = slot.widen(&joined, env);
        if widened == *slot {
            return false;
        }
        *slot = widened;
        return true;
    }
    *slot = joined;
    true
}

/// Phase 2: Certified narrowing (2 synchronous passes), accepted ONLY if verified
/// as a sound post-fixpoint (`F(X') ⊑ X'`).
fn run_certified_narrowing(
    func: &MirFn,
    entry_state: &AbsState,
    in_states: Vec<AbsState>,
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    let mut candidate = in_states.clone();
    for _ in 0..2 {
        candidate = step_synchronous(func, entry_state, &candidate, live, env, summaries);
    }
    let verified = step_synchronous(func, entry_state, &candidate, live, env, summaries);
    let is_post_fixpoint =
        (0..func.blocks.len()).all(|i| verified[i].is_subset_of(&candidate[i], env));
    if is_post_fixpoint {
        candidate
    } else {
        in_states
    }
}

fn collect_unproved_param_needs(
    func: &MirFn,
    in_states: &[AbsState],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
    qualifier: qualify::CheckQualifier,
) -> Vec<InferredNeed> {
    let mut mutated_val_params = find_mutated_value_params(func, env);
    for &pid in &func.params {
        if !qualifier.unchanged_params().contains(&pid) {
            mutated_val_params.insert(pid);
        }
    }
    let mut first_staying_check: Vec<Option<usize>> = vec![None; func.blocks.len()];
    type ReqCandidate = (
        usize,
        usize,
        denim_mir::Span,
        u32,
        Option<String>,
        Option<denim_mir::Span>,
        Option<denim_sema::FnId>,
        bool,
        Vec<ParamNeed>,
    );
    let mut candidates: Vec<ReqCandidate> = Vec::new();
    for bb_idx in qualify::rpo_blocks(func) {
        if qualifier.is_test_assert_entry(bb_idx) {
            continue;
        }
        let bb = &func.blocks[bb_idx];
        let mut state = in_states[bb_idx].clone();
        for (stmt_idx, stmt) in bb.stmts.iter().enumerate() {
            if qualify::is_runtime_check(stmt)
                && let MirStmt::Check {
                    fact, span, line, ..
                } = stmt
                && !check_fact(&state, fact, env)
            {
                let promoted = qualifier.stmt_qualifies(bb_idx, stmt_idx).then(|| {
                    qualify::check_becomes_requirement(func, &state, fact, env, &mutated_val_params)
                });
                if let Some(Some(stmt_needs)) = promoted {
                    let (rule_msg, rule_span) = if func.is_rule_check_fn()
                        && let CheckFact::Assert {
                            message, origin, ..
                        } = fact.as_ref()
                    {
                        let msg = message.first().and_then(|p| match p {
                            denim_mir::MirPrintPart::Literal(s) => {
                                Some(s.trim_end_matches(" (").to_string())
                            }
                            _ => None,
                        });
                        let rspan = match origin {
                            AssertOrigin::StructInvariant { rule_span, .. }
                            | AssertOrigin::ElemRule { rule_span } => Some(*rule_span),
                            _ => None,
                        };
                        (msg, rspan)
                    } else {
                        (None, None)
                    };
                    let (cand_span, cand_line, origin_callee, origin_inferred) = if func
                        .is_synthetic_eq_fn()
                        && let CheckFact::Assert {
                            origin:
                                AssertOrigin::CallerReq {
                                    callee,
                                    req_span,
                                    inferred,
                                },
                            ..
                        } = fact.as_ref()
                        && (req_span.start != 0 || req_span.end != 0)
                    {
                        let end = req_span.start.min(env.module.source.len());
                        let req_line = env.module.source.as_bytes()[..end]
                            .iter()
                            .filter(|&&b| b == b'\n')
                            .count() as u32
                            + 1;
                        (*req_span, req_line, Some(*callee), *inferred)
                    } else {
                        (*span, *line, None, true)
                    };
                    candidates.push((
                        bb_idx,
                        stmt_idx,
                        cand_span,
                        cand_line,
                        rule_msg,
                        rule_span,
                        origin_callee,
                        origin_inferred,
                        stmt_needs,
                    ));
                } else {
                    first_staying_check[bb_idx].get_or_insert(stmt_idx);
                }
            }
            transfer_stmt(&mut state, stmt, env, summaries);
        }
    }

    let qualifier = qualifier.with_extra_barriers(func, &first_staying_check);
    let mut needs: Vec<InferredNeed> = Vec::new();
    for (
        bb_idx,
        stmt_idx,
        span,
        line,
        rule_msg,
        rule_span,
        origin_callee,
        origin_inferred,
        stmt_needs,
    ) in candidates
    {
        if !qualifier.stmt_qualifies(bb_idx, stmt_idx) {
            continue;
        }
        for need in stmt_needs {
            if !needs.iter().any(|existing| existing.need == need) {
                needs.push(InferredNeed {
                    need,
                    span,
                    line,
                    rule_msg: rule_msg.clone(),
                    rule_span,
                    origin_callee,
                    origin_inferred,
                });
            }
        }
    }
    needs
}

/// Whether the check walks a list, and whether it is a contract check refuted on every path.
fn walks_list_and_refutation(
    state: &AbsState,
    fact: &CheckFact,
    proved: bool,
    env: &FnEnv<'_>,
) -> (bool, bool) {
    match fact {
        CheckFact::Assert {
            cond,
            is_test: false,
            walks_list,
            origin,
            ..
        } => {
            let refutable_origin = matches!(
                origin,
                AssertOrigin::CalleePromise { .. }
                    | AssertOrigin::CallerReq { .. }
                    | AssertOrigin::StructInvariant { .. }
                    | AssertOrigin::EnumFieldRule { .. }
                    | AssertOrigin::ElemRule { .. }
            );
            let refuted = !proved
                && refutable_origin
                && pub_req::is_assert_statically_refuted(state, cond, env);
            (*walks_list, refuted)
        }
        _ => (false, false),
    }
}

/// A check that fails every time it is reached. A written `panic` or a literal `assert(false)` is
/// the programmer's own trap, so neither counts.
fn fact_always_fails(state: &AbsState, fact: &CheckFact, env: &FnEnv<'_>) -> bool {
    match fact {
        CheckFact::Assert {
            cond,
            is_test: false,
            origin: AssertOrigin::Body,
            ..
        } => {
            !matches!(cond, Operand::ConstBool(_))
                && pub_req::is_assert_statically_refuted(state, cond, env)
        }
        CheckFact::Assert { .. } | CheckFact::Panic { .. } => false,
        _ => check_fact_always_fails(state, fact, env),
    }
}

/// Discharges `MirStmt::Check` statements in `func` using verified post-fixpoint `in_states`,
/// callee `summaries`, and precomputed `fn_blocks_req`, marking proved checks in place.
pub(crate) fn discharge_fn_with_barriers(
    module: &MirModule,
    fn_name: String,
    func: &mut MirFn,
    in_states: &[AbsState],
    summaries: &BTreeMap<usize, FnSummary>,
    fn_blocks_req: &[bool],
) -> Vec<CheckReportEntry> {
    if func.blocks.is_empty() {
        return Vec::new();
    }

    let env = build_fn_env(module, func);
    let untouched_params = pub_req::compute_untouched_params(func, &env);
    let param_len_temps = pub_req::collect_param_len_temps(func);
    let qualifier = qualify::CheckQualifier::build(func, fn_blocks_req);

    // Phase 3: Discharge checks and collect report entries.
    let mut decisions: Vec<(usize, usize, bool, Option<CheckReportEntry>)> = Vec::new();
    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        let mut state = in_states[bb_idx].clone();
        for (stmt_idx, stmt) in bb.stmts.iter().enumerate() {
            if let MirStmt::Check {
                kind,
                span,
                line,
                fact,
                ..
            } = stmt
            {
                if matches!(
                    fact.as_ref(),
                    CheckFact::Assert {
                        origin: AssertOrigin::EntryAssume,
                        ..
                    }
                ) {
                    // Prover-only assumption (never runs at runtime, never counted in ProofCounts).
                    decisions.push((bb_idx, stmt_idx, true, None));
                    transfer_stmt(&mut state, stmt, &env, summaries);
                    continue;
                }
                let proved = check_fact(&state, fact, &env);
                let evidence = if proved {
                    None
                } else {
                    collect_unproved_evidence(&state, fact, &env)
                };
                let (walks_list, statically_refuted) =
                    walks_list_and_refutation(&state, fact, proved, &env);
                let always_fails =
                    !proved && !statically_refuted && fact_always_fails(&state, fact, &env);
                let pub_missing_req = if proved || statically_refuted || always_fails {
                    None
                } else {
                    pub_req::check_pub_missing_req(
                        func,
                        fact,
                        &untouched_params,
                        &param_len_temps,
                        qualifier.stmt_qualifies(bb_idx, stmt_idx),
                    )
                };
                decisions.push((
                    bb_idx,
                    stmt_idx,
                    proved,
                    Some(CheckReportEntry {
                        fn_id: func.id,
                        fn_name: fn_name.clone(),
                        line: *line,
                        span: *span,
                        kind: *kind,
                        proved,
                        fact: (**fact).clone(),
                        evidence,
                        walks_list,
                        statically_refuted,
                        always_fails,
                        pub_missing_req,
                        when_type: None,
                        report_hidden: false,
                    }),
                ));
            }
            transfer_stmt(&mut state, stmt, &env, summaries);
        }
    }

    drop(env);

    let mut entries = Vec::with_capacity(decisions.len());
    for (bb_idx, stmt_idx, is_proved, entry) in decisions {
        if let MirStmt::Check { proved, .. } = &mut func.blocks[bb_idx].stmts[stmt_idx] {
            *proved = is_proved;
        }
        if let Some(e) = entry {
            entries.push(e);
        }
    }
    entries
}

fn step_synchronous(
    func: &MirFn,
    entry_state: &AbsState,
    cur: &[AbsState],
    live: &BlockLiveness,
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) -> Vec<AbsState> {
    let mut next: Vec<AbsState> = vec![AbsState::Bottom; func.blocks.len()];
    next[0] = entry_state.clone();

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        let mut state = cur[bb_idx].clone();
        if state.is_bottom() {
            continue;
        }
        for stmt in &bb.stmts {
            transfer_stmt(&mut state, stmt, env, summaries);
            if state.is_bottom() {
                break;
            }
        }
        for (succ, mut edge_state) in transfer_terminator(state, &bb.terminator, env) {
            if edge_state.is_bottom() {
                continue;
            }
            edge_state.prune_dead_temps(&live.locals_in[succ.0], &live.bools_in[succ.0], env);
            next[succ.0] = next[succ.0].join(&edge_state, env);
        }
    }
    next
}

pub(super) fn compute_rpo_and_headers(
    func: &MirFn,
) -> (Vec<BlockId>, BTreeMap<BlockId, usize>, HashSet<BlockId>) {
    let mut visited = vec![false; func.blocks.len()];
    let mut postorder = Vec::with_capacity(func.blocks.len());

    // Iterative DFS to avoid stack overflow on very large CFGs.
    let mut stack: Vec<(BlockId, bool)> = vec![(BlockId(0), false)];
    while let Some((bb, expanded)) = stack.pop() {
        if expanded {
            postorder.push(bb);
            continue;
        }
        if visited[bb.0] {
            continue;
        }
        visited[bb.0] = true;
        stack.push((bb, true));
        match func.blocks[bb.0].terminator {
            Terminator::Goto(t) => {
                if !visited[t.0] {
                    stack.push((t, false));
                }
            }
            Terminator::Branch {
                then_bb, else_bb, ..
            } => {
                if !visited[else_bb.0] {
                    stack.push((else_bb, false));
                }
                if !visited[then_bb.0] {
                    stack.push((then_bb, false));
                }
            }
            Terminator::Return(_) | Terminator::Unreachable => {}
        }
    }

    postorder.reverse();
    let rpo_idx: BTreeMap<BlockId, usize> =
        postorder.iter().enumerate().map(|(i, &b)| (b, i)).collect();

    let mut loop_headers = HashSet::new();
    for &bb in &postorder {
        let u_pos = rpo_idx[&bb];
        let succs: Vec<BlockId> = match func.blocks[bb.0].terminator {
            Terminator::Goto(t) => vec![t],
            Terminator::Branch {
                then_bb, else_bb, ..
            } => vec![then_bb, else_bb],
            Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
        };
        for s in succs {
            if let Some(&s_pos) = rpo_idx.get(&s)
                && s_pos <= u_pos
            {
                loop_headers.insert(s);
            }
        }
    }

    (postorder, rpo_idx, loop_headers)
}
