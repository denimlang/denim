//! Converts Layer 1 prover states (`AbsState`, `FnSummary`) into linear certificates
//! (`LinearFnCert`, `LinearSummary`) using the untrusted exact recipe finder.

use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

use proto_certify::linear::{
    Affine, BaseVar, CheckCert, EdgeCert, Fact, FactBank, FactProof, Goal, Ineq, LinearBlockCert,
    LinearFnCert, LinearSummary, NeProof, PlacePath, ReturnCert, StateAtom, StateFact, StateIneq,
    StateNe, SummaryFact, SummaryIneq, SummaryLookup, SummaryVar, VarLeaf, WriteEffect, check_goal,
    goals::operand_affine,
    meaning::{build_entry_bank, collect_addr_taken_locals, step_stmt, step_terminator_edges},
    summary::{resolve_return_var, verify_write_effects},
    verify::{is_certifiable_check, load_block_bank},
};
use proto_mir::{CheckFact, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, Terminator};
use proto_sema::IntKind;

use crate::analyze::compute_liveness;
use crate::domain::{
    AbsState, CoreState, ExprDef, Interval, PlaceBaseKey, PlaceKey, Sym, SymLeaf, VariantState,
};
use crate::recipe::RecipeFinder;
use crate::summary::{FnSummary, ParamWriteEffect, SumSym, SummaryFacts, VariantSummary};

/// Maximum times a single candidate `StateFact` bound may be relaxed during Houdini pruning.
const MAX_FACT_RELAXATIONS: u8 = 4;
pub(crate) fn conv_linear_summary(func: &MirFn, sum: &FnSummary) -> Option<LinearSummary> {
    if func.blocks.is_empty() {
        return None;
    }
    match sum {
        FnSummary::Bottom => Some(LinearSummary::Dead),
        FnSummary::Reachable(r) => {
            let writes = r.mut_writes.iter().map(conv_write_effect).collect();
            let mut post = Vec::new();
            append_summary_facts(&r.post_facts, &[], &mut post);

            for (variant, vs) in &r.ret_variants {
                let tag = variant.tag_value();
                let guards = ret_tag_guards(tag);
                match vs {
                    VariantSummary::Unreachable => {
                        post.push(SummaryFact {
                            guards,
                            body: SummaryIneq::new([], -1),
                            is_eq: false,
                        });
                    }
                    VariantSummary::Reachable(sf) => {
                        append_summary_facts(sf, &guards, &mut post);
                    }
                }
            }

            if let Some(bs) = &r.ret_bool {
                let ret_val = SummaryVar::Ret {
                    fields: Vec::new(),
                    leaf: VarLeaf::Value,
                };
                match &bs.if_true {
                    None => post.push(SummaryFact {
                        guards: Vec::new(),
                        body: SummaryIneq::new([(ret_val.clone(), 1)], 0),
                        is_eq: false,
                    }),
                    Some(sf) => {
                        let g = vec![SummaryIneq::new([(ret_val.clone(), -1)], -1)];
                        append_summary_facts(sf, &g, &mut post);
                    }
                }
                match &bs.if_false {
                    None => post.push(SummaryFact {
                        guards: Vec::new(),
                        body: SummaryIneq::new([(ret_val, -1)], -1),
                        is_eq: false,
                    }),
                    Some(sf) => {
                        let g = vec![SummaryIneq::new([(ret_val, 1)], 0)];
                        append_summary_facts(sf, &g, &mut post);
                    }
                }
            }

            Some(LinearSummary::Live { writes, post })
        }
    }
}

/// Builds a verified-ready `LinearFnCert` for `func`, pruning any candidate state or summary
/// fact that the recipe finder cannot prove so one unprovable fact never drops a whole function.
///
/// Returns `(fn_cert, summary_kept_intact)`.
pub(crate) fn build_linear_fn_cert(
    mir: &MirModule,
    func: &MirFn,
    in_states: &[AbsState],
    candidate_summary: Option<LinearSummary>,
    sums: &SummaryLookup<'_>,
) -> (LinearFnCert, bool) {
    if func.blocks.is_empty() {
        return (LinearFnCert::default(), true);
    }

    let (live_in, _) = compute_liveness(func);
    let addr_taken = collect_addr_taken_locals(func);
    let entry_param_refs = collect_summary_entry_params(candidate_summary.as_ref());

    let mut blocks = Vec::with_capacity(in_states.len());
    let mut block_ne_vec: Vec<Vec<StateNe>> = Vec::with_capacity(in_states.len());
    for (bi, st) in in_states.iter().enumerate() {
        let (bc, bne) = build_block_cert(st, func, mir, &live_in[bi], &entry_param_refs);
        blocks.push(bc);
        block_ne_vec.push(bne);
    }

    // 1. Entry edge: prune any block-0 fact not implied by parameter bounds + EntryParam snapshots.
    let mut entry_bank = build_entry_bank(func, mir);
    let mut relax_counts: Vec<Vec<u8>> = blocks
        .iter()
        .map(|b| match b {
            LinearBlockCert::Dead => Vec::new(),
            LinearBlockCert::Live(fs) => vec![0; fs.len()],
        })
        .collect();
    let mut entry_edge = prove_or_prune_edge(
        &mut entry_bank,
        &mut blocks[0],
        &mut block_ne_vec[0],
        &mut relax_counts[0],
    );

    // 2. Houdini worklist over CFG edges until every edge verifies cleanly.
    let mut edges: BTreeMap<(usize, usize), EdgeCert> = BTreeMap::new();
    let mut unreachable_proofs: BTreeMap<usize, proto_certify::linear::Recipe> = BTreeMap::new();
    stabilize_cfg_edges(
        func,
        mir,
        sums,
        &addr_taken,
        &mut blocks,
        &mut block_ne_vec,
        &mut relax_counts,
        &mut entry_edge,
        &mut edges,
        &mut unreachable_proofs,
    );

    // 3. Final pass over live blocks: prove every `proved` check and collect return banks.
    let mut checks = BTreeMap::new();
    let mut return_banks: Vec<(usize, Option<Operand>, FactBank)> = Vec::new();
    for (bi, bb) in func.blocks.iter().enumerate() {
        let LinearBlockCert::Live(state_facts) = &blocks[bi] else {
            continue;
        };
        let mut bank = load_block_bank(state_facts, &block_ne_vec[bi]);
        for (si, stmt) in bb.stmts.iter().enumerate() {
            if is_certifiable_check(stmt)
                && let MirStmt::Check { fact, .. } = stmt
                && let Some(cc) = prove_check_cert(&bank, fact, mir)
            {
                checks.insert((bi, si), cc);
            }
            step_stmt(&mut bank, stmt, func, sums, &addr_taken, mir);
        }
        if let Terminator::Return(ret_op) = &bb.terminator {
            return_banks.push((bi, ret_op.clone(), bank));
        }
    }

    // 4. Prove (or prune) the function's summary across every live Return block.
    let (summary, returns, intact) =
        prove_or_prune_summary(func, mir, candidate_summary, sums, &mut return_banks);

    let block_ne = block_ne_vec
        .into_iter()
        .enumerate()
        .filter(|(_, nes)| !nes.is_empty())
        .collect();

    (
        LinearFnCert {
            blocks,
            block_ne,
            entry_edge,
            edges,
            unreachable_proofs,
            checks,
            returns,
            summary,
        },
        intact,
    )
}

/// Worklist loop: steps each dirty source block and proves its outgoing edges. Whenever a
/// target `Live` block drops unprovable facts, existing predecessor edge proofs are filtered
/// in place in O(facts) instead of re-stepping predecessors; only the weakened target block
/// itself is re-queued. If a `Dead` target downgrades to `Live`, predecessors are re-queued.
#[allow(clippy::too_many_arguments)]
fn stabilize_cfg_edges(
    func: &MirFn,
    mir: &MirModule,
    sums: &SummaryLookup<'_>,
    addr_taken: &BTreeSet<usize>,
    blocks: &mut [LinearBlockCert],
    block_ne: &mut [Vec<StateNe>],
    relax_counts: &mut [Vec<u8>],
    entry_edge: &mut EdgeCert,
    edges: &mut BTreeMap<(usize, usize), EdgeCert>,
    unreachable_proofs: &mut BTreeMap<usize, proto_certify::linear::Recipe>,
) {
    let n = func.blocks.len();
    let preds = build_cfg_preds(func);
    let mut in_queue = vec![true; n];
    let mut queue: VecDeque<usize> = (0..n).collect();

    while let Some(bi) = queue.pop_front() {
        in_queue[bi] = false;
        let LinearBlockCert::Live(state_facts) = &blocks[bi] else {
            continue;
        };
        let mut bank = load_block_bank(state_facts, &block_ne[bi]);
        for stmt in &func.blocks[bi].stmts {
            step_stmt(&mut bank, stmt, func, sums, addr_taken, mir);
        }
        match &func.blocks[bi].terminator {
            Terminator::Return(_) => {}
            Terminator::Unreachable => {
                let mut finder = RecipeFinder::new(&bank);
                if let Some(recipe) = finder.prove_dead() {
                    unreachable_proofs.insert(bi, recipe);
                } else {
                    unreachable_proofs.remove(&bi);
                }
            }
            term @ (Terminator::Goto(_) | Terminator::Branch { .. }) => {
                for (succ, mut edge_bank) in step_terminator_edges(bank, term, mir) {
                    step_cfg_edge_target(
                        bi,
                        succ,
                        &mut edge_bank,
                        blocks,
                        block_ne,
                        relax_counts,
                        entry_edge,
                        edges,
                        &preds,
                        &mut queue,
                        &mut in_queue,
                    );
                }
            }
        }
    }
}

fn build_cfg_preds(func: &MirFn) -> Vec<Vec<usize>> {
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); func.blocks.len()];
    for (bi, bb) in func.blocks.iter().enumerate() {
        match &bb.terminator {
            Terminator::Goto(t) => preds[t.0].push(bi),
            Terminator::Branch {
                then_bb, else_bb, ..
            } => {
                preds[then_bb.0].push(bi);
                if else_bb.0 != then_bb.0 {
                    preds[else_bb.0].push(bi);
                }
            }
            Terminator::Return(_) | Terminator::Unreachable => {}
        }
    }
    preds
}

#[allow(clippy::too_many_arguments)]
fn step_cfg_edge_target(
    bi: usize,
    succ: usize,
    edge_bank: &mut FactBank,
    blocks: &mut [LinearBlockCert],
    block_ne: &mut [Vec<StateNe>],
    relax_counts: &mut [Vec<u8>],
    entry_edge: &mut EdgeCert,
    edges: &mut BTreeMap<(usize, usize), EdgeCert>,
    preds: &[Vec<usize>],
    queue: &mut VecDeque<usize>,
    in_queue: &mut [bool],
) {
    match &mut blocks[succ] {
        LinearBlockCert::Dead => {
            let mut finder = RecipeFinder::new(edge_bank);
            if let Some(recipe) = finder.prove_dead() {
                edges.insert((bi, succ), EdgeCert::dead(recipe));
                return;
            }
            drop(finder);
            let mut seeded = match &blocks[bi] {
                LinearBlockCert::Live(src_facts) => src_facts.clone(),
                LinearBlockCert::Dead => Vec::new(),
            };
            let mut seeded_ne = block_ne[bi].clone();
            let mut seed_relaxed = vec![0u8; seeded.len()];
            let (edge_cert, _, _, _) = prove_or_prune_live_facts(
                edge_bank,
                &mut seeded,
                &mut seeded_ne,
                &mut seed_relaxed,
            );
            blocks[succ] = LinearBlockCert::Live(seeded);
            block_ne[succ] = seeded_ne;
            relax_counts[succ] = seed_relaxed;
            edges.insert((bi, succ), edge_cert);
            if succ == 0 {
                *entry_edge = EdgeCert::live(Vec::new());
            }
            enqueue(queue, in_queue, succ);
            for &p in &preds[succ] {
                enqueue(queue, in_queue, p);
            }
        }
        LinearBlockCert::Live(target_facts) => {
            let (edge_cert, fact_mask, ne_mask, relaxed_any) = prove_or_prune_live_facts(
                edge_bank,
                target_facts,
                &mut block_ne[succ],
                &mut relax_counts[succ],
            );
            edges.insert((bi, succ), edge_cert);
            let mut changed = relaxed_any;
            if let Some(mask) = fact_mask {
                filter_incoming_edge_proofs(succ, bi, &mask, entry_edge, edges);
                changed = true;
            }
            if let Some(mask) = ne_mask {
                filter_incoming_ne_proofs(succ, bi, &mask, entry_edge, edges);
                changed = true;
            }
            if changed {
                enqueue(queue, in_queue, succ);
            }
        }
    }
}

fn filter_incoming_ne_proofs(
    succ: usize,
    updated_src: usize,
    keep_mask: &[bool],
    entry_edge: &mut EdgeCert,
    edges: &mut BTreeMap<(usize, usize), EdgeCert>,
) {
    if succ == 0 && entry_edge.dead_proof.is_none() && entry_edge.ne_proofs.len() == keep_mask.len()
    {
        retain_by_mask(&mut entry_edge.ne_proofs, keep_mask);
    }
    for (&(src, dst), ec) in edges.iter_mut() {
        if dst == succ
            && src != updated_src
            && ec.dead_proof.is_none()
            && ec.ne_proofs.len() == keep_mask.len()
        {
            retain_by_mask(&mut ec.ne_proofs, keep_mask);
        }
    }
}

fn filter_incoming_edge_proofs(
    succ: usize,
    updated_src: usize,
    keep_mask: &[bool],
    entry_edge: &mut EdgeCert,
    edges: &mut BTreeMap<(usize, usize), EdgeCert>,
) {
    if succ == 0
        && entry_edge.dead_proof.is_none()
        && entry_edge.fact_proofs.len() == keep_mask.len()
    {
        retain_by_mask(&mut entry_edge.fact_proofs, keep_mask);
    }
    for (&(src, dst), ec) in edges.iter_mut() {
        if dst == succ
            && src != updated_src
            && ec.dead_proof.is_none()
            && ec.fact_proofs.len() == keep_mask.len()
        {
            retain_by_mask(&mut ec.fact_proofs, keep_mask);
        }
    }
}

fn retain_by_mask<T>(items: &mut Vec<T>, mask: &[bool]) {
    let mut idx = 0;
    items.retain(|_| {
        let keep = mask[idx];
        idx += 1;
        keep
    });
}

fn enqueue(queue: &mut VecDeque<usize>, in_queue: &mut [bool], bb: usize) {
    if !in_queue[bb] {
        in_queue[bb] = true;
        queue.push_back(bb);
    }
}

fn prove_or_prune_edge(
    bank: &mut FactBank,
    target: &mut LinearBlockCert,
    target_ne: &mut Vec<StateNe>,
    relax_counts: &mut Vec<u8>,
) -> EdgeCert {
    match target {
        LinearBlockCert::Dead => {
            let mut finder = RecipeFinder::new(bank);
            if let Some(recipe) = finder.prove_dead() {
                EdgeCert::dead(recipe)
            } else {
                *target = LinearBlockCert::Live(Vec::new());
                target_ne.clear();
                relax_counts.clear();
                EdgeCert::live(Vec::new())
            }
        }
        LinearBlockCert::Live(facts) => {
            prove_or_prune_live_facts(bank, facts, target_ne, relax_counts).0
        }
    }
}

/// Proves every `StateFact` in `target_facts` and `StateNe` in `target_ne` against `bank`.
fn prove_or_prune_live_facts(
    bank: &mut FactBank,
    target_facts: &mut Vec<StateFact>,
    target_ne: &mut Vec<StateNe>,
    relax_counts: &mut Vec<u8>,
) -> (EdgeCert, Option<Vec<bool>>, Option<Vec<bool>>, bool) {
    let mut kept = Vec::with_capacity(target_facts.len());
    let mut kept_counts = Vec::with_capacity(target_facts.len());
    let mut proofs = Vec::with_capacity(target_facts.len());
    let mut keep_mask = Vec::with_capacity(target_facts.len());
    let mut dropped_any = false;
    let mut relaxed_any = false;

    let mut unguarded_finder = RecipeFinder::new(bank);
    let mut guarded_indices = Vec::new();
    let mut results: Vec<Option<FactProof>> = vec![None; target_facts.len()];

    for (idx, sf) in target_facts.iter_mut().enumerate() {
        if sf.guards.is_empty() {
            let body = sf.body.resolve(|base| bank.current_var(base));
            if let Some(proof) = unguarded_finder.prove_fact(&body, sf.is_eq) {
                results[idx] = Some(proof);
            } else if !sf.is_eq
                && relax_counts[idx] < MAX_FACT_RELAXATIONS
                && let Some((new_rhs, recipe)) = unguarded_finder.relax_diff_ineq(&body)
            {
                sf.body.rhs = new_rhs;
                relax_counts[idx] += 1;
                relaxed_any = true;
                results[idx] = Some(FactProof::single(recipe));
            }
        } else {
            guarded_indices.push(idx);
        }
    }
    drop(unguarded_finder);

    prove_guarded_live_facts(bank, target_facts, &guarded_indices, &mut results);

    for ((sf, count), res) in target_facts
        .drain(..)
        .zip(relax_counts.drain(..))
        .zip(results)
    {
        if let Some(proof) = res {
            kept.push(sf);
            kept_counts.push(count);
            proofs.push(proof);
            keep_mask.push(true);
        } else {
            dropped_any = true;
            keep_mask.push(false);
        }
    }
    *target_facts = kept;
    *relax_counts = kept_counts;

    let (ne_proofs, ne_mask) = prove_or_prune_live_ne(bank, target_ne);
    (
        EdgeCert::live_with_ne(proofs, ne_proofs),
        dropped_any.then_some(keep_mask),
        ne_mask,
        relaxed_any,
    )
}

fn prove_guarded_live_facts(
    bank: &mut FactBank,
    target_facts: &[StateFact],
    guarded_indices: &[usize],
    results: &mut [Option<FactProof>],
) {
    let mut pos = 0;
    while pos < guarded_indices.len() {
        let first_idx = guarded_indices[pos];
        let first_guards = &target_facts[first_idx].guards;
        let mut end = pos + 1;
        while end < guarded_indices.len()
            && target_facts[guarded_indices[end]].guards == *first_guards
        {
            end += 1;
        }
        let resolved_guards: Vec<Ineq> = first_guards
            .iter()
            .map(|g| g.resolve(|base| bank.current_var(base)))
            .collect();
        let saved_len = bank.facts.len();
        for g in resolved_guards {
            bank.facts.push(Fact {
                guards: Vec::new(),
                body: g,
                is_eq: false,
            });
        }
        let mut finder = RecipeFinder::new(bank);
        for &idx in &guarded_indices[pos..end] {
            let sf = &target_facts[idx];
            let body = sf.body.resolve(|base| bank.current_var(base));
            results[idx] = finder.prove_fact(&body, sf.is_eq);
        }
        drop(finder);
        bank.facts.truncate(saved_len);
        pos = end;
    }
}

fn prove_or_prune_live_ne(
    bank: &mut FactBank,
    target_ne: &mut Vec<StateNe>,
) -> (Vec<NeProof>, Option<Vec<bool>>) {
    if target_ne.is_empty() {
        return (Vec::new(), None);
    }
    let mut results: Vec<Option<NeProof>> = vec![None; target_ne.len()];
    let mut guarded_indices = Vec::new();
    let mut finder = RecipeFinder::new(bank);
    for (idx, sn) in target_ne.iter().enumerate() {
        if sn.guards.is_empty() {
            let lhs = sn.lhs.resolve(|base| bank.current_var(base));
            let rhs = sn.rhs.resolve(|base| bank.current_var(base));
            results[idx] = finder.prove_ne(&lhs, &rhs);
        } else {
            guarded_indices.push(idx);
        }
    }
    drop(finder);

    let mut pos = 0;
    while pos < guarded_indices.len() {
        let first_idx = guarded_indices[pos];
        let first_guards = &target_ne[first_idx].guards;
        let mut end = pos + 1;
        while end < guarded_indices.len() && target_ne[guarded_indices[end]].guards == *first_guards
        {
            end += 1;
        }
        let resolved_guards: Vec<Ineq> = first_guards
            .iter()
            .map(|g| g.resolve(|base| bank.current_var(base)))
            .collect();
        let saved_len = bank.facts.len();
        for g in resolved_guards {
            bank.facts.push(Fact {
                guards: Vec::new(),
                body: g,
                is_eq: false,
            });
        }
        let mut gfinder = RecipeFinder::new(bank);
        for &idx in &guarded_indices[pos..end] {
            let sn = &target_ne[idx];
            let lhs = sn.lhs.resolve(|base| bank.current_var(base));
            let rhs = sn.rhs.resolve(|base| bank.current_var(base));
            results[idx] = gfinder.prove_ne(&lhs, &rhs);
        }
        drop(gfinder);
        bank.facts.truncate(saved_len);
        pos = end;
    }

    let mut kept = Vec::with_capacity(target_ne.len());
    let mut proofs = Vec::with_capacity(target_ne.len());
    let mut mask = Vec::with_capacity(target_ne.len());
    let mut dropped = false;
    for (sn, res) in target_ne.drain(..).zip(results) {
        if let Some(p) = res {
            kept.push(sn);
            proofs.push(p);
            mask.push(true);
        } else {
            dropped = true;
            mask.push(false);
        }
    }
    *target_ne = kept;
    (proofs, dropped.then_some(mask))
}

fn prove_check_cert(bank: &FactBank, fact: &CheckFact, mir: &MirModule) -> Option<CheckCert> {
    let mut finder = RecipeFinder::new(bank);
    let Some(goal) = check_goal(bank, fact, mir) else {
        return finder.prove_dead().map(|r| CheckCert::all(vec![r]));
    };
    match goal {
        Goal::All(ineqs) => {
            let mut recipes = Vec::with_capacity(ineqs.len());
            for ineq in &ineqs {
                if let Some(r) = finder.prove_ineq(ineq) {
                    recipes.push(r);
                } else {
                    return finder.prove_dead().map(|r| CheckCert::all(vec![r]));
                }
            }
            Some(CheckCert::all(recipes))
        }
        Goal::Any(branches) => {
            for (idx, branch) in branches.iter().enumerate() {
                if let Some(r) = finder.prove_ineq(branch) {
                    return Some(CheckCert::choice(idx, r));
                }
            }
            match fact {
                CheckFact::NonZero { divisor, .. } => {
                    if let Some(b) = operand_affine(bank, divisor, mir)
                        && let Some(np) = finder.prove_ne(&b, &Affine::constant(0))
                    {
                        return Some(CheckCert::ne(np));
                    }
                }
                CheckFact::NotEqual { lhs, rhs } => {
                    if let (Some(a), Some(b)) = (
                        operand_affine(bank, lhs, mir),
                        operand_affine(bank, rhs, mir),
                    ) && let Some(np) = finder.prove_ne(&a, &b)
                    {
                        return Some(CheckCert::ne(np));
                    }
                }
                _ => {}
            }
            finder.prove_dead().map(|r| CheckCert::choice(0, r))
        }
        Goal::Dead => finder.prove_dead().map(|r| CheckCert::all(vec![r])),
    }
}

fn prove_or_prune_summary(
    func: &MirFn,
    mir: &MirModule,
    candidate: Option<LinearSummary>,
    sums: &SummaryLookup<'_>,
    return_banks: &mut [(usize, Option<Operand>, FactBank)],
) -> (Option<LinearSummary>, BTreeMap<usize, ReturnCert>, bool) {
    let Some(summary) = candidate else {
        return (None, BTreeMap::new(), true);
    };
    match summary {
        LinearSummary::Dead => {
            let mut returns = BTreeMap::new();
            for (bi, _, bank) in return_banks.iter() {
                let mut finder = RecipeFinder::new(bank);
                let Some(recipe) = finder.prove_dead() else {
                    return (None, BTreeMap::new(), false);
                };
                returns.insert(
                    *bi,
                    ReturnCert {
                        dead_proof: Some(recipe),
                        post_proofs: Vec::new(),
                    },
                );
            }
            (Some(LinearSummary::Dead), returns, true)
        }
        LinearSummary::Live { writes, post } => {
            if !verify_write_effects(func, &writes, sums) {
                return (None, BTreeMap::new(), false);
            }
            let mut surviving_post = Vec::with_capacity(post.len());
            let mut per_return_proofs: Vec<Vec<FactProof>> = vec![Vec::new(); return_banks.len()];
            let mut intact = true;

            for sfact in post {
                let mut proofs_for_fact = Vec::with_capacity(return_banks.len());
                let mut all_ok = true;
                for (_, ret_op, bank) in return_banks.iter_mut() {
                    if let Some(p) =
                        prove_return_summary_fact(bank, func, ret_op.as_ref(), &sfact, mir)
                    {
                        proofs_for_fact.push(p);
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                if all_ok {
                    surviving_post.push(sfact);
                    for (ri, proof) in proofs_for_fact.into_iter().enumerate() {
                        per_return_proofs[ri].push(proof);
                    }
                } else {
                    intact = false;
                }
            }

            let mut returns = BTreeMap::new();
            for ((bi, _, _), post_proofs) in return_banks.iter().zip(per_return_proofs) {
                returns.insert(
                    *bi,
                    ReturnCert {
                        dead_proof: None,
                        post_proofs,
                    },
                );
            }
            (
                Some(LinearSummary::Live {
                    writes,
                    post: surviving_post,
                }),
                returns,
                intact,
            )
        }
    }
}

fn prove_return_summary_fact(
    bank: &mut FactBank,
    func: &MirFn,
    ret_op: Option<&Operand>,
    sfact: &SummaryFact,
    mir: &MirModule,
) -> Option<FactProof> {
    let guards: Vec<Ineq> = sfact
        .guards
        .iter()
        .map(|g| g.instantiate(|sv| resolve_return_var(bank, func, ret_op, sv, mir)))
        .collect::<Option<Vec<_>>>()?;
    let body = sfact
        .body
        .instantiate(|sv| resolve_return_var(bank, func, ret_op, sv, mir))?;
    crate::recipe::prove_guarded_fact(bank, &guards, &body, sfact.is_eq)
}

/// Converts a block's `AbsState` plus static type bounds for live locals/params into candidate `StateFact`s.
fn build_block_cert(
    st: &AbsState,
    func: &MirFn,
    mir: &MirModule,
    live_locals: &HashSet<MirLocalId>,
    entry_param_refs: &[(usize, Vec<usize>, VarLeaf)],
) -> (LinearBlockCert, Vec<StateNe>) {
    let AbsState::Live {
        core,
        bools,
        variants,
    } = st
    else {
        return (LinearBlockCert::Dead, Vec::new());
    };

    let mut out = Vec::new();
    let mut out_ne = Vec::new();
    append_core_state_facts(core, &[], &mut out, &mut out_ne);

    // Guarded bool facts for live bools: `b == 1` (`-b <= -1`) and `b == 0` (`b <= 0`).
    // Keep guarded copies even when also present in `core`, so if Houdini prunes an
    // unguarded fact (e.g. from signed `% 4`) the guarded version (e.g. from `idx < 4`) survives.
    for (lid, bf) in bools {
        if !live_locals.contains(lid) {
            continue;
        }
        let b = BaseVar::place_val(PlacePath::local(lid.0));
        match &bf.if_true {
            None => push_unique(
                &mut out,
                StateFact::ineq(StateIneq::new([(b.clone(), 1)], 0)),
            ),
            Some(ct) => {
                let g = vec![StateIneq::new([(b.clone(), -1)], -1)];
                append_core_state_facts(ct, &g, &mut out, &mut out_ne);
            }
        }
        match &bf.if_false {
            None => push_unique(&mut out, StateFact::ineq(StateIneq::new([(b, -1)], -1))),
            Some(cf) => {
                let g = vec![StateIneq::new([(b, 1)], 0)];
                append_core_state_facts(cf, &g, &mut out, &mut out_ne);
            }
        }
    }

    // Guarded variant facts: `tag(p) == t` (`tag <= t` and `-tag <= -t`).
    for (pk, vf) in variants {
        let tag_var = BaseVar::place_tag(conv_place_path(pk));
        for (variant, vs) in &vf.entries {
            let t = variant.tag_value();
            let Some(nt) = t.checked_neg() else {
                continue;
            };
            let guards = vec![
                StateIneq::new([(tag_var.clone(), 1)], t),
                StateIneq::new([(tag_var.clone(), -1)], nt),
            ];
            match vs {
                VariantState::Unreachable => {
                    push_unique(
                        &mut out,
                        StateFact::guarded(guards, StateIneq::new([], -1), false),
                    );
                }
                VariantState::Reachable(cv) => {
                    append_core_state_facts(cv, &guards, &mut out, &mut out_ne);
                }
            }
        }
    }

    // Static type bounds for parameters and live locals (needed because `load_block_bank`
    // starts from a clean bank with only `MAXINT`/`MININT` axioms).
    let mut bounded_locals: BTreeSet<usize> = BTreeSet::new();
    for &pid in &func.params {
        bounded_locals.insert(pid.0);
    }
    for &lid in live_locals {
        bounded_locals.insert(lid.0);
    }
    for local_idx in bounded_locals {
        if let Some(local) = func.locals.get(local_idx) {
            let (path, ty) = match &local.ty {
                MirType::Ptr(inner) => (PlacePath::deref(local_idx), inner.as_ref()),
                other => (PlacePath::local(local_idx), other),
            };
            append_type_bounds_state_facts(&path, ty, mir, 0, &mut out);
        }
    }

    // Candidate `param == EntryParam` equalities for any `ParamPre` used by the function summary.
    for (param_idx, fields, leaf) in entry_param_refs {
        if let Some(&pid) = func.params.get(*param_idx)
            && let Some(local) = func.locals.get(pid.0)
        {
            let deref = matches!(local.ty, MirType::Ptr(_));
            let cur = BaseVar::Place {
                path: PlacePath {
                    deref,
                    local: pid.0,
                    fields: fields.clone(),
                },
                leaf: *leaf,
            };
            let snap = BaseVar::EntryParam {
                param_idx: *param_idx,
                fields: fields.clone(),
                leaf: *leaf,
            };
            push_unique(
                &mut out,
                StateFact::eq(StateIneq::new([(cur, 1), (snap, -1)], 0)),
            );
        }
    }

    (LinearBlockCert::Live(out), out_ne)
}

fn append_core_state_facts(
    core: &CoreState,
    guards: &[StateIneq],
    out: &mut Vec<StateFact>,
    out_ne: &mut Vec<StateNe>,
) {
    for (sym, c) in &core.diseqs_const {
        if let Some(var) = conv_sym(sym) {
            let sn = StateNe::new(guards.to_vec(), StateAtom::Var(var), StateAtom::Const(*c));
            if !out_ne.contains(&sn) {
                out_ne.push(sn);
            }
        }
    }
    for (u, v) in &core.diseqs_sym {
        if let (Some(bu), Some(bv)) = (conv_sym(u), conv_sym(v)) {
            let sn = StateNe::new(guards.to_vec(), StateAtom::Var(bu), StateAtom::Var(bv));
            if !out_ne.contains(&sn) {
                out_ne.push(sn);
            }
        }
    }
    for (sym, &iv) in &core.intervals {
        let Some(var) = conv_sym(sym) else {
            continue;
        };
        append_interval_state_facts(var, iv, guards, out);
    }
    for ((u, v), &c) in &core.diffs {
        let (Some(bu), Some(bv)) = (conv_sym(u), conv_sym(v)) else {
            continue;
        };
        // Emit `u - v == c` once when both `u - v <= c` and `v - u <= -c` hold.
        if let Some(nc) = c.checked_neg()
            && core.diffs.get(&(v.clone(), u.clone())) == Some(&nc)
        {
            if bu < bv {
                let body = StateIneq::new([(bu, 1), (bv, -1)], c);
                push_unique(out, StateFact::guarded(guards.to_vec(), body, true));
            }
            continue;
        }
        let body = StateIneq::new([(bu, 1), (bv, -1)], c);
        push_unique(out, StateFact::guarded(guards.to_vec(), body, false));
    }
    for (sym, edef) in &core.expr_defs {
        let Some(bs) = conv_sym(sym) else {
            continue;
        };
        match edef {
            ExprDef::Sub(a, b) => {
                if let (Some(ba), Some(bb)) = (conv_sym(a), conv_sym(b)) {
                    let body = StateIneq::new([(bs, 1), (ba, -1), (bb, 1)], 0);
                    push_unique(out, StateFact::guarded(guards.to_vec(), body, true));
                }
            }
            ExprDef::DivConst(a, k) if *k > 0 => {
                if let Some(ba) = conv_sym(a) {
                    let mut g_pos = guards.to_vec();
                    g_pos.push(StateIneq::new([(ba.clone(), -1)], 0));
                    push_unique(
                        out,
                        StateFact::guarded(
                            g_pos.clone(),
                            StateIneq::new([(bs.clone(), *k), (ba.clone(), -1)], 0),
                            false,
                        ),
                    );
                    push_unique(
                        out,
                        StateFact::guarded(
                            g_pos,
                            StateIneq::new([(ba.clone(), 1), (bs.clone(), -*k)], *k - 1),
                            false,
                        ),
                    );
                    let mut g_neg = guards.to_vec();
                    g_neg.push(StateIneq::new([(ba.clone(), 1)], 0));
                    push_unique(
                        out,
                        StateFact::guarded(
                            g_neg.clone(),
                            StateIneq::new([(ba.clone(), 1), (bs.clone(), -*k)], 0),
                            false,
                        ),
                    );
                    push_unique(
                        out,
                        StateFact::guarded(
                            g_neg,
                            StateIneq::new([(bs, *k), (ba, -1)], *k - 1),
                            false,
                        ),
                    );
                }
            }
            ExprDef::DivConst(..) => {}
        }
    }
}

fn append_interval_state_facts(
    var: BaseVar,
    iv: Interval,
    guards: &[StateIneq],
    out: &mut Vec<StateFact>,
) {
    if let (Some(lo), Some(hi)) = (iv.lo, iv.hi)
        && lo == hi
    {
        let body = StateIneq::new([(var, 1)], lo);
        push_unique(out, StateFact::guarded(guards.to_vec(), body, true));
        return;
    }
    if let Some(lo) = iv.lo
        && let Some(nl) = lo.checked_neg()
    {
        let body = StateIneq::new([(var.clone(), -1)], nl);
        push_unique(out, StateFact::guarded(guards.to_vec(), body, false));
    }
    if let Some(hi) = iv.hi {
        let body = StateIneq::new([(var, 1)], hi);
        push_unique(out, StateFact::guarded(guards.to_vec(), body, false));
    }
}

fn append_type_bounds_state_facts(
    path: &PlacePath,
    ty: &MirType,
    mir: &MirModule,
    depth: usize,
    out: &mut Vec<StateFact>,
) {
    if depth > 16 {
        return;
    }
    match ty {
        MirType::Int(IntKind::Int) => {
            let v = BaseVar::place_val(path.clone());
            push_unique(
                out,
                StateFact::ineq(StateIneq::new([(v.clone(), -1), (BaseVar::MinInt, 1)], 0)),
            );
            push_unique(
                out,
                StateFact::ineq(StateIneq::new([(v, 1), (BaseVar::MaxInt, -1)], 0)),
            );
        }
        MirType::Int(kind) => {
            let v = BaseVar::place_val(path.clone());
            if let Some(neg_min) = kind.min_value().checked_neg() {
                push_unique(
                    out,
                    StateFact::ineq(StateIneq::new([(v.clone(), -1)], neg_min)),
                );
            }
            push_unique(
                out,
                StateFact::ineq(StateIneq::new([(v, 1)], kind.max_value())),
            );
        }
        MirType::Bool => {
            let v = BaseVar::place_val(path.clone());
            push_unique(out, StateFact::ineq(StateIneq::new([(v.clone(), -1)], 0)));
            push_unique(out, StateFact::ineq(StateIneq::new([(v, 1)], 1)));
        }
        MirType::View { .. } | MirType::List { .. } | MirType::String => {
            let len = BaseVar::place_len(path.clone());
            push_unique(out, StateFact::ineq(StateIneq::new([(len.clone(), -1)], 0)));
            push_unique(
                out,
                StateFact::ineq(StateIneq::new([(len, 1), (BaseVar::MaxInt, -1)], 0)),
            );
        }
        MirType::Array { len, .. } => {
            if let Ok(n) = i128::try_from(*len) {
                let v = BaseVar::place_len(path.clone());
                push_unique(out, StateFact::eq(StateIneq::new([(v, 1)], n)));
            }
        }
        MirType::Option(_) | MirType::Result { .. } => {
            let tag = BaseVar::place_tag(path.clone());
            push_unique(out, StateFact::ineq(StateIneq::new([(tag.clone(), -1)], 0)));
            push_unique(out, StateFact::ineq(StateIneq::new([(tag, 1)], 1)));
        }
        MirType::Enum(eid) => {
            if let Some(edef) = mir.enums.get(eid.0)
                && !edef.variants.is_empty()
                && let Ok(max_tag) = i128::try_from(edef.variants.len() - 1)
            {
                let tag = BaseVar::place_tag(path.clone());
                push_unique(out, StateFact::ineq(StateIneq::new([(tag.clone(), -1)], 0)));
                push_unique(out, StateFact::ineq(StateIneq::new([(tag, 1)], max_tag)));
            }
        }
        MirType::Struct(sid) => {
            if let Some(sdef) = mir.structs.get(sid.0) {
                for (idx, field) in sdef.fields.iter().enumerate() {
                    append_type_bounds_state_facts(
                        &path.field(idx),
                        &field.ty,
                        mir,
                        depth + 1,
                        out,
                    );
                }
            }
        }
        _ => {}
    }
}

fn push_unique(out: &mut Vec<StateFact>, sf: StateFact) {
    if !out.contains(&sf) {
        out.push(sf);
    }
}

fn collect_summary_entry_params(
    summary: Option<&LinearSummary>,
) -> Vec<(usize, Vec<usize>, VarLeaf)> {
    let Some(LinearSummary::Live { post, .. }) = summary else {
        return Vec::new();
    };
    let mut set = BTreeSet::new();
    for sf in post {
        for g in &sf.guards {
            for sv in g.terms.keys() {
                if let SummaryVar::ParamPre {
                    param_idx,
                    fields,
                    leaf,
                } = sv
                {
                    set.insert((*param_idx, fields.clone(), *leaf));
                }
            }
        }
        for sv in sf.body.terms.keys() {
            if let SummaryVar::ParamPre {
                param_idx,
                fields,
                leaf,
            } = sv
            {
                set.insert((*param_idx, fields.clone(), *leaf));
            }
        }
    }
    set.into_iter().collect()
}

fn append_summary_facts(sf: &SummaryFacts, guards: &[SummaryIneq], out: &mut Vec<SummaryFact>) {
    for (s, &iv) in &sf.intervals {
        let sv = conv_sum_sym(s);
        if let (Some(lo), Some(hi)) = (iv.lo, iv.hi)
            && lo == hi
        {
            out.push(SummaryFact {
                guards: guards.to_vec(),
                body: SummaryIneq::new([(sv, 1)], lo),
                is_eq: true,
            });
            continue;
        }
        if let Some(lo) = iv.lo
            && let Some(nl) = lo.checked_neg()
        {
            out.push(SummaryFact {
                guards: guards.to_vec(),
                body: SummaryIneq::new([(sv.clone(), -1)], nl),
                is_eq: false,
            });
        }
        if let Some(hi) = iv.hi {
            out.push(SummaryFact {
                guards: guards.to_vec(),
                body: SummaryIneq::new([(sv, 1)], hi),
                is_eq: false,
            });
        }
    }
    for ((u, v), &c) in &sf.diffs {
        let su = conv_sum_sym(u);
        let sv = conv_sum_sym(v);
        if let Some(nc) = c.checked_neg()
            && sf.diffs.get(&(v.clone(), u.clone())) == Some(&nc)
        {
            if su < sv {
                out.push(SummaryFact {
                    guards: guards.to_vec(),
                    body: SummaryIneq::new([(su, 1), (sv, -1)], c),
                    is_eq: true,
                });
            }
            continue;
        }
        out.push(SummaryFact {
            guards: guards.to_vec(),
            body: SummaryIneq::new([(su, 1), (sv, -1)], c),
            is_eq: false,
        });
    }
}

fn ret_tag_guards(tag: i128) -> Vec<SummaryIneq> {
    let sv = SummaryVar::Ret {
        fields: Vec::new(),
        leaf: VarLeaf::Tag,
    };
    let mut guards = vec![SummaryIneq::new([(sv.clone(), 1)], tag)];
    if let Some(nt) = tag.checked_neg() {
        guards.push(SummaryIneq::new([(sv, -1)], nt));
    }
    guards
}

fn conv_leaf(leaf: SymLeaf) -> VarLeaf {
    match leaf {
        SymLeaf::Value => VarLeaf::Value,
        SymLeaf::Len => VarLeaf::Len,
        SymLeaf::Tag => VarLeaf::Tag,
    }
}

fn conv_place_path(pk: &PlaceKey) -> PlacePath {
    match pk.base {
        PlaceBaseKey::Local(id) => PlacePath {
            deref: false,
            local: id,
            fields: pk.fields.clone(),
        },
        PlaceBaseKey::Deref(id) => PlacePath {
            deref: true,
            local: id,
            fields: pk.fields.clone(),
        },
    }
}

fn conv_sym(sym: &Sym) -> Option<BaseVar> {
    Some(match sym {
        Sym::Place(pk) => BaseVar::place_val(conv_place_path(pk)),
        Sym::Len(pk) => BaseVar::place_len(conv_place_path(pk)),
        Sym::Tag(pk) => BaseVar::place_tag(conv_place_path(pk)),
        Sym::Payload {
            place,
            variant,
            field_idx,
            subfields,
            leaf,
        } => BaseVar::Payload {
            path: conv_place_path(place),
            tag: variant.tag_value(),
            field_idx: *field_idx,
            subfields: subfields.clone(),
            leaf: conv_leaf(*leaf),
        },
        Sym::EntryParam {
            param_idx,
            fields,
            leaf,
        } => BaseVar::EntryParam {
            param_idx: *param_idx,
            fields: fields.clone(),
            leaf: conv_leaf(*leaf),
        },
        Sym::CallPre { .. } => return None,
    })
}

fn conv_sum_sym(sym: &SumSym) -> SummaryVar {
    match sym {
        SumSym::ParamPre {
            param_idx,
            fields,
            leaf,
        } => SummaryVar::ParamPre {
            param_idx: *param_idx,
            fields: fields.clone(),
            leaf: conv_leaf(*leaf),
        },
        SumSym::ParamPost {
            param_idx,
            fields,
            leaf,
        } => SummaryVar::ParamPost {
            param_idx: *param_idx,
            fields: fields.clone(),
            leaf: conv_leaf(*leaf),
        },
        SumSym::Ret { fields, leaf } => SummaryVar::Ret {
            fields: fields.clone(),
            leaf: conv_leaf(*leaf),
        },
        SumSym::RetPayload {
            variant,
            field_idx,
            subfields,
            leaf,
        } => SummaryVar::RetPayload {
            tag: variant.tag_value(),
            field_idx: *field_idx,
            subfields: subfields.clone(),
            leaf: conv_leaf(*leaf),
        },
    }
}

fn conv_write_effect(eff: &ParamWriteEffect) -> WriteEffect {
    match eff {
        ParamWriteEffect::Unchanged => WriteEffect::default(),
        ParamWriteEffect::Full => WriteEffect {
            full: true,
            ..WriteEffect::default()
        },
        ParamWriteEffect::Partial {
            written_fields,
            len_or_tag_written,
            ..
        } => WriteEffect {
            full: false,
            fields: written_fields.clone(),
            len_or_tag: *len_or_tag_written,
        },
    }
}
