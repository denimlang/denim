//! Converts Layer 1 prover states (`AbsState`, `FnSummary`) into linear certificates
//! (`LinearFnCert`, `LinearSummary`) using the untrusted exact recipe finder.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

use denim_certify::linear::{
    Affine, BaseVar, CheckCert, EdgeCert, Fact, FactBank, FactProof, Goal, Ineq, LinearBlockCert,
    LinearFnCert, LinearSummary, NeProof, PlacePath, ReturnCert, StateAtom, StateFact, StateIneq,
    StateNe, StateTerm, SummaryFact, SummaryIneq, SummaryLookup, SummaryVar, VarLeaf, WriteEffect,
    check_goal,
    goals::operand_affine,
    meaning::{build_entry_bank, collect_addr_taken_locals, step_stmt, step_terminator_edges},
    summary::{resolve_return_var, verify_write_effects},
    verify::{is_certifiable_check, load_block_bank_for_width},
};
use denim_mir::{
    BasicBlock, CheckFact, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, Place,
    PlaceBase, Rvalue, Terminator,
};
use denim_sema::{BinaryOp, IntKind};

use crate::analyze::compute_liveness;
use crate::domain::{
    AbsState, CoreState, ExprDef, Interval, PlaceBaseKey, PlaceKey, Sym, SymLeaf, VariantState,
};
use crate::recipe::RecipeFinder;
use crate::summary::{FnSummary, ParamWriteEffect, SumSym, SummaryFacts, VariantSummary};

/// Entry guard for a specialized Layer 1 pass whose block states seed guarded `StateFact`s.
pub(crate) enum EntrySpecGuard {
    ConstArgs(Vec<(usize, i128)>),
    ParamGe {
        param_idx: usize,
        fields: Vec<usize>,
        leaf: VarLeaf,
        min: i128,
    },
}

/// Specialized Layer 1 block states paired with their entry guard.
pub(crate) type ConstSpecStates = (EntrySpecGuard, Vec<AbsState>);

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
            append_reachable_summary_facts(r, &[], false, &mut post);
            for (spec_args, spec_sum) in &r.const_specs {
                let Some(spec_guards) = const_arg_guards(spec_args) else {
                    continue;
                };
                match spec_sum {
                    FnSummary::Bottom => {
                        post.push(SummaryFact {
                            guards: spec_guards,
                            body: SummaryIneq::new([], -1),
                            is_eq: false,
                        });
                    }
                    FnSummary::Reachable(spec_r) => {
                        append_reachable_summary_facts(spec_r, &spec_guards, true, &mut post);
                    }
                }
            }
            for (param_idx, fields, leaf) in &r.guarded_shrinks {
                post.push(guarded_shrink_summary_fact(*param_idx, fields, *leaf));
            }

            Some(LinearSummary::Live { writes, post })
        }
    }
}

fn guarded_shrink_summary_fact(param_idx: usize, fields: &[usize], leaf: SymLeaf) -> SummaryFact {
    let vleaf = conv_leaf(leaf);
    let pre = SummaryVar::ParamPre {
        param_idx,
        fields: fields.to_vec(),
        leaf: vleaf,
    };
    let post_v = SummaryVar::ParamPost {
        param_idx,
        fields: fields.to_vec(),
        leaf: vleaf,
    };
    SummaryFact {
        guards: vec![SummaryIneq::new([(pre.clone(), -1)], -1)],
        body: SummaryIneq::new([(post_v, 1), (pre, -1)], -1),
        is_eq: false,
    }
}

fn const_arg_guards(spec_args: &[(usize, i128)]) -> Option<Vec<SummaryIneq>> {
    let mut guards = Vec::with_capacity(spec_args.len() * 2);
    for &(param_idx, val) in spec_args {
        let neg_val = val.checked_neg()?;
        let sv = SummaryVar::ParamPre {
            param_idx,
            fields: Vec::new(),
            leaf: VarLeaf::Value,
        };
        guards.push(SummaryIneq::new([(sv.clone(), 1)], val));
        guards.push(SummaryIneq::new([(sv, -1)], neg_val));
    }
    Some(guards)
}

fn is_output_summary_fact(body: &SummaryIneq) -> bool {
    body.terms.keys().any(|sv| {
        matches!(
            sv,
            SummaryVar::Ret { .. } | SummaryVar::RetPayload { .. } | SummaryVar::ParamPost { .. }
        )
    })
}

fn append_reachable_summary_facts(
    r: &crate::summary::ReachableSummary,
    base_guards: &[SummaryIneq],
    output_only: bool,
    post: &mut Vec<SummaryFact>,
) {
    let start = post.len();
    append_summary_facts(&r.post_facts, base_guards, post);

    for (variant, vs) in &r.ret_variants {
        let tag = variant.tag_value();
        let mut guards = base_guards.to_vec();
        guards.extend(ret_tag_guards(tag));
        match vs {
            VariantSummary::Unreachable => {
                post.push(SummaryFact {
                    guards,
                    body: SummaryIneq::new([], -1),
                    is_eq: false,
                });
            }
            VariantSummary::Reachable(sf) => {
                append_summary_facts(sf, &guards, post);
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
                guards: base_guards.to_vec(),
                body: SummaryIneq::new([(ret_val.clone(), 1)], 0),
                is_eq: false,
            }),
            Some(sf) => {
                let mut g = base_guards.to_vec();
                g.push(SummaryIneq::new([(ret_val.clone(), -1)], -1));
                append_summary_facts(sf, &g, post);
                append_bool_contrapositives(
                    sf,
                    base_guards,
                    SummaryIneq::new([(ret_val.clone(), 1)], 0),
                    post,
                );
            }
        }
        match &bs.if_false {
            None => post.push(SummaryFact {
                guards: base_guards.to_vec(),
                body: SummaryIneq::new([(ret_val, -1)], -1),
                is_eq: false,
            }),
            Some(sf) => {
                let mut g = base_guards.to_vec();
                g.push(SummaryIneq::new([(ret_val.clone(), 1)], 0));
                append_summary_facts(sf, &g, post);
                append_bool_contrapositives(
                    sf,
                    base_guards,
                    SummaryIneq::new([(ret_val, -1)], -1),
                    post,
                );
            }
        }
    }

    if output_only {
        let mut idx = start;
        while idx < post.len() {
            let keep = post[idx].body.terms.is_empty() || is_output_summary_fact(&post[idx].body);
            if keep {
                idx += 1;
            } else {
                post.remove(idx);
            }
        }
    }
}

fn append_bool_contrapositives(
    sf: &SummaryFacts,
    base_guards: &[SummaryIneq],
    conclusion: SummaryIneq,
    post: &mut Vec<SummaryFact>,
) {
    let mut push_contra = |guard: SummaryIneq| {
        let mut guards = base_guards.to_vec();
        guards.push(guard);
        post.push(SummaryFact {
            guards,
            body: conclusion.clone(),
            is_eq: false,
        });
    };
    for (s, &iv) in &sf.intervals {
        let sv = conv_sum_sym(s);
        if let Some(lo) = iv.lo
            && let Some(lo_minus_1) = lo.checked_sub(1)
        {
            push_contra(SummaryIneq::new([(sv.clone(), 1)], lo_minus_1));
        }
        if let Some(hi) = iv.hi
            && let Some(neg_hi_plus_1) = hi.checked_add(1).and_then(i128::checked_neg)
        {
            push_contra(SummaryIneq::new([(sv, -1)], neg_hi_plus_1));
        }
    }
    for ((u, v), &c) in &sf.diffs {
        if let Some(neg_c_plus_1) = c.checked_add(1).and_then(i128::checked_neg) {
            let su = conv_sum_sym(u);
            let sv = conv_sum_sym(v);
            push_contra(SummaryIneq::new([(su, -1), (sv, 1)], neg_c_plus_1));
        }
    }
}

/// Filters `fn_sum`'s `const_specs` to keep only bounds and differences that survived
/// certificate verification in `ls`, so callers never prove checks from uncertified
/// specialized facts (e.g. constant-folded `BitOr` / `BitXor`).
pub(crate) fn filter_const_specs_to_certified(fn_sum: &mut FnSummary, ls: Option<&LinearSummary>) {
    let FnSummary::Reachable(rs) = fn_sum else {
        return;
    };
    if rs.const_specs.is_empty() && rs.guarded_shrinks.is_empty() {
        return;
    }
    let Some(LinearSummary::Live { post, .. }) = ls else {
        rs.const_specs.clear();
        rs.guarded_shrinks.clear();
        return;
    };
    rs.guarded_shrinks.retain(|(param_idx, fields, leaf)| {
        let want = guarded_shrink_summary_fact(*param_idx, fields, *leaf);
        post.iter().any(|sf| sf == &want)
    });
    if rs.const_specs.is_empty() {
        return;
    }
    let mut kept = BTreeMap::new();
    for (spec_args, spec_sum) in std::mem::take(&mut rs.const_specs) {
        let Some(spec_guards) = const_arg_guards(&spec_args) else {
            continue;
        };
        match spec_sum {
            FnSummary::Bottom => {
                let dead_ok = post.iter().any(|sf| {
                    sf.guards == spec_guards && sf.body.terms.is_empty() && sf.body.rhs < 0
                });
                if dead_ok {
                    kept.insert(spec_args, FnSummary::Bottom);
                }
            }
            FnSummary::Reachable(mut spec_r) => {
                filter_summary_facts_by_post(&mut spec_r.post_facts, &spec_guards, post);
                for (variant, vs) in &mut spec_r.ret_variants {
                    let mut vguards = spec_guards.clone();
                    vguards.extend(ret_tag_guards(variant.tag_value()));
                    match vs {
                        VariantSummary::Unreachable => {
                            let ok = post.iter().any(|sf| {
                                sf.guards == vguards && sf.body.terms.is_empty() && sf.body.rhs < 0
                            });
                            if !ok {
                                *vs = VariantSummary::Reachable(SummaryFacts::default());
                            }
                        }
                        VariantSummary::Reachable(sf) => {
                            filter_summary_facts_by_post(sf, &vguards, post);
                        }
                    }
                }
                if let Some(bs) = &mut spec_r.ret_bool {
                    let ret_val = SummaryVar::Ret {
                        fields: Vec::new(),
                        leaf: VarLeaf::Value,
                    };
                    if let Some(sf) = &mut bs.if_true {
                        let mut g = spec_guards.clone();
                        g.push(SummaryIneq::new([(ret_val.clone(), -1)], -1));
                        filter_summary_facts_by_post(sf, &g, post);
                    }
                    if let Some(sf) = &mut bs.if_false {
                        let mut g = spec_guards.clone();
                        g.push(SummaryIneq::new([(ret_val, 1)], 0));
                        filter_summary_facts_by_post(sf, &g, post);
                    }
                }
                kept.insert(spec_args, FnSummary::Reachable(spec_r));
            }
        }
    }
    rs.const_specs = kept;
}

fn record_summary_post_ineq(
    body: &SummaryIneq,
    intervals: &mut BTreeMap<SummaryVar, Interval>,
    diffs: &mut BTreeMap<(SummaryVar, SummaryVar), i128>,
    lin: &mut BTreeMap<Vec<(SummaryVar, i128)>, i128>,
) {
    if body.terms.len() == 1
        && let Some((v, &c)) = body.terms.iter().next()
    {
        let iv = if c == 1 {
            Interval::at_most(body.rhs)
        } else if c == -1
            && let Some(lo) = body.rhs.checked_neg()
        {
            Interval::at_least(lo)
        } else {
            return;
        };
        intervals
            .entry(v.clone())
            .and_modify(|cur| {
                if let Some(next) = cur.intersect(iv) {
                    *cur = next;
                }
            })
            .or_insert(iv);
    } else if body.terms.len() == 2 {
        let mut it = body.terms.iter();
        let (v1, &c1) = it.next().unwrap();
        let (v2, &c2) = it.next().unwrap();
        let pair = if c1 == 1 && c2 == -1 {
            Some((v1.clone(), v2.clone()))
        } else if c1 == -1 && c2 == 1 {
            Some((v2.clone(), v1.clone()))
        } else {
            None
        };
        if let Some(key) = pair {
            diffs
                .entry(key)
                .and_modify(|cur| *cur = (*cur).min(body.rhs))
                .or_insert(body.rhs);
        } else {
            let key: Vec<(SummaryVar, i128)> =
                body.terms.iter().map(|(v, &c)| (v.clone(), c)).collect();
            lin.entry(key)
                .and_modify(|cur| *cur = (*cur).min(body.rhs))
                .or_insert(body.rhs);
        }
    } else if body.terms.len() > 2 {
        let key: Vec<(SummaryVar, i128)> =
            body.terms.iter().map(|(v, &c)| (v.clone(), c)).collect();
        lin.entry(key)
            .and_modify(|cur| *cur = (*cur).min(body.rhs))
            .or_insert(body.rhs);
    }
}

fn filter_summary_facts_by_post(
    sf: &mut SummaryFacts,
    expected_guards: &[SummaryIneq],
    post: &[SummaryFact],
) {
    let mut cert_intervals: BTreeMap<SummaryVar, Interval> = BTreeMap::new();
    let mut cert_diffs: BTreeMap<(SummaryVar, SummaryVar), i128> = BTreeMap::new();
    let mut cert_lin: BTreeMap<Vec<(SummaryVar, i128)>, i128> = BTreeMap::new();
    for fact in post {
        if fact.guards != expected_guards && !fact.guards.is_empty() {
            continue;
        }
        record_summary_post_ineq(
            &fact.body,
            &mut cert_intervals,
            &mut cert_diffs,
            &mut cert_lin,
        );
        if fact.is_eq
            && let Some(neg_rhs) = fact.body.rhs.checked_neg()
        {
            let neg_terms: Vec<(SummaryVar, i128)> = fact
                .body
                .terms
                .iter()
                .filter_map(|(v, &c)| Some((v.clone(), c.checked_neg()?)))
                .collect();
            if neg_terms.len() == fact.body.terms.len() {
                let neg = SummaryIneq::new(neg_terms, neg_rhs);
                record_summary_post_ineq(&neg, &mut cert_intervals, &mut cert_diffs, &mut cert_lin);
            }
        }
    }
    sf.intervals.retain(|sym, iv| {
        let sv = conv_sum_sym(sym);
        if let Some(&civ) = cert_intervals.get(&sv) {
            iv.lo = match (iv.lo, civ.lo) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (_, b) => b,
            };
            iv.hi = match (iv.hi, civ.hi) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (_, b) => b,
            };
            iv.lo.is_some() || iv.hi.is_some()
        } else {
            false
        }
    });
    sf.diffs.retain(|(u, v), bound| {
        let su = conv_sum_sym(u);
        let sv = conv_sum_sym(v);
        if let Some(&cbound) = cert_diffs.get(&(su, sv)) {
            *bound = (*bound).max(cbound);
            true
        } else {
            false
        }
    });
    sf.lin_bounds.retain(|terms, bound| {
        let ineq = SummaryIneq::new(terms.iter().map(|(s, c)| (conv_sum_sym(s), *c)), *bound);
        let key: Vec<(SummaryVar, i128)> =
            ineq.terms.iter().map(|(v, &c)| (v.clone(), c)).collect();
        if let Some(&cbound) = cert_lin.get(&key) {
            *bound = (*bound).max(cbound);
            true
        } else {
            false
        }
    });
    sf.diseqs_const.clear();
}

/// Builds a verified-ready `LinearFnCert` for `func`, pruning any candidate state or summary
/// fact that the recipe finder cannot prove so one unprovable fact never drops a whole function.
///
/// Returns `(fn_cert, summary_kept_intact)`.
pub(crate) fn build_linear_fn_cert(
    mir: &MirModule,
    func: &MirFn,
    in_states: &[AbsState],
    spec_states: &[ConstSpecStates],
    candidate_summary: Option<LinearSummary>,
    sums: &SummaryLookup<'_>,
) -> (LinearFnCert, bool) {
    if func.blocks.is_empty() {
        return (LinearFnCert::default(), true);
    }

    let (live_in, _) = compute_liveness(func);
    let needed_in = compute_needed_locals(func, in_states, candidate_summary.as_ref(), sums);
    let addr_taken = collect_addr_taken_locals(func);
    let entry_param_refs = collect_summary_entry_params(candidate_summary.as_ref());

    let mut blocks = Vec::with_capacity(in_states.len());
    let mut block_ne_vec: Vec<Vec<StateNe>> = Vec::with_capacity(in_states.len());
    for (bi, st) in in_states.iter().enumerate() {
        let (bc, bne) = build_block_cert(
            bi,
            st,
            spec_states,
            func,
            mir,
            &live_in[bi],
            &needed_in[bi],
            &entry_param_refs,
        );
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
    let mut unreachable_proofs: BTreeMap<usize, denim_certify::linear::Recipe> = BTreeMap::new();
    stabilize_cfg_edges(
        func,
        mir,
        sums,
        &addr_taken,
        &needed_in,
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
        let mut bank = load_block_bank_for_width(state_facts, &block_ne_vec[bi], func.int_width);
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
    live_in: &[HashSet<MirLocalId>],
    blocks: &mut [LinearBlockCert],
    block_ne: &mut [Vec<StateNe>],
    relax_counts: &mut [Vec<u8>],
    entry_edge: &mut EdgeCert,
    edges: &mut BTreeMap<(usize, usize), EdgeCert>,
    unreachable_proofs: &mut BTreeMap<usize, denim_certify::linear::Recipe>,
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
        let mut bank = load_block_bank_for_width(state_facts, &block_ne[bi], func.int_width);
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
                        &live_in[succ],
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
    succ_live: &HashSet<MirLocalId>,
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
            seed_live_facts_from_edge_bank(edge_bank, succ_live, &mut seeded);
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

fn seed_live_facts_from_edge_bank(
    edge_bank: &FactBank,
    succ_needed: &HashSet<MirLocalId>,
    seeded: &mut Vec<StateFact>,
) {
    let mut seen: BTreeSet<OrdStateFact> = seeded.iter().cloned().map(OrdStateFact).collect();
    for fact in &edge_bank.facts {
        if !fact.guards.is_empty() || fact.body.lhs.terms.len() != 1 {
            continue;
        }
        let Some((var, &coeff)) = fact.body.lhs.terms.iter().next() else {
            continue;
        };
        let Some(atom) = var.as_single() else {
            continue;
        };
        if edge_bank.current_var(&atom.base) != *var {
            continue;
        }
        let Some(path) = atom.base.place_path() else {
            continue;
        };
        if !succ_needed.contains(&MirLocalId(path.local)) {
            continue;
        }
        let body = StateIneq::new([(atom.base.clone(), coeff)], fact.body.rhs);
        let sf = StateFact::guarded(Vec::new(), body, fact.is_eq);
        if seen.insert(OrdStateFact(sf.clone())) {
            seeded.push(sf);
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

    prove_guarded_live_facts(
        bank,
        target_facts,
        relax_counts,
        &guarded_indices,
        &mut results,
        &mut relaxed_any,
    );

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
    target_facts: &mut [StateFact],
    relax_counts: &mut [u8],
    guarded_indices: &[usize],
    results: &mut [Option<FactProof>],
    relaxed_any: &mut bool,
) {
    let mut pos = 0;
    while pos < guarded_indices.len() {
        let first_idx = guarded_indices[pos];
        let first_guards = target_facts[first_idx].guards.clone();
        let mut end = pos + 1;
        while end < guarded_indices.len()
            && target_facts[guarded_indices[end]].guards == first_guards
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
            let sf = &mut target_facts[idx];
            let body = sf.body.resolve(|base| bank.current_var(base));
            if let Some(proof) = finder.prove_fact(&body, sf.is_eq) {
                results[idx] = Some(proof);
            } else if !sf.is_eq
                && relax_counts[idx] < MAX_FACT_RELAXATIONS
                && let Some((new_rhs, recipe)) = finder.relax_diff_ineq(&body)
            {
                sf.body.rhs = new_rhs;
                relax_counts[idx] += 1;
                *relaxed_any = true;
                results[idx] = Some(FactProof::single(recipe));
            }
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

/// A recipe for each of `ineqs`, or `None` when one has no proof.
fn prove_all(
    finder: &mut RecipeFinder<'_>,
    ineqs: &[Ineq],
) -> Option<Vec<denim_certify::linear::Recipe>> {
    ineqs.iter().map(|ineq| finder.prove_ineq(ineq)).collect()
}

fn prove_check_cert(bank: &FactBank, fact: &CheckFact, mir: &MirModule) -> Option<CheckCert> {
    let mut finder = RecipeFinder::new(bank);
    prove_check_with(&mut finder, bank, fact, mir).or_else(|| {
        finder.derive_ranges();
        prove_check_with(&mut finder, bank, fact, mir)
    })
}

fn prove_check_with(
    finder: &mut RecipeFinder<'_>,
    bank: &FactBank,
    fact: &CheckFact,
    mir: &MirModule,
) -> Option<CheckCert> {
    let Some(goal) = check_goal(bank, fact, mir) else {
        return finder.prove_dead().map(|r| CheckCert::all(vec![r]));
    };
    match goal {
        Goal::All(ineqs) => prove_all(finder, &ineqs)
            .or_else(|| finder.prove_dead().map(|r| vec![r]))
            .map(CheckCert::all),
        Goal::AnyAll(branches) => branches
            .iter()
            .enumerate()
            .find_map(|(branch, ineqs)| {
                prove_all(finder, ineqs).map(|recipes| CheckCert {
                    branch,
                    recipes,
                    ne_proof: None,
                })
            })
            .or_else(|| finder.prove_dead().map(|r| CheckCert::choice(0, r))),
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
                CheckFact::DivNoOverflow { kind, rhs, .. } if kind.is_signed() => {
                    if let Some(b) = operand_affine(bank, rhs, mir)
                        && let Some(np) = finder.prove_ne(&b, &Affine::constant(-1))
                    {
                        return Some(CheckCert::ne(np));
                    }
                }
                CheckFact::DisjointRanges { .. } => {
                    if let Some((lhs, rhs)) = fact.as_point_pair()
                        && let (Some(a), Some(b)) = (
                            operand_affine(bank, lhs, mir),
                            operand_affine(bank, rhs, mir),
                        )
                        && let Some(np) = finder.prove_ne(&a, &b)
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

            for mut sfact in post {
                if let Some(proofs_for_fact) =
                    prove_summary_fact_all_returns(func, mir, &sfact, return_banks)
                {
                    surviving_post.push(sfact);
                    for (ri, proof) in proofs_for_fact.into_iter().enumerate() {
                        per_return_proofs[ri].push(proof);
                    }
                } else if !sfact.is_eq
                    && let Some((new_rhs, proofs_for_fact)) =
                        relax_summary_fact_all_returns(func, mir, &sfact, return_banks)
                {
                    sfact.body.rhs = new_rhs;
                    surviving_post.push(sfact);
                    for (ri, proof) in proofs_for_fact.into_iter().enumerate() {
                        per_return_proofs[ri].push(proof);
                    }
                    intact = false;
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

fn prove_summary_fact_all_returns(
    func: &MirFn,
    mir: &MirModule,
    sfact: &SummaryFact,
    return_banks: &mut [(usize, Option<Operand>, FactBank)],
) -> Option<Vec<FactProof>> {
    let mut proofs = Vec::with_capacity(return_banks.len());
    for (_, ret_op, bank) in return_banks.iter_mut() {
        proofs.push(prove_return_summary_fact(
            bank,
            func,
            ret_op.as_ref(),
            sfact,
            mir,
        )?);
    }
    Some(proofs)
}

fn relax_summary_fact_all_returns(
    func: &MirFn,
    mir: &MirModule,
    sfact: &SummaryFact,
    return_banks: &mut [(usize, Option<Operand>, FactBank)],
) -> Option<(i128, Vec<FactProof>)> {
    let mut relaxed_rhs = sfact.body.rhs;
    for (_, ret_op, bank) in return_banks.iter_mut() {
        let guards: Vec<Ineq> = sfact
            .guards
            .iter()
            .map(|g| g.instantiate(|sv| resolve_return_var(bank, func, ret_op.as_ref(), sv, mir)))
            .collect::<Option<Vec<_>>>()?;
        let body = sfact
            .body
            .instantiate(|sv| resolve_return_var(bank, func, ret_op.as_ref(), sv, mir))?;
        let saved_len = bank.facts.len();
        for g in &guards {
            bank.add_ineq(g.clone());
        }
        let mut finder = RecipeFinder::new(bank);
        let needed = if finder.prove_ineq(&body).is_some() {
            Some(sfact.body.rhs)
        } else {
            finder.relax_diff_ineq(&body).map(|(new_rhs, _)| new_rhs)
        };
        drop(finder);
        bank.facts.truncate(saved_len);
        let needed_rhs = needed?;
        if needed_rhs > relaxed_rhs {
            relaxed_rhs = needed_rhs;
        }
    }
    if relaxed_rhs <= sfact.body.rhs {
        return None;
    }
    let mut relaxed = sfact.clone();
    relaxed.body.rhs = relaxed_rhs;
    let proofs = prove_summary_fact_all_returns(func, mir, &relaxed, return_banks)?;
    Some((relaxed_rhs, proofs))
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
/// Converts a block's `AbsState` plus static type bounds for needed locals into candidate
/// `StateFact`s, filtering `variants` by live/needed locals, deduplicating via sorted sets,
/// and emitting facts only for variables used by checks, guarding branches, and return summaries.
#[allow(clippy::too_many_arguments)]
fn build_block_cert(
    bi: usize,
    st: &AbsState,
    spec_states: &[ConstSpecStates],
    func: &MirFn,
    mir: &MirModule,
    live_locals: &HashSet<MirLocalId>,
    needed_locals: &HashSet<MirLocalId>,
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

    let mut out = BTreeSet::new();
    let mut out_ne = BTreeSet::new();
    append_core_state_facts(core, &[], needed_locals, &mut out, &mut out_ne);

    // Guarded bool facts for live & needed bools: `b == 1` (`-b <= -1`) and `b == 0` (`b <= 0`).
    for (lid, bf) in bools {
        if !live_locals.contains(lid) || !needed_locals.contains(lid) {
            continue;
        }
        let b = BaseVar::place_val(PlacePath::local(lid.0));
        match &bf.if_true {
            None => insert_fact(
                &mut out,
                StateFact::ineq(StateIneq::new([(b.clone(), 1)], 0)),
            ),
            Some(ct) => {
                let g = vec![StateIneq::new([(b.clone(), -1)], -1)];
                append_core_state_facts(ct, &g, needed_locals, &mut out, &mut out_ne);
            }
        }
        match &bf.if_false {
            None => insert_fact(&mut out, StateFact::ineq(StateIneq::new([(b, -1)], -1))),
            Some(cf) => {
                let g = vec![StateIneq::new([(b, 1)], 0)];
                append_core_state_facts(cf, &g, needed_locals, &mut out, &mut out_ne);
            }
        }
    }

    // Guarded variant facts filtered to live & needed locals: `tag(p) == t`.
    append_variant_state_facts(
        variants,
        &[],
        live_locals,
        needed_locals,
        &mut out,
        &mut out_ne,
    );

    // Static type bounds for needed locals (needed because `load_block_bank`
    // starts from a clean bank with only `MAXINT`/`MININT` axioms).
    let mut bounded_locals: BTreeSet<usize> = BTreeSet::new();
    for &lid in needed_locals {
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
            insert_fact(
                &mut out,
                StateFact::eq(StateIneq::new([(cur, 1), (snap, -1)], 0)),
            );
        }
    }

    if bi > 0 {
        append_const_spec_block_facts(bi, spec_states, live_locals, needed_locals, &mut out);
    }

    let facts = out.into_iter().map(|f| f.0).collect();
    let nes = out_ne.into_iter().map(|n| n.0).collect();
    (LinearBlockCert::Live(facts), nes)
}

fn append_variant_state_facts(
    variants: &BTreeMap<PlaceKey, crate::domain::VariantFacts>,
    base_guards: &[StateIneq],
    live_locals: &HashSet<MirLocalId>,
    needed_locals: &HashSet<MirLocalId>,
    out: &mut BTreeSet<OrdStateFact>,
    out_ne: &mut BTreeSet<OrdStateNe>,
) {
    for (pk, vf) in variants {
        let base_id = pk.base_local_id();
        if !live_locals.contains(&base_id) || !needed_locals.contains(&base_id) {
            continue;
        }
        let tag_var = BaseVar::place_tag(conv_place_path(pk));
        for (variant, vs) in &vf.entries {
            let t = variant.tag_value();
            let Some(nt) = t.checked_neg() else {
                continue;
            };
            let mut guards = base_guards.to_vec();
            guards.push(StateIneq::new([(tag_var.clone(), 1)], t));
            guards.push(StateIneq::new([(tag_var.clone(), -1)], nt));
            match vs {
                VariantState::Unreachable => {
                    insert_fact(
                        out,
                        StateFact::guarded(guards, StateIneq::constant(-1), false),
                    );
                }
                VariantState::Reachable(cv) => {
                    append_core_state_facts(cv, &guards, needed_locals, out, out_ne);
                }
            }
        }
    }
}

fn append_const_spec_block_facts(
    bi: usize,
    spec_states: &[ConstSpecStates],
    live_locals: &HashSet<MirLocalId>,
    needed_locals: &HashSet<MirLocalId>,
    out: &mut BTreeSet<OrdStateFact>,
) {
    let mut dummy_ne = BTreeSet::new();
    for (entry_guard, states) in spec_states {
        let Some(st) = states.get(bi) else {
            continue;
        };
        let Some(spec_guards) = entry_spec_state_guards(entry_guard) else {
            continue;
        };
        match st {
            AbsState::Bottom => {
                insert_fact(
                    out,
                    StateFact::guarded(spec_guards, StateIneq::constant(-1), false),
                );
            }
            AbsState::Live { core, variants, .. } => {
                append_core_state_facts(core, &spec_guards, needed_locals, out, &mut dummy_ne);
                append_variant_state_facts(
                    variants,
                    &spec_guards,
                    live_locals,
                    needed_locals,
                    out,
                    &mut dummy_ne,
                );
            }
        }
    }
}

fn entry_spec_state_guards(guard: &EntrySpecGuard) -> Option<Vec<StateIneq>> {
    match guard {
        EntrySpecGuard::ConstArgs(spec_args) => const_arg_state_guards(spec_args),
        EntrySpecGuard::ParamGe {
            param_idx,
            fields,
            leaf,
            min,
        } => {
            let neg_min = min.checked_neg()?;
            let bv = BaseVar::EntryParam {
                param_idx: *param_idx,
                fields: fields.clone(),
                leaf: *leaf,
            };
            Some(vec![StateIneq::new([(bv, -1)], neg_min)])
        }
    }
}

fn const_arg_state_guards(spec_args: &[(usize, i128)]) -> Option<Vec<StateIneq>> {
    let mut guards = Vec::with_capacity(spec_args.len() * 2);
    for &(param_idx, val) in spec_args {
        let neg_val = val.checked_neg()?;
        let bv = BaseVar::EntryParam {
            param_idx,
            fields: Vec::new(),
            leaf: VarLeaf::Value,
        };
        guards.push(StateIneq::new([(bv.clone(), 1)], val));
        guards.push(StateIneq::new([(bv, -1)], neg_val));
    }
    Some(guards)
}

fn append_core_state_facts(
    core: &CoreState,
    guards: &[StateIneq],
    needed: &HashSet<MirLocalId>,
    out: &mut BTreeSet<OrdStateFact>,
    out_ne: &mut BTreeSet<OrdStateNe>,
) {
    for (sym, c) in &core.diseqs_const {
        if sym_needed(sym, needed)
            && let Some(var) = conv_sym(sym)
        {
            out_ne.insert(OrdStateNe(StateNe::new(
                guards.to_vec(),
                StateAtom::Var(var),
                StateAtom::Const(*c),
            )));
        }
    }
    for (u, v) in &core.diseqs_sym {
        if sym_needed(u, needed)
            && sym_needed(v, needed)
            && let (Some(bu), Some(bv)) = (conv_sym(u), conv_sym(v))
        {
            out_ne.insert(OrdStateNe(StateNe::new(
                guards.to_vec(),
                StateAtom::Var(bu),
                StateAtom::Var(bv),
            )));
        }
    }
    for (sym, &iv) in &core.intervals {
        if !sym_needed(sym, needed) {
            continue;
        }
        let Some(var) = conv_sym(sym) else {
            continue;
        };
        append_interval_state_facts(var, iv, guards, out);
    }
    for ((u, v), &c) in &core.diffs {
        if !sym_needed(u, needed) || !sym_needed(v, needed) {
            continue;
        }
        let (Some(bu), Some(bv)) = (conv_sym(u), conv_sym(v)) else {
            continue;
        };
        // Emit `u - v == c` once when both `u - v <= c` and `v - u <= -c` hold.
        if let Some(nc) = c.checked_neg()
            && core.diffs.get(&(v.clone(), u.clone())) == Some(&nc)
        {
            if bu < bv {
                let body = StateIneq::new([(bu, 1), (bv, -1)], c);
                insert_fact(out, StateFact::guarded(guards.to_vec(), body, true));
            }
            continue;
        }
        let body = StateIneq::new([(bu, 1), (bv, -1)], c);
        insert_fact(out, StateFact::guarded(guards.to_vec(), body, false));
    }
    append_core_expr_and_sum_facts(core, guards, needed, out);
}

fn append_core_expr_and_sum_facts(
    core: &CoreState,
    guards: &[StateIneq],
    needed: &HashSet<MirLocalId>,
    out: &mut BTreeSet<OrdStateFact>,
) {
    for ((a, b, c), &bound) in &core.sum_bounds {
        if sym_needed(a, needed)
            && sym_needed(b, needed)
            && sym_needed(c, needed)
            && let (Some(ba), Some(bb), Some(bc)) = (conv_sym(a), conv_sym(b), conv_sym(c))
        {
            let body = StateIneq::new([(ba, 1), (bb, 1), (bc, -1)], bound);
            insert_fact(out, StateFact::guarded(guards.to_vec(), body, false));
        }
    }
    for ((a, b, c_opt, is_lower), &bound) in &core.prod_bounds {
        if sym_needed(a, needed)
            && sym_needed(b, needed)
            && c_opt.as_ref().is_none_or(|c| sym_needed(c, needed))
            && let (Some(ba), Some(bb)) = (conv_sym(a), conv_sym(b))
        {
            let prod_coeff = if *is_lower { -1 } else { 1 };
            let body = match c_opt {
                Some(c) => {
                    let Some(bc) = conv_sym(c) else {
                        continue;
                    };
                    let c_coeff = if *is_lower { 1 } else { -1 };
                    StateIneq::new(
                        [
                            (StateTerm::prod(ba, bb), prod_coeff),
                            (StateTerm::Var(bc), c_coeff),
                        ],
                        bound,
                    )
                }
                None => StateIneq::new([(StateTerm::prod(ba, bb), prod_coeff)], bound),
            };
            insert_fact(out, StateFact::guarded(guards.to_vec(), body, false));
        }
    }
    for (terms, &rhs) in &core.lin_bounds {
        if !terms.iter().all(|(s, _)| sym_needed(s, needed)) {
            continue;
        }
        let converted: Option<Vec<(BaseVar, i128)>> = terms
            .iter()
            .map(|(s, c)| Some((conv_sym(s)?, *c)))
            .collect();
        if let Some(conv_terms) = converted {
            let body = StateIneq::new(conv_terms, rhs);
            insert_fact(out, StateFact::guarded(guards.to_vec(), body, false));
        }
    }
    for ((guard_sym, k, target_sym), &iv) in &core.prefix_bounds {
        if sym_needed(guard_sym, needed)
            && sym_needed(target_sym, needed)
            && let (Some(bg), Some(bt)) = (conv_sym(guard_sym), conv_sym(target_sym))
        {
            let mut pguards = guards.to_vec();
            pguards.push(StateIneq::new([(bg, 1)], *k));
            append_interval_state_facts(bt, iv, &pguards, out);
        }
    }
    for (sym, edef) in &core.expr_defs {
        append_expr_def_fact(sym, edef, guards, needed, out);
    }
}

fn append_expr_def_fact(
    sym: &Sym,
    edef: &ExprDef,
    guards: &[StateIneq],
    needed: &HashSet<MirLocalId>,
    out: &mut BTreeSet<OrdStateFact>,
) {
    if !sym_needed(sym, needed) {
        return;
    }
    let Some(bs) = conv_sym(sym) else {
        return;
    };
    match edef {
        ExprDef::Add(a, b) => {
            if sym_needed(a, needed)
                && sym_needed(b, needed)
                && let (Some(ba), Some(bb)) = (conv_sym(a), conv_sym(b))
            {
                let body = StateIneq::new([(bs, 1), (ba, -1), (bb, -1)], 0);
                insert_fact(out, StateFact::guarded(guards.to_vec(), body, true));
            }
        }
        ExprDef::Sub(a, b) => {
            if sym_needed(a, needed)
                && sym_needed(b, needed)
                && let (Some(ba), Some(bb)) = (conv_sym(a), conv_sym(b))
            {
                let body = StateIneq::new([(bs, 1), (ba, -1), (bb, 1)], 0);
                insert_fact(out, StateFact::guarded(guards.to_vec(), body, true));
            }
        }
        ExprDef::Mul(a, b) => {
            if sym_needed(a, needed)
                && sym_needed(b, needed)
                && let (Some(ba), Some(bb)) = (conv_sym(a), conv_sym(b))
            {
                let body =
                    StateIneq::new([(StateTerm::Var(bs), 1), (StateTerm::prod(ba, bb), -1)], 0);
                insert_fact(out, StateFact::guarded(guards.to_vec(), body, true));
            }
        }
        ExprDef::DivConst(a, k) if *k > 0 => {
            if sym_needed(a, needed)
                && let Some(ba) = conv_sym(a)
            {
                let mut g_pos = guards.to_vec();
                g_pos.push(StateIneq::new([(ba.clone(), -1)], 0));
                insert_fact(
                    out,
                    StateFact::guarded(
                        g_pos.clone(),
                        StateIneq::new([(bs.clone(), *k), (ba.clone(), -1)], 0),
                        false,
                    ),
                );
                insert_fact(
                    out,
                    StateFact::guarded(
                        g_pos,
                        StateIneq::new([(ba.clone(), 1), (bs.clone(), -*k)], *k - 1),
                        false,
                    ),
                );
                let mut g_neg = guards.to_vec();
                g_neg.push(StateIneq::new([(ba.clone(), 1)], 0));
                insert_fact(
                    out,
                    StateFact::guarded(
                        g_neg.clone(),
                        StateIneq::new([(ba.clone(), 1), (bs.clone(), -*k)], 0),
                        false,
                    ),
                );
                insert_fact(
                    out,
                    StateFact::guarded(g_neg, StateIneq::new([(bs, *k), (ba, -1)], *k - 1), false),
                );
            }
        }
        ExprDef::DivConst(..) => {}
    }
}

fn append_interval_state_facts(
    var: BaseVar,
    iv: Interval,
    guards: &[StateIneq],
    out: &mut BTreeSet<OrdStateFact>,
) {
    if let (Some(lo), Some(hi)) = (iv.lo, iv.hi)
        && lo == hi
    {
        let body = StateIneq::new([(var, 1)], lo);
        insert_fact(out, StateFact::guarded(guards.to_vec(), body, true));
        return;
    }
    if let Some(lo) = iv.lo
        && let Some(nl) = lo.checked_neg()
    {
        let body = StateIneq::new([(var.clone(), -1)], nl);
        insert_fact(out, StateFact::guarded(guards.to_vec(), body, false));
    }
    if let Some(hi) = iv.hi {
        let body = StateIneq::new([(var, 1)], hi);
        insert_fact(out, StateFact::guarded(guards.to_vec(), body, false));
    }
}

fn append_type_bounds_state_facts(
    path: &PlacePath,
    ty: &MirType,
    mir: &MirModule,
    depth: usize,
    out: &mut BTreeSet<OrdStateFact>,
) {
    if depth > 16 {
        return;
    }
    match ty {
        MirType::Int(IntKind::Int) => {
            let v = BaseVar::place_val(path.clone());
            insert_fact(
                out,
                StateFact::ineq(StateIneq::new([(v.clone(), -1), (BaseVar::MinInt, 1)], 0)),
            );
            insert_fact(
                out,
                StateFact::ineq(StateIneq::new([(v, 1), (BaseVar::MaxInt, -1)], 0)),
            );
        }
        MirType::Int(kind) => {
            let v = BaseVar::place_val(path.clone());
            if let Some(neg_min) = kind.min_value().checked_neg() {
                insert_fact(
                    out,
                    StateFact::ineq(StateIneq::new([(v.clone(), -1)], neg_min)),
                );
            }
            insert_fact(
                out,
                StateFact::ineq(StateIneq::new([(v, 1)], kind.max_value())),
            );
        }
        MirType::Bool => {
            let v = BaseVar::place_val(path.clone());
            insert_fact(out, StateFact::ineq(StateIneq::new([(v.clone(), -1)], 0)));
            insert_fact(out, StateFact::ineq(StateIneq::new([(v, 1)], 1)));
        }
        MirType::View { .. } | MirType::List { .. } | MirType::String => {
            let len = BaseVar::place_len(path.clone());
            insert_fact(out, StateFact::ineq(StateIneq::new([(len.clone(), -1)], 0)));
            insert_fact(
                out,
                StateFact::ineq(StateIneq::new([(len, 1), (BaseVar::MaxInt, -1)], 0)),
            );
        }
        MirType::Array { len, .. } => {
            if let Ok(n) = i128::try_from(*len) {
                let v = BaseVar::place_len(path.clone());
                insert_fact(out, StateFact::eq(StateIneq::new([(v, 1)], n)));
            }
        }
        MirType::Option(_) | MirType::Result { .. } => {
            let tag = BaseVar::place_tag(path.clone());
            insert_fact(out, StateFact::ineq(StateIneq::new([(tag.clone(), -1)], 0)));
            insert_fact(out, StateFact::ineq(StateIneq::new([(tag, 1)], 1)));
        }
        MirType::Enum(eid) => {
            if let Some(edef) = mir.enums.get(eid.0)
                && !edef.variants.is_empty()
                && let Ok(max_tag) = i128::try_from(edef.variants.len() - 1)
            {
                let tag = BaseVar::place_tag(path.clone());
                insert_fact(out, StateFact::ineq(StateIneq::new([(tag.clone(), -1)], 0)));
                insert_fact(out, StateFact::ineq(StateIneq::new([(tag, 1)], max_tag)));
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

#[derive(Debug, Clone, PartialEq, Eq)]
struct OrdStateFact(StateFact);

impl Ord for OrdStateFact {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_state_ineq_slice(&self.0.guards, &other.0.guards)
            .then_with(|| self.0.is_eq.cmp(&other.0.is_eq))
            .then_with(|| cmp_state_ineq(&self.0.body, &other.0.body))
    }
}

impl PartialOrd for OrdStateFact {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct OrdStateNe(StateNe);

impl Ord for OrdStateNe {
    fn cmp(&self, other: &Self) -> Ordering {
        cmp_state_ineq_slice(&self.0.guards, &other.0.guards)
            .then_with(|| cmp_state_atom(&self.0.lhs, &other.0.lhs))
            .then_with(|| cmp_state_atom(&self.0.rhs, &other.0.rhs))
    }
}

impl PartialOrd for OrdStateNe {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn cmp_state_ineq(a: &StateIneq, b: &StateIneq) -> Ordering {
    a.rhs.cmp(&b.rhs).then_with(|| a.terms.cmp(&b.terms))
}

fn cmp_state_ineq_slice(a: &[StateIneq], b: &[StateIneq]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| {
        for (x, y) in a.iter().zip(b) {
            let ord = cmp_state_ineq(x, y);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        Ordering::Equal
    })
}

fn cmp_state_atom(a: &StateAtom, b: &StateAtom) -> Ordering {
    match (a, b) {
        (StateAtom::Var(x), StateAtom::Var(y)) => x.cmp(y),
        (StateAtom::Const(x), StateAtom::Const(y)) => x.cmp(y),
        (StateAtom::Var(_), StateAtom::Const(_)) => Ordering::Less,
        (StateAtom::Const(_), StateAtom::Var(_)) => Ordering::Greater,
    }
}

fn insert_fact(out: &mut BTreeSet<OrdStateFact>, sf: StateFact) {
    out.insert(OrdStateFact(sf));
}

fn sym_needed(sym: &Sym, needed: &HashSet<MirLocalId>) -> bool {
    match sym {
        Sym::Place(pk)
        | Sym::Len(pk)
        | Sym::Tag(pk)
        | Sym::Payload { place: pk, .. }
        | Sym::ElemLen { root: pk, .. } => needed.contains(&pk.base_local_id()),
        Sym::EntryParam { .. } | Sym::MaxInt | Sym::MinInt => true,
        Sym::CallPre { .. } => false,
    }
}

fn sym_local(sym: &Sym) -> Option<MirLocalId> {
    match sym {
        Sym::Place(pk)
        | Sym::Len(pk)
        | Sym::Tag(pk)
        | Sym::Payload { place: pk, .. }
        | Sym::ElemLen { root: pk, .. } => Some(pk.base_local_id()),
        Sym::EntryParam { .. } | Sym::CallPre { .. } | Sym::MaxInt | Sym::MinInt => None,
    }
}

fn single_missing_bridge(
    locals: impl IntoIterator<Item = Option<MirLocalId>>,
    needed: &HashSet<MirLocalId>,
) -> Option<MirLocalId> {
    let mut missing: Option<MirLocalId> = None;
    let mut missing_count = 0usize;
    let mut needed_count = 0usize;
    for id in locals.into_iter().flatten() {
        if needed.contains(&id) {
            needed_count += 1;
        } else if missing != Some(id) {
            missing = Some(id);
            missing_count += 1;
        }
    }
    if needed_count >= 2 && missing_count == 1 {
        missing
    } else {
        None
    }
}

/// Keeps the variables that show a proved sum or product cannot overflow: `a` for `b + 1`
/// when `b < a`, or `n` for `b * 10` when `10 * b <= n`. Only that proof needs them, and
/// neither the check nor a branch names them.
fn add_overflow_witnesses(bb: &BasicBlock, core: &CoreState, needed: &mut HashSet<MirLocalId>) {
    for stmt in &bb.stmts {
        let MirStmt::Check { fact, .. } = stmt else {
            continue;
        };
        let CheckFact::ArithNoOverflow {
            op: BinaryOp::Add | BinaryOp::Mul,
            lhs,
            rhs,
            ..
        } = fact.as_ref()
        else {
            continue;
        };
        if !is_certifiable_check(stmt) {
            continue;
        }
        for op in [lhs, rhs] {
            let (Operand::Copy(place) | Operand::Move(place)) = op else {
                continue;
            };
            let Some(sym) = PlaceKey::from_place(place).map(Sym::Place) else {
                continue;
            };
            if core.intervals.get(&sym).is_some_and(|iv| iv.hi.is_some()) {
                continue;
            }
            let above: Vec<MirLocalId> = core
                .diffs
                .iter()
                .filter(|((low, _), bound)| *low == sym && **bound < 0)
                .filter_map(|((_, high), _)| sym_local(high))
                .collect();
            if !above.iter().any(|id| needed.contains(id)) {
                needed.extend(above.first());
            }
            for terms in core.lin_bounds.keys() {
                let limits_sym = terms.iter().any(|(s, c)| *s == sym && *c > 0);
                if limits_sym && terms.iter().any(|(_, c)| *c < 0) {
                    needed.extend(terms.iter().filter_map(|(s, _)| sym_local(s)));
                }
            }
        }
    }
}

/// Keeps a single bridge variable from a non-closed `sum_bounds` or `lin_bounds` fact
/// when the other variables are already needed and `core.diffs` links the bridge to a
/// needed variable (e.g. `delta <= cnt - 1` + `cnt + off - n <= 0`, or `lo <= mid` +
/// `hi - lo - _tm0 <= 0`).
fn expand_needed_bridges(core: &CoreState, needed: &mut HashSet<MirLocalId>) {
    let mut bridges = Vec::new();
    let is_linked_to_needed = |id: MirLocalId| {
        core.diffs.keys().any(|(u, v)| {
            (sym_local(u) == Some(id)
                && sym_local(v).is_some_and(|w| w != id && needed.contains(&w)))
                || (sym_local(v) == Some(id)
                    && sym_local(u).is_some_and(|w| w != id && needed.contains(&w)))
        })
    };
    for (a, b, c) in core.sum_bounds.keys() {
        let locals = [sym_local(a), sym_local(b), sym_local(c)];
        if let Some(id) = single_missing_bridge(locals, needed)
            && is_linked_to_needed(id)
        {
            bridges.push(id);
        }
    }
    for (a, b, c_opt, _) in core.prod_bounds.keys() {
        let locals = [
            sym_local(a),
            sym_local(b),
            c_opt.as_ref().and_then(sym_local),
        ];
        if let Some(id) = single_missing_bridge(locals, needed)
            && is_linked_to_needed(id)
        {
            bridges.push(id);
        }
    }
    for terms in core.lin_bounds.keys() {
        if let Some(id) = single_missing_bridge(terms.iter().map(|(s, _)| sym_local(s)), needed)
            && is_linked_to_needed(id)
        {
            bridges.push(id);
        }
    }
    needed.extend(bridges);
}

/// Backward dataflow over `func`: returns per-block locals used (directly or transitively)
/// by certifiable checks, branches guarding checks/dead blocks/return summaries, and return
/// summaries themselves.
fn compute_needed_locals(
    func: &MirFn,
    in_states: &[AbsState],
    candidate_summary: Option<&LinearSummary>,
    sums: &SummaryLookup<'_>,
) -> Vec<HashSet<MirLocalId>> {
    let (summary_needs_ret, summary_param_locals) =
        collect_summary_needed_locals(func, candidate_summary);
    let reaches_goal = compute_blocks_reaching_goal(
        func,
        in_states,
        summary_needs_ret || !summary_param_locals.is_empty(),
    );

    let n = func.blocks.len();
    let mut order = crate::analyze::qualify::cfg_rpo_blocks(func);
    order.reverse();
    let mut needed_in: Vec<HashSet<MirLocalId>> = vec![HashSet::new(); n];
    loop {
        let mut changed = false;
        for &bi in &order {
            let bb = &func.blocks[bi];
            let mut needed = HashSet::new();
            match &bb.terminator {
                Terminator::Goto(t) => needed.extend(&needed_in[t.0]),
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    ..
                } => {
                    needed.extend(&needed_in[then_bb.0]);
                    needed.extend(&needed_in[else_bb.0]);
                    if reaches_goal[then_bb.0] || reaches_goal[else_bb.0] {
                        collect_op_locals(cond, &mut needed);
                    }
                }
                Terminator::Return(ret_op) => {
                    needed.extend(&summary_param_locals);
                    if summary_needs_ret && let Some(op) = ret_op {
                        collect_op_locals(op, &mut needed);
                    }
                }
                Terminator::Unreachable => {}
            }
            for stmt in bb.stmts.iter().rev() {
                step_needed_stmt(stmt, reaches_goal[bi], sums, &mut needed);
            }
            if let Some(AbsState::Live { core, .. }) = in_states.get(bi) {
                add_overflow_witnesses(bb, core, &mut needed);
                expand_needed_bridges(core, &mut needed);
            }
            if needed != needed_in[bi] {
                needed_in[bi] = needed;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    needed_in
}

fn collect_summary_needed_locals(
    func: &MirFn,
    candidate_summary: Option<&LinearSummary>,
) -> (bool, HashSet<MirLocalId>) {
    let mut needs_ret = false;
    let mut params = HashSet::new();
    let Some(LinearSummary::Live { post, .. }) = candidate_summary else {
        return (false, params);
    };
    for sf in post {
        let all_vars = sf
            .guards
            .iter()
            .flat_map(|g| g.terms.keys())
            .chain(sf.body.terms.keys());
        for sv in all_vars {
            match sv {
                SummaryVar::Ret { .. } | SummaryVar::RetPayload { .. } => needs_ret = true,
                SummaryVar::ParamPre { param_idx, .. }
                | SummaryVar::ParamPost { param_idx, .. } => {
                    if let Some(&pid) = func.params.get(*param_idx) {
                        params.insert(pid);
                    }
                }
                SummaryVar::MinInt | SummaryVar::MaxInt => {}
            }
        }
    }
    (needs_ret, params)
}

fn compute_blocks_reaching_goal(
    func: &MirFn,
    in_states: &[AbsState],
    has_summary: bool,
) -> Vec<bool> {
    let n = func.blocks.len();
    let mut reaches = vec![false; n];
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut queue = std::collections::VecDeque::new();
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
        let has_goal = matches!(in_states.get(bi), Some(AbsState::Bottom))
            || matches!(bb.terminator, Terminator::Unreachable)
            || (has_summary && matches!(bb.terminator, Terminator::Return(_)))
            || bb.stmts.iter().any(is_certifiable_check);
        if has_goal {
            reaches[bi] = true;
            queue.push_back(bi);
        }
    }
    while let Some(bi) = queue.pop_front() {
        for &p in &preds[bi] {
            if !reaches[p] {
                reaches[p] = true;
                queue.push_back(p);
            }
        }
    }
    reaches
}

fn step_needed_opaque_call(
    dest: Option<&Place>,
    callee: Option<&Operand>,
    args: &[Operand],
    needed: &mut HashSet<MirLocalId>,
) {
    let dest_needed = dest
        .and_then(place_base_local)
        .is_some_and(|id| needed.contains(&id));
    let arg_mut_needed = args.iter().any(|a| {
        matches!(a, Operand::AddrOf(p) if place_base_local(p).is_some_and(|id| needed.contains(&id)))
    });
    if dest_needed || arg_mut_needed {
        if let Some(d) = dest {
            kill_or_keep_place(d, needed);
        }
        if let Some(c) = callee {
            collect_op_locals(c, needed);
        }
        for a in args {
            collect_op_locals(a, needed);
        }
    }
}

fn step_needed_stmt(
    stmt: &MirStmt,
    block_reaches_goal: bool,
    sums: &SummaryLookup<'_>,
    needed: &mut HashSet<MirLocalId>,
) {
    match stmt {
        MirStmt::Check { fact, .. } => {
            if is_certifiable_check(stmt) {
                collect_fact_locals(fact, needed);
            } else {
                let mut fl = HashSet::new();
                collect_fact_locals(fact, &mut fl);
                let refines_branch =
                    block_reaches_goal && matches!(fact.as_ref(), CheckFact::Assert { .. });
                if refines_branch || fl.iter().any(|l| needed.contains(l)) {
                    needed.extend(fl);
                }
            }
        }
        MirStmt::Assign { place, rvalue, .. } => {
            if place_base_local(place).is_some_and(|id| needed.contains(&id)) {
                kill_or_keep_place(place, needed);
                collect_rv_locals(rvalue, needed);
            }
        }
        MirStmt::Call {
            callee, dest, args, ..
        } => {
            let dest_needed = dest
                .as_ref()
                .and_then(place_base_local)
                .is_some_and(|id| needed.contains(&id));
            let arg_mut_needed = args.iter().any(|a| {
                matches!(a, Operand::AddrOf(p) if place_base_local(p).is_some_and(|id| needed.contains(&id)))
            });
            let dead_sum = matches!(sums.get(callee.0), Some(LinearSummary::Dead));
            if dest_needed || arg_mut_needed || dead_sum {
                if let Some(d) = dest {
                    kill_or_keep_place(d, needed);
                }
                for a in args {
                    collect_op_locals(a, needed);
                }
            }
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => step_needed_opaque_call(dest.as_ref(), Some(callee), args, needed),
        MirStmt::ConceptCall { dest, args, .. } => {
            step_needed_opaque_call(dest.as_ref(), None, args, needed);
        }
        MirStmt::ListPush { place, value, .. }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            if place_base_local(place).is_some_and(|id| needed.contains(&id)) {
                collect_pl_locals(place, needed);
                collect_op_locals(value, needed);
            }
        }
        MirStmt::ListInsert {
            place,
            index,
            value,
            ..
        } => {
            if place_base_local(place).is_some_and(|id| needed.contains(&id)) {
                collect_pl_locals(place, needed);
                collect_op_locals(index, needed);
                collect_op_locals(value, needed);
            }
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            if place_base_local(place).is_some_and(|id| needed.contains(&id)) {
                collect_pl_locals(place, needed);
                collect_op_locals(new_len, needed);
            }
        }
        MirStmt::ListReserve { place, cap, .. } => {
            if place_base_local(place).is_some_and(|id| needed.contains(&id)) {
                collect_pl_locals(place, needed);
                collect_op_locals(cap, needed);
            }
        }
        MirStmt::Swap { a, b, .. } => {
            if place_base_local(a).is_some_and(|id| needed.contains(&id)) {
                collect_pl_locals(a, needed);
                collect_pl_locals(b, needed);
            }
        }
        MirStmt::ListClear { .. }
        | MirStmt::Print { .. }
        | MirStmt::Drop { .. }
        | MirStmt::ContextPush { .. }
        | MirStmt::ContextPop { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::RefMakeMutEnd { .. }
        | MirStmt::LiveEnd { .. }
        | MirStmt::RawWrite { .. } => {}
    }
}

fn place_base_local(p: &Place) -> Option<MirLocalId> {
    match p.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(id),
        PlaceBase::Global(_) => None,
    }
}

fn kill_or_keep_place(place: &Place, needed: &mut HashSet<MirLocalId>) {
    if place.projections.is_empty()
        && let PlaceBase::Local(id) = place.base
    {
        needed.remove(&id);
    } else {
        collect_pl_locals(place, needed);
    }
}

fn collect_pl_locals(p: &Place, out: &mut HashSet<MirLocalId>) {
    p.visit_locals(&mut |id| {
        out.insert(id);
    });
}

fn collect_op_locals(op: &Operand, out: &mut HashSet<MirLocalId>) {
    op.visit_locals(&mut |id| {
        out.insert(id);
    });
}

fn collect_rv_locals(rv: &Rvalue, out: &mut HashSet<MirLocalId>) {
    rv.visit_locals(&mut |id| {
        out.insert(id);
    });
}

fn collect_fact_locals(fact: &CheckFact, out: &mut HashSet<MirLocalId>) {
    fact.visit_locals(false, &mut |id| {
        out.insert(id);
    });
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
    for (terms, &rhs) in &sf.lin_bounds {
        let body = SummaryIneq::new(terms.iter().map(|(s, c)| (conv_sum_sym(s), *c)), rhs);
        if !body.terms.is_empty() {
            out.push(SummaryFact {
                guards: guards.to_vec(),
                body,
                is_eq: false,
            });
        }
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
        Sym::ElemLen { root, steps } => BaseVar::ElemLen {
            root: conv_place_path(root),
            steps: steps.clone(),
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
        Sym::MaxInt => BaseVar::MaxInt,
        Sym::MinInt => BaseVar::MinInt,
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
