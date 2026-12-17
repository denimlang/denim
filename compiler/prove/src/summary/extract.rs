//! Postcondition extraction from post-fixpoint return states.

use std::collections::{BTreeMap, BTreeSet};

use denim_mir::{
    AssertOrigin, BinaryOp, CheckFact, MirConstInit, MirFn, MirLocalId, MirStmt, MirType, Operand,
    PlaceBase, Rvalue, Terminator,
};

use crate::analyze::transfer_stmt;
use crate::check::eval_operand;
use crate::domain::{
    AbsState, BoolFacts, CoreState, FnEnv, Interval, PayloadVariant, PlaceBaseKey, PlaceKey, Sym,
    SymLeaf, VariantFacts, VariantState, variants_of_type,
};

use super::effects::{compute_mut_writes, find_mutated_value_params};
use super::{
    BoolSummary, FnSummary, InferredNeed, MAX_SUMMARY_DIFFS, ParamWriteEffect, ReachableSummary,
    SumSym, SummaryFacts, VariantSummary, collect_type_leaves, sum_sym_mir_type,
    sum_sym_type_bounds,
};

struct ReturnExtractCtx<'a> {
    func: &'a MirFn,
    param_is_mut: &'a [bool],
    mut_writes: &'a [ParamWriteEffect],
    mutated_val_params: &'a BTreeSet<MirLocalId>,
    needs: &'a [InferredNeed],
    env: &'a FnEnv<'a>,
}

struct ReturnPathOut {
    post_map: BTreeMap<Sym, Vec<SumSym>>,
    const_ret_iv: Option<(SumSym, Interval)>,
    ret_variants: BTreeMap<PayloadVariant, VariantSummary>,
    ret_bool: Option<BoolSummary>,
}

/// Extracts a sound `FnSummary` from the post-fixpoint states of `func`.
#[must_use]
pub fn extract_fn_summary(
    func: &MirFn,
    in_states: &[AbsState],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
    needs: Vec<InferredNeed>,
) -> FnSummary {
    let mut_writes = compute_mut_writes(func, env.module, summaries);
    let param_is_mut: Vec<bool> = func
        .params
        .iter()
        .map(|pid| matches!(func.locals[pid.0].ty, MirType::Ptr(_)))
        .collect();
    let mutated_val_params = find_mutated_value_params(func, env);
    let ctx = ReturnExtractCtx {
        func,
        param_is_mut: &param_is_mut,
        mut_writes: &mut_writes,
        mutated_val_params: &mutated_val_params,
        needs: &needs,
        env,
    };

    let mut combined: Option<FnSummary> = None;

    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        let Terminator::Return(opt_ret) = &bb.terminator else {
            continue;
        };
        let mut state = in_states[bb_idx].clone();
        if state.is_bottom() {
            continue;
        }
        let mut promised_list_diffs: BTreeMap<(SumSym, SumSym), i128> = BTreeMap::new();
        for (stmt_idx, stmt) in bb.stmts.iter().enumerate() {
            if func.vis_pub
                && let AbsState::Live { core, .. } = &state
                && let MirStmt::Check { fact, .. } = stmt
                && let CheckFact::Assert {
                    cond,
                    origin: AssertOrigin::CalleePromise { .. },
                    ..
                } = fact.as_ref()
            {
                record_promised_list_diffs(
                    &ctx,
                    &bb.stmts[..stmt_idx],
                    cond,
                    core,
                    &mut promised_list_diffs,
                );
            }
            transfer_stmt(&mut state, stmt, env, summaries);
            if state.is_bottom() {
                break;
            }
        }
        let AbsState::Live {
            core,
            bools,
            variants,
        } = state
        else {
            continue;
        };

        let path_sum = extract_return_path_summary(
            &ctx,
            opt_ret.as_ref(),
            &core,
            &bools,
            &variants,
            &promised_list_diffs,
        );
        combined = Some(match combined {
            None => path_sum,
            Some(prev) => prev.join(&path_sum, func, env.module),
        });
    }

    combined.unwrap_or(FnSummary::Bottom)
}

fn extract_return_path_summary(
    ctx: &ReturnExtractCtx<'_>,
    opt_ret: Option<&Operand>,
    core: &CoreState,
    bools: &BTreeMap<MirLocalId, BoolFacts>,
    variants: &BTreeMap<PlaceKey, VariantFacts>,
    promised_list_diffs: &BTreeMap<(SumSym, SumSym), i128>,
) -> FnSummary {
    let base_map = build_param_sym_map(ctx);
    let mut out = ReturnPathOut {
        post_map: base_map.clone(),
        const_ret_iv: None,
        ret_variants: BTreeMap::new(),
        ret_bool: None,
    };

    if let Some(ret_op) = opt_ret {
        map_return_operand(ctx, ret_op, core, bools, variants, &base_map, &mut out);
    }

    let mut post_facts = extract_facts_from_core(core, &out.post_map, ctx.func, ctx.env);
    if let Some((ret_sum, iv)) = out.const_ret_iv {
        materialize_const_ret_facts(ctx, core, &base_map, ret_sum, iv, &mut post_facts);
    }
    if ctx.func.vis_pub {
        restrict_pub_list_post_facts(ctx, &mut post_facts, promised_list_diffs);
    }

    FnSummary::Reachable(Box::new(ReachableSummary {
        param_is_mut: ctx.param_is_mut.to_vec(),
        mut_writes: ctx.mut_writes.to_vec(),
        post_facts,
        ret_variants: out.ret_variants,
        ret_bool: out.ret_bool,
        needs: ctx.needs.to_vec(),
        const_specs: BTreeMap::new(),
        guarded_shrinks: std::collections::BTreeSet::new(),
    }))
}

fn map_return_operand(
    ctx: &ReturnExtractCtx<'_>,
    ret_op: &Operand,
    core: &CoreState,
    bools: &BTreeMap<MirLocalId, BoolFacts>,
    variants: &BTreeMap<PlaceKey, VariantFacts>,
    base_map: &BTreeMap<Sym, Vec<SumSym>>,
    out: &mut ReturnPathOut,
) {
    match &ctx.func.return_type {
        MirType::Int(_) => {
            let v = eval_operand(core, ret_op, ctx.env);
            let ret_sum = SumSym::Ret {
                fields: Vec::new(),
                leaf: SymLeaf::Value,
            };
            if let Some(rsym) = v.sym {
                out.post_map.entry(rsym).or_default().push(ret_sum);
            } else {
                out.const_ret_iv = Some((ret_sum, v.iv));
            }
        }
        MirType::View { .. } | MirType::List { .. } | MirType::String => {
            let ret_sum = SumSym::Ret {
                fields: Vec::new(),
                leaf: SymLeaf::Len,
            };
            match ret_op {
                Operand::Copy(p) | Operand::Move(p) => {
                    if let Some(pk) = PlaceKey::from_place(p) {
                        out.post_map.entry(Sym::Len(pk)).or_default().push(ret_sum);
                    }
                }
                Operand::ConstString(s) => {
                    out.const_ret_iv = Some((
                        ret_sum,
                        Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
                    ));
                }
                Operand::ConstRef(cid) => {
                    if let Some(c) = ctx.env.module.consts.get(cid.0)
                        && let MirConstInit::String(s) = &c.init
                    {
                        out.const_ret_iv = Some((
                            ret_sum,
                            Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
                        ));
                    }
                }
                _ => {}
            }
        }
        MirType::Struct(_) => {
            if let Operand::Copy(p) | Operand::Move(p) = ret_op
                && let Some(ret_pk) = PlaceKey::from_place(p)
            {
                let mut leaves = Vec::new();
                let mut prefix = Vec::new();
                collect_type_leaves(
                    &ctx.func.return_type,
                    ctx.env.module,
                    &mut prefix,
                    0,
                    &mut leaves,
                );
                for (fields, leaf) in leaves {
                    let mut fpk = ret_pk.clone();
                    fpk.fields.extend_from_slice(&fields);
                    out.post_map
                        .entry(Sym::from_place_leaf(fpk, leaf))
                        .or_default()
                        .push(SumSym::Ret { fields, leaf });
                }
            }
        }
        MirType::Option(_) | MirType::Result { .. } | MirType::Enum(_) => {
            if let Operand::Copy(p) | Operand::Move(p) = ret_op
                && let Some(ret_pk) = PlaceKey::from_place(p)
            {
                map_return_tagged(ctx, &ret_pk, core, variants, base_map, out);
            }
        }
        MirType::Bool if !ctx.env.module.is_custom_eq_fn(ctx.func.id) => {
            out.ret_bool = Some(extract_bool_summary(
                ret_op, core, bools, base_map, ctx.func, ctx.env,
            ));
        }
        _ => {}
    }
}

fn map_return_tagged(
    ctx: &ReturnExtractCtx<'_>,
    ret_pk: &PlaceKey,
    core: &CoreState,
    variants: &BTreeMap<PlaceKey, VariantFacts>,
    base_map: &BTreeMap<Sym, Vec<SumSym>>,
    out: &mut ReturnPathOut,
) {
    let tag_sym = Sym::Tag(ret_pk.clone());
    out.post_map
        .entry(tag_sym.clone())
        .or_default()
        .push(SumSym::Ret {
            fields: Vec::new(),
            leaf: SymLeaf::Tag,
        });
    let tag_iv = core.interval_of(&tag_sym, ctx.env);
    let vf = variants.get(ret_pk);
    for v in variants_of_type(&ctx.func.return_type, ctx.env.module) {
        let tv = v.tag_value();
        if !tag_iv.contains(tv) || core.knows_neq_const(&tag_sym, tv, ctx.env) {
            out.ret_variants.insert(v, VariantSummary::Unreachable);
            continue;
        }
        match vf.and_then(|f| f.entries.get(&v)) {
            Some(VariantState::Unreachable) => {
                out.ret_variants.insert(v, VariantSummary::Unreachable);
            }
            Some(VariantState::Reachable(vc)) => {
                let vfacts =
                    extract_variant_payload_facts(ret_pk, v, vc, core, base_map, ctx.func, ctx.env);
                if !vfacts.is_empty() {
                    out.ret_variants
                        .insert(v, VariantSummary::Reachable(vfacts));
                }
            }
            None => {}
        }
    }
}

fn materialize_const_ret_facts(
    ctx: &ReturnExtractCtx<'_>,
    core: &CoreState,
    base_map: &BTreeMap<Sym, Vec<SumSym>>,
    ret_sum: SumSym,
    iv: Interval,
    post_facts: &mut SummaryFacts,
) {
    if iv != sum_sym_type_bounds(&ret_sum, ctx.func, ctx.env.module) {
        post_facts.intervals.insert(ret_sum.clone(), iv);
    }
    for (sym, sums) in base_map {
        let oiv = core.interval_of(sym, ctx.env);
        for ssum in sums {
            if post_facts.diffs.len() >= MAX_SUMMARY_DIFFS {
                break;
            }
            if let (Some(rh), Some(ol)) = (iv.hi, oiv.lo)
                && let Some(d) = rh.checked_sub(ol)
            {
                post_facts.diffs.insert((ret_sum.clone(), ssum.clone()), d);
            }
            if let (Some(oh), Some(rl)) = (oiv.hi, iv.lo)
                && let Some(d) = oh.checked_sub(rl)
            {
                post_facts.diffs.insert((ssum.clone(), ret_sum.clone()), d);
            }
        }
    }
}

fn build_param_sym_map(ctx: &ReturnExtractCtx<'_>) -> BTreeMap<Sym, Vec<SumSym>> {
    let mut map: BTreeMap<Sym, Vec<SumSym>> = BTreeMap::new();
    for (pidx, &pid) in ctx.func.params.iter().enumerate() {
        let loc = &ctx.func.locals[pid.0];
        let pointee_ty = match &loc.ty {
            MirType::Ptr(inner) => inner.as_ref(),
            other => other,
        };
        let mut leaves = Vec::new();
        let mut prefix = Vec::new();
        collect_type_leaves(pointee_ty, ctx.env.module, &mut prefix, 0, &mut leaves);

        let is_mut = ctx.param_is_mut[pidx];
        for (fields, leaf) in leaves {
            let pre_sum = SumSym::ParamPre {
                param_idx: pidx,
                fields: fields.clone(),
                leaf,
            };
            if is_mut {
                let entry_sym = Sym::EntryParam {
                    param_idx: pidx,
                    fields: fields.clone(),
                    leaf,
                };
                map.entry(entry_sym).or_default().push(pre_sum);

                if ctx.mut_writes[pidx] != ParamWriteEffect::Unchanged {
                    let pk = PlaceKey {
                        base: PlaceBaseKey::Deref(pid.0),
                        fields: fields.clone(),
                    };
                    map.entry(Sym::from_place_leaf(pk, leaf)).or_default().push(
                        SumSym::ParamPost {
                            param_idx: pidx,
                            fields,
                            leaf,
                        },
                    );
                }
            } else if ctx.mutated_val_params.contains(&pid) {
                let entry_sym = Sym::EntryParam {
                    param_idx: pidx,
                    fields,
                    leaf,
                };
                map.entry(entry_sym).or_default().push(pre_sum);
            } else {
                let pk = PlaceKey {
                    base: PlaceBaseKey::Local(pid.0),
                    fields,
                };
                map.entry(Sym::from_place_leaf(pk, leaf))
                    .or_default()
                    .push(pre_sum);
            }
        }
    }
    map
}

fn extract_facts_from_core(
    core: &CoreState,
    sym_map: &BTreeMap<Sym, Vec<SumSym>>,
    func: &MirFn,
    env: &FnEnv<'_>,
) -> SummaryFacts {
    let mut facts = SummaryFacts::default();
    let entries: Vec<(&Sym, &Vec<SumSym>)> = sym_map.iter().collect();

    for &(sym, sums) in &entries {
        let iv = core.interval_of(sym, env);
        for ssum in sums {
            if iv != sum_sym_type_bounds(ssum, func, env.module) {
                facts.intervals.insert(ssum.clone(), iv);
            }
        }
        for (ds, c) in &core.diseqs_const {
            if ds == sym {
                for ssum in sums {
                    if facts.interval_of(ssum, func, env.module).contains(*c) {
                        facts.diseqs_const.insert((ssum.clone(), *c));
                    }
                }
            }
        }
    }

    for &(sa, sums_a) in &entries {
        for &(sb, sums_b) in &entries {
            if sa == sb {
                for ua in sums_a {
                    for ub in sums_b {
                        if ua != ub && facts.diffs.len() < MAX_SUMMARY_DIFFS {
                            facts.diffs.insert((ua.clone(), ub.clone()), 0);
                        }
                    }
                }
                continue;
            }
            let Some(bound) = core.diff_bound(sa, sb, env) else {
                continue;
            };
            let is_explicit = core.diffs.contains_key(&(sa.clone(), sb.clone()));
            for ua in sums_a {
                for ub in sums_b {
                    if ua == ub || facts.diffs.len() >= MAX_SUMMARY_DIFFS {
                        continue;
                    }
                    let involves_out = matches!(
                        ua,
                        SumSym::Ret { .. } | SumSym::RetPayload { .. } | SumSym::ParamPost { .. }
                    ) || matches!(
                        ub,
                        SumSym::Ret { .. } | SumSym::RetPayload { .. } | SumSym::ParamPost { .. }
                    );
                    if !involves_out && !is_explicit {
                        continue;
                    }
                    let iva = facts.interval_of(ua, func, env.module);
                    let ivb = facts.interval_of(ub, func, env.module);
                    let iv_implied = iva.hi.zip(ivb.lo).and_then(|(ah, bl)| ah.checked_sub(bl));
                    if is_explicit || iv_implied.is_none_or(|imp| bound < imp) {
                        insert_tighter_diff(&mut facts, ua.clone(), ub.clone(), bound);
                    }
                }
            }
        }
    }

    extract_lin_bounds_from_core(core, sym_map, &mut facts);

    facts
}

fn extract_lin_bounds_from_core(
    core: &CoreState,
    sym_map: &BTreeMap<Sym, Vec<SumSym>>,
    facts: &mut SummaryFacts,
) {
    for (terms, &rhs) in &core.lin_bounds {
        if facts.lin_bounds.len() >= MAX_SUMMARY_DIFFS {
            break;
        }
        let mut mapped_terms: BTreeMap<SumSym, i128> = BTreeMap::new();
        let mut all_mapped = !terms.is_empty();
        for (sym, coeff) in terms {
            let Some(sums) = sym_map.get(sym) else {
                all_mapped = false;
                break;
            };
            let Some(ssum) = sums
                .iter()
                .find(|s| matches!(s, SumSym::ParamPre { .. }))
                .or_else(|| sums.first())
            else {
                all_mapped = false;
                break;
            };
            let next = mapped_terms
                .get(ssum)
                .copied()
                .unwrap_or(0)
                .checked_add(*coeff);
            let Some(next) = next else {
                all_mapped = false;
                break;
            };
            if next == 0 {
                mapped_terms.remove(ssum);
            } else {
                mapped_terms.insert(ssum.clone(), next);
            }
        }
        if all_mapped && !mapped_terms.is_empty() {
            let key: Vec<(SumSym, i128)> = mapped_terms.into_iter().collect();
            facts
                .lin_bounds
                .entry(key)
                .and_modify(|cur| *cur = (*cur).min(rhs))
                .or_insert(rhs);
        }
    }
}

fn insert_tighter_diff(facts: &mut SummaryFacts, u: SumSym, v: SumSym, bound: i128) {
    if facts.diffs.len() >= MAX_SUMMARY_DIFFS {
        return;
    }
    let key = (u, v);
    if !facts.diffs.get(&key).is_some_and(|&old| old <= bound) {
        facts.diffs.insert(key, bound);
    }
}

fn min_opt_i128(a: Option<i128>, b: Option<i128>) -> Option<i128> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.min(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

fn collect_variant_payload_map(
    ret_pk: &PlaceKey,
    variant: PayloadVariant,
    vc: &CoreState,
) -> BTreeMap<Sym, SumSym> {
    let matches_target = |s: &Sym| matches!(s, Sym::Payload { place, variant: v, .. } if place == ret_pk && *v == variant);
    let mut payload_syms: BTreeSet<Sym> = BTreeSet::new();
    for s in vc.intervals.keys() {
        if matches_target(s) {
            payload_syms.insert(s.clone());
        }
    }
    for (u, v) in vc.diffs.keys() {
        if matches_target(u) {
            payload_syms.insert(u.clone());
        }
        if matches_target(v) {
            payload_syms.insert(v.clone());
        }
    }
    for (s, _) in &vc.diseqs_const {
        if matches_target(s) {
            payload_syms.insert(s.clone());
        }
    }

    let mut payload_map = BTreeMap::new();
    for ps in payload_syms {
        if let Sym::Payload {
            field_idx,
            subfields,
            leaf,
            ..
        } = &ps
        {
            payload_map.insert(
                ps.clone(),
                SumSym::RetPayload {
                    variant,
                    field_idx: *field_idx,
                    subfields: subfields.clone(),
                    leaf: *leaf,
                },
            );
        }
    }
    payload_map
}

fn extract_variant_payload_facts(
    ret_pk: &PlaceKey,
    variant: PayloadVariant,
    vc: &CoreState,
    ret_core: &CoreState,
    base_map: &BTreeMap<Sym, Vec<SumSym>>,
    func: &MirFn,
    env: &FnEnv<'_>,
) -> SummaryFacts {
    let mut facts = SummaryFacts::default();
    let payload_map = collect_variant_payload_map(ret_pk, variant, vc);

    for (ps, psum) in &payload_map {
        let iv = vc.interval_of(ps, env);
        if iv != sum_sym_type_bounds(psum, func, env.module) {
            facts.intervals.insert(psum.clone(), iv);
        }
        for (ds, c) in &vc.diseqs_const {
            if ds == ps && facts.interval_of(psum, func, env.module).contains(*c) {
                facts.diseqs_const.insert((psum.clone(), *c));
            }
        }
    }

    for (ps, psum) in &payload_map {
        let piv = vc.interval_of(ps, env);
        for (bsym, bsums) in base_map {
            let biv = ret_core.interval_of(bsym, env);
            let fwd = min_opt_i128(
                vc.diffs.get(&(ps.clone(), bsym.clone())).copied(),
                piv.hi.zip(biv.lo).and_then(|(ph, bl)| ph.checked_sub(bl)),
            );
            if let Some(c) = fwd {
                for bsum in bsums {
                    insert_tighter_diff(&mut facts, psum.clone(), bsum.clone(), c);
                }
            }
            let rev = min_opt_i128(
                vc.diffs.get(&(bsym.clone(), ps.clone())).copied(),
                biv.hi.zip(piv.lo).and_then(|(bh, pl)| bh.checked_sub(pl)),
            );
            if let Some(c) = rev {
                for bsum in bsums {
                    insert_tighter_diff(&mut facts, bsum.clone(), psum.clone(), c);
                }
            }
        }
    }

    for (pa, suma) in &payload_map {
        for (pb, sumb) in &payload_map {
            if pa != pb
                && let Some(&c) = vc.diffs.get(&(pa.clone(), pb.clone()))
                && facts.diffs.len() < MAX_SUMMARY_DIFFS
            {
                facts.diffs.insert((suma.clone(), sumb.clone()), c);
            }
        }
    }

    facts
}

fn extract_bool_summary(
    ret_op: &Operand,
    core: &CoreState,
    bools: &BTreeMap<MirLocalId, BoolFacts>,
    base_map: &BTreeMap<Sym, Vec<SumSym>>,
    func: &MirFn,
    env: &FnEnv<'_>,
) -> BoolSummary {
    match ret_op {
        Operand::ConstBool(true) => BoolSummary {
            if_true: Some(extract_facts_from_core(core, base_map, func, env)),
            if_false: None,
        },
        Operand::ConstBool(false) => BoolSummary {
            if_true: None,
            if_false: Some(extract_facts_from_core(core, base_map, func, env)),
        },
        Operand::ConstRef(cid) => {
            let f = extract_facts_from_core(core, base_map, func, env);
            if let Some(c) = env.module.consts.get(cid.0)
                && let MirConstInit::Bool(b) = c.init
            {
                return if b {
                    BoolSummary {
                        if_true: Some(f),
                        if_false: None,
                    }
                } else {
                    BoolSummary {
                        if_true: None,
                        if_false: Some(f),
                    }
                };
            }
            BoolSummary {
                if_true: Some(f.clone()),
                if_false: Some(f),
            }
        }
        Operand::Copy(p)
            if p.projections.is_empty()
                && let PlaceBase::Local(bid) = p.base
                && let Some(bf) = bools.get(&bid) =>
        {
            BoolSummary {
                if_true: bf
                    .if_true
                    .as_ref()
                    .map(|c| extract_facts_from_core(c, base_map, func, env)),
                if_false: bf
                    .if_false
                    .as_ref()
                    .map(|c| extract_facts_from_core(c, base_map, func, env)),
            }
        }
        _ => {
            let f = extract_facts_from_core(core, base_map, func, env);
            BoolSummary {
                if_true: Some(f.clone()),
                if_false: Some(f),
            }
        }
    }
}

fn sym_offset_from(core: &CoreState, sym: &Sym, target: &Sym, env: &FnEnv<'_>) -> Option<i128> {
    if sym == target {
        return Some(0);
    }
    let hi = core.diff_bound(sym, target, env)?;
    let lo = core.diff_bound(target, sym, env)?;
    (hi.checked_add(lo) == Some(0)).then_some(hi)
}

fn record_tighter_promised(
    out: &mut BTreeMap<(SumSym, SumSym), i128>,
    lhs: SumSym,
    rhs: SumSym,
    bound: i128,
) {
    out.entry((lhs, rhs))
        .and_modify(|cur| *cur = (*cur).min(bound))
        .or_insert(bound);
}

fn record_promised_list_diffs(
    ctx: &ReturnExtractCtx<'_>,
    prior_stmts: &[MirStmt],
    cond: &Operand,
    core: &CoreState,
    out: &mut BTreeMap<(SumSym, SumSym), i128>,
) {
    let (Operand::Copy(p) | Operand::Move(p)) = cond else {
        return;
    };
    if !p.projections.is_empty() {
        return;
    }
    let PlaceBase::Local(cond_lid) = p.base else {
        return;
    };
    let Some((op, lhs, rhs)) = prior_stmts.iter().rev().find_map(|s| {
        if let MirStmt::Assign { place, rvalue, .. } = s
            && place.projections.is_empty()
            && place.base == PlaceBase::Local(cond_lid)
            && let Rvalue::Binary { op, lhs, rhs, .. } = rvalue.as_ref()
        {
            Some((*op, lhs, rhs))
        } else {
            None
        }
    }) else {
        return;
    };
    let Some(lhs_sym) = eval_operand(core, lhs, ctx.env).sym else {
        return;
    };
    let Some(rhs_sym) = eval_operand(core, rhs, ctx.env).sym else {
        return;
    };

    for (pidx, &pid) in ctx.func.params.iter().enumerate() {
        if !ctx.param_is_mut[pidx] || ctx.mut_writes[pidx] == ParamWriteEffect::Unchanged {
            continue;
        }
        let MirType::Ptr(pointee_ty) = &ctx.func.locals[pid.0].ty else {
            continue;
        };
        let mut leaves = Vec::new();
        let mut prefix = Vec::new();
        collect_type_leaves(pointee_ty, ctx.env.module, &mut prefix, 0, &mut leaves);
        for (fields, leaf) in leaves {
            if leaf != SymLeaf::Len {
                continue;
            }
            let pre_sum = SumSym::ParamPre {
                param_idx: pidx,
                fields: fields.clone(),
                leaf,
            };
            let post_sum = SumSym::ParamPost {
                param_idx: pidx,
                fields: fields.clone(),
                leaf,
            };
            if !matches!(
                sum_sym_mir_type(&post_sum, ctx.func, ctx.env.module),
                Some(MirType::List { .. })
            ) {
                continue;
            }
            let entry_sym = Sym::EntryParam {
                param_idx: pidx,
                fields: fields.clone(),
                leaf,
            };
            let post_sym = Sym::Len(PlaceKey {
                base: PlaceBaseKey::Deref(pid.0),
                fields,
            });
            let record_le =
                |a_sym: &Sym,
                 b_sym: &Sym,
                 bias: i128,
                 out: &mut BTreeMap<(SumSym, SumSym), i128>| {
                    if let (Some(ca), Some(cb)) = (
                        sym_offset_from(core, a_sym, &entry_sym, ctx.env),
                        sym_offset_from(core, b_sym, &post_sym, ctx.env),
                    ) && let Some(bound) = cb.checked_add(bias).and_then(|v| v.checked_sub(ca))
                    {
                        record_tighter_promised(out, pre_sum.clone(), post_sum.clone(), bound);
                    }
                    if let (Some(ca), Some(cb)) = (
                        sym_offset_from(core, a_sym, &post_sym, ctx.env),
                        sym_offset_from(core, b_sym, &entry_sym, ctx.env),
                    ) && let Some(bound) = cb.checked_add(bias).and_then(|v| v.checked_sub(ca))
                    {
                        record_tighter_promised(out, post_sum.clone(), pre_sum.clone(), bound);
                    }
                };
            match op {
                BinaryOp::GtEq => record_le(&rhs_sym, &lhs_sym, 0, out),
                BinaryOp::Gt => record_le(&rhs_sym, &lhs_sym, -1, out),
                BinaryOp::LtEq => record_le(&lhs_sym, &rhs_sym, 0, out),
                BinaryOp::Lt => record_le(&lhs_sym, &rhs_sym, -1, out),
                BinaryOp::Eq => {
                    record_le(&lhs_sym, &rhs_sym, 0, out);
                    record_le(&rhs_sym, &lhs_sym, 0, out);
                }
                _ => {}
            }
        }
    }
}

fn is_list_param_post(sym: &SumSym, func: &MirFn, module: &denim_mir::MirModule) -> bool {
    matches!(
        sym,
        SumSym::ParamPost {
            leaf: SymLeaf::Len,
            ..
        }
    ) && matches!(
        sum_sym_mir_type(sym, func, module),
        Some(MirType::List { .. })
    )
}

fn restrict_pub_list_post_facts(
    ctx: &ReturnExtractCtx<'_>,
    post_facts: &mut SummaryFacts,
    promised_list_diffs: &BTreeMap<(SumSym, SumSym), i128>,
) {
    let func = ctx.func;
    let module = ctx.env.module;
    post_facts
        .intervals
        .retain(|s, _| !is_list_param_post(s, func, module));
    post_facts
        .diseqs_const
        .retain(|(s, _)| !is_list_param_post(s, func, module));
    post_facts.lin_bounds.retain(|terms, _| {
        !terms
            .iter()
            .any(|(s, _)| is_list_param_post(s, func, module))
    });
    let mut kept_diffs = BTreeMap::new();
    for ((u, v), bound) in std::mem::take(&mut post_facts.diffs) {
        if is_list_param_post(&u, func, module) || is_list_param_post(&v, func, module) {
            if let Some(&p_bound) = promised_list_diffs.get(&(u.clone(), v.clone())) {
                kept_diffs.insert((u, v), bound.max(p_bound));
            }
        } else {
            kept_diffs.insert((u, v), bound);
        }
    }
    post_facts.diffs = kept_diffs;
}
