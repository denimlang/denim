//! Applying callee `FnSummary` postconditions and write effects at MIR call sites.

use std::collections::{BTreeMap, BTreeSet};

use denim_mir::{MirConstInit, MirLocalId, MirType, Operand, Place, PlaceBase};
use denim_sema::{FnId, IntKind};

use crate::analyze::{
    invalidate_all_derefs_and_addr_taken, invalidate_place_key, invalidate_write,
};
use crate::check::eval_operand;
use crate::domain::{
    AbsState, BoolFacts, CoreState, FnEnv, Interval, PlaceBaseKey, PlaceKey, Sym, SymLeaf,
    VariantFacts, VariantState, type_may_contain_len, type_may_contain_tag, types_may_overlap,
};

use super::{
    BoolSummary, FnSummary, ParamWriteEffect, ReachableSummary, SumSym, SummaryFacts,
    VariantSummary,
};

struct CallMutArgs<'a> {
    places: Vec<Option<&'a Place>>,
    pks: Vec<Option<PlaceKey>>,
    aliased: Vec<bool>,
}

/// Applies `callee`'s Layer 1 `FnSummary` at a call site `dest = callee(args)`.
/// Falls back to full conservative invalidation if no summary exists or arguments may alias.
pub fn apply_call_summary(
    state: &mut AbsState,
    dest: Option<&Place>,
    callee: FnId,
    args: &[Operand],
    env: &FnEnv<'_>,
    summaries: &BTreeMap<usize, FnSummary>,
) {
    let Some(summary) = summaries.get(&callee.0) else {
        invalidate_call_conservative(state, dest, args, env);
        return;
    };
    let FnSummary::Reachable(base_rs) = summary else {
        // Callee has no reachable returning path -> continuation is unreachable.
        *state = AbsState::Bottom;
        return;
    };
    let rs = match select_const_spec(base_rs, state, args, env) {
        Some(FnSummary::Bottom) => {
            *state = AbsState::Bottom;
            return;
        }
        Some(FnSummary::Reachable(spec_rs)) => spec_rs,
        None => base_rs,
    };
    if rs.mut_writes.len() != args.len() {
        invalidate_call_conservative(state, dest, args, env);
        return;
    }

    let mut_args = resolve_mut_args_and_aliasing(rs, args, env);
    let pre_map = snapshot_pre_args(state, rs, args, env);
    invalidate_mut_args(state, rs, args, &mut_args, env);

    let dest_pk = dest.and_then(PlaceKey::from_place);
    if let Some(d) = dest {
        invalidate_write(state, d, env);
    }

    let sym_to_caller = build_post_sym_map(rs, args.len(), &mut_args, dest_pk.as_ref(), pre_map);

    let ok = match state {
        AbsState::Bottom => false,
        AbsState::Live { core, .. } => {
            let base_ok = apply_summary_facts_to_core(core, &rs.post_facts, &sym_to_caller, env);
            if base_ok && !rs.guarded_shrinks.is_empty() {
                apply_guarded_shrinks_to_core(core, rs, &sym_to_caller, env)
            } else {
                base_ok
            }
        }
    };
    if !ok {
        *state = AbsState::Bottom;
        return;
    }

    if let Some(dpk) = &dest_pk
        && !rs.ret_variants.is_empty()
        && !instantiate_ret_variants(state, rs, dpk, &sym_to_caller, env)
    {
        *state = AbsState::Bottom;
        return;
    }

    if let Some(bs) = &rs.ret_bool {
        instantiate_ret_bool(state, bs, dest, &sym_to_caller, env);
    }

    // Forget all ephemeral `Sym::CallPre` symbols from `state`.
    state.forget_matching(|s| matches!(s, Sym::CallPre { .. }));
}

fn select_const_spec<'a>(
    base_rs: &'a ReachableSummary,
    state: &AbsState,
    args: &[Operand],
    env: &FnEnv<'_>,
) -> Option<&'a FnSummary> {
    if base_rs.const_specs.is_empty() {
        return None;
    }
    let AbsState::Live { core, .. } = state else {
        return None;
    };
    let mut best: Option<(usize, &'a FnSummary)> = None;
    for (spec_args, spec_sum) in &base_rs.const_specs {
        let matched = spec_args.iter().all(|&(param_idx, val)| {
            args.get(param_idx)
                .is_some_and(|op| eval_operand(core, op, env).iv.as_exact() == Some(val))
        });
        if matched && best.is_none_or(|(len, _)| spec_args.len() > len) {
            best = Some((spec_args.len(), spec_sum));
        }
    }
    best.map(|(_, s)| s)
}

fn resolve_mut_args_and_aliasing<'a>(
    rs: &ReachableSummary,
    args: &'a [Operand],
    env: &FnEnv<'_>,
) -> CallMutArgs<'a> {
    let mut places: Vec<Option<&'a Place>> = vec![None; args.len()];
    let mut pks: Vec<Option<PlaceKey>> = vec![None; args.len()];
    for (i, arg) in args.iter().enumerate() {
        if !rs.param_is_mut[i] {
            continue;
        }
        if let Operand::AddrOf(place) = arg {
            places[i] = Some(place);
            pks[i] = PlaceKey::from_place(place);
        }
    }

    let mut aliased: Vec<bool> = vec![false; args.len()];
    for i in 0..args.len() {
        if !rs.param_is_mut[i] {
            continue;
        }
        let Some(pki) = &pks[i] else {
            aliased[i] = true;
            continue;
        };
        for j in (i + 1)..args.len() {
            if !rs.param_is_mut[j] {
                continue;
            }
            let may_overlap = match &pks[j] {
                None => places[j].is_none_or(|pj| place_key_may_alias_place(pki, pj, env)),
                Some(pkj) => place_keys_may_alias(pki, pkj, env),
            };
            if may_overlap {
                aliased[i] = true;
                aliased[j] = true;
            }
        }
    }
    CallMutArgs {
        places,
        pks,
        aliased,
    }
}

fn collect_summary_syms(
    rs: &ReachableSummary,
    pred: impl Fn(&SumSym) -> bool,
    out: &mut BTreeSet<SumSym>,
) {
    rs.post_facts.collect_syms(&pred, out);
    for vs in rs.ret_variants.values() {
        if let VariantSummary::Reachable(vf) = vs {
            vf.collect_syms(&pred, out);
        }
    }
    if let Some(bs) = &rs.ret_bool {
        if let Some(f) = &bs.if_true {
            f.collect_syms(&pred, out);
        }
        if let Some(f) = &bs.if_false {
            f.collect_syms(&pred, out);
        }
    }
    for (param_idx, fields, leaf) in &rs.guarded_shrinks {
        let pre = SumSym::ParamPre {
            param_idx: *param_idx,
            fields: fields.clone(),
            leaf: *leaf,
        };
        if pred(&pre) {
            out.insert(pre);
        }
        let post = SumSym::ParamPost {
            param_idx: *param_idx,
            fields: fields.clone(),
            leaf: *leaf,
        };
        if pred(&post) {
            out.insert(post);
        }
    }
}

fn apply_guarded_shrinks_to_core(
    core: &mut CoreState,
    rs: &ReachableSummary,
    sym_to_caller: &BTreeMap<SumSym, Sym>,
    env: &FnEnv<'_>,
) -> bool {
    for (param_idx, fields, leaf) in &rs.guarded_shrinks {
        let pre_sum = SumSym::ParamPre {
            param_idx: *param_idx,
            fields: fields.clone(),
            leaf: *leaf,
        };
        let post_sum = SumSym::ParamPost {
            param_idx: *param_idx,
            fields: fields.clone(),
            leaf: *leaf,
        };
        let (Some(pre_caller), Some(post_caller)) =
            (sym_to_caller.get(&pre_sum), sym_to_caller.get(&post_sum))
        else {
            continue;
        };
        if core
            .interval_of(pre_caller, env)
            .lo
            .is_some_and(|lo| lo >= 1)
            && !core.add_diff(post_caller.clone(), pre_caller.clone(), -1, env)
        {
            return false;
        }
    }
    true
}

fn snapshot_pre_args(
    state: &mut AbsState,
    rs: &ReachableSummary,
    args: &[Operand],
    env: &FnEnv<'_>,
) -> BTreeMap<SumSym, Sym> {
    let mut needed_pre = BTreeSet::new();
    collect_summary_syms(
        rs,
        |s| matches!(s, SumSym::ParamPre { .. }),
        &mut needed_pre,
    );

    let mut pre_map: BTreeMap<SumSym, Sym> = BTreeMap::new();
    let AbsState::Live { core, .. } = state else {
        return pre_map;
    };
    for (snap_idx, pre_sum) in needed_pre.into_iter().enumerate() {
        let SumSym::ParamPre {
            param_idx,
            ref fields,
            leaf,
        } = pre_sum
        else {
            continue;
        };
        if param_idx >= args.len() {
            continue;
        }
        let Some((call_pre_sym, init_iv, src_sym, src_diseqs)) = resolve_pre_arg(
            snap_idx,
            &args[param_idx],
            rs.param_is_mut[param_idx],
            fields,
            leaf,
            core,
            env,
        ) else {
            continue;
        };
        let mut ok = core.tighten_interval(&call_pre_sym, init_iv, env);
        if ok && let Some(ss) = src_sym {
            ok &= core.add_eq_offset(call_pre_sym.clone(), ss, 0, env);
        }
        for c in src_diseqs {
            if ok {
                ok &= core.add_neq_const(call_pre_sym.clone(), c, env);
            }
        }
        if ok {
            pre_map.insert(pre_sum, call_pre_sym);
        }
    }
    pre_map
}

fn invalidate_mut_args(
    state: &mut AbsState,
    rs: &ReachableSummary,
    args: &[Operand],
    mut_args: &CallMutArgs<'_>,
    env: &FnEnv<'_>,
) {
    for (i, arg) in args.iter().enumerate() {
        if !rs.param_is_mut[i] {
            continue;
        }
        if mut_args.aliased[i] {
            match arg {
                Operand::AddrOf(place) => {
                    invalidate_write(state, place, env);
                    if !is_pure_indexed_place(place)
                        && (matches!(place.base, PlaceBase::Deref(_))
                            || PlaceKey::from_place(place).is_none())
                    {
                        invalidate_all_derefs_and_addr_taken(state, env);
                    }
                }
                Operand::Copy(place) if matches!(place.ty, MirType::Ptr(_)) => {
                    invalidate_all_derefs_and_addr_taken(state, env);
                }
                _ => {}
            }
            continue;
        }

        let (Some(base_pk), Some(mut_place)) = (&mut_args.pks[i], mut_args.places[i]) else {
            continue;
        };
        match &rs.mut_writes[i] {
            ParamWriteEffect::Unchanged => {}
            ParamWriteEffect::Full => invalidate_write(state, mut_place, env),
            ParamWriteEffect::Partial {
                written_fields,
                len_or_tag_written,
                elem_written_types,
            } => {
                for fpath in written_fields {
                    let mut sub_pk = base_pk.clone();
                    sub_pk.fields.extend_from_slice(fpath);
                    invalidate_place_key(state, &sub_pk, env);
                }
                if *len_or_tag_written {
                    let pk_clone = base_pk.clone();
                    state.forget_matching(|s| match s {
                        Sym::Len(pk) | Sym::Tag(pk) => pk.overlaps_write(&pk_clone),
                        Sym::Payload { place, .. } => place.overlaps_write(&pk_clone),
                        _ => false,
                    });
                }
                for elem_ty in elem_written_types {
                    invalidate_elem_write_aliases(state, elem_ty, env);
                }
            }
        }
    }
}

fn build_post_sym_map(
    rs: &ReachableSummary,
    arg_count: usize,
    mut_args: &CallMutArgs<'_>,
    dest_pk: Option<&PlaceKey>,
    mut sym_to_caller: BTreeMap<SumSym, Sym>,
) -> BTreeMap<SumSym, Sym> {
    for i in 0..arg_count {
        if !rs.param_is_mut[i] || mut_args.aliased[i] {
            continue;
        }
        let Some(base_pk) = &mut_args.pks[i] else {
            continue;
        };
        // Skip `ParamPost` for any target overlapping `dest` (dest overwrites it on return!).
        if dest_pk.is_some_and(|dpk| base_pk.overlaps_write(dpk)) {
            continue;
        }
        let mut needed_post = BTreeSet::new();
        collect_summary_syms(
            rs,
            |s| matches!(s, SumSym::ParamPost { param_idx, .. } if *param_idx == i),
            &mut needed_post,
        );
        for psum in needed_post {
            if let SumSym::ParamPost {
                ref fields, leaf, ..
            } = psum
            {
                let mut fpk = base_pk.clone();
                fpk.fields.extend_from_slice(fields);
                if dest_pk.is_some_and(|dpk| fpk.overlaps_write(dpk)) {
                    continue;
                }
                sym_to_caller.insert(psum, Sym::from_place_leaf(fpk, leaf));
            }
        }
    }

    if let Some(dpk) = dest_pk {
        let mut needed_ret = BTreeSet::new();
        rs.post_facts
            .collect_syms(|s| matches!(s, SumSym::Ret { .. }), &mut needed_ret);
        for rsum in needed_ret {
            if let SumSym::Ret { ref fields, leaf } = rsum {
                let mut fpk = dpk.clone();
                fpk.fields.extend_from_slice(fields);
                sym_to_caller.insert(rsum, Sym::from_place_leaf(fpk, leaf));
            }
        }
    }
    sym_to_caller
}

fn instantiate_ret_variants(
    state: &mut AbsState,
    rs: &ReachableSummary,
    dpk: &PlaceKey,
    sym_to_caller: &BTreeMap<SumSym, Sym>,
    env: &FnEnv<'_>,
) -> bool {
    let AbsState::Live { core, variants, .. } = state else {
        return true;
    };
    let mut impossible_tags: Vec<i128> = Vec::new();
    let mut vf = VariantFacts::new();
    for (&variant, vsum) in &rs.ret_variants {
        match vsum {
            VariantSummary::Unreachable => {
                vf.entries.insert(variant, VariantState::Unreachable);
                impossible_tags.push(variant.tag_value());
            }
            VariantSummary::Reachable(vfacts) => {
                let mut vmap = sym_to_caller.clone();
                let mut needed_payload = BTreeSet::new();
                vfacts.collect_syms(
                    |s| matches!(s, SumSym::RetPayload { variant: v, .. } if *v == variant),
                    &mut needed_payload,
                );
                let mut payload_syms = Vec::new();
                for psum in needed_payload {
                    if let SumSym::RetPayload {
                        field_idx,
                        ref subfields,
                        leaf,
                        ..
                    } = psum
                    {
                        let psym = Sym::Payload {
                            place: dpk.clone(),
                            variant,
                            field_idx,
                            subfields: subfields.clone(),
                            leaf,
                        };
                        payload_syms.push(psym.clone());
                        vmap.insert(psum, psym);
                    }
                }

                let mut vc_core = core.clone();
                if !apply_summary_facts_to_core(&mut vc_core, vfacts, &vmap, env) {
                    vf.entries.insert(variant, VariantState::Unreachable);
                    impossible_tags.push(variant.tag_value());
                } else {
                    for ps in &payload_syms {
                        vc_core.materialize_diffs_for(ps, env);
                    }
                    vc_core.forget_matching(|s| matches!(s, Sym::CallPre { .. }));
                    let projected = vc_core.project_anchored(Sym::is_payload);
                    if !projected.is_empty() {
                        vf.entries
                            .insert(variant, VariantState::Reachable(Box::new(projected)));
                    }
                }
            }
        }
    }
    if !vf.is_empty() {
        variants.insert(dpk.clone(), vf);
    }
    for tv in impossible_tags {
        if !core.add_neq_const(Sym::Tag(dpk.clone()), tv, env) {
            return false;
        }
    }
    true
}

fn instantiate_ret_bool(
    state: &mut AbsState,
    bs: &BoolSummary,
    dest: Option<&Place>,
    sym_to_caller: &BTreeMap<SumSym, Sym>,
    env: &FnEnv<'_>,
) {
    let Some(d) = dest else {
        return;
    };
    if d.ty != MirType::Bool || !d.projections.is_empty() {
        return;
    }
    let PlaceBase::Local(dest_id) = d.base else {
        return;
    };
    let AbsState::Live { core, bools, .. } = state else {
        return;
    };
    let inst_branch = |opt_f: &Option<SummaryFacts>| -> Option<CoreState> {
        let f = opt_f.as_ref()?;
        let mut bc = core.clone();
        if !apply_summary_facts_to_core(&mut bc, f, sym_to_caller, env) {
            return None;
        }
        bc.forget_matching(|s| matches!(s, Sym::CallPre { .. }));
        Some(bc)
    };
    let bf = BoolFacts {
        if_true: inst_branch(&bs.if_true),
        if_false: inst_branch(&bs.if_false),
    };
    bools.insert(dest_id, bf);
}

/// Conservative call invalidation used when no summary is available.
fn invalidate_call_conservative(
    state: &mut AbsState,
    dest: Option<&Place>,
    args: &[Operand],
    env: &FnEnv<'_>,
) {
    for arg in args {
        match arg {
            Operand::AddrOf(place) => {
                invalidate_write(state, place, env);
                if !is_pure_indexed_place(place)
                    && (matches!(place.base, PlaceBase::Deref(_))
                        || PlaceKey::from_place(place).is_none())
                {
                    invalidate_all_derefs_and_addr_taken(state, env);
                }
            }
            Operand::Copy(place) if matches!(place.ty, MirType::Ptr(_)) => {
                invalidate_all_derefs_and_addr_taken(state, env);
            }
            _ => {}
        }
    }
    if let Some(d) = dest {
        invalidate_write(state, d, env);
    }
}

fn is_pure_indexed_place(place: &Place) -> bool {
    if matches!(place.base, PlaceBase::Global(_)) {
        return false;
    }
    let mut saw_index = false;
    for proj in &place.projections {
        match proj {
            denim_mir::Projection::Index { .. } => saw_index = true,
            denim_mir::Projection::RefDeref { .. } | denim_mir::Projection::PtrDeref { .. } => {
                return false;
            }
            denim_mir::Projection::Field { .. } => {}
        }
    }
    saw_index
}

fn place_key_may_alias_place(pk: &PlaceKey, place: &Place, env: &FnEnv<'_>) -> bool {
    if !is_pure_indexed_place(place) {
        return true;
    }
    let elem_ty = place.projections.iter().find_map(|proj| match proj {
        denim_mir::Projection::Index { elem_ty, .. } => Some(elem_ty),
        _ => None,
    });
    match (env.place_type(pk), elem_ty) {
        (Some(ta), Some(tb)) => types_may_overlap(ta, tb, env.module),
        _ => true,
    }
}

fn place_keys_may_alias(a: &PlaceKey, b: &PlaceKey, env: &FnEnv<'_>) -> bool {
    if a.overlaps_write(b) {
        return true;
    }
    match (a.base, b.base) {
        (PlaceBaseKey::Local(la), PlaceBaseKey::Local(lb)) => la == lb,
        (PlaceBaseKey::Deref(da), PlaceBaseKey::Deref(db)) => {
            if da == db {
                return a.overlaps_write(b);
            }
            match (env.place_type(a), env.place_type(b)) {
                (Some(ta), Some(tb)) => types_may_overlap(ta, tb, env.module),
                _ => true,
            }
        }
        (PlaceBaseKey::Deref(d), PlaceBaseKey::Local(l))
        | (PlaceBaseKey::Local(l), PlaceBaseKey::Deref(d)) => {
            if env.func.params.contains(&MirLocalId(d))
                || !env.addr_taken_locals.contains(&MirLocalId(l))
            {
                return false;
            }
            match (env.place_type(a), env.place_type(b)) {
                (Some(ta), Some(tb)) => types_may_overlap(ta, tb, env.module),
                _ => true,
            }
        }
    }
}

fn invalidate_elem_write_aliases(state: &mut AbsState, elem_ty: &MirType, env: &FnEnv<'_>) {
    let may_len = type_may_contain_len(elem_ty, env.module);
    let may_tag = type_may_contain_tag(elem_ty, env.module);
    state.forget_matching(|s| {
        let Some(spk) = s.place_key() else {
            return false;
        };
        let is_indirect_or_addr = match spk.base {
            PlaceBaseKey::Deref(_) => true,
            PlaceBaseKey::Local(lid) => env.addr_taken_locals.contains(&MirLocalId(lid)),
        };
        if !is_indirect_or_addr {
            return false;
        }
        let type_overlaps = env
            .place_type(spk)
            .is_none_or(|st| types_may_overlap(elem_ty, st, env.module));
        match s {
            Sym::Len(_) => may_len && type_overlaps,
            Sym::Tag(_) | Sym::Payload { .. } => may_tag && type_overlaps,
            Sym::Place(_) => type_overlaps,
            Sym::ElemLen { .. } => true,
            Sym::EntryParam { .. } | Sym::CallPre { .. } | Sym::MaxInt | Sym::MinInt => false,
        }
    });
}

fn pre_const_int(snap_idx: usize, v: i128, k: IntKind) -> (Sym, Interval, Option<Sym>, Vec<i128>) {
    let sym = Sym::CallPre {
        idx: snap_idx,
        is_len_or_tag: false,
        int_kind: Some(k),
    };
    (sym, Interval::exact(v), None, Vec::new())
}

fn pre_const_str_len(snap_idx: usize, s: &str) -> (Sym, Interval, Option<Sym>, Vec<i128>) {
    let sym = Sym::CallPre {
        idx: snap_idx,
        is_len_or_tag: true,
        int_kind: Some(IntKind::Int),
    };
    (
        sym,
        Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
        None,
        Vec::new(),
    )
}

fn resolve_pre_arg(
    snap_idx: usize,
    arg: &Operand,
    is_mut_param: bool,
    fields: &[usize],
    leaf: SymLeaf,
    core: &CoreState,
    env: &FnEnv<'_>,
) -> Option<(Sym, Interval, Option<Sym>, Vec<i128>)> {
    let place_opt = match (is_mut_param, arg) {
        (true, Operand::AddrOf(p)) | (false, Operand::Copy(p)) => Some(p),
        _ => None,
    };

    if let Some(p) = place_opt {
        let mut full_pk = PlaceKey::from_place(p)?;
        full_pk.fields.extend_from_slice(fields);
        let src_sym = Sym::from_place_leaf(full_pk, leaf);
        let iv = core.interval_of(&src_sym, env);
        let int_kind = env.sym_int_kind(&src_sym);
        let diseqs: Vec<i128> = core
            .diseqs_const
            .iter()
            .filter_map(|(s, c)| (s == &src_sym).then_some(*c))
            .collect();
        let call_pre = Sym::CallPre {
            idx: snap_idx,
            is_len_or_tag: !matches!(leaf, SymLeaf::Value),
            int_kind,
        };
        return Some((call_pre, iv, Some(src_sym), diseqs));
    }

    if !is_mut_param && fields.is_empty() {
        match (arg, leaf) {
            (Operand::ConstInt(v, k), SymLeaf::Value) => {
                return Some(pre_const_int(snap_idx, *v, *k));
            }
            (Operand::ConstString(s), SymLeaf::Len) => return Some(pre_const_str_len(snap_idx, s)),
            (Operand::ConstRef(cid), _) => {
                if let Some(c) = env.module.consts.get(cid.0) {
                    match (&c.init, leaf) {
                        (MirConstInit::Int(v, k), SymLeaf::Value) => {
                            return Some(pre_const_int(snap_idx, *v, *k));
                        }
                        (MirConstInit::String(s), SymLeaf::Len) => {
                            return Some(pre_const_str_len(snap_idx, s));
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    None
}

fn apply_summary_facts_to_core(
    core: &mut CoreState,
    facts: &SummaryFacts,
    sym_map: &BTreeMap<SumSym, Sym>,
    env: &FnEnv<'_>,
) -> bool {
    for (ssum, &iv) in &facts.intervals {
        if let Some(csym) = sym_map.get(ssum)
            && !core.tighten_interval(csym, iv, env)
        {
            return false;
        }
    }
    for ((u, v), &c) in &facts.diffs {
        if let (Some(cu), Some(cv)) = (sym_map.get(u), sym_map.get(v))
            && !core.add_diff(cu.clone(), cv.clone(), c, env)
        {
            return false;
        }
    }
    for (ssum, c) in &facts.diseqs_const {
        if let Some(csym) = sym_map.get(ssum)
            && !core.add_neq_const(csym.clone(), *c, env)
        {
            return false;
        }
    }
    for (terms, &rhs) in &facts.lin_bounds {
        let mut mapped = Vec::with_capacity(terms.len());
        let mut all_mapped = true;
        for (ssum, coeff) in terms {
            if let Some(csym) = sym_map.get(ssum) {
                let resolved = resolve_call_pre_alias(core, csym);
                mapped.push((resolved, *coeff));
            } else {
                all_mapped = false;
                break;
            }
        }
        if all_mapped && !mapped.is_empty() {
            core.add_lin_bound(mapped, rhs);
            if !core.derive_from_lin_bounds(env) {
                return false;
            }
        }
    }
    true
}

fn resolve_call_pre_alias(core: &CoreState, sym: &Sym) -> Sym {
    if !matches!(sym, Sym::CallPre { .. }) {
        return sym.clone();
    }
    for ((u, v), &d) in &core.diffs {
        if d == 0
            && u == sym
            && !matches!(v, Sym::CallPre { .. })
            && core.diffs.get(&(v.clone(), u.clone())) == Some(&0)
        {
            return v.clone();
        }
    }
    sym.clone()
}
