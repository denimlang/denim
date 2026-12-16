//! Aggregate assignment transfer (views, slices, strings, structs, enums/Option/Result).

use std::collections::{BTreeMap, HashSet};

use denim_mir::{IndexContainer, MirConstInit, MirType, Operand, PayloadKind, Place, Rvalue};
use denim_sema::StructId;

use crate::check::eval_operand;
use crate::domain::{
    AbsState, CoreState, FnEnv, Interval, PayloadVariant, PlaceKey, Sym, SymLeaf, VariantFacts,
    VariantState, variants_of_type,
};

use super::transfer::invalidate_write;

#[derive(Default)]
struct FieldFact {
    path: Vec<usize>,
    int_iv: Option<Interval>,
    eq: Option<(Sym, i128)>,
    upper_diffs: Vec<(Sym, i128)>,
    lower_diffs: Vec<(Sym, i128)>,
    len_iv: Option<Interval>,
    len_eq: Option<Sym>,
}

impl FieldFact {
    fn int(path: Vec<usize>, iv: Interval, eq: Option<(Sym, i128)>) -> Self {
        Self {
            path,
            int_iv: Some(iv),
            eq,
            ..Self::default()
        }
    }

    fn len(path: Vec<usize>, iv: Interval, len_eq: Option<Sym>) -> Self {
        Self {
            path,
            len_iv: Some(iv),
            len_eq,
            ..Self::default()
        }
    }
}

enum PostAggregate {
    None,
    Unreachable,
    LenExact(i128),
    LenFrom {
        iv: Interval,
        eq_offset: Option<(Sym, i128)>,
        upper_diffs: Vec<(Sym, i128)>,
        lower_diffs: Vec<(Sym, i128)>,
    },
    TagExact(i128, VariantFacts),
    TagCopy(Sym, Interval, Option<VariantFacts>),
    TagVariants(VariantFacts),
    StructFields(Vec<FieldFact>),
}

pub(super) fn collect_payload_diffs(
    vc: &CoreState,
    psym: &Sym,
    dest_pk: &PlaceKey,
    upper_diffs: &mut Vec<(Sym, i128)>,
    lower_diffs: &mut Vec<(Sym, i128)>,
) {
    for ((u, v), &bound) in &vc.diffs {
        if u == psym
            && !v.is_payload()
            && !v.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
        {
            upper_diffs.push((v.clone(), bound));
        } else if v == psym
            && !u.is_payload()
            && !u.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
        {
            lower_diffs.push((u.clone(), bound));
        }
    }
}

pub(super) fn transfer_aggregate_assign(
    state: &mut AbsState,
    dest_pk: &PlaceKey,
    place: &Place,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) {
    let post = {
        let AbsState::Live { core, variants, .. } = state else {
            return;
        };
        compute_post_aggregate(core, variants, dest_pk, place, rvalue, env)
    };

    if matches!(post, PostAggregate::Unreachable) {
        *state = AbsState::Bottom;
        return;
    }

    invalidate_write(state, place, env);

    if !apply_post_aggregate(state, dest_pk, post, env) {
        *state = AbsState::Bottom;
    }
}

fn collect_copied_subfields(
    core: &CoreState,
    src_pk: &PlaceKey,
    prefix: &[usize],
    out: &mut Vec<FieldFact>,
) {
    for (sym, iv) in &core.intervals {
        let Some(pk) = sym.place_key() else {
            continue;
        };
        if pk.base != src_pk.base
            || pk.fields.len() <= src_pk.fields.len()
            || !pk.fields.starts_with(&src_pk.fields)
        {
            continue;
        }
        let mut path = prefix.to_vec();
        path.extend_from_slice(&pk.fields[src_pk.fields.len()..]);
        match sym {
            Sym::Place(_) => out.push(FieldFact::int(path, *iv, Some((sym.clone(), 0)))),
            Sym::Len(_) => out.push(FieldFact::len(path, *iv, Some(sym.clone()))),
            Sym::Tag(_) | Sym::Payload { .. } | Sym::EntryParam { .. } | Sym::CallPre { .. } => {}
        }
    }
}

struct VariantBuildCtx<'a> {
    core: &'a CoreState,
    dest_pk: &'a PlaceKey,
    constructed: PayloadVariant,
    env: &'a FnEnv<'a>,
    vc_core: CoreState,
    created_syms: Vec<Sym>,
}

fn build_constructed_variant_facts(
    core: &CoreState,
    dest_pk: &PlaceKey,
    dest_ty: &MirType,
    constructed: PayloadVariant,
    payload_ops: &[&Operand],
    env: &FnEnv<'_>,
) -> VariantFacts {
    let mut vf = VariantFacts::new();
    for v in variants_of_type(dest_ty, env.module) {
        if v != constructed {
            vf.entries.insert(v, VariantState::Unreachable);
        }
    }
    if payload_ops.is_empty() {
        return vf;
    }
    let mut ctx = VariantBuildCtx {
        core,
        dest_pk,
        constructed,
        env,
        vc_core: core.clone(),
        created_syms: Vec::new(),
    };
    for (field_idx, &op) in payload_ops.iter().enumerate() {
        let Some(field_ty) = env.payload_type(dest_pk, constructed, field_idx, &[]) else {
            continue;
        };
        record_variant_payload_field(&mut ctx, field_idx, field_ty, op);
    }
    for ps in &ctx.created_syms {
        ctx.vc_core.materialize_diffs_for(ps, env);
    }
    // Drop any symbol overlapping `dest_pk` (except `Payload` itself).
    ctx.vc_core.forget_matching(|s| {
        !s.is_payload() && s.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
    });
    let projected = ctx.vc_core.project_anchored(Sym::is_payload);
    if !projected.is_empty() {
        vf.entries
            .insert(constructed, VariantState::Reachable(Box::new(projected)));
    }
    vf
}

fn record_variant_payload_field(
    ctx: &mut VariantBuildCtx<'_>,
    field_idx: usize,
    field_ty: &MirType,
    op: &Operand,
) {
    match field_ty {
        MirType::Int(_) => {
            let v = eval_operand(ctx.core, op, ctx.env);
            let psym = Sym::Payload {
                place: ctx.dest_pk.clone(),
                variant: ctx.constructed,
                field_idx,
                subfields: Vec::new(),
                leaf: SymLeaf::Value,
            };
            let mut ok = ctx.vc_core.tighten_interval(&psym, v.iv, ctx.env);
            if ok && let Some(src_sym) = v.sym {
                if !src_sym
                    .place_key()
                    .is_some_and(|pk| pk.overlaps_write(ctx.dest_pk))
                {
                    ok &= ctx
                        .vc_core
                        .add_eq_offset(psym.clone(), src_sym.clone(), 0, ctx.env);
                }
                for (ds, c) in &ctx.core.diseqs_const {
                    if ok && ds == &src_sym {
                        ok &= ctx.vc_core.add_neq_const(psym.clone(), *c, ctx.env);
                    }
                }
            }
            if ok {
                ctx.created_syms.push(psym);
            }
        }
        MirType::View { .. } | MirType::String => {
            record_variant_len_field(ctx, field_idx, op);
        }
        MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => {
            if let Operand::Copy(p) | Operand::Move(p) = op
                && let Some(src_pk) = PlaceKey::from_place(p)
            {
                let psym = Sym::Payload {
                    place: ctx.dest_pk.clone(),
                    variant: ctx.constructed,
                    field_idx,
                    subfields: Vec::new(),
                    leaf: SymLeaf::Tag,
                };
                let src_tag = Sym::Tag(src_pk.clone());
                let iv = ctx.core.interval_of(&src_tag, ctx.env);
                let mut ok = ctx.vc_core.tighten_interval(&psym, iv, ctx.env);
                if ok && !src_pk.overlaps_write(ctx.dest_pk) {
                    ok &= ctx.vc_core.add_eq_offset(psym.clone(), src_tag, 0, ctx.env);
                }
                if ok {
                    ctx.created_syms.push(psym);
                }
            }
        }
        MirType::Struct(_) => record_variant_struct_field(ctx, field_idx, op),
        _ => {}
    }
}

fn record_variant_len_field(ctx: &mut VariantBuildCtx<'_>, field_idx: usize, op: &Operand) {
    let psym = Sym::Payload {
        place: ctx.dest_pk.clone(),
        variant: ctx.constructed,
        field_idx,
        subfields: Vec::new(),
        leaf: SymLeaf::Len,
    };
    let mut ok = true;
    match op {
        Operand::Copy(p) | Operand::Move(p) => {
            if let Some(src_pk) = PlaceKey::from_place(p) {
                let src_len = Sym::Len(src_pk.clone());
                let iv = ctx.core.interval_of(&src_len, ctx.env);
                ok &= ctx.vc_core.tighten_interval(&psym, iv, ctx.env);
                if ok && !src_pk.overlaps_write(ctx.dest_pk) {
                    ok &= ctx.vc_core.add_eq_offset(psym.clone(), src_len, 0, ctx.env);
                }
            }
        }
        Operand::ConstString(s) => {
            ok &= ctx.vc_core.tighten_interval(
                &psym,
                Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
                ctx.env,
            );
        }
        Operand::ConstRef(cid) => {
            if let Some(c) = ctx.env.module.consts.get(cid.0)
                && let MirConstInit::String(s) = &c.init
            {
                ok &= ctx.vc_core.tighten_interval(
                    &psym,
                    Interval::exact(i128::try_from(s.len()).unwrap_or(0)),
                    ctx.env,
                );
            }
        }
        _ => {}
    }
    if ok {
        ctx.created_syms.push(psym);
    }
}

fn record_variant_struct_field(ctx: &mut VariantBuildCtx<'_>, field_idx: usize, op: &Operand) {
    let (Operand::Copy(p) | Operand::Move(p)) = op else {
        return;
    };
    let Some(src_pk) = PlaceKey::from_place(p) else {
        return;
    };
    let mut sub = Vec::new();
    collect_copied_subfields(ctx.core, &src_pk, &[], &mut sub);
    for ff in sub {
        if let Some(iv) = ff.int_iv {
            let psym = Sym::Payload {
                place: ctx.dest_pk.clone(),
                variant: ctx.constructed,
                field_idx,
                subfields: ff.path.clone(),
                leaf: SymLeaf::Value,
            };
            let mut ok = ctx.vc_core.tighten_interval(&psym, iv, ctx.env);
            if ok
                && let Some((src, off)) = ff.eq
                && !src
                    .place_key()
                    .is_some_and(|pk| pk.overlaps_write(ctx.dest_pk))
            {
                ok &= ctx.vc_core.add_eq_offset(psym.clone(), src, off, ctx.env);
            }
            if ok {
                ctx.created_syms.push(psym);
            }
        }
        if let Some(liv) = ff.len_iv {
            let psym = Sym::Payload {
                place: ctx.dest_pk.clone(),
                variant: ctx.constructed,
                field_idx,
                subfields: ff.path,
                leaf: SymLeaf::Len,
            };
            if ctx.vc_core.tighten_interval(&psym, liv, ctx.env) {
                ctx.created_syms.push(psym);
            }
        }
    }
}

fn compute_post_aggregate(
    core: &CoreState,
    variants: &BTreeMap<PlaceKey, VariantFacts>,
    dest_pk: &PlaceKey,
    place: &Place,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) -> PostAggregate {
    match rvalue {
        Rvalue::ArrayToView { len, .. } | Rvalue::ArrayZero { len, .. } => {
            PostAggregate::LenExact(i128::try_from(*len).unwrap_or(0))
        }
        Rvalue::ArrayLit { elems, .. } | Rvalue::ListLit { elems, .. } => {
            PostAggregate::LenExact(i128::try_from(elems.len()).unwrap_or(0))
        }
        Rvalue::ListZero { .. } => PostAggregate::LenExact(0),
        Rvalue::Slice {
            place: base_place,
            container,
            start,
            end,
            inclusive,
            ..
        } => compute_slice_post(core, base_place, *container, start, end, *inclusive, env),
        Rvalue::Use(Operand::ConstString(s)) => {
            PostAggregate::LenExact(i128::try_from(s.len()).unwrap_or(0))
        }
        Rvalue::Use(Operand::ConstRef(cid)) => {
            if let Some(c) = env.module.consts.get(cid.0)
                && let MirConstInit::String(s) = &c.init
            {
                PostAggregate::LenExact(i128::try_from(s.len()).unwrap_or(0))
            } else {
                PostAggregate::None
            }
        }
        Rvalue::Use(Operand::Copy(src_place) | Operand::Move(src_place))
        | Rvalue::ListToView {
            place: src_place, ..
        }
        | Rvalue::ReadString(src_place)
        | Rvalue::ListClone {
            place: src_place, ..
        }
        | Rvalue::ValueClone {
            place: src_place, ..
        }
        | Rvalue::CloneIn {
            place: src_place, ..
        } => compute_copy_aggregate_post(core, variants, dest_pk, place, src_place, env),
        Rvalue::StructLit { struct_id, fields } => {
            compute_struct_lit_post(core, *struct_id, fields, env)
        }
        Rvalue::OptionNone
        | Rvalue::OptionSome(_)
        | Rvalue::ResultOk(_)
        | Rvalue::ResultErr(_)
        | Rvalue::EnumLit { .. } => compute_tagged_post(core, dest_pk, &place.ty, rvalue, env),
        Rvalue::ReadPayload {
            place: src_place,
            kind,
            field_idx,
            ..
        } => compute_read_payload_aggregate_post(
            variants, dest_pk, &place.ty, src_place, *kind, *field_idx, env,
        ),
        Rvalue::BinarySearch {
            place: src_place,
            container,
            ..
        } => compute_binary_search_post(core, dest_pk, src_place, *container, env),
        _ => PostAggregate::None,
    }
}

fn compute_binary_search_post(
    core: &CoreState,
    dest_pk: &PlaceKey,
    src_place: &Place,
    container: IndexContainer,
    env: &FnEnv<'_>,
) -> PostAggregate {
    let psym = Sym::Payload {
        place: dest_pk.clone(),
        variant: PayloadVariant::OptionSome,
        field_idx: 0,
        subfields: Vec::new(),
        leaf: SymLeaf::Value,
    };
    let mut vf = VariantFacts::new();
    let some_state = match container {
        IndexContainer::FixedArray(0) => VariantState::Unreachable,
        IndexContainer::FixedArray(n) => {
            let mut vc = CoreState::new();
            let hi = i128::try_from(n).unwrap_or(0) - 1;
            let _ = vc.tighten_interval(
                &psym,
                Interval {
                    lo: Some(0),
                    hi: Some(hi),
                },
                env,
            );
            VariantState::Reachable(Box::new(vc))
        }
        IndexContainer::View | IndexContainer::List | IndexContainer::String => {
            let mut vc = CoreState::new();
            let _ = vc.tighten_interval(&psym, Interval::at_least(0), env);
            if let Some(src_pk) = PlaceKey::from_place(src_place) {
                let len_sym = Sym::Len(src_pk);
                let len_iv = core.interval_of(&len_sym, env);
                if len_iv.hi.is_some_and(|h| h <= 0) {
                    vf.entries
                        .insert(PayloadVariant::OptionSome, VariantState::Unreachable);
                    return PostAggregate::TagVariants(vf);
                }
                if let Some(h) = len_iv.hi {
                    let _ = vc.tighten_interval(
                        &psym,
                        Interval {
                            lo: Some(0),
                            hi: Some(h - 1),
                        },
                        env,
                    );
                }
                if !len_sym
                    .place_key()
                    .is_some_and(|pk| pk.overlaps_write(dest_pk))
                {
                    let _ = vc.add_diff(psym, len_sym, -1, env);
                }
            }
            VariantState::Reachable(Box::new(vc))
        }
    };
    vf.entries.insert(PayloadVariant::OptionSome, some_state);
    PostAggregate::TagVariants(vf)
}

fn compute_tagged_post(
    core: &CoreState,
    dest_pk: &PlaceKey,
    dest_ty: &MirType,
    rvalue: &Rvalue,
    env: &FnEnv<'_>,
) -> PostAggregate {
    match rvalue {
        Rvalue::OptionNone => {
            build_tag_post(core, dest_pk, dest_ty, PayloadVariant::OptionNone, &[], env)
        }
        Rvalue::OptionSome(op) => build_tag_post(
            core,
            dest_pk,
            dest_ty,
            PayloadVariant::OptionSome,
            &[op],
            env,
        ),
        Rvalue::ResultOk(opt_op) => {
            let ops: Vec<&Operand> = opt_op.iter().collect();
            build_tag_post(core, dest_pk, dest_ty, PayloadVariant::ResultOk, &ops, env)
        }
        Rvalue::ResultErr(op) => build_tag_post(
            core,
            dest_pk,
            dest_ty,
            PayloadVariant::ResultErr,
            &[op],
            env,
        ),
        Rvalue::EnumLit {
            enum_id,
            variant_idx,
            args,
        } => {
            let ops: Vec<&Operand> = args.iter().collect();
            let v = PayloadVariant::Enum {
                enum_id: enum_id.0,
                variant_idx: *variant_idx,
            };
            build_tag_post(core, dest_pk, dest_ty, v, &ops, env)
        }
        _ => PostAggregate::None,
    }
}

fn build_tag_post(
    core: &CoreState,
    dest_pk: &PlaceKey,
    dest_ty: &MirType,
    variant: PayloadVariant,
    ops: &[&Operand],
    env: &FnEnv<'_>,
) -> PostAggregate {
    let vf = build_constructed_variant_facts(core, dest_pk, dest_ty, variant, ops, env);
    PostAggregate::TagExact(variant.tag_value(), vf)
}

fn compute_slice_post(
    core: &CoreState,
    base_place: &Place,
    container: IndexContainer,
    start: &Operand,
    end: &Operand,
    inclusive: bool,
    env: &FnEnv<'_>,
) -> PostAggregate {
    let s = eval_operand(core, start, env);
    let e = eval_operand(core, end, env);
    let mut iv = e.iv.sub(s.iv);
    if inclusive {
        iv = iv.add(Interval::exact(1));
    }
    iv = iv
        .intersect(Interval::at_least(0))
        .unwrap_or(Interval::at_least(0));
    let eq_offset = if let (Some(cs), Some(es)) = (s.iv.as_exact(), e.sym.clone()) {
        let bonus = i128::from(inclusive);
        bonus.checked_sub(cs).map(|off| (es, off))
    } else {
        None
    };
    let mut upper_diffs = Vec::new();
    if s.iv.lo.is_some_and(|l| l >= 0) {
        if let Some(es) = e.sym {
            upper_diffs.push((es, i128::from(inclusive)));
        }
        if matches!(container, IndexContainer::View | IndexContainer::String)
            && let Some(bpk) = PlaceKey::from_place(base_place)
        {
            upper_diffs.push((Sym::Len(bpk), 0));
        }
    }
    PostAggregate::LenFrom {
        iv,
        eq_offset,
        upper_diffs,
        lower_diffs: Vec::new(),
    }
}

fn compute_copy_aggregate_post(
    core: &CoreState,
    variants: &BTreeMap<PlaceKey, VariantFacts>,
    dest_pk: &PlaceKey,
    place: &Place,
    src_place: &Place,
    env: &FnEnv<'_>,
) -> PostAggregate {
    let Some(src_pk) = PlaceKey::from_place(src_place) else {
        return PostAggregate::None;
    };
    if &src_pk == dest_pk {
        return PostAggregate::None;
    }
    match place.ty {
        MirType::View { .. } | MirType::String | MirType::List { .. } => {
            let src_len = Sym::Len(src_pk);
            let iv = core.interval_of(&src_len, env);
            PostAggregate::LenFrom {
                iv,
                eq_offset: Some((src_len, 0)),
                upper_diffs: Vec::new(),
                lower_diffs: Vec::new(),
            }
        }
        MirType::Array { len, .. } => PostAggregate::LenExact(i128::try_from(len).unwrap_or(0)),
        MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => {
            let src_tag = Sym::Tag(src_pk.clone());
            let iv = core.interval_of(&src_tag, env);
            let copied_vf = variants
                .get(&src_pk)
                .map(|vf| vf.remap_place(&src_pk, dest_pk));
            PostAggregate::TagCopy(src_tag, iv, copied_vf)
        }
        MirType::Struct(_) => {
            let mut field_facts = Vec::new();
            collect_copied_subfields(core, &src_pk, &[], &mut field_facts);
            PostAggregate::StructFields(field_facts)
        }
        _ => PostAggregate::None,
    }
}

fn compute_struct_lit_post(
    core: &CoreState,
    struct_id: StructId,
    fields: &[(usize, Operand)],
    env: &FnEnv<'_>,
) -> PostAggregate {
    let mut field_facts = Vec::new();
    let mut provided = HashSet::new();
    for (fidx, op) in fields {
        provided.insert(*fidx);
        if let Operand::Copy(p) | Operand::Move(p) = op
            && matches!(p.ty, MirType::Struct(_))
            && let Some(src_pk) = PlaceKey::from_place(p)
        {
            collect_copied_subfields(core, &src_pk, &[*fidx], &mut field_facts);
            continue;
        }
        let v = eval_operand(core, op, env);
        let int_iv = v.int_kind.map(|_| v.iv);
        let eq = v.sym.map(|s| (s, 0));
        let (len_iv, len_eq) = match op {
            Operand::Copy(p) | Operand::Move(p)
                if matches!(
                    p.ty,
                    MirType::View { .. } | MirType::String | MirType::List { .. }
                ) =>
            {
                if let Some(pk) = PlaceKey::from_place(p) {
                    let sym = Sym::Len(pk);
                    (Some(core.interval_of(&sym, env)), Some(sym))
                } else {
                    (None, None)
                }
            }
            Operand::Copy(p) | Operand::Move(p) => {
                if let MirType::Array { len, .. } = p.ty {
                    (
                        Some(Interval::exact(i128::try_from(len).unwrap_or(0))),
                        None,
                    )
                } else {
                    (None, None)
                }
            }
            Operand::ConstString(s) => (
                Some(Interval::exact(i128::try_from(s.len()).unwrap_or(0))),
                None,
            ),
            _ => (None, None),
        };
        field_facts.push(FieldFact {
            path: vec![*fidx],
            int_iv,
            eq,
            upper_diffs: Vec::new(),
            lower_diffs: Vec::new(),
            len_iv,
            len_eq,
        });
    }
    // Record exact zero-initialization facts for omitted scalar/view/string/list fields.
    if let Some(sdef) = env.module.structs.get(struct_id.0) {
        for (fidx, fdef) in sdef.fields.iter().enumerate() {
            if provided.contains(&fidx) {
                continue;
            }
            match fdef.ty {
                MirType::Int(_) => {
                    field_facts.push(FieldFact::int(vec![fidx], Interval::exact(0), None))
                }
                MirType::View { .. } | MirType::String | MirType::List { .. } => {
                    field_facts.push(FieldFact::len(vec![fidx], Interval::exact(0), None));
                }
                _ => {}
            }
        }
    }
    PostAggregate::StructFields(field_facts)
}

fn compute_read_payload_aggregate_post(
    variants: &BTreeMap<PlaceKey, VariantFacts>,
    dest_pk: &PlaceKey,
    dest_ty: &MirType,
    src_place: &Place,
    kind: PayloadKind,
    field_idx: usize,
    env: &FnEnv<'_>,
) -> PostAggregate {
    let Some(src_pk) = PlaceKey::from_place(src_place) else {
        return PostAggregate::None;
    };
    let Some(vf) = variants.get(&src_pk) else {
        return PostAggregate::None;
    };
    let variant = PayloadVariant::from_payload_kind(kind);
    let Some(vs) = vf.entries.get(&variant) else {
        return PostAggregate::None;
    };
    let VariantState::Reachable(vc) = vs else {
        return PostAggregate::Unreachable;
    };
    match dest_ty {
        MirType::View { .. } | MirType::String => {
            let psym = Sym::Payload {
                place: src_pk,
                variant,
                field_idx,
                subfields: Vec::new(),
                leaf: SymLeaf::Len,
            };
            let iv = vc.interval_of(&psym, env);
            let mut upper_diffs = Vec::new();
            let mut lower_diffs = Vec::new();
            collect_payload_diffs(vc, &psym, dest_pk, &mut upper_diffs, &mut lower_diffs);
            PostAggregate::LenFrom {
                iv,
                eq_offset: None,
                upper_diffs,
                lower_diffs,
            }
        }
        MirType::Enum(_) | MirType::Option(_) | MirType::Result { .. } => {
            let psym = Sym::Payload {
                place: src_pk,
                variant,
                field_idx,
                subfields: Vec::new(),
                leaf: SymLeaf::Tag,
            };
            let iv = vc.interval_of(&psym, env);
            if let Some(exact) = iv.as_exact() {
                PostAggregate::TagExact(exact, VariantFacts::new())
            } else {
                PostAggregate::None
            }
        }
        MirType::Struct(_) => {
            let mut field_facts = Vec::new();
            for (sym, &iv) in &vc.intervals {
                if let Sym::Payload {
                    place: p,
                    variant: pv,
                    field_idx: fi,
                    subfields,
                    leaf,
                } = sym
                    && p == &src_pk
                    && *pv == variant
                    && *fi == field_idx
                    && !subfields.is_empty()
                {
                    match leaf {
                        SymLeaf::Value => {
                            let mut upper_diffs = Vec::new();
                            let mut lower_diffs = Vec::new();
                            collect_payload_diffs(
                                vc,
                                sym,
                                dest_pk,
                                &mut upper_diffs,
                                &mut lower_diffs,
                            );
                            field_facts.push(FieldFact {
                                path: subfields.clone(),
                                int_iv: Some(iv),
                                eq: None,
                                upper_diffs,
                                lower_diffs,
                                len_iv: None,
                                len_eq: None,
                            });
                        }
                        SymLeaf::Len => {
                            field_facts.push(FieldFact::len(subfields.clone(), iv, None))
                        }
                        SymLeaf::Tag => {}
                    }
                }
            }
            PostAggregate::StructFields(field_facts)
        }
        _ => PostAggregate::None,
    }
}

fn apply_post_aggregate(
    state: &mut AbsState,
    dest_pk: &PlaceKey,
    post: PostAggregate,
    env: &FnEnv<'_>,
) -> bool {
    let AbsState::Live { core, variants, .. } = state else {
        return true;
    };
    let mut ok = true;
    match post {
        PostAggregate::None | PostAggregate::Unreachable => {}
        PostAggregate::LenExact(n) => {
            ok &= core.tighten_interval(&Sym::Len(dest_pk.clone()), Interval::exact(n), env);
        }
        PostAggregate::LenFrom {
            iv,
            eq_offset,
            upper_diffs,
            lower_diffs,
        } => {
            let dest_len = Sym::Len(dest_pk.clone());
            ok &= core.tighten_interval(&dest_len, iv, env);
            if ok
                && let Some((src, off)) = eq_offset
                && src != dest_len
            {
                ok &= core.add_eq_offset(dest_len.clone(), src, off, env);
            }
            for (u, b) in upper_diffs {
                if ok && u != dest_len {
                    ok &= core.add_diff(dest_len.clone(), u, b, env);
                }
            }
            for (u, b) in lower_diffs {
                if ok && u != dest_len {
                    ok &= core.add_diff(u, dest_len.clone(), b, env);
                }
            }
        }
        PostAggregate::TagExact(t, vf) => {
            ok &= core.tighten_interval(&Sym::Tag(dest_pk.clone()), Interval::exact(t), env);
            if ok && !vf.is_empty() {
                variants.insert(dest_pk.clone(), vf);
            }
        }
        PostAggregate::TagCopy(src_tag, iv, opt_vf) => {
            let dest_tag = Sym::Tag(dest_pk.clone());
            ok &= core.tighten_interval(&dest_tag, iv, env);
            if ok && src_tag != dest_tag {
                ok &= core.add_eq_offset(dest_tag, src_tag, 0, env);
            }
            if ok
                && let Some(vf) = opt_vf
                && !vf.is_empty()
            {
                variants.insert(dest_pk.clone(), vf);
            }
        }
        PostAggregate::TagVariants(vf) => {
            if !vf.is_empty() {
                variants.insert(dest_pk.clone(), vf);
            }
        }
        PostAggregate::StructFields(fields) => {
            for ff in fields {
                let mut fpk = dest_pk.clone();
                fpk.fields.extend_from_slice(&ff.path);
                if let Some(iv) = ff.int_iv {
                    let fsym = Sym::Place(fpk.clone());
                    ok &= core.tighten_interval(&fsym, iv, env);
                    if ok
                        && let Some((src, off)) = ff.eq
                        && src != fsym
                        && !src.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
                    {
                        ok &= core.add_eq_offset(fsym.clone(), src, off, env);
                    }
                    for (u, b) in ff.upper_diffs {
                        if ok && u != fsym {
                            ok &= core.add_diff(fsym.clone(), u, b, env);
                        }
                    }
                    for (u, b) in ff.lower_diffs {
                        if ok && u != fsym {
                            ok &= core.add_diff(u, fsym.clone(), b, env);
                        }
                    }
                }
                if ok && let Some(liv) = ff.len_iv {
                    let lsym = Sym::Len(fpk);
                    ok &= core.tighten_interval(&lsym, liv, env);
                    if ok
                        && let Some(src) = ff.len_eq
                        && src != lsym
                        && !src.place_key().is_some_and(|pk| pk.overlaps_write(dest_pk))
                    {
                        ok &= core.add_eq_offset(lsym, src, 0, env);
                    }
                }
            }
        }
    }
    ok
}
