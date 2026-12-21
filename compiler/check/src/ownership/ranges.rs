//! Slice ranges: whether two parts of one container overlap, are disjoint, or need a runtime check.

use std::collections::HashMap;

use denim_mir::{
    CheckFact, CheckKind, IndexContainer, MirFn, MirLocalId, MirModule, MirStmt, Operand, Place,
    PlaceBase, Projection, Rvalue, Span,
};

use crate::{CheckError, push_unique};

use super::borrows::{operands_statically_equal, same_base};
use super::diag::place_display;
use super::verify::VerifyCtx;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SliceRange {
    pub start: Operand,
    pub end: Operand,
    pub inclusive: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct SliceOrigin {
    pub place: Place,
    pub range: Option<SliceRange>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum RangeOverlap {
    Disjoint,
    StaticOverlap,
    Dynamic(Box<(SliceRange, SliceRange)>),
}

fn count_local_writes(func: &MirFn) -> Vec<usize> {
    let mut counts = vec![0usize; func.locals.len()];
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. } => {
                    if place.projections.is_empty()
                        && let PlaceBase::Local(id) = place.base
                    {
                        counts[id.0] = counts[id.0].saturating_add(1);
                    }
                    rvalue.visit_operands(|op| {
                        if let Operand::AddrOf(p) = op
                            && let PlaceBase::Local(id) = p.base
                        {
                            counts[id.0] = counts[id.0].saturating_add(2);
                        }
                    });
                }
                MirStmt::Call { dest, args, .. } | MirStmt::CallIndirect { dest, args, .. } => {
                    if let Some(d) = dest
                        && d.projections.is_empty()
                        && let PlaceBase::Local(id) = d.base
                    {
                        counts[id.0] = counts[id.0].saturating_add(1);
                    }
                    for op in args {
                        if let Operand::AddrOf(p) = op
                            && let PlaceBase::Local(id) = p.base
                        {
                            counts[id.0] = counts[id.0].saturating_add(2);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    counts
}

pub(super) fn operand_is_stable(func: &MirFn, write_counts: &[usize], op: &Operand) -> bool {
    match op {
        Operand::ConstInt(_, _) | Operand::ConstRef(_) => true,
        Operand::Copy(p) | Operand::Move(p) => {
            p.projections.is_empty()
                && matches!(p.base, PlaceBase::Local(id) if !func.locals[id.0].is_mut || write_counts[id.0] <= 1)
        }
        _ => false,
    }
}

fn push_unique_origin(vec: &mut Vec<SliceOrigin>, orig: SliceOrigin) -> bool {
    if vec.contains(&orig) {
        false
    } else {
        vec.push(orig);
        true
    }
}

fn shift_sub_range(
    func: &MirFn,
    write_counts: &[usize],
    parent: Option<&SliceRange>,
    start: &Operand,
    end: &Operand,
    inclusive: bool,
) -> Option<SliceRange> {
    let parent = parent?;
    if !operand_is_stable(func, write_counts, start) || !operand_is_stable(func, write_counts, end)
    {
        return None;
    }
    if matches!(parent.start, Operand::ConstInt(0, _)) {
        return Some(SliceRange {
            start: start.clone(),
            end: end.clone(),
            inclusive,
        });
    }
    if let (Operand::ConstInt(ps, pk), Operand::ConstInt(s, _), Operand::ConstInt(e, _)) =
        (&parent.start, start, end)
    {
        let ns = ps.checked_add(*s)?;
        let ne = ps.checked_add(*e)?;
        return Some(SliceRange {
            start: Operand::ConstInt(ns, *pk),
            end: Operand::ConstInt(ne, *pk),
            inclusive,
        });
    }
    None
}

fn collect_operand_origins(
    op: &Operand,
    origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
    out: &mut Vec<SliceOrigin>,
) {
    let (Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = op else {
        return;
    };
    if p.projections.is_empty()
        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
        && let Some(list) = origins.get(&id)
    {
        for orig in list {
            push_unique_origin(out, orig.clone());
        }
    }
}

pub(super) fn collect_slice_origins(
    func: &MirFn,
) -> (HashMap<MirLocalId, Vec<SliceOrigin>>, Vec<usize>) {
    let write_counts = count_local_writes(func);
    let mut origins: HashMap<MirLocalId, Vec<SliceOrigin>> = HashMap::new();
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                let MirStmt::Assign { place, rvalue, .. } = stmt else {
                    continue;
                };
                if !place.projections.is_empty() {
                    continue;
                }
                let PlaceBase::Local(dst) = place.base else {
                    continue;
                };
                let found = rvalue_slice_origins(func, &write_counts, rvalue, &origins);
                let entry = origins.entry(dst).or_default();
                for orig in found {
                    changed |= push_unique_origin(entry, orig);
                }
            }
        }
    }
    let mut assign_counts = vec![0usize; func.locals.len()];
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, .. } = stmt
                && place.projections.is_empty()
                && let PlaceBase::Local(dst) = place.base
                && let Some(c) = assign_counts.get_mut(dst.0)
            {
                *c += 1;
            }
        }
    }
    for (&dst, entry) in &mut origins {
        if entry.len() > 1
            || (!func.locals[dst.0].is_temp && assign_counts.get(dst.0).copied().unwrap_or(0) > 1)
        {
            for orig in entry.iter_mut() {
                orig.range = None;
            }
        }
    }
    (origins, write_counts)
}

fn rvalue_slice_origins(
    func: &MirFn,
    write_counts: &[usize],
    rv: &Rvalue,
    origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
) -> Vec<SliceOrigin> {
    let mut out = Vec::new();
    match rv {
        Rvalue::Slice {
            place,
            container,
            start,
            end,
            inclusive,
            ..
        } => {
            if *container != IndexContainer::View {
                let range = (operand_is_stable(func, write_counts, start)
                    && operand_is_stable(func, write_counts, end))
                .then(|| SliceRange {
                    start: start.clone(),
                    end: end.clone(),
                    inclusive: *inclusive,
                });
                push_unique_origin(
                    &mut out,
                    SliceOrigin {
                        place: place.clone(),
                        range,
                    },
                );
            } else if place.projections.is_empty()
                && let PlaceBase::Local(src_id) | PlaceBase::Deref(src_id) = place.base
                && let Some(parent_list) = origins.get(&src_id)
            {
                for parent in parent_list {
                    let sub = shift_sub_range(
                        func,
                        write_counts,
                        parent.range.as_ref(),
                        start,
                        end,
                        *inclusive,
                    );
                    push_unique_origin(
                        &mut out,
                        SliceOrigin {
                            place: parent.place.clone(),
                            range: sub,
                        },
                    );
                }
            } else {
                let range = (operand_is_stable(func, write_counts, start)
                    && operand_is_stable(func, write_counts, end))
                .then(|| SliceRange {
                    start: start.clone(),
                    end: end.clone(),
                    inclusive: *inclusive,
                });
                push_unique_origin(
                    &mut out,
                    SliceOrigin {
                        place: place.clone(),
                        range,
                    },
                );
            }
        }
        Rvalue::ArrayToView { place, len, .. } => {
            let range = i128::try_from(*len).ok().map(|n| SliceRange {
                start: Operand::ConstInt(0, denim_mir::IntKind::Int),
                end: Operand::ConstInt(n, denim_mir::IntKind::Int),
                inclusive: false,
            });
            push_unique_origin(
                &mut out,
                SliceOrigin {
                    place: place.clone(),
                    range,
                },
            );
        }
        Rvalue::ListToView { place, .. } | Rvalue::ReadString(place) => {
            push_unique_origin(
                &mut out,
                SliceOrigin {
                    place: place.clone(),
                    range: None,
                },
            );
        }
        Rvalue::Use(op) | Rvalue::OptionSome(op) => {
            collect_operand_origins(op, origins, &mut out);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_origins(op, origins, &mut out);
            }
        }
        Rvalue::EnumLit { args, .. }
        | Rvalue::ArrayLit { elems: args, .. }
        | Rvalue::ListLit { elems: args, .. }
        | Rvalue::TryListLit { elems: args, .. } => {
            for op in args {
                collect_operand_origins(op, origins, &mut out);
            }
        }
        _ => {}
    }
    out
}

pub(super) fn split_trailing_index(place: &Place) -> Option<(Place, SliceRange)> {
    let (last, prefix) = place.projections.split_last()?;
    let Projection::Index { index, .. } = last else {
        return None;
    };
    let container = Place {
        base: place.base,
        projections: prefix.to_vec(),
        ty: place.ty.clone(),
    };
    let range = SliceRange {
        start: index.clone(),
        end: index.clone(),
        inclusive: true,
    };
    Some((container, range))
}

pub(super) fn same_container_place(a: &Place, b: &Place) -> bool {
    if !same_base(a.base, b.base) || a.projections.len() != b.projections.len() {
        return false;
    }
    a.projections
        .iter()
        .zip(b.projections.iter())
        .all(|(pa, pb)| match (pa, pb) {
            (Projection::Field { field_idx: fa, .. }, Projection::Field { field_idx: fb, .. }) => {
                fa == fb
            }
            (Projection::RefDeref { .. }, Projection::RefDeref { .. }) => true,
            (Projection::Index { index: ia, .. }, Projection::Index { index: ib, .. }) => ia == ib,
            _ => false,
        })
}

fn const_range_bounds(r: &SliceRange) -> Option<(i128, i128)> {
    let (Operand::ConstInt(lo, _), Operand::ConstInt(hi, _)) = (&r.start, &r.end) else {
        return None;
    };
    let hi_excl = if r.inclusive { hi.checked_add(1)? } else { *hi };
    Some((*lo, hi_excl))
}

pub(super) fn compare_ranges(
    func: &MirFn,
    a: Option<&SliceRange>,
    b: Option<&SliceRange>,
) -> RangeOverlap {
    let (Some(ra), Some(rb)) = (a, b) else {
        return RangeOverlap::StaticOverlap;
    };
    let ca = const_range_bounds(ra);
    let cb = const_range_bounds(rb);
    if ca.is_some_and(|(a0, a1)| a1 <= a0) || cb.is_some_and(|(b0, b1)| b1 <= b0) {
        return RangeOverlap::Disjoint;
    }
    if let (Some((a0, a1)), Some((b0, b1))) = (ca, cb) {
        return if a1 <= b0 || b1 <= a0 {
            RangeOverlap::Disjoint
        } else {
            RangeOverlap::StaticOverlap
        };
    }
    if ra.inclusive
        && rb.inclusive
        && operands_statically_equal(func, &ra.start, &ra.end)
        && operands_statically_equal(func, &rb.start, &rb.end)
        && operands_statically_equal(func, &ra.start, &rb.start)
    {
        return RangeOverlap::StaticOverlap;
    }
    RangeOverlap::Dynamic(Box::new((ra.clone(), rb.clone())))
}

pub(super) fn disjoint_ranges_check(
    ra: SliceRange,
    rb: SliceRange,
    span: Span,
    line: u32,
) -> MirStmt {
    MirStmt::Check {
        kind: CheckKind::BorrowDistinct,
        span,
        line,
        fact: Box::new(CheckFact::DisjointRanges {
            a_start: ra.start,
            a_end: ra.end,
            a_incl: ra.inclusive,
            b_start: rb.start,
            b_end: rb.end,
            b_incl: rb.inclusive,
        }),
        proved: false,
        certified: false,
        check_id: 0,
        template_check_idx: None,
    }
}

pub(super) fn push_unique_borrow_check(out: &mut Vec<MirStmt>, chk: MirStmt) {
    if !out.contains(&chk) {
        out.push(chk);
    }
}

fn place_is_mut_target(func: &MirFn, place: &Place) -> bool {
    match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            func.locals.get(id.0).is_some_and(|l| l.is_mut)
        }
        PlaceBase::Global(_) => true,
    }
}

pub(super) fn check_mut_aggregate_slice_overlap(
    ctx: &mut VerifyCtx<'_>,
    dest: &Place,
    rvalue: &Rvalue,
    span: Span,
    line: u32,
) {
    if !place_is_mut_target(ctx.func, dest) {
        return;
    }
    let ops: Vec<&Operand> = match rvalue {
        Rvalue::StructLit { fields, .. } => fields.iter().map(|(_, op)| op).collect(),
        Rvalue::EnumLit { args, .. }
        | Rvalue::ArrayLit { elems: args, .. }
        | Rvalue::ListLit { elems: args, .. }
        | Rvalue::TryListLit { elems: args, .. } => args.iter().collect(),
        _ => return,
    };
    let mut slot_origins: Vec<Vec<SliceOrigin>> = Vec::with_capacity(ops.len());
    for op in ops {
        let mut found = Vec::new();
        collect_operand_origins(op, ctx.slice_origins, &mut found);
        slot_origins.push(found);
    }
    for i in 0..slot_origins.len() {
        for j in (i + 1)..slot_origins.len() {
            for oa in &slot_origins[i] {
                for ob in &slot_origins[j] {
                    if !same_container_place(&oa.place, &ob.place) {
                        continue;
                    }
                    check_slice_pair_overlap(
                        ctx.mir,
                        ctx.func,
                        &oa.place,
                        oa.range.as_ref(),
                        ob.range.as_ref(),
                        span,
                        line,
                        ctx.reported,
                        ctx.errors,
                        ctx.chk08_out,
                    );
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_slice_pair_overlap(
    mir: &MirModule,
    func: &MirFn,
    container: &Place,
    ra: Option<&SliceRange>,
    rb: Option<&SliceRange>,
    span: Span,
    line: u32,
    reported: &mut std::collections::HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) {
    match compare_ranges(func, ra, rb) {
        RangeOverlap::Disjoint => {}
        RangeOverlap::StaticOverlap => {
            let name = place_display(mir, func, container);
            push_unique(
                errors,
                reported,
                line,
                format!("overlap_slice_{name}"),
                CheckError::new(
                    format!("cannot borrow overlapping slices of `{name}` while mutating"),
                    span,
                )
                .with_fix("use non-overlapping ranges"),
            );
        }
        RangeOverlap::Dynamic(pair) => {
            let (ra, rb) = *pair;
            push_unique_borrow_check(chk08_out, disjoint_ranges_check(ra, rb, span, line));
        }
    }
}

pub(super) fn holder_slice_range_for_target(
    slice_origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
    holder: MirLocalId,
    target: &Place,
) -> Option<SliceRange> {
    let list = slice_origins.get(&holder)?;
    let mut matched: Option<&SliceRange> = None;
    for orig in list {
        if !same_container_place(&orig.place, target) {
            continue;
        }
        let r = orig.range.as_ref()?;
        if matched.is_some() {
            return None;
        }
        matched = Some(r);
    }
    matched.cloned()
}
