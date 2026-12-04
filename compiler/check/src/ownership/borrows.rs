//! Borrow provenance, place overlap, and pairwise call-argument conflict checks (`STM-09`, `CHK-08`).

use std::collections::HashMap;

use proto_mir::{
    CheckFact, CheckKind, LoanKind, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand,
    ParamMode, Place, PlaceBase, Projection, Rvalue, Span,
};

use crate::{CheckError, push_unique};

use super::Pos;
use super::diag::place_display;
use super::verify::{VerifyCtx, check_operand_use, check_place_access};

/// Information about a single access inside a call.
#[derive(Debug, Clone)]
pub(super) struct Access {
    pub arg_idx: usize,
    pub place: Place,
    pub is_write: bool,
    pub span: Span,
    pub line: u32,
}

/// Result of comparing two places for overlap.
pub(super) enum Overlap {
    Disjoint,
    Same,
    /// Diverge at an index projection on the same container (`a[i]` vs `a[j]`).
    IndexedPair { lhs: Operand, rhs: Operand },
}

/// Maps local IDs holding mutating borrowing closures to the outer places they mutate.
pub(super) fn collect_closure_mut_captures(func: &MirFn) -> HashMap<MirLocalId, Vec<Place>> {
    let mut map: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt
                && place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
                && let Rvalue::MakeClosure {
                    is_own: false,
                    mutates_capture: true,
                    captures,
                    ..
                } = rvalue.as_ref()
            {
                let places: Vec<Place> = captures
                    .iter()
                    .filter(|c| c.mutated)
                    .map(|c| c.outer_place.clone())
                    .collect();
                if !places.is_empty() {
                    map.insert(id, places);
                }
            }
        }
    }
    map
}

/// Maps locals/temporaries holding views, slices, view structs, borrowing closures, or
/// `Option[[]T]` to the underlying source places they borrow.
pub(super) fn collect_place_borrows(
    mir: &MirModule,
    func: &MirFn,
) -> HashMap<MirLocalId, Vec<Place>> {
    let mut borrows: HashMap<MirLocalId, Vec<Place>> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                holder,
                target,
                kind: LoanKind::View | LoanKind::With,
                ..
            } = stmt
            {
                push_unique_place(borrows.entry(*holder).or_default(), target.clone());
            }
        }
    }

    for _ in 0..8 {
        let mut changed = false;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if step_place_borrows_stmt(mir, stmt, &mut borrows) {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    borrows
}

fn step_place_borrows_stmt(
    mir: &MirModule,
    stmt: &MirStmt,
    borrows: &mut HashMap<MirLocalId, Vec<Place>>,
) -> bool {
    let mut changed = false;
    match stmt {
        MirStmt::Assign { place, rvalue, .. }
            if place.projections.is_empty()
                && let PlaceBase::Local(dest_id) = place.base =>
        {
            let found = rvalue_borrowed_places(mir, rvalue, &place.ty, borrows);
            if !found.is_empty() {
                let entry = borrows.entry(dest_id).or_default();
                for p in found {
                    if push_unique_place(entry, p) {
                        changed = true;
                    }
                }
            }
        }
        MirStmt::Call {
            dest: Some(d),
            args,
            ..
        }
        | MirStmt::CallIndirect {
            dest: Some(d),
            args,
            ..
        } if d.projections.is_empty()
            && let PlaceBase::Local(dest_id) = d.base
            && mir.is_view_type(&d.ty) =>
        {
            let mut found = Vec::new();
            for arg in args {
                collect_arg_borrowed_places(mir, arg, borrows, &mut found);
            }
            if !found.is_empty() {
                let entry = borrows.entry(dest_id).or_default();
                for p in found {
                    if push_unique_place(entry, p) {
                        changed = true;
                    }
                }
            }
        }
        _ => {}
    }
    changed
}

fn push_unique_place(vec: &mut Vec<Place>, place: Place) -> bool {
    if vec.contains(&place) {
        false
    } else {
        vec.push(place);
        true
    }
}

fn expand_place_borrows(
    place: &Place,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if place.projections.is_empty()
        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
        && let Some(sources) = borrows.get(&id)
    {
        for s in sources {
            push_unique_place(out, s.clone());
        }
        return;
    }
    push_unique_place(out, place.clone());
}

fn collect_arg_borrowed_places(
    mir: &MirModule,
    arg: &Operand,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if let Some(p) = operand_place(arg) {
        let base_ty = match &p.ty {
            MirType::Ptr(inner) => inner.as_ref(),
            other => other,
        };
        let supplies_buffer = matches!(
            base_ty,
            MirType::View { .. } | MirType::Array { .. } | MirType::List { .. }
        ) || mir.is_view_type(base_ty);
        if supplies_buffer {
            expand_place_borrows(p, borrows, out);
        }
    }
}

fn rvalue_borrowed_places(
    mir: &MirModule,
    rv: &Rvalue,
    dest_ty: &MirType,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut out = Vec::new();
    match rv {
        Rvalue::ListToView { place, .. }
        | Rvalue::ArrayToView { place, .. }
        | Rvalue::Slice { place, .. } => expand_place_borrows(place, borrows, &mut out),
        Rvalue::OptionSome(op) => {
            if let Some(p) = operand_place(op)
                && (mir.is_view_type(&p.ty)
                    || matches!(p.base, PlaceBase::Local(id) if borrows.contains_key(&id)))
            {
                expand_place_borrows(p, borrows, &mut out);
            }
        }
        Rvalue::StructLit { fields, .. } if mir.is_view_type(dest_ty) => {
            for (_, op) in fields {
                if let Some(p) = operand_place(op)
                    && (mir.is_view_type(&p.ty)
                        || matches!(p.base, PlaceBase::Local(id) if borrows.contains_key(&id)))
                {
                    expand_place_borrows(p, borrows, &mut out);
                }
            }
        }
        Rvalue::ReadPayload { place, .. } | Rvalue::AddrOfPayload { place, .. }
            if mir.is_view_type(dest_ty) =>
        {
            expand_place_borrows(place, borrows, &mut out);
        }
        Rvalue::MakeClosure {
            is_own: false,
            captures,
            ..
        } => {
            for c in captures {
                expand_place_borrows(&c.outer_place, borrows, &mut out);
            }
        }
        Rvalue::Use(Operand::AddrOf(p)) => expand_place_borrows(p, borrows, &mut out),
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => {
            let is_view_copy = mir.is_view_type(dest_ty) || mir.is_view_type(&p.ty);
            let is_temp_borrow = p.projections.is_empty()
                && matches!(p.base, PlaceBase::Local(id) | PlaceBase::Deref(id) if borrows.contains_key(&id));
            if is_view_copy || is_temp_borrow || matches!(dest_ty, MirType::Ptr(_)) {
                expand_place_borrows(p, borrows, &mut out);
            }
        }
        _ => {}
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_call_aliasing_and_uses(
    ctx: &mut VerifyCtx<'_>,
    args: &[Operand],
    arg_spans: &[Span],
    param_modes: &[ParamMode],
    pos: Pos,
    span: Span,
    line: u32,
) {
    let accesses = collect_call_accesses(ctx, args, arg_spans, param_modes, span, line);
    for i in 0..accesses.len() {
        for j in (i + 1)..accesses.len() {
            if accesses[i].arg_idx != accesses[j].arg_idx
                && (accesses[i].is_write || accesses[j].is_write)
            {
                check_pair_conflict(ctx, &accesses[i], &accesses[j]);
            }
        }
    }
    for (idx, arg) in args.iter().enumerate() {
        let mode = param_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        if mode == ParamMode::Mut || matches!(arg, Operand::AddrOf(_)) {
            if let Some(p) = operand_place(arg) {
                check_place_access(ctx, p, true, pos, span, line);
            }
        } else {
            check_operand_use(ctx, arg, pos, span, line);
        }
    }
}

fn collect_call_accesses(
    ctx: &VerifyCtx<'_>,
    args: &[Operand],
    arg_spans: &[Span],
    param_modes: &[ParamMode],
    fallback_span: Span,
    line: u32,
) -> Vec<Access> {
    let mut accesses: Vec<Access> = Vec::new();
    for (idx, arg) in args.iter().enumerate() {
        let mode = param_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        let arg_span = arg_spans
            .get(idx)
            .copied()
            .filter(|s| s.end > s.start)
            .unwrap_or(fallback_span);
        let Some(p) = operand_place(arg) else {
            continue;
        };
        let is_write = mode == ParamMode::Mut || matches!(arg, Operand::AddrOf(_));
        accesses.push(Access {
            arg_idx: idx,
            place: p.clone(),
            is_write,
            span: arg_span,
            line,
        });
        if p.projections.is_empty()
            && let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
            && let Some(borrowed) = ctx.place_borrows.get(&id)
        {
            for bp in borrowed {
                accesses.push(Access {
                    arg_idx: idx,
                    place: bp.clone(),
                    is_write,
                    span: arg_span,
                    line,
                });
            }
        }
        if p.projections.is_empty()
            && let PlaceBase::Local(cid) = p.base
            && let Some(caps) = ctx.closure_mut_captures.get(&cid)
        {
            for cp in caps {
                accesses.push(Access {
                    arg_idx: idx,
                    place: cp.clone(),
                    is_write: true,
                    span: arg_span,
                    line,
                });
            }
        }
    }
    accesses
}

pub(super) fn check_pair_conflict(ctx: &mut VerifyCtx<'_>, a: &Access, b: &Access) {
    match places_overlap(ctx.func, &a.place, &b.place) {
        Overlap::Disjoint => {}
        Overlap::Same => {
            let name = place_display(ctx.mir, ctx.func, &a.place);
            let (msg, primary, secondary, primary_label, secondary_label) =
                if a.is_write && b.is_write {
                    (
                        format!("cannot pass `{name}` as `mut` more than once in the same call"),
                        a,
                        b,
                        "first `mut` argument here",
                        "second `mut` argument here",
                    )
                } else if a.is_write {
                    (
                        format!("cannot both read and mutate `{name}` in the same call"),
                        a,
                        b,
                        "mutated here",
                        "also read here",
                    )
                } else {
                    (
                        format!("cannot both read and mutate `{name}` in the same call"),
                        b,
                        a,
                        "mutated here",
                        "also read here",
                    )
                };
            let mut err = CheckError::new(msg, primary.span)
                .with_label(primary_label)
                .with_note("one writer per place keeps views and references valid")
                .with_fix("copy what you need into a local first, or pass two different places");
            if secondary.span != primary.span {
                err = err.with_secondary(secondary.span, secondary_label);
            }
            push_unique(ctx.errors, ctx.reported, primary.line, format!("alias_call_{name}"), err);
        }
        Overlap::IndexedPair { lhs, rhs } => {
            if operands_statically_equal(ctx.func, &lhs, &rhs) {
                let name = place_display(ctx.mir, ctx.func, &a.place);
                let mut err = CheckError::new(
                    format!("cannot pass the same index of `{name}` twice while mutating"),
                    a.span,
                )
                .with_label("first use of this index")
                .with_fix("pass two different indices");
                if b.span != a.span {
                    err = err.with_secondary(b.span, "same index used here");
                }
                push_unique(
                    ctx.errors,
                    ctx.reported,
                    a.line,
                    format!("alias_call_same_idx_{name}"),
                    err,
                );
            } else {
                ctx.chk08_out.push(MirStmt::Check {
                    kind: CheckKind::BorrowDistinct,
                    span: a.span,
                    line: a.line,
                    fact: Box::new(CheckFact::NotEqual { lhs, rhs }),
                    proved: false,
                });
            }
        }
    }
}

pub(super) fn same_base(a: PlaceBase, b: PlaceBase) -> bool {
    match (a, b) {
        (PlaceBase::Local(x) | PlaceBase::Deref(x), PlaceBase::Local(y) | PlaceBase::Deref(y)) => {
            x == y
        }
        (PlaceBase::Global(x), PlaceBase::Global(y)) => x == y,
        _ => false,
    }
}

pub(super) fn places_overlap(_func: &MirFn, a: &Place, b: &Place) -> Overlap {
    if !same_base(a.base, b.base) {
        return Overlap::Disjoint;
    }
    let min_len = a.projections.len().min(b.projections.len());
    let mut dynamic_pair: Option<(Operand, Operand)> = None;
    for i in 0..min_len {
        match (&a.projections[i], &b.projections[i]) {
            (
                Projection::Field { field_idx: fa, .. },
                Projection::Field { field_idx: fb, .. },
            ) if fa != fb => return Overlap::Disjoint,
            (
                Projection::Field { .. },
                Projection::Field { .. },
            )
            | (Projection::RefDeref { .. }, Projection::RefDeref { .. }) => {}
            (
                Projection::Index { index: ia, .. },
                Projection::Index { index: ib, .. },
            ) => {
                if let (Operand::ConstInt(ca, _), Operand::ConstInt(cb, _)) = (ia, ib) {
                    if ca != cb {
                        return Overlap::Disjoint;
                    }
                } else if dynamic_pair.is_none() {
                    dynamic_pair = Some((ia.clone(), ib.clone()));
                }
            }
            _ => {
                return match dynamic_pair {
                    Some((lhs, rhs)) => Overlap::IndexedPair { lhs, rhs },
                    None => Overlap::Same,
                };
            }
        }
    }
    match dynamic_pair {
        Some((lhs, rhs)) => Overlap::IndexedPair { lhs, rhs },
        None => Overlap::Same,
    }
}

pub(super) fn operands_statically_equal(func: &MirFn, a: &Operand, b: &Operand) -> bool {
    match (a, b) {
        (Operand::ConstInt(x, _), Operand::ConstInt(y, _)) => x == y,
        (Operand::Copy(pa) | Operand::Move(pa), Operand::Copy(pb) | Operand::Move(pb)) => {
            if pa.base == pb.base && pa.projections.is_empty() && pb.projections.is_empty() {
                return true;
            }
            if let (PlaceBase::Local(la), PlaceBase::Local(lb)) = (pa.base, pb.base)
                && pa.projections.is_empty()
                && pb.projections.is_empty()
            {
                let loc_a = &func.locals[la.0];
                let loc_b = &func.locals[lb.0];
                if let (Some(sa), Some(sb)) = (&loc_a.source_expr, &loc_b.source_expr)
                    && sa == sb
                {
                    let any_mut_named = func
                        .locals
                        .iter()
                        .any(|l| !l.is_temp && l.name == *sa && l.is_mut);
                    return !any_mut_named && !loc_a.is_mut && !loc_b.is_mut;
                }
            }
            false
        }
        _ => false,
    }
}

pub(super) fn operand_place(op: &Operand) -> Option<&Place> {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    }
}
