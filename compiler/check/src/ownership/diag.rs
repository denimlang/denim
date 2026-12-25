//! Tests accesses against active loans, and reports moves and loan conflicts with their places named.

use std::collections::HashMap;

use denim_mir::{
    CheckFact, CheckKind, LoanKind, MirFn, MirLocalId, MirModule, MirStmt, MirType, Place,
    PlaceBase, Projection, Span,
};

use crate::liveness::{can_reach, find_last_use_line};
use crate::views::type_contains_raw_ptr;
use crate::{CheckError, CheckFix, effective_span, push_unique};

use super::borrows::{
    Overlap, base_local, collect_place_existing_borrows, expand_place_borrows, is_behind_local_ptr,
    operands_statically_equal, places_overlap, write_reaches_borrowed,
};
use super::ranges::{
    RangeOverlap, SliceRange, compare_ranges, disjoint_ranges_check, push_unique_borrow_check,
    same_container_place, split_trailing_index,
};
use super::verify::VerifyCtx;
use super::{ActiveLoan, FlowState, MoveInfo, MovePath, Pos};

pub(super) fn stmt_line(stmt: &MirStmt) -> u32 {
    stmt.loc().1
}

pub(super) fn exact_stmt_span(source: &str, stmt: &MirStmt, cur_line: u32) -> Span {
    effective_span(source, stmt.loc().0, cur_line)
}

pub(super) fn report_moved_twice_in_call(
    ctx: &mut VerifyCtx<'_>,
    name: &str,
    span: Span,
    line: u32,
) {
    let (msg, fix) = if ctx.stmt_is_call {
        (
            format!("`{name}` is moved twice in this call"),
            format!("call `{name}.clone()` for one of the arguments"),
        )
    } else {
        (
            format!("`{name}` is moved twice in this expression"),
            format!("call `{name}.clone()` for one of the uses"),
        )
    };
    let err = CheckError::new(msg, span).with_fix(fix);
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        format!("use_after_move_{name}"),
        err,
    );
}

pub(super) fn report_use_after_move(
    ctx: &mut VerifyCtx<'_>,
    name: &str,
    span: Span,
    line: u32,
    cur_pos: Pos,
    origin: MoveInfo,
    moved_in_same_stmt: bool,
) {
    if moved_in_same_stmt {
        let noun = if ctx.stmt_is_call {
            "call"
        } else {
            "expression"
        };
        let err = CheckError::new(
            format!("`{name}` is moved and also used in this {noun}"),
            span,
        )
        .with_fix(format!("call `{name}.clone()` before moving `{name}`"));
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("use_after_move_{name}"),
            err,
        );
        return;
    }
    let from_prev_pass = (origin.pos.bb == cur_pos.bb && origin.pos.stmt_idx >= cur_pos.stmt_idx)
        || (origin.pos.bb != cur_pos.bb
            && origin.line >= line
            && can_reach(ctx.func, cur_pos.bb, origin.pos.bb));
    let (label, secondary, fix) = if from_prev_pass {
        (
            format!("`{name}` was moved in the previous pass of the loop"),
            "moved in the previous pass of the loop".to_string(),
            format!("call `{name}.clone()` on each pass, or move `{name}` after the loop ends"),
        )
    } else {
        (
            format!("`{name}` was already moved"),
            format!(
                "moved on line {}",
                shown_line(ctx.mir, ctx.func, origin.line)
            ),
            format!(
                "call `{name}.clone()` before moving it, or do not use `{name}` after line {}",
                shown_line(ctx.mir, ctx.func, origin.line)
            ),
        )
    };
    let mut err = CheckError::new(format!("use of moved value `{name}`"), span)
        .with_label(label)
        .with_fix(fix);
    if origin.span != span {
        err = err.with_secondary(origin.span, secondary);
    }
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        format!("use_after_move_{name}"),
        err,
    );
}

#[allow(clippy::too_many_arguments)]
pub(super) fn report_use_of_partially_moved(
    ctx: &mut VerifyCtx<'_>,
    whole_name: &str,
    field_name: &str,
    span: Span,
    line: u32,
    cur_pos: Pos,
    origin: MoveInfo,
    moved_in_same_stmt: bool,
) {
    if moved_in_same_stmt {
        let noun = if ctx.stmt_is_call {
            "call"
        } else {
            "expression"
        };
        let err = CheckError::new(
            format!("`{field_name}` is moved and `{whole_name}` is also used in this {noun}"),
            span,
        )
        .with_fix(format!("call `{field_name}.clone()` before moving it"));
        push_unique(
            ctx.errors,
            ctx.reported,
            line,
            format!("use_after_move_{whole_name}"),
            err,
        );
        return;
    }
    let from_prev_pass = (origin.pos.bb == cur_pos.bb && origin.pos.stmt_idx >= cur_pos.stmt_idx)
        || (origin.pos.bb != cur_pos.bb
            && origin.line >= line
            && can_reach(ctx.func, cur_pos.bb, origin.pos.bb));
    let (label, secondary, fix) = if from_prev_pass {
        (
            format!("field `{field_name}` was moved in the previous pass of the loop"),
            format!("field `{field_name}` moved in the previous pass of the loop"),
            format!("call `{field_name}.clone()` on each pass, or move it after the loop ends"),
        )
    } else {
        (
            format!("field `{field_name}` was already moved"),
            format!(
                "field `{field_name}` moved on line {}",
                shown_line(ctx.mir, ctx.func, origin.line)
            ),
            format!(
                "call `{field_name}.clone()` before moving it, or use the remaining fields of `{whole_name}` directly"
            ),
        )
    };
    let mut err = CheckError::new(format!("use of partially moved value `{whole_name}`"), span)
        .with_label(label)
        .with_fix(fix);
    if origin.span != span {
        err = err.with_secondary(origin.span, secondary);
    }
    push_unique(
        ctx.errors,
        ctx.reported,
        line,
        format!("use_after_move_{whole_name}"),
        err,
    );
}

fn shown_line(mir: &MirModule, func: &MirFn, line: u32) -> u32 {
    mir.resolve_loc(Span::new(0, 0), line, func.span).1
}

pub(super) fn describe_loan_secondary(mir: &MirModule, func: &MirFn, loan: &ActiveLoan) -> String {
    let holder_desc = describe_loan_holder(mir, func, loan);
    let holder = &func.locals[loan.holder.0];
    let borrowed = if holder.is_temp {
        format!("borrowed by {holder_desc}")
    } else {
        format!(
            "borrowed by {holder_desc} on line {}",
            shown_line(mir, func, loan.line)
        )
    };
    if held_until_drop(mir, func, loan) {
        format!("{borrowed}; dropping it runs a `drop`, which may read this")
    } else {
        borrowed
    }
}

fn held_until_drop(mir: &MirModule, func: &MirFn, loan: &ActiveLoan) -> bool {
    loan.kind == LoanKind::View && mir.drop_runs_user_code(&func.locals[loan.holder.0].ty)
}

pub(super) fn describe_loan_holder(mir: &MirModule, func: &MirFn, loan: &ActiveLoan) -> String {
    let loc = &func.locals[loan.holder.0];
    if !loc.is_temp {
        return format!("`{}`", loc.name);
    }
    if held_until_drop(mir, func, loan) {
        return format!(
            "the value made on line {}",
            shown_line(mir, func, loan.line)
        );
    }
    match loan.kind {
        LoanKind::Closure => format!("the closure on line {}", shown_line(mir, func, loan.line)),
        LoanKind::For => format!(
            "the `for` loop on line {}",
            shown_line(mir, func, loan.line)
        ),
        LoanKind::With => format!(
            "the `with` block on line {}",
            shown_line(mir, func, loan.line)
        ),
        LoanKind::Switch => format!(
            "the `switch` arm on line {}",
            shown_line(mir, func, loan.line)
        ),
        LoanKind::View => format!("the view on line {}", shown_line(mir, func, loan.line)),
        LoanKind::Call => format!("the call on line {}", shown_line(mir, func, loan.line)),
        LoanKind::Comparison => format!(
            "the comparison on line {}",
            shown_line(mir, func, loan.line)
        ),
    }
}

pub(super) fn with_loan_fix(
    mir: &MirModule,
    func: &MirFn,
    loan: &ActiveLoan,
    target_name: &str,
    conflict_line: u32,
    err: CheckError,
) -> CheckError {
    if held_until_drop(mir, func, loan) {
        err.with_check_fix(CheckFix::HolderDrops {
            fn_id: func.id,
            holder: loan.holder,
            line: loan.line,
        })
    } else {
        err.with_fix(loan_conflict_fix(
            mir,
            func,
            loan,
            target_name,
            conflict_line,
        ))
    }
}

fn loan_conflict_fix(
    mir: &MirModule,
    func: &MirFn,
    loan: &ActiveLoan,
    target_name: &str,
    conflict_line: u32,
) -> String {
    let holder_loc = &func.locals[loan.holder.0];
    let holder_desc = describe_loan_holder(mir, func, loan);
    if !holder_loc.is_temp
        && matches!(loan.kind, LoanKind::View | LoanKind::Closure)
        && let Some(last_line) = find_last_use_line(func, loan.holder, conflict_line)
    {
        let last_line = shown_line(mir, func, last_line);
        return format!(
            "{holder_desc} is still used on line {last_line}: move this after that line, or copy what you need first"
        );
    }
    match (loan.kind, loan.mutable) {
        (LoanKind::With, true) => {
            format!("use {holder_desc} inside the `with mut` block, or move this after the block")
        }
        (LoanKind::With, false) => {
            format!(
                "move this after the `with` block, or copy what you need from `{target_name}` first"
            )
        }
        (LoanKind::For, true) => {
            format!("mutate {holder_desc} inside the `for mut` loop, or move this after the loop")
        }
        (LoanKind::For, false) => {
            "collect changes into a separate list, or update after the `for` loop".to_string()
        }
        (LoanKind::Switch, true) => {
            format!("mutate {holder_desc} inside the `case`, or move this after the `switch`")
        }
        (LoanKind::Switch, false) => {
            format!(
                "move this after the `switch`, or copy what you need from `{target_name}` first"
            )
        }
        (LoanKind::Closure, _) if holder_loc.is_temp => format!(
            "copy what you need from `{target_name}` before the call, or mutate `{target_name}` after the call"
        ),
        (LoanKind::Closure, _) => format!(
            "move this after {holder_desc} is last called, or copy what you need from `{target_name}` first"
        ),
        (LoanKind::View, _) => {
            format!("move this after {holder_desc} is last used, or copy what you need first")
        }
        (LoanKind::Call, _) => format!(
            "copy what you need from `{target_name}` before the call, or mutate `{target_name}` after the call"
        ),
        (LoanKind::Comparison, _) => format!(
            "copy what you need from `{target_name}` before the comparison, or mutate `{target_name}` after the comparison"
        ),
    }
}

fn add_loop_temp_borrows(
    mir: &MirModule,
    func: &MirFn,
    loan: &ActiveLoan,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    targets: &mut Vec<Place>,
) {
    let looped_is_temp = base_local(&loan.target).is_some_and(|id| func.locals[id.0].is_temp);
    if looped_is_temp && !holds_its_own_elements(mir, &loan.target) {
        collect_place_existing_borrows(mir, &loan.target, place_borrows, targets);
    }
    if func.locals[loan.holder.0].is_temp
        && let Some(cursor_borrows) = place_borrows.get(&loan.holder)
    {
        targets.extend_from_slice(cursor_borrows);
    }
}

fn holds_its_own_elements(mir: &MirModule, looped: &Place) -> bool {
    let only_fields = looped
        .projections
        .iter()
        .all(|p| matches!(p, Projection::Field { .. }));
    let owned_elem = match &looped.ty {
        MirType::List { elem } | MirType::Array { elem, .. } => !mir.ty_may_borrow(elem),
        _ => false,
    };
    only_fields && owned_elem
}

fn loan_effective_targets(
    mir: &MirModule,
    func: &MirFn,
    loan: &ActiveLoan,
    state: &FlowState,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut targets = Vec::new();
    if loan.kind == LoanKind::View {
        expand_place_borrows(mir, &loan.target, place_borrows, &mut targets);
        if loan.mutable && mir.contains_mut_ptr(&loan.target.ty) && !targets.contains(&loan.target)
        {
            targets.push(loan.target.clone());
        }
        if loan.target.ty == MirType::String
            && is_behind_local_ptr(func, &loan.target)
            && !targets.contains(&loan.target)
        {
            targets.push(loan.target.clone());
        }
        targets.retain(|t| base_local(t).is_none_or(|id| state.is_viewed(id)));
    } else {
        targets.push(loan.target.clone());
        if loan.kind == LoanKind::With && matches!(loan.target.ty, MirType::Cap(_)) {
            collect_place_existing_borrows(mir, &loan.target, place_borrows, &mut targets);
        }
        if loan.kind == LoanKind::For {
            add_loop_temp_borrows(mir, func, loan, place_borrows, &mut targets);
        }
    }
    targets
}

fn is_last_used_here(ctx: &VerifyCtx<'_>, loan: &ActiveLoan) -> bool {
    let holder_ty = &ctx.func.locals[loan.holder.0].ty;
    let holds_only_raw = type_contains_raw_ptr(ctx.mir, holder_ty)
        && !ctx.mir.is_view_type(holder_ty)
        && !ctx.mir.needs_drop(holder_ty);
    loan.kind == LoanKind::View
        && holds_only_raw
        && ctx
            .live_after
            .is_some_and(|live| !live.contains(&loan.holder))
}

pub(super) fn check_loans_for_access(
    ctx: &mut VerifyCtx<'_>,
    place: &Place,
    is_write: bool,
    span: Span,
    line: u32,
) {
    let access_root = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(id),
        PlaceBase::Global(_) => None,
    };

    let mut access_places = vec![place.clone()];
    let ptr_deref_tail: Option<(MirLocalId, &[Projection])> = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id)
            if place
                .projections
                .iter()
                .any(|pr| matches!(pr, Projection::PtrDeref { .. })) =>
        {
            if matches!(place.projections.first(), Some(Projection::PtrDeref { .. })) {
                Some((id, &place.projections[1..]))
            } else {
                Some((id, &[]))
            }
        }
        _ => None,
    };
    let borrowed_map = if is_write {
        ctx.mut_borrowed_places
    } else {
        ctx.place_borrows
    };
    if let Some((id, tail_projs)) = ptr_deref_tail
        && let Some(borrowed) = borrowed_map.get(&id)
    {
        let deref_inner = match &ctx.func.locals[id.0].ty {
            MirType::Ptr(inner) | MirType::ViewPtr { inner, .. } => Some(inner.as_ref()),
            _ => None,
        };
        for bp in borrowed {
            let expanded =
                if deref_inner.is_some_and(|inner| *inner == bp.ty) && !tail_projs.is_empty() {
                    let mut projs = bp.projections.clone();
                    projs.extend(tail_projs.iter().cloned());
                    Place {
                        base: bp.base,
                        projections: projs,
                        ty: place.ty.clone(),
                    }
                } else {
                    bp.clone()
                };
            if !access_places.contains(&expanded) {
                access_places.push(expanded);
            }
        }
    }

    let mut loans: Vec<&ActiveLoan> = ctx.state.loans.values().collect();
    loans.sort_by_key(|loan| loan.kind == LoanKind::For);
    for loan in loans {
        let is_loan_of_accessed = access_root.is_some_and(
            |id| matches!(loan.target.base, PlaceBase::Local(t) | PlaceBase::Deref(t) if t == id),
        );
        let is_ancestor = access_root.is_some_and(|id| {
            ctx.place_borrows.get(&id).is_some_and(|bps| {
                bps.iter().any(|bp| {
                    matches!(
                        bp.base,
                        PlaceBase::Local(b) | PlaceBase::Deref(b) if b == loan.holder
                    )
                })
            })
        });
        if access_root == Some(loan.holder)
            || ctx.skip_loan_holder == Some(loan.holder)
            || (is_ancestor && !is_loan_of_accessed)
            || (!is_write && !loan.mutable)
        {
            continue;
        }
        if ctx.storing_plain_value && is_last_used_here(ctx, loan) {
            continue;
        }
        let target_root = match loan.target.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(id),
            PlaceBase::Global(_) => None,
        };
        let reaches_borrowed = write_reaches_borrowed(ctx.mir, ctx.func, &loan.target);
        for target in loan_effective_targets(ctx.mir, ctx.func, loan, ctx.state, ctx.place_borrows)
        {
            let is_read_only_through_target = loan.mutable
                && target != loan.target
                && !reaches_borrowed
                && !target_root
                    .and_then(|id| ctx.mut_borrowed_places.get(&id))
                    .is_some_and(|places| places.contains(&target));
            if is_read_only_through_target && !is_write {
                continue;
            }
            let shared = ActiveLoan {
                mutable: false,
                ..loan.clone()
            };
            let loan = if is_read_only_through_target {
                &shared
            } else {
                loan
            };
            for access_place in &access_places {
                if check_loan_ranged_access(
                    ctx.mir,
                    ctx.func,
                    ctx.access_range.as_ref(),
                    loan,
                    &target,
                    access_place,
                    is_write,
                    span,
                    line,
                    ctx.reported,
                    ctx.errors,
                    ctx.chk08_out,
                ) {
                    continue;
                }
                match places_overlap(ctx.func, &target, access_place) {
                    Overlap::Disjoint => {}
                    Overlap::Same => {
                        if ctx.freeing_at_scope_end {
                            report_freed_while_borrowed(
                                ctx.mir,
                                ctx.func,
                                loan,
                                &target,
                                span,
                                line,
                                ctx.reported,
                                ctx.errors,
                            );
                        } else {
                            report_loan_same_conflict(
                                ctx.mir,
                                ctx.func,
                                loan,
                                &target,
                                is_write,
                                span,
                                line,
                                ctx.reported,
                                ctx.errors,
                            );
                        }
                    }
                    Overlap::IndexedPair { lhs, rhs } => {
                        if operands_statically_equal(ctx.func, &lhs, &rhs) {
                            let target_name = place_display(ctx.mir, ctx.func, &target);
                            let how = if loan.mutable {
                                "mutably borrowed"
                            } else {
                                "borrowed"
                            };
                            push_unique(
                            ctx.errors,
                            ctx.reported,
                            line,
                            format!("loan_same_idx_{}_{}", loan.loan_id, is_write),
                            CheckError::new(
                                format!(
                                    "cannot access `{target_name}` at the same index while {how}"
                                ),
                                span,
                            )
                            .with_secondary(loan.span, "already borrowed")
                            .with_fix("use two different indices"),
                        );
                        } else {
                            push_unique_borrow_check(
                                ctx.chk08_out,
                                MirStmt::Check {
                                    kind: CheckKind::BorrowDistinct,
                                    span,
                                    line,
                                    fact: Box::new(CheckFact::point_not_equal(lhs, rhs)),
                                    proved: false,
                                    certified: false,
                                    check_id: 0,
                                    template_check_idx: None,
                                },
                            );
                        }
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_loan_ranged_access(
    mir: &MirModule,
    func: &MirFn,
    access_range: Option<&SliceRange>,
    loan: &ActiveLoan,
    target: &Place,
    place: &Place,
    is_write: bool,
    span: Span,
    line: u32,
    reported: &mut std::collections::HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) -> bool {
    if loan.slice_range.is_none() && access_range.is_none() {
        return false;
    }
    let loan_cr: Option<(Place, SliceRange)> = if let Some(r) = &loan.slice_range {
        Some((target.clone(), r.clone()))
    } else {
        split_trailing_index(target)
    };
    let access_cr: Option<(Place, SliceRange)> = if let Some(r) = access_range {
        Some((place.clone(), r.clone()))
    } else {
        split_trailing_index(place)
    };
    let (Some((lc, lr)), Some((ac, ar))) = (loan_cr, access_cr) else {
        return false;
    };
    if !same_container_place(&lc, &ac) {
        return false;
    }
    match compare_ranges(func, Some(&lr), Some(&ar)) {
        RangeOverlap::Disjoint => {}
        RangeOverlap::StaticOverlap => {
            let target_name = place_display(mir, func, &lc);
            let holder_desc = describe_loan_holder(mir, func, loan);
            let how = if loan.mutable {
                "mutably borrowed"
            } else {
                "borrowed"
            };
            push_unique(
                errors,
                reported,
                line,
                format!("loan_overlap_{}_{}", loan.loan_id, is_write),
                CheckError::new(
                    format!(
                        "cannot borrow overlapping slices of `{target_name}` while it is {how} by {holder_desc}"
                    ),
                    span,
                )
                .with_secondary(loan.span, describe_loan_secondary(mir, func, loan))
                .with_fix("use non-overlapping ranges"),
            );
        }
        RangeOverlap::Dynamic(pair) => {
            let (ra, rb) = *pair;
            push_unique_borrow_check(chk08_out, disjoint_ranges_check(ra, rb, span, line));
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn report_freed_while_borrowed(
    mir: &MirModule,
    func: &MirFn,
    loan: &ActiveLoan,
    target: &Place,
    brace: Span,
    line: u32,
    reported: &mut std::collections::HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let escape_already_reported = errors.iter().any(|e| match e.check_fix {
        Some(CheckFix::InnerLocalBorrow {
            fn_id,
            src_id,
            dest_id,
        }) => fn_id == func.id && Some(src_id) == base_local(target) && dest_id == loan.holder,
        Some(CheckFix::ReturnLocalView { fn_id, local_id }) => {
            fn_id == func.id && Some(local_id) == base_local(target)
        }
        _ => false,
    });
    if escape_already_reported || errors.iter().any(|e| e.span == loan.span) {
        return;
    }
    let is_temp = base_local(target).is_some_and(|id| func.locals[id.0].is_temp);
    let target_name = if is_temp {
        "a temporary value".to_string()
    } else {
        format!("`{}`", place_display(mir, func, target))
    };
    let holder_desc = describe_loan_holder(mir, func, loan);
    let msg = if held_until_drop(mir, func, loan) {
        format!(
            "the drop of {holder_desc} uses {target_name}, which is freed first at the end of the block"
        )
    } else {
        format!(
            "{target_name} is freed at the end of the block while {holder_desc} still borrows it"
        )
    };
    let fix = if is_temp {
        format!("bind the value to a variable declared before {holder_desc}")
    } else {
        format!("declare {target_name} before {holder_desc}, so that it is freed after it")
    };
    let err = CheckError::new(msg, loan.span)
        .with_label("borrowed here")
        .with_secondary(brace, format!("{target_name} is freed here"))
        .with_fix(fix);
    push_unique(
        errors,
        reported,
        line,
        format!("freed_while_borrowed_{}", loan.loan_id),
        err,
    );
}

#[allow(clippy::too_many_arguments)]
fn report_loan_same_conflict(
    mir: &MirModule,
    func: &MirFn,
    loan: &ActiveLoan,
    target: &Place,
    is_write: bool,
    span: Span,
    line: u32,
    reported: &mut std::collections::HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let target_name = place_display(mir, func, target);
    if (loan.kind == LoanKind::View || (func.locals[loan.holder.0].is_temp && loan.line == line))
        && reported.contains(&(line, format!("alias_call_{target_name}")))
    {
        return;
    }
    let same_access = format!("same_access_{target_name}_{}_{is_write}", span.start);
    let already_reported = !reported.insert((line, same_access));
    if already_reported && loan.kind == LoanKind::For {
        return;
    }
    let holder_desc = describe_loan_holder(mir, func, loan);
    let msg = if is_write && loan.mutable {
        format!("cannot mutate `{target_name}` while it is mutably borrowed by {holder_desc}")
    } else if is_write {
        format!("cannot mutate `{target_name}` while it is borrowed by {holder_desc}")
    } else {
        format!("cannot read `{target_name}` while it is mutably borrowed by {holder_desc}")
    };
    let mut err = CheckError::new(msg, span);
    if loan.line == line
        && matches!(loan.kind, LoanKind::Call | LoanKind::Comparison)
        && loan.span.end > loan.span.start
        && loan.span != span
    {
        err = err
            .with_label(if is_write {
                "changed here"
            } else {
                "read here"
            })
            .with_secondary(loan.span, "lent here");
    } else {
        err = err.with_secondary(loan.span, describe_loan_secondary(mir, func, loan));
    }
    push_unique(
        errors,
        reported,
        line,
        format!("loan_conflict_{}_{}", loan.loan_id, is_write),
        with_loan_fix(mir, func, loan, &target_name, line, err),
    );
}

pub(super) fn find_conflicting_loan<'a>(
    mir: &MirModule,
    func: &MirFn,
    state: &'a FlowState,
    place: &Place,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    is_write: bool,
) -> Option<&'a ActiveLoan> {
    state.loans.values().find(|loan| {
        (is_write || loan.mutable)
            && loan_effective_targets(mir, func, loan, state, place_borrows)
                .iter()
                .any(|t| !matches!(places_overlap(func, t, place), Overlap::Disjoint))
    })
}

pub(super) fn move_path_display(mir: &MirModule, func: &MirFn, path: &MovePath) -> String {
    let loc = &func.locals[path.local.0];
    let mut s = if !loc.is_temp {
        loc.name.clone()
    } else if let Some(ref expr) = loc.source_expr {
        expr.clone()
    } else {
        "this value".to_string()
    };
    let mut cur_ty = match &loc.ty {
        MirType::Ptr(inner) => inner.as_ref(),
        other => other,
    };
    for &fidx in &path.fields {
        let MirType::Struct(sid) = cur_ty else {
            break;
        };
        let Some(field) = mir.structs.get(sid.0).and_then(|st| st.fields.get(fidx)) else {
            break;
        };
        s.push('.');
        s.push_str(&field.name);
        cur_ty = &field.ty;
    }
    s
}

pub(super) fn place_display(mir: &MirModule, func: &MirFn, place: &Place) -> String {
    let mut s = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            let loc = &func.locals[id.0];
            if !loc.is_temp {
                loc.name.clone()
            } else if let Some(ref expr) = loc.source_expr {
                expr.clone()
            } else {
                "this value".to_string()
            }
        }
        PlaceBase::Global(gid) => mir
            .globals
            .get(gid.0)
            .map_or_else(|| "this global".to_string(), |g| g.name.clone()),
    };
    for proj in &place.projections {
        if let Projection::Field {
            struct_id,
            field_idx,
            ..
        } = proj
            && let Some(st) = mir.structs.get(struct_id.0)
            && let Some(field) = st.fields.get(*field_idx)
        {
            s.push('.');
            s.push_str(&field.name);
        }
    }
    s
}
