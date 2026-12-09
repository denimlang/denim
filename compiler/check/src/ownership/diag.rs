use std::collections::HashMap;

use proto_mir::{
    CheckFact, CheckKind, LoanKind, MirFn, MirLocalId, MirModule, MirStmt, Place, PlaceBase,
    Projection, Span,
};

use crate::liveness::{can_reach, find_last_use_line};
use crate::{CheckError, effective_span, push_unique};

use super::borrows::{
    Overlap, expand_place_borrows, operands_statically_equal, places_overlap, same_base,
};
use super::verify::VerifyCtx;
use super::{ActiveLoan, FlowState, MoveInfo, Pos};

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
            format!("moved on line {}", origin.line),
            format!(
                "call `{name}.clone()` before moving it, or do not use `{name}` after line {}",
                origin.line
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

pub(super) fn describe_loan_secondary(func: &MirFn, loan: &ActiveLoan) -> String {
    let holder_desc = describe_loan_holder(func, loan);
    if func.locals[loan.holder.0].is_temp {
        format!("borrowed by {holder_desc}")
    } else {
        format!("borrowed by {holder_desc} on line {}", loan.line)
    }
}

pub(super) fn describe_loan_holder(func: &MirFn, loan: &ActiveLoan) -> String {
    let loc = &func.locals[loan.holder.0];
    if !loc.is_temp {
        return format!("`{}`", loc.name);
    }
    match loan.kind {
        LoanKind::Closure => format!("the closure on line {}", loan.line),
        LoanKind::For => format!("the `for` loop on line {}", loan.line),
        LoanKind::With => format!("the `with` block on line {}", loan.line),
        LoanKind::Switch => format!("the `switch` arm on line {}", loan.line),
        LoanKind::View => format!("the view on line {}", loan.line),
    }
}

pub(super) fn loan_conflict_fix(
    func: &MirFn,
    loan: &ActiveLoan,
    target_name: &str,
    conflict_line: u32,
) -> String {
    let holder_loc = &func.locals[loan.holder.0];
    let holder_desc = describe_loan_holder(func, loan);
    if !holder_loc.is_temp
        && matches!(loan.kind, LoanKind::View | LoanKind::Closure)
        && let Some(last_line) = find_last_use_line(func, loan.holder, conflict_line)
    {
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
    }
}

fn loan_effective_targets(
    mir: &MirModule,
    loan: &ActiveLoan,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<Place> {
    let mut targets = Vec::new();
    if loan.kind == LoanKind::View {
        expand_place_borrows(mir, &loan.target, place_borrows, &mut targets);
    } else {
        targets.push(loan.target.clone());
    }
    targets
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

    for loan in ctx.state.loans.values() {
        if access_root == Some(loan.holder) || (!is_write && !loan.mutable) {
            continue;
        }
        for target in loan_effective_targets(ctx.mir, loan, ctx.place_borrows) {
            match places_overlap(ctx.func, &target, place) {
                Overlap::Disjoint => {}
                Overlap::Same => {
                    let target_name = place_display(ctx.mir, ctx.func, &target);
                    if (loan.kind == LoanKind::View
                        || (ctx.func.locals[loan.holder.0].is_temp && loan.line == line))
                        && ctx
                            .reported
                            .contains(&(line, format!("alias_call_{target_name}")))
                    {
                        continue;
                    }
                    let holder_desc = describe_loan_holder(ctx.func, loan);
                    let msg = if is_write && loan.mutable {
                        format!(
                            "cannot mutate `{target_name}` while it is mutably borrowed by {holder_desc}"
                        )
                    } else if is_write {
                        format!(
                            "cannot mutate `{target_name}` while it is borrowed by {holder_desc}"
                        )
                    } else {
                        format!(
                            "cannot read `{target_name}` while it is mutably borrowed by {holder_desc}"
                        )
                    };
                    let fix = loan_conflict_fix(ctx.func, loan, &target_name, line);
                    push_unique(
                        ctx.errors,
                        ctx.reported,
                        line,
                        format!("loan_conflict_{}_{}", loan.loan_id, is_write),
                        CheckError::new(msg, span)
                            .with_secondary(loan.span, describe_loan_secondary(ctx.func, loan))
                            .with_fix(fix),
                    );
                }
                Overlap::IndexedPair { lhs, rhs } => {
                    if operands_statically_equal(ctx.func, &lhs, &rhs) {
                        let target_name = place_display(ctx.mir, ctx.func, &target);
                        push_unique(
                            ctx.errors,
                            ctx.reported,
                            line,
                            format!("loan_same_idx_{}_{}", loan.loan_id, is_write),
                            CheckError::new(
                                format!(
                                    "cannot access `{target_name}` at the same index while mutably borrowed"
                                ),
                                span,
                            )
                            .with_secondary(loan.span, "already borrowed")
                            .with_fix("use two different indices"),
                        );
                    } else {
                        ctx.chk08_out.push(MirStmt::Check {
                            kind: CheckKind::BorrowDistinct,
                            span,
                            line,
                            fact: Box::new(CheckFact::NotEqual { lhs, rhs }),
                            proved: false,
                            certified: false,
                        });
                    }
                }
            }
        }
    }
}

pub(super) fn find_conflicting_loan<'a>(
    mir: &MirModule,
    state: &'a FlowState,
    place: &Place,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    is_write: bool,
) -> Option<&'a ActiveLoan> {
    state.loans.values().find(|loan| {
        (is_write || loan.mutable)
            && loan_effective_targets(mir, loan, place_borrows)
                .iter()
                .any(|t| same_base(t.base, place.base))
    })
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
