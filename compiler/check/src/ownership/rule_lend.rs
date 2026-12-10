use std::collections::HashMap;

use proto_mir::{
    BlockId, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode, Place, PlaceBase,
    Projection, Span, alloc_guard_flag, assign_guard_flag_stmt, splice_guarded_self_check,
    splice_self_check,
};

use super::borrows::expand_place_borrows;
use super::{ActiveLoan, FlowState, Pos};

#[derive(Debug, Clone)]
pub(super) struct PendingRuleCheck {
    pub bb_idx: usize,
    pub stmt_idx: usize,
    pub struct_place: Place,
    pub struct_idx: usize,
    pub field_idx: usize,
    pub start_pos: Pos,
    pub span: Span,
    pub line: u32,
}

pub(super) fn rule_field_targets(
    mir: &MirModule,
    target: &Place,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<(Place, usize, usize)> {
    let mut places = vec![target.clone()];
    if target.projections.is_empty()
        && matches!(target.base, PlaceBase::Local(_) | PlaceBase::Deref(_))
    {
        expand_place_borrows(mir, target, place_borrows, &mut places);
    }
    let mut out = Vec::new();
    for p in &places {
        let mut prefix = Vec::new();
        let mut per_place = Vec::new();
        for proj in &p.projections {
            if let Projection::Field {
                struct_id,
                field_idx,
                ..
            } = proj
                && mir
                    .structs
                    .get(struct_id.0)
                    .and_then(|s| s.field_rule_check(*field_idx))
                    .is_some()
            {
                let struct_place = Place {
                    base: p.base,
                    projections: prefix.clone(),
                    ty: MirType::Struct(*struct_id),
                };
                per_place.push((struct_place, struct_id.0, *field_idx));
            }
            prefix.push(proj.clone());
        }
        for item in per_place.into_iter().rev() {
            if !out.contains(&item) {
                out.push(item);
            }
        }
    }
    out
}

fn active_mut_loan_covers(
    mir: &MirModule,
    state: &FlowState,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    struct_place: &Place,
    struct_idx: usize,
    field_idx: usize,
) -> bool {
    state.loans.values().any(|loan| {
        loan.mutable
            && rule_field_targets(mir, &loan.target, place_borrows)
                .into_iter()
                .any(|(sp, sid, fi)| sp == *struct_place && sid == struct_idx && fi == field_idx)
    })
}

fn push_unique_rule_check(out: &mut Vec<PendingRuleCheck>, item: PendingRuleCheck) {
    let dup = out.iter().any(|existing| {
        existing.bb_idx == item.bb_idx
            && existing.stmt_idx == item.stmt_idx
            && existing.struct_place == item.struct_place
            && existing.struct_idx == item.struct_idx
            && existing.field_idx == item.field_idx
    });
    if !dup {
        out.push(item);
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn record_ended_mut_loan(
    mir: &MirModule,
    state: &FlowState,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    loan: &ActiveLoan,
    bb_idx: usize,
    stmt_idx: usize,
    span: Span,
    line: u32,
    out: &mut Vec<PendingRuleCheck>,
) {
    if !loan.mutable {
        return;
    }
    for (struct_place, struct_idx, field_idx) in
        rule_field_targets(mir, &loan.target, place_borrows)
    {
        if active_mut_loan_covers(
            mir,
            state,
            place_borrows,
            &struct_place,
            struct_idx,
            field_idx,
        ) {
            continue;
        }
        push_unique_rule_check(
            out,
            PendingRuleCheck {
                bb_idx,
                stmt_idx,
                struct_place,
                struct_idx,
                field_idx,
                start_pos: loan.start_pos,
                span,
                line,
            },
        );
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn record_temp_mut_call_ends(
    mir: &MirModule,
    func: &MirFn,
    state: &FlowState,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    args: &[Operand],
    param_modes: &[ParamMode],
    bb_idx: usize,
    after_stmt_idx: usize,
    span: Span,
    line: u32,
    out: &mut Vec<PendingRuleCheck>,
) {
    for (arg, mode) in args.iter().zip(param_modes.iter()) {
        if *mode != ParamMode::Mut {
            continue;
        }
        let Operand::AddrOf(p) = arg else {
            continue;
        };
        if !p.projections.is_empty() {
            continue;
        }
        let PlaceBase::Local(tmp) = p.base else {
            continue;
        };
        if !func.locals[tmp.0].is_temp {
            continue;
        }
        let Some(borrowed) = place_borrows.get(&tmp) else {
            continue;
        };
        for bp in borrowed {
            for (struct_place, struct_idx, field_idx) in rule_field_targets(mir, bp, place_borrows)
            {
                if active_mut_loan_covers(
                    mir,
                    state,
                    place_borrows,
                    &struct_place,
                    struct_idx,
                    field_idx,
                ) {
                    continue;
                }
                push_unique_rule_check(
                    out,
                    PendingRuleCheck {
                        bb_idx,
                        stmt_idx: after_stmt_idx,
                        struct_place,
                        struct_idx,
                        field_idx,
                        start_pos: Pos {
                            bb: BlockId(bb_idx),
                            stmt_idx: after_stmt_idx.saturating_sub(1),
                        },
                        span,
                        line,
                    },
                );
            }
        }
    }
}

enum PendingEdit {
    CheckStmt(MirStmt),
    RuleCheck {
        check: PendingRuleCheck,
        guard: Option<MirLocalId>,
    },
    GuardStmt(MirStmt),
}

fn place_has_index(place: &Place) -> bool {
    place
        .projections
        .iter()
        .any(|p| matches!(p, Projection::Index { .. }))
}

pub(super) fn apply_pending_edits(
    mir: &mut MirModule,
    fn_idx: usize,
    pending_checks: Vec<(usize, usize, MirStmt)>,
    pending_rules: Vec<PendingRuleCheck>,
) {
    let mut edits: Vec<(usize, usize, u8, usize, PendingEdit)> = Vec::new();
    let mut seq = 0usize;

    for (bb_idx, stmt_idx, chk) in pending_checks {
        edits.push((bb_idx, stmt_idx, 3, seq, PendingEdit::CheckStmt(chk)));
        seq += 1;
    }

    for check in pending_rules {
        let needs_guard =
            place_has_index(&check.struct_place) && check.start_pos.bb.0 != check.bb_idx;
        let guard = if needs_guard {
            let flag_id = alloc_guard_flag(&mut mir.functions[fn_idx], check.span, check.line);
            let init_stmt = assign_guard_flag_stmt(flag_id, false, check.span, check.line);
            edits.push((0, 0, 0, seq, PendingEdit::GuardStmt(init_stmt)));
            seq += 1;
            let set_stmt = assign_guard_flag_stmt(flag_id, true, check.span, check.line);
            edits.push((
                check.start_pos.bb.0,
                check.start_pos.stmt_idx + 1,
                1,
                seq,
                PendingEdit::GuardStmt(set_stmt),
            ));
            seq += 1;
            Some(flag_id)
        } else {
            None
        };
        edits.push((
            check.bb_idx,
            check.stmt_idx,
            2,
            seq,
            PendingEdit::RuleCheck { check, guard },
        ));
        seq += 1;
    }

    edits.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| b.2.cmp(&a.2))
            .then_with(|| b.3.cmp(&a.3))
    });

    let func = &mut mir.functions[fn_idx];
    let structs = &mir.structs;
    for (bb_idx, stmt_idx, _, _, edit) in edits {
        match edit {
            PendingEdit::CheckStmt(stmt) | PendingEdit::GuardStmt(stmt) => {
                func.blocks[bb_idx].stmts.insert(stmt_idx, stmt);
            }
            PendingEdit::RuleCheck { check, guard } => {
                let Some(template) = structs
                    .get(check.struct_idx)
                    .and_then(|s| s.field_rule_check(check.field_idx))
                else {
                    continue;
                };
                if let Some(flag_id) = guard {
                    splice_guarded_self_check(
                        func,
                        bb_idx,
                        stmt_idx,
                        flag_id,
                        template,
                        &check.struct_place,
                        check.span,
                        check.line,
                    );
                } else {
                    splice_self_check(
                        func,
                        bb_idx,
                        stmt_idx,
                        template,
                        &check.struct_place,
                        check.span,
                        check.line,
                    );
                }
            }
        }
    }
}
