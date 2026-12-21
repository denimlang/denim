//! Runs the struct rule check again when a `mut` loan of a ruled field ends.

use std::collections::HashMap;

use denim_mir::{
    BasicBlock, BlockId, MirFn, MirLocal, MirLocalId, MirModule, MirStmt, MirType, Operand,
    ParamMode, Place, PlaceBase, Projection, Rvalue, Span, Terminator,
};

use super::borrows::expand_place_borrows;
use super::{ActiveLoan, FlowState, Pos};

#[derive(Debug, Clone)]
pub(super) struct PendingRuleCheck {
    pub bb_idx: usize,
    pub stmt_idx: usize,
    pub struct_place: Place,
    pub struct_idx: usize,
    pub start_pos: Pos,
    pub span: Span,
    pub line: u32,
}

pub(super) fn rule_field_targets(
    mir: &MirModule,
    target: &Place,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
) -> Vec<(Place, usize)> {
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
                    .is_some_and(|s| s.rule_check_fn.is_some() && s.is_ruled_field(*field_idx))
            {
                let struct_place = Place {
                    base: p.base,
                    projections: prefix.clone(),
                    ty: MirType::Struct(*struct_id),
                };
                per_place.push((struct_place, struct_id.0));
            }
            prefix.push(proj.clone());
        }
        if let MirType::Struct(struct_id) = p.ty
            && mir
                .structs
                .get(struct_id.0)
                .is_some_and(|s| s.rule_check_fn.is_some())
        {
            per_place.push((p.clone(), struct_id.0));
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
) -> bool {
    state.loans.values().any(|loan| {
        loan.mutable
            && rule_field_targets(
                mir,
                loan.rule_target.as_ref().unwrap_or(&loan.target),
                place_borrows,
            )
            .into_iter()
            .any(|(sp, sid)| sp == *struct_place && sid == struct_idx)
    })
}

fn push_unique_rule_check(out: &mut Vec<PendingRuleCheck>, item: PendingRuleCheck) {
    let dup = out.iter().any(|existing| {
        existing.bb_idx == item.bb_idx
            && existing.stmt_idx == item.stmt_idx
            && existing.struct_place == item.struct_place
            && existing.struct_idx == item.struct_idx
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
    for (struct_place, struct_idx) in rule_field_targets(
        mir,
        loan.rule_target.as_ref().unwrap_or(&loan.target),
        place_borrows,
    ) {
        if active_mut_loan_covers(mir, state, place_borrows, &struct_place, struct_idx) {
            continue;
        }
        push_unique_rule_check(
            out,
            PendingRuleCheck {
                bb_idx,
                stmt_idx,
                struct_place,
                struct_idx,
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
    mut_borrowed_places: &HashMap<MirLocalId, Vec<Place>>,
    args: &[Operand],
    param_modes: &[ParamMode],
    bb_idx: usize,
    after_stmt_idx: usize,
    span: Span,
    line: u32,
    out: &mut Vec<PendingRuleCheck>,
) {
    for (arg, mode) in args.iter().zip(param_modes.iter()) {
        let (tmp, borrowed) = if *mode == ParamMode::Mut {
            let Operand::AddrOf(p) = arg else {
                continue;
            };
            if !p.projections.is_empty() {
                continue;
            }
            let PlaceBase::Local(tmp) = p.base else {
                continue;
            };
            let Some(borrowed) = place_borrows.get(&tmp) else {
                continue;
            };
            (tmp, borrowed)
        } else if let Operand::Copy(p) | Operand::Move(p) = arg
            && p.projections.is_empty()
            && let PlaceBase::Local(tmp) = p.base
            && mir.contains_mut_ptr(&func.locals[tmp.0].ty)
        {
            let Some(borrowed) = mut_borrowed_places.get(&tmp) else {
                continue;
            };
            (tmp, borrowed)
        } else {
            continue;
        };
        if !func.locals[tmp.0].is_temp {
            continue;
        }
        for bp in borrowed {
            for (struct_place, struct_idx) in rule_field_targets(mir, bp, place_borrows) {
                if active_mut_loan_covers(mir, state, place_borrows, &struct_place, struct_idx) {
                    continue;
                }
                push_unique_rule_check(
                    out,
                    PendingRuleCheck {
                        bb_idx,
                        stmt_idx: after_stmt_idx,
                        struct_place,
                        struct_idx,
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

fn alloc_guard_flag(func: &mut MirFn, span: Span, line: u32) -> MirLocalId {
    let id = MirLocalId(func.locals.len());
    func.locals.push(MirLocal {
        id,
        name: format!("_rf{}", id.0),
        ty: MirType::Bool,
        is_param: false,
        is_temp: true,
        is_mut: true,
        mode: ParamMode::Read,
        is_ghost: false,
        is_with_loan: false,
        is_borrowed: false,
        decl_depth: 0,
        source_expr: None,
        elem_rule: None,
        decl_span: span,
        decl_line: line,
    });
    id
}

fn assign_guard_flag_stmt(flag_id: MirLocalId, value: bool, span: Span, line: u32) -> MirStmt {
    MirStmt::Assign {
        place: Place::local(flag_id, MirType::Bool),
        rvalue: Box::new(Rvalue::Use(Operand::ConstBool(value))),
        span,
        line,
    }
}

#[allow(clippy::too_many_arguments)]
fn insert_guarded_rule_call(
    func: &mut MirFn,
    bb_idx: usize,
    stmt_idx: usize,
    flag_id: MirLocalId,
    call_stmt: MirStmt,
    span: Span,
    line: u32,
) {
    let tail_stmts = func.blocks[bb_idx].stmts.split_off(stmt_idx);
    let orig_term = std::mem::replace(&mut func.blocks[bb_idx].terminator, Terminator::Unreachable);
    let orig_term_line = func.blocks[bb_idx].term_line;
    let orig_term_span = func.blocks[bb_idx].term_span;
    let alloc_holder = func.blocks[bb_idx].alloc_holder;
    let in_alloc_none = func.blocks[bb_idx].in_alloc_none;
    let check_bb = BlockId(func.blocks.len());
    let after_bb = BlockId(func.blocks.len() + 1);
    func.blocks[bb_idx].terminator = Terminator::Branch {
        cond: Operand::Copy(Place::local(flag_id, MirType::Bool)),
        then_bb: check_bb,
        else_bb: after_bb,
        line,
    };
    func.blocks[bb_idx].term_line = line;
    func.blocks[bb_idx].term_span = span;
    func.blocks.push(BasicBlock {
        id: check_bb,
        stmts: vec![
            assign_guard_flag_stmt(flag_id, false, span, line),
            call_stmt,
        ],
        terminator: Terminator::Goto(after_bb),
        term_line: line,
        term_span: span,
        alloc_holder,
        in_alloc_none,
    });
    func.blocks.push(BasicBlock {
        id: after_bb,
        stmts: tail_stmts,
        terminator: orig_term,
        term_line: orig_term_line,
        term_span: orig_term_span,
        alloc_holder,
        in_alloc_none,
    });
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
                let Some(rule_fn) = structs.get(check.struct_idx).and_then(|s| s.rule_check_fn)
                else {
                    continue;
                };
                let call_stmt = MirStmt::Call {
                    dest: None,
                    callee: rule_fn,
                    args: vec![Operand::Copy(check.struct_place)],
                    arg_spans: vec![check.span],
                    span: check.span,
                    line: check.line,
                };
                if let Some(flag_id) = guard {
                    insert_guarded_rule_call(
                        func, bb_idx, stmt_idx, flag_id, call_stmt, check.span, check.line,
                    );
                } else {
                    func.blocks[bb_idx].stmts.insert(stmt_idx, call_stmt);
                }
            }
        }
    }
}
