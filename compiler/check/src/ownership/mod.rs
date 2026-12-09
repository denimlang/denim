mod borrows;
mod diag;
mod verify;

use std::collections::{BTreeMap, HashMap, HashSet};

use proto_mir::{
    BlockId, LoanKind, MirFn, MirLocalId, MirModule, MirStmt, Operand, Place, PlaceBase, Rvalue,
    Span, Terminator,
};

use crate::liveness::{block_successors, compute_view_holder_liveness};
use crate::views::{FlowInfo, FnEscapeSummary};
use crate::{CheckError, effective_span, line_of_offset, span_of_line};

use borrows::{
    SyntheticLoanMap, collect_closure_mut_captures, collect_mut_borrowed_places,
    collect_place_borrows, collect_synthetic_view_loans, insert_synthetic_loans,
};
use diag::{exact_stmt_span, stmt_line};
use verify::{VerifyCtx, check_operand_use, verify_and_step_stmt};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Pos {
    pub bb: BlockId,
    pub stmt_idx: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct MoveInfo {
    pub span: Span,
    pub line: u32,
    pub pos: Pos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ActiveLoan {
    pub loan_id: u32,
    pub holder: MirLocalId,
    pub target: Place,
    pub mutable: bool,
    pub kind: LoanKind,
    pub span: Span,
    pub line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct FlowState {
    pub moved: BTreeMap<MirLocalId, MoveInfo>,
    pub loans: BTreeMap<u32, ActiveLoan>,
}

impl FlowState {
    fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (&lid, &info) in &other.moved {
            if let std::collections::btree_map::Entry::Vacant(e) = self.moved.entry(lid) {
                e.insert(info);
                changed = true;
            }
        }
        for (&id, loan) in &other.loans {
            if let std::collections::btree_map::Entry::Vacant(e) = self.loans.entry(id) {
                e.insert(loan.clone());
                changed = true;
            }
        }
        changed
    }
}

pub(crate) fn check_fn_ownership(
    source: &str,
    mir: &mut MirModule,
    fn_idx: usize,
    summaries: &[FnEscapeSummary],
    flow_info: Option<&FlowInfo>,
    errors: &mut Vec<CheckError>,
) {
    if mir.functions[fn_idx].blocks.is_empty() {
        return;
    }

    let place_borrows = collect_place_borrows(mir, &mir.functions[fn_idx], summaries, flow_info);
    let mut_borrowed_places = collect_mut_borrowed_places(&mir.functions[fn_idx]);
    let (synthetic_loans, extra_tracked) = collect_synthetic_view_loans(
        mir,
        &mir.functions[fn_idx],
        summaries,
        flow_info,
        &place_borrows,
    );
    let view_live_before = compute_view_holder_liveness(&mir.functions[fn_idx], &extra_tracked);
    let in_states = compute_block_entry_states(
        source,
        mir,
        &mir.functions[fn_idx],
        &view_live_before,
        &synthetic_loans,
    );
    let closure_mut_captures = collect_closure_mut_captures(&mir.functions[fn_idx]);

    let pending_checks = verify_all_blocks(
        source,
        mir,
        &mir.functions[fn_idx],
        in_states,
        &view_live_before,
        &closure_mut_captures,
        &place_borrows,
        &mut_borrowed_places,
        &synthetic_loans,
        errors,
    );

    for (bb_idx, stmt_idx, chk) in pending_checks.into_iter().rev() {
        mir.functions[fn_idx].blocks[bb_idx]
            .stmts
            .insert(stmt_idx, chk);
    }
}

fn compute_block_entry_states(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    view_live_before: &[Vec<HashSet<MirLocalId>>],
    synthetic_loans: &SyntheticLoanMap,
) -> Vec<Option<FlowState>> {
    let mut in_states: Vec<Option<FlowState>> = vec![None; func.blocks.len()];
    in_states[0] = Some(FlowState::default());

    let mut worklist = vec![BlockId(0)];
    while let Some(bb_id) = worklist.pop() {
        let Some(mut state) = in_states[bb_id.0].clone() else {
            continue;
        };
        let mut cur_line = line_of_offset(source, func.span.start);
        for (stmt_idx, stmt) in func.blocks[bb_id.0].stmts.iter().enumerate() {
            expire_dead_view_loans(&mut state, &view_live_before[bb_id.0][stmt_idx]);
            let pos = Pos {
                bb: bb_id,
                stmt_idx,
            };
            step_state_only(mir, func, stmt, pos, &mut state, &mut cur_line, source);
            let s = exact_stmt_span(source, stmt, cur_line);
            insert_synthetic_loans(synthetic_loans, pos, s, cur_line, &mut state);
        }
        if let Some(term_live) = view_live_before[bb_id.0].last() {
            expire_dead_view_loans(&mut state, term_live);
        }
        for succ in block_successors(&func.blocks[bb_id.0].terminator) {
            match &mut in_states[succ.0] {
                None => {
                    in_states[succ.0] = Some(state.clone());
                    worklist.push(succ);
                }
                Some(existing) => {
                    if existing.join_from(&state) {
                        worklist.push(succ);
                    }
                }
            }
        }
    }
    in_states
}

#[allow(clippy::too_many_arguments)]
fn verify_all_blocks(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    in_states: Vec<Option<FlowState>>,
    view_live_before: &[Vec<HashSet<MirLocalId>>],
    closure_mut_captures: &HashMap<MirLocalId, Vec<Place>>,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    mut_borrowed_places: &HashMap<MirLocalId, Vec<Place>>,
    synthetic_loans: &SyntheticLoanMap,
    errors: &mut Vec<CheckError>,
) -> Vec<(usize, usize, MirStmt)> {
    let mut reported: HashSet<(u32, String)> = HashSet::new();
    let mut pending_checks: Vec<(usize, usize, MirStmt)> = Vec::new();
    let fn_start_line = line_of_offset(source, func.span.start);

    for (bb_idx, opt_state) in in_states.into_iter().enumerate() {
        let Some(mut state) = opt_state else {
            continue;
        };
        let bb_id = BlockId(bb_idx);
        let mut cur_line = fn_start_line;
        let mut chk08_scratch: Vec<MirStmt> = Vec::new();

        for (stmt_idx, stmt) in func.blocks[bb_idx].stmts.iter().enumerate() {
            expire_dead_view_loans(&mut state, &view_live_before[bb_idx][stmt_idx]);
            let l = stmt_line(stmt);
            if l > 0 {
                cur_line = l;
            }
            let span = exact_stmt_span(source, stmt, cur_line);
            let pos = Pos {
                bb: bb_id,
                stmt_idx,
            };
            chk08_scratch.clear();
            let stmt_is_call = match stmt {
                MirStmt::Call { .. } | MirStmt::CallIndirect { .. } => true,
                MirStmt::Assign { rvalue, .. } => {
                    matches!(
                        rvalue.as_ref(),
                        Rvalue::ListLit { .. } | Rvalue::TryListLit { .. }
                    )
                }
                _ => false,
            };
            let mut ctx = VerifyCtx {
                mir,
                func,
                closure_mut_captures,
                place_borrows,
                mut_borrowed_places,
                state: &mut state,
                moved_in_stmt: HashSet::new(),
                stmt_is_call,
                reported: &mut reported,
                errors,
                chk08_out: &mut chk08_scratch,
            };
            verify_and_step_stmt(&mut ctx, stmt, pos, span, cur_line);
            insert_synthetic_loans(synthetic_loans, pos, span, cur_line, &mut state);
            for chk in chk08_scratch.drain(..) {
                pending_checks.push((bb_idx, stmt_idx, chk));
            }
        }

        verify_terminator(
            source,
            mir,
            func,
            bb_id,
            cur_line,
            closure_mut_captures,
            place_borrows,
            mut_borrowed_places,
            &mut state,
            &mut reported,
            errors,
        );
    }
    pending_checks
}

#[allow(clippy::too_many_arguments)]
fn verify_terminator(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    bb_id: BlockId,
    cur_line: u32,
    closure_mut_captures: &HashMap<MirLocalId, Vec<Place>>,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    mut_borrowed_places: &HashMap<MirLocalId, Vec<Place>>,
    state: &mut FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let bb = &func.blocks[bb_id.0];
    let term_pos = Pos {
        bb: bb_id,
        stmt_idx: bb.stmts.len(),
    };
    let term_line = if bb.term_line > 0 {
        bb.term_line
    } else {
        cur_line
    };
    let term_span = effective_span(source, bb.term_span, term_line);
    let mut unused_chk = Vec::new();
    let mut ctx = VerifyCtx {
        mir,
        func,
        closure_mut_captures,
        place_borrows,
        mut_borrowed_places,
        state,
        moved_in_stmt: HashSet::new(),
        stmt_is_call: false,
        reported,
        errors,
        chk08_out: &mut unused_chk,
    };
    match &bb.terminator {
        Terminator::Branch { cond, line, .. } => {
            let l = if *line > 0 { *line } else { term_line };
            check_operand_use(&mut ctx, cond, term_pos, span_of_line(source, l), l);
        }
        Terminator::Return(Some(op)) => {
            check_operand_use(&mut ctx, op, term_pos, term_span, term_line);
        }
        Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
    }
}

fn step_state_only(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    pos: Pos,
    state: &mut FlowState,
    cur_line: &mut u32,
    source: &str,
) {
    let l = stmt_line(stmt);
    if l > 0 {
        *cur_line = l;
    }
    let s = exact_stmt_span(source, stmt, *cur_line);
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            record_rvalue_moves(mir, func, rvalue, pos, s, *cur_line, state);
            clear_moved_if_plain_local(state, place);
        }
        MirStmt::Call { dest, args, .. } => {
            for a in args {
                record_operand_move(mir, func, a, pos, s, *cur_line, state);
            }
            if let Some(d) = dest {
                clear_moved_if_plain_local(state, d);
            }
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            record_operand_move(mir, func, callee, pos, s, *cur_line, state);
            for a in args {
                record_operand_move(mir, func, a, pos, s, *cur_line, state);
            }
            if let Some(d) = dest {
                clear_moved_if_plain_local(state, d);
            }
        }
        MirStmt::ListPush { value, .. } | MirStmt::LockSet { value, .. } => {
            record_operand_move(mir, func, value, pos, s, *cur_line, state);
        }
        MirStmt::LoanStart {
            loan_id,
            holder,
            target,
            mutable,
            kind,
            span,
            line,
        } => {
            state.loans.insert(
                *loan_id,
                ActiveLoan {
                    loan_id: *loan_id,
                    holder: *holder,
                    target: target.clone(),
                    mutable: *mutable,
                    kind: *kind,
                    span: *span,
                    line: *line,
                },
            );
        }
        MirStmt::LoanEnd(id) => {
            state.loans.remove(id);
        }
        _ => {}
    }
}

pub(super) fn clear_moved_if_plain_local(state: &mut FlowState, place: &Place) {
    if place.projections.is_empty()
        && let PlaceBase::Local(id) = place.base
    {
        state.moved.remove(&id);
    }
}

fn record_operand_move(
    mir: &MirModule,
    func: &MirFn,
    op: &Operand,
    pos: Pos,
    span: Span,
    line: u32,
    state: &mut FlowState,
) {
    if let Operand::Move(p) = op
        && !mir.is_copy_type(&p.ty)
        && p.projections.is_empty()
        && let PlaceBase::Local(id) = p.base
        && !func.locals[id.0].is_temp
    {
        state
            .moved
            .entry(id)
            .or_insert(MoveInfo { span, line, pos });
    }
}

fn record_rvalue_moves(
    mir: &MirModule,
    func: &MirFn,
    rv: &Rvalue,
    pos: Pos,
    span: Span,
    line: u32,
    state: &mut FlowState,
) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::ResultOk(Some(op))
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::LockReplace { value: op, .. }
        | Rvalue::ListTryPush { value: op, .. } => {
            record_operand_move(mir, func, op, pos, span, line, state);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                record_operand_move(mir, func, op, pos, span, line, state);
            }
        }
        Rvalue::EnumLit { args, .. } | Rvalue::ArrayLit { elems: args, .. } => {
            for op in args {
                record_operand_move(mir, func, op, pos, span, line, state);
            }
        }
        Rvalue::ReadPayload {
            place,
            move_out: true,
            ..
        } => {
            record_operand_move(
                mir,
                func,
                &Operand::Move(place.clone()),
                pos,
                span,
                line,
                state,
            );
        }
        Rvalue::MakeClosure {
            is_own: true,
            captures,
            ..
        } => {
            for c in captures {
                record_operand_move(mir, func, &c.operand, pos, c.span, line, state);
            }
        }
        _ => {}
    }
}

fn expire_dead_view_loans(state: &mut FlowState, live_holders: &HashSet<MirLocalId>) {
    state.loans.retain(|_, loan| {
        !matches!(loan.kind, LoanKind::View | LoanKind::Closure)
            || live_holders.contains(&loan.holder)
    });
}
