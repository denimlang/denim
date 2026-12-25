//! Ownership check: follows moves and active loans through the blocks of a function.

mod borrows;
mod diag;
mod ranges;
mod rule_lend;
mod self_views;
mod text_owner;
mod verify;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use denim_mir::{
    BlockId, LoanKind, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, PayloadKind, Place,
    PlaceBase, Projection, Rvalue, Span, Terminator,
};

use crate::liveness::{block_successors, compute_view_holder_liveness};
use crate::views::{FlowInfo, FnEscapeSummary};
use crate::{CheckError, effective_span, line_of_offset, span_of_line};

use borrows::{
    SyntheticLoanMap, ViewTracker, collect_closure_mut_captures, collect_mut_borrowed_places,
    collect_place_borrows, collect_synthetic_view_loans, insert_synthetic_loans,
    views_never_tracked,
};
use diag::{exact_stmt_span, stmt_line};
use ranges::{SliceOrigin, SliceRange, collect_slice_origins, holder_slice_range_for_target};
use rule_lend::{PendingRuleCheck, apply_pending_edits, record_ended_mut_loan};
use verify::{VerifyCtx, check_operand_use, verify_and_step_stmt};

pub(crate) use self_views::check_self_views;
pub(crate) use text_owner::TextSummary;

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
    pub rule_target: Option<Place>,
    pub mutable: bool,
    pub kind: LoanKind,
    pub(super) slice_range: Option<SliceRange>,
    pub start_pos: Pos,
    pub span: Span,
    pub line: u32,
}

/// Identifies a moved local (fields empty) or a moved struct-field chain; two paths
/// conflict if and only if one is a prefix of the other.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct MovePath {
    pub local: MirLocalId,
    pub fields: Vec<usize>,
}

impl MovePath {
    pub(super) fn from_place_prefix(place: &Place) -> Option<Self> {
        let local = match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => id,
            PlaceBase::Global(_) => return None,
        };
        let mut fields = Vec::new();
        for proj in &place.projections {
            match proj {
                Projection::Field { field_idx, .. } => fields.push(*field_idx),
                _ => break,
            }
        }
        Some(Self { local, fields })
    }

    pub(super) fn from_field_move_place(place: &Place) -> Option<Self> {
        let PlaceBase::Local(local) = place.base else {
            return None;
        };
        let mut fields = Vec::with_capacity(place.projections.len());
        for proj in &place.projections {
            match proj {
                Projection::Field { field_idx, .. } => fields.push(*field_idx),
                _ => return None,
            }
        }
        Some(Self { local, fields })
    }

    pub(super) fn from_drop_place(place: &Place) -> Option<Self> {
        let local = match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => id,
            PlaceBase::Global(_) => return None,
        };
        let mut fields = Vec::with_capacity(place.projections.len());
        for proj in &place.projections {
            match proj {
                Projection::Field { field_idx, .. } => fields.push(*field_idx),
                _ => return None,
            }
        }
        Some(Self { local, fields })
    }

    pub(super) fn overlaps(&self, other: &Self) -> bool {
        self.local == other.local
            && (self.fields.starts_with(&other.fields) || other.fields.starts_with(&self.fields))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct FlowState {
    pub moved: BTreeMap<MovePath, MoveInfo>,
    pub loans: BTreeMap<u32, ActiveLoan>,
    pub views: BTreeSet<(MirLocalId, MirLocalId)>,
}

impl FlowState {
    fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (path, &info) in &other.moved {
            if let std::collections::btree_map::Entry::Vacant(e) = self.moved.entry(path.clone()) {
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
        for &view in &other.views {
            changed |= self.views.insert(view);
        }
        changed
    }

    pub(super) fn is_viewed(&self, id: MirLocalId) -> bool {
        self.views.iter().any(|&(_, viewed)| viewed == id)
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

    let (place_borrows, mut_place_borrows) =
        collect_place_borrows(mir, &mir.functions[fn_idx], summaries, flow_info);
    let mut mut_borrowed_places = collect_mut_borrowed_places(&mir.functions[fn_idx]);
    for (h, ps) in &mut_place_borrows {
        let entry = mut_borrowed_places.entry(*h).or_default();
        for p in ps {
            if !entry.contains(p) {
                entry.push(p.clone());
            }
        }
    }
    let (slice_origins, write_counts) = collect_slice_origins(&mir.functions[fn_idx]);
    let (synthetic_loans, extra_tracked) = collect_synthetic_view_loans(
        mir,
        &mir.functions[fn_idx],
        summaries,
        flow_info,
        &place_borrows,
        &mut_borrowed_places,
    );
    let view_tracker = ViewTracker::new(
        mir,
        &mir.functions[fn_idx],
        summaries,
        flow_info,
        &place_borrows,
    );
    let first_state = FlowState {
        views: views_never_tracked(
            view_tracker.as_ref(),
            &mir.functions[fn_idx],
            &place_borrows,
        ),
        ..FlowState::default()
    };
    let view_live_before =
        compute_view_holder_liveness(mir, &mir.functions[fn_idx], &extra_tracked);
    let in_states = compute_block_entry_states(
        source,
        mir,
        &mir.functions[fn_idx],
        &view_live_before,
        &synthetic_loans,
        view_tracker.as_ref(),
        first_state,
        &slice_origins,
    );
    let closure_mut_captures = collect_closure_mut_captures(&mir.functions[fn_idx]);

    let errors_before = errors.len();
    let (pending_checks, pending_rules) = verify_all_blocks(
        source,
        mir,
        &mir.functions[fn_idx],
        in_states,
        &view_live_before,
        flow_info,
        &closure_mut_captures,
        &place_borrows,
        &mut_borrowed_places,
        &synthetic_loans,
        view_tracker.as_ref(),
        &slice_origins,
        &write_counts,
        errors,
    );

    let rules_to_apply = if errors.len() == errors_before {
        pending_rules
    } else {
        Vec::new()
    };
    apply_pending_edits(mir, fn_idx, pending_checks, rules_to_apply);
}

#[allow(clippy::too_many_arguments)]
fn compute_block_entry_states(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    view_live_before: &[Vec<HashSet<MirLocalId>>],
    synthetic_loans: &SyntheticLoanMap,
    view_tracker: Option<&ViewTracker<'_>>,
    first_state: FlowState,
    slice_origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
) -> Vec<Option<FlowState>> {
    let mut in_states: Vec<Option<FlowState>> = vec![None; func.blocks.len()];
    in_states[0] = Some(first_state);

    let mut worklist = vec![BlockId(0)];
    while let Some(bb_id) = worklist.pop() {
        let Some(mut state) = in_states[bb_id.0].clone() else {
            continue;
        };
        let mut cur_line = line_of_offset(source, func.span.start);
        for (stmt_idx, stmt) in func.blocks[bb_id.0].stmts.iter().enumerate() {
            expire_dead_view_loans(&mut state, &view_live_before[bb_id.0][stmt_idx]);
            if let Some(tracker) = view_tracker {
                tracker.forget_unreachable(&mut state, bb_id, stmt_idx);
            }
            let pos = Pos {
                bb: bb_id,
                stmt_idx,
            };
            step_state_only(
                mir,
                func,
                stmt,
                pos,
                slice_origins,
                &mut state,
                &mut cur_line,
                source,
            );
            let s = exact_stmt_span(source, stmt, cur_line);
            insert_synthetic_loans(
                func,
                synthetic_loans,
                slice_origins,
                pos,
                s,
                cur_line,
                &mut state,
            );
            release_moved_holders(mir, func, stmt, &mut state);
            if let Some(tracker) = view_tracker {
                tracker.record(&mut state, stmt);
            }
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
    flow_info: Option<&FlowInfo>,
    closure_mut_captures: &HashMap<MirLocalId, Vec<Place>>,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    mut_borrowed_places: &HashMap<MirLocalId, Vec<Place>>,
    synthetic_loans: &SyntheticLoanMap,
    view_tracker: Option<&ViewTracker<'_>>,
    slice_origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
    write_counts: &[usize],
    errors: &mut Vec<CheckError>,
) -> (Vec<(usize, usize, MirStmt)>, Vec<PendingRuleCheck>) {
    let mut reported: HashSet<(u32, String)> = HashSet::new();
    let mut pending_checks: Vec<(usize, usize, MirStmt)> = Vec::new();
    let mut pending_rules: Vec<PendingRuleCheck> = Vec::new();
    let fn_start_line = line_of_offset(source, func.span.start);

    for (bb_idx, opt_state) in in_states.into_iter().enumerate() {
        let Some(mut state) = opt_state else {
            continue;
        };
        let (cur_line, prev_line, prev_span) = verify_block_stmts(
            source,
            mir,
            func,
            bb_idx,
            fn_start_line,
            &view_live_before[bb_idx],
            flow_info,
            closure_mut_captures,
            place_borrows,
            mut_borrowed_places,
            synthetic_loans,
            view_tracker,
            slice_origins,
            write_counts,
            &mut state,
            &mut reported,
            errors,
            &mut pending_checks,
            &mut pending_rules,
        );

        if let Some(term_live) = view_live_before[bb_idx].last() {
            let expired = expire_dead_view_loans(&mut state, term_live);
            if !expired.is_empty() {
                let bb = &func.blocks[bb_idx];
                let (end_span, end_line) = if prev_line > 0 {
                    (prev_span, prev_line)
                } else if bb.term_line > 0 {
                    (
                        effective_span(source, bb.term_span, bb.term_line),
                        bb.term_line,
                    )
                } else {
                    (Span::new(0, 0), 0)
                };
                record_expired_loans(
                    mir,
                    &state,
                    place_borrows,
                    &expired,
                    bb_idx,
                    bb.stmts.len(),
                    end_span,
                    end_line,
                    &mut pending_rules,
                );
            }
        }

        if let Some(tracker) = view_tracker {
            tracker.forget_unreachable(
                &mut state,
                BlockId(bb_idx),
                func.blocks[bb_idx].stmts.len(),
            );
        }
        verify_terminator(
            source,
            mir,
            func,
            BlockId(bb_idx),
            cur_line,
            flow_info,
            closure_mut_captures,
            place_borrows,
            mut_borrowed_places,
            slice_origins,
            write_counts,
            &mut state,
            &mut reported,
            errors,
        );
    }
    (pending_checks, pending_rules)
}

#[allow(clippy::too_many_arguments)]
fn verify_block_stmts(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    bb_idx: usize,
    fn_start_line: u32,
    block_live_before: &[HashSet<MirLocalId>],
    flow_info: Option<&FlowInfo>,
    closure_mut_captures: &HashMap<MirLocalId, Vec<Place>>,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    mut_borrowed_places: &HashMap<MirLocalId, Vec<Place>>,
    synthetic_loans: &SyntheticLoanMap,
    view_tracker: Option<&ViewTracker<'_>>,
    slice_origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
    write_counts: &[usize],
    state: &mut FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    pending_checks: &mut Vec<(usize, usize, MirStmt)>,
    pending_rules: &mut Vec<PendingRuleCheck>,
) -> (u32, u32, Span) {
    let bb_id = BlockId(bb_idx);
    let mut cur_line = fn_start_line;
    let mut prev_line = 0u32;
    let mut prev_span = Span::new(0, 0);
    let mut chk08_scratch: Vec<MirStmt> = Vec::new();

    for (stmt_idx, stmt) in func.blocks[bb_idx].stmts.iter().enumerate() {
        let expired = expire_dead_view_loans(state, &block_live_before[stmt_idx]);
        if let Some(tracker) = view_tracker {
            tracker.forget_unreachable(state, bb_id, stmt_idx);
        }
        let l = stmt_line(stmt);
        if l > 0 {
            cur_line = l;
        }
        let (span, use_line) = if let MirStmt::Drop { place, .. } = stmt {
            drop_stmt_loc(
                source,
                func,
                &func.blocks[bb_idx],
                stmt_idx,
                place,
                cur_line,
            )
        } else {
            (exact_stmt_span(source, stmt, cur_line), cur_line)
        };
        if !expired.is_empty() {
            let (end_span, end_line) = if prev_line > 0 {
                (prev_span, prev_line)
            } else if l > 0 {
                (span, l)
            } else {
                (span, cur_line)
            };
            record_expired_loans(
                mir,
                state,
                place_borrows,
                &expired,
                bb_idx,
                stmt_idx,
                end_span,
                end_line,
                pending_rules,
            );
        }
        let pos = Pos {
            bb: bb_id,
            stmt_idx,
        };
        chk08_scratch.clear();
        let stmt_is_call = is_call_like_stmt(stmt);
        let mut ctx = VerifyCtx {
            mir,
            func,
            flow_info,
            closure_mut_captures,
            place_borrows,
            mut_borrowed_places,
            slice_origins,
            live_after: block_live_before.get(stmt_idx + 1),
            borrows_made_here: synthetic_loans
                .get(&(bb_id, stmt_idx))
                .map_or(&[], Vec::as_slice),
            write_counts,
            state,
            moved_in_stmt: HashSet::new(),
            stmt_is_call,
            allow_view_string_move: false,
            reported,
            errors,
            chk08_out: &mut chk08_scratch,
            rule_checks_out: pending_rules,
            prev_span,
            prev_line,
            skip_loan_holder: None,
            freeing_at_scope_end: false,
            storing_plain_value: false,
            access_range: None,
        };
        verify_and_step_stmt(&mut ctx, stmt, pos, span, use_line);
        release_moved_holders(mir, func, stmt, state);
        insert_synthetic_loans(
            func,
            synthetic_loans,
            slice_origins,
            pos,
            span,
            cur_line,
            state,
        );
        if let Some(tracker) = view_tracker {
            tracker.record(state, stmt);
        }
        if l > 0 {
            prev_line = l;
            prev_span = span;
        }
        for chk in chk08_scratch.drain(..) {
            let dup = pending_checks
                .iter()
                .any(|(b, _, existing)| *b == bb_idx && existing == &chk);
            if !dup {
                pending_checks.push((bb_idx, stmt_idx, chk));
            }
        }
    }
    (cur_line, prev_line, prev_span)
}

#[allow(clippy::too_many_arguments)]
fn record_expired_loans(
    mir: &MirModule,
    state: &FlowState,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    expired: &[ActiveLoan],
    bb_idx: usize,
    stmt_idx: usize,
    end_span: Span,
    end_line: u32,
    pending_rules: &mut Vec<PendingRuleCheck>,
) {
    for loan in expired {
        let (ls, ll) = if end_line > 0 {
            (end_span, end_line)
        } else {
            (loan.span, loan.line)
        };
        record_ended_mut_loan(
            mir,
            state,
            place_borrows,
            loan,
            bb_idx,
            stmt_idx,
            ls,
            ll,
            pending_rules,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_terminator(
    source: &str,
    mir: &MirModule,
    func: &MirFn,
    bb_id: BlockId,
    cur_line: u32,
    flow_info: Option<&FlowInfo>,
    closure_mut_captures: &HashMap<MirLocalId, Vec<Place>>,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    mut_borrowed_places: &HashMap<MirLocalId, Vec<Place>>,
    slice_origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
    write_counts: &[usize],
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
    let mut unused_rules = Vec::new();
    let mut ctx = VerifyCtx {
        mir,
        func,
        flow_info,
        closure_mut_captures,
        place_borrows,
        mut_borrowed_places,
        slice_origins,
        live_after: None,
        borrows_made_here: &[],
        write_counts,
        state,
        moved_in_stmt: HashSet::new(),
        stmt_is_call: false,
        allow_view_string_move: true,
        reported,
        errors,
        chk08_out: &mut unused_chk,
        rule_checks_out: &mut unused_rules,
        prev_span: term_span,
        prev_line: term_line,
        skip_loan_holder: None,
        freeing_at_scope_end: false,
        storing_plain_value: false,
        access_range: None,
    };
    match &bb.terminator {
        Terminator::Branch { cond, line, .. } => {
            let l = if *line > 0 { *line } else { term_line };
            check_operand_use(&mut ctx, cond, term_pos, span_of_line(source, l), l);
        }
        Terminator::Return(Some(op)) => {
            check_operand_use(&mut ctx, op, term_pos, term_span, term_line);
            verify::check_owning_sink_operand(&mut ctx, op, term_span, term_line);
        }
        Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn step_state_only(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    pos: Pos,
    slice_origins: &HashMap<MirLocalId, Vec<SliceOrigin>>,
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
            clear_moved_on_write(func, state, place, pos);
        }
        MirStmt::Call { dest, args, .. } => {
            for a in args {
                record_operand_move(mir, func, a, pos, s, *cur_line, state);
            }
            if let Some(d) = dest {
                clear_moved_on_write(func, state, d, pos);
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
                clear_moved_on_write(func, state, d, pos);
            }
        }
        MirStmt::ListPush { value, .. }
        | MirStmt::ListInsert { value, .. }
        | MirStmt::LockSet { value, .. } => {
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
                    rule_target: None,
                    mutable: *mutable,
                    kind: *kind,
                    slice_range: holder_slice_range_for_target(slice_origins, *holder, target),
                    start_pos: pos,
                    span: *span,
                    line: *line,
                },
            );
        }
        MirStmt::LoanEnd(id) => {
            state.loans.remove(id);
        }
        MirStmt::Drop { place, .. } => {
            if let Some(path) = MovePath::from_drop_place(place) {
                state.moved.entry(path).or_insert(MoveInfo {
                    span: s,
                    line: *cur_line,
                    pos,
                });
            }
        }
        _ => {}
    }
}

fn release_moved_holders(mir: &MirModule, func: &MirFn, stmt: &MirStmt, state: &mut FlowState) {
    let mut moved = Vec::new();
    let mut see = |op: &Operand| {
        if let Operand::Move(p) = op
            && p.projections.is_empty()
            && let PlaceBase::Local(id) = p.base
            && mir.drop_runs_user_code(&func.locals[id.0].ty)
        {
            moved.push(id);
        }
    };
    match stmt {
        MirStmt::Assign { rvalue, .. } => match rvalue.as_ref() {
            Rvalue::ReadPayload {
                place,
                kind: PayloadKind::OptionSome | PayloadKind::ResultOk | PayloadKind::ResultErr,
                move_out: true,
                ..
            } => see(&Operand::Move(place.clone())),
            other => other.visit_operands(&mut see),
        },
        MirStmt::Call { args, .. } | MirStmt::ConceptCall { args, .. } => {
            args.iter().for_each(see);
        }
        MirStmt::CallIndirect { callee, args, .. } => {
            see(callee);
            args.iter().for_each(see);
        }
        MirStmt::ListPush { value, .. }
        | MirStmt::ListInsert { value, .. }
        | MirStmt::LockSet { value, .. } => see(value),
        _ => {}
    }
    let dead = match stmt {
        MirStmt::Drop { place, .. } if place.projections.is_empty() => match place.base {
            PlaceBase::Local(id) => Some(id),
            _ => None,
        },
        MirStmt::LiveEnd { local } => Some(*local),
        MirStmt::Assign { rvalue, .. } => match rvalue.as_ref() {
            Rvalue::Replace {
                place,
                ty: MirType::Option(_),
                ..
            } if place.projections.is_empty() => match place.base {
                PlaceBase::Local(id) => Some(id),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    };
    state.loans.retain(|_, loan| {
        let ended =
            Some(loan.holder) == dead && matches!(loan.kind, LoanKind::View | LoanKind::Closure);
        !ended && !moved.contains(&loan.holder)
    });
}

fn is_call_like_stmt(stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Call { .. } | MirStmt::CallIndirect { .. } => true,
        MirStmt::Assign { rvalue, .. } => {
            matches!(rvalue.as_ref(), Rvalue::ListLit { .. })
        }
        _ => false,
    }
}

fn drop_stmt_loc(
    source: &str,
    func: &MirFn,
    bb: &denim_mir::BasicBlock,
    stmt_idx: usize,
    place: &Place,
    cur_line: u32,
) -> (Span, u32) {
    if let Some(MirStmt::Assign {
        place: next_place,
        span: ns,
        line: nl,
        ..
    }) = bb.stmts.get(stmt_idx + 1)
        && next_place == place
    {
        let line = if *nl > 0 { *nl } else { cur_line };
        return (effective_span(source, *ns, line), line);
    }
    if bb.term_line > cur_line {
        return (
            effective_span(source, bb.term_span, bb.term_line),
            bb.term_line,
        );
    }
    if func.span.end > 0 {
        let end = func.span.end.saturating_sub(1);
        let end_line = line_of_offset(source, end);
        if end_line >= cur_line {
            return (Span::new(end, func.span.end), end_line);
        }
    }
    (span_of_line(source, cur_line), cur_line)
}

pub(super) fn just_dropped_place_path(
    func: &MirFn,
    state: &FlowState,
    place: &Place,
    pos: Pos,
) -> Option<MovePath> {
    if pos.stmt_idx == 0 {
        return None;
    }
    let dest_path = MovePath::from_drop_place(place)?;
    let prev_pos = Pos {
        bb: pos.bb,
        stmt_idx: pos.stmt_idx - 1,
    };
    let MirStmt::Drop { place: dp, .. } = &func.blocks[pos.bb.0].stmts[prev_pos.stmt_idx] else {
        return None;
    };
    if MovePath::from_drop_place(dp).as_ref() != Some(&dest_path) {
        return None;
    }
    if state
        .moved
        .get(&dest_path)
        .is_some_and(|info| info.pos == prev_pos)
    {
        Some(dest_path)
    } else {
        None
    }
}

pub(super) fn clear_moved_on_write(func: &MirFn, state: &mut FlowState, place: &Place, pos: Pos) {
    if place.projections.is_empty()
        && let PlaceBase::Local(id) = place.base
    {
        state.moved.retain(|mp, _| mp.local != id);
    } else if let Some(dest_path) = just_dropped_place_path(func, state, place, pos) {
        state.moved.remove(&dest_path);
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
        && let Some(path) = MovePath::from_field_move_place(p)
        && !func.locals[path.local.0].is_temp
    {
        state
            .moved
            .entry(path)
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
        | Rvalue::Replace { value: op, .. }
        | Rvalue::ListTryPush { value: op, .. }
        | Rvalue::ListTryInsert { value: op, .. } => {
            record_operand_move(mir, func, op, pos, span, line, state);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                record_operand_move(mir, func, op, pos, span, line, state);
            }
        }
        Rvalue::EnumLit { args, .. }
        | Rvalue::ArrayLit { elems: args, .. }
        | Rvalue::ListLit { elems: args, .. } => {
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

fn expire_dead_view_loans(
    state: &mut FlowState,
    live_holders: &HashSet<MirLocalId>,
) -> Vec<ActiveLoan> {
    let mut expired = Vec::new();
    state.loans.retain(|_, loan| {
        let keep = !matches!(loan.kind, LoanKind::View | LoanKind::Closure)
            || live_holders.contains(&loan.holder);
        if !keep {
            expired.push(loan.clone());
        }
        keep
    });
    expired
}

pub(crate) fn check_fn_cell_copies(
    source: &str,
    mir: &MirModule,
    fn_idx: usize,
    errors: &mut Vec<CheckError>,
) {
    let func = &mir.functions[fn_idx];
    for stmt in func.blocks.iter().flat_map(|bb| &bb.stmts) {
        let MirStmt::Assign {
            place,
            rvalue,
            span,
            line,
        } = stmt
        else {
            continue;
        };
        let is_payload = match rvalue.as_ref() {
            Rvalue::Use(Operand::Copy(_)) => false,
            Rvalue::ReadPayload {
                move_out: false, ..
            } => true,
            _ => continue,
        };
        if mir.holds_cell(&place.ty) {
            errors.push(
                CheckError::new(
                    "a value holding an `Atomic` or `Lock` cannot be copied",
                    effective_span(source, *span, *line),
                )
                .with_check_fix(crate::CheckFix::CellCopy { is_payload }),
            );
        }
    }
}
