//! Ownership (moves / use-after-move), active loans (one-writer rule), and `CHK-08`
//! (`i != j` borrow-distinct checks for simultaneous indexed accesses).

use std::collections::{BTreeMap, HashMap, HashSet};

use proto_mir::{
    BlockId, CheckFact, CheckKind, LoanKind, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt,
    MirType, Operand, ParamMode, Place, PlaceBase, Projection, Rvalue, Span, Terminator,
};

use crate::liveness::{block_successors, can_reach, compute_view_holder_liveness, find_last_use_line};
use crate::{CheckError, effective_span, line_of_offset, span_of_line};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Pos {
    bb: BlockId,
    stmt_idx: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct MoveInfo {
    span: Span,
    line: u32,
    pos: Pos,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ActiveLoan {
    loan_id: u32,
    holder: MirLocalId,
    target: Place,
    mutable: bool,
    kind: LoanKind,
    span: Span,
    line: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct FlowState {
    /// Locals that have been moved along at least one path reaching this point.
    moved: BTreeMap<MirLocalId, MoveInfo>,
    /// Currently active scoped loans (`with`, `for`, borrowing closures).
    loans: BTreeMap<u32, ActiveLoan>,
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

/// Information about a single access inside a statement or call.
#[derive(Debug, Clone)]
struct Access {
    arg_idx: usize,
    place: Place,
    is_write: bool,
    span: Span,
    line: u32,
}

/// Result of comparing two places for aliasing.
enum Overlap {
    Disjoint,
    Same,
    /// Diverge at an index projection on the same container (`a[i]` vs `a[j]`).
    IndexedPair { lhs: Operand, rhs: Operand },
}

pub(crate) fn check_fn_ownership(
    source: &str,
    mir: &mut MirModule,
    fn_idx: usize,
    errors: &mut Vec<CheckError>,
) {
    let bb_count = mir.functions[fn_idx].blocks.len();
    if bb_count == 0 {
        return;
    }

    // 0. Compute backward liveness for `LoanKind::View` holders so view-local loans
    //    stay active until the view's last use and release cleanly once dead (`C-08`).
    let view_live_before = compute_view_holder_liveness(&mir.functions[fn_idx]);

    // 1. Standard forward CFG dataflow to compute entry `FlowState` for each block.
    let mut in_states: Vec<Option<FlowState>> = vec![None; bb_count];
    in_states[0] = Some(FlowState::default());

    let mut worklist = vec![BlockId(0)];
    while let Some(bb_id) = worklist.pop() {
        let Some(mut state) = in_states[bb_id.0].clone() else {
            continue;
        };
        let func = &mir.functions[fn_idx];
        let mut cur_line = line_of_offset(source, func.span.start);
        for (stmt_idx, stmt) in func.blocks[bb_id.0].stmts.iter().enumerate() {
            expire_dead_view_loans(&mut state, &view_live_before[bb_id.0][stmt_idx]);
            let pos = Pos { bb: bb_id, stmt_idx };
            step_state_only(mir, func, stmt, pos, &mut state, &mut cur_line, source);
        }
        if let Some(term_live) = view_live_before[bb_id.0].last() {
            expire_dead_view_loans(&mut state, term_live);
        }
        let succs = block_successors(&func.blocks[bb_id.0].terminator);
        for succ in succs {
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

    // 2. Collect mutating-closure capture info (`EXP-14`) and view/temp borrow provenance
    //    so calls passing a `mut` arg alongside a read-only view/slice of the same place
    //    (e.g. `f(mut xs, xs)`, `f(xs, mut xs)`, `f(mut s.xs, s.xs[0..1])`, `s.grow(s.xs)`)
    //    are caught in either order.
    let closure_mut_captures = collect_closure_mut_captures(&mir.functions[fn_idx]);
    let place_borrows = collect_place_borrows(mir, &mir.functions[fn_idx]);

    // 3. Single verification pass per reachable block, emitting errors and CHK-08 checks.
    let mut reported: HashSet<(u32, String)> = HashSet::new();
    let mut pending_checks: Vec<(usize, usize, MirStmt)> = Vec::new();

    for (bb_idx, opt_state) in in_states.into_iter().enumerate() {
        let Some(mut state) = opt_state else {
            continue;
        };
        let func = &mir.functions[fn_idx];
        let bb_id = BlockId(bb_idx);
        let mut cur_line = line_of_offset(source, func.span.start);

        for (stmt_idx, stmt) in func.blocks[bb_idx].stmts.iter().enumerate() {
            expire_dead_view_loans(&mut state, &view_live_before[bb_idx][stmt_idx]);
            match stmt {
                MirStmt::Assign { line, .. }
                | MirStmt::Check { line, .. }
                | MirStmt::Call { line, .. }
                | MirStmt::CallIndirect { line, .. }
                | MirStmt::ListPush { line, .. }
                | MirStmt::ListClear { line, .. }
                | MirStmt::ListTruncate { line, .. }
                | MirStmt::ListReserve { line, .. }
                | MirStmt::AtomicStore { line, .. }
                | MirStmt::LockSet { line, .. }
                | MirStmt::LoanStart { line, .. }
                    if *line > 0 =>
                {
                    cur_line = *line;
                }
                _ => {}
            }
            let stmt_span = exact_stmt_span(source, stmt, cur_line);
            let pos = Pos { bb: bb_id, stmt_idx };

            let mut chk08_for_stmt: Vec<MirStmt> = Vec::new();
            verify_and_step_stmt(
                mir,
                func,
                stmt,
                pos,
                stmt_span,
                cur_line,
                &closure_mut_captures,
                &place_borrows,
                &mut state,
                &mut reported,
                errors,
                &mut chk08_for_stmt,
            );
            for chk in chk08_for_stmt {
                pending_checks.push((bb_idx, stmt_idx, chk));
            }
        }

        // Check terminator operands (e.g. `return x` or `if cond` using a moved variable).
        let term_pos = Pos {
            bb: bb_id,
            stmt_idx: func.blocks[bb_idx].stmts.len(),
        };
        let term_line = if func.blocks[bb_idx].term_line > 0 {
            func.blocks[bb_idx].term_line
        } else {
            cur_line
        };
        let term_span = effective_span(source, func.blocks[bb_idx].term_span, term_line);
        match &func.blocks[bb_idx].terminator {
            Terminator::Branch { cond, line, .. } => {
                let l = if *line > 0 { *line } else { term_line };
                check_operand_use(
                    mir,
                    func,
                    cond,
                    term_pos,
                    span_of_line(source, l),
                    l,
                    &mut state,
                    &mut reported,
                    errors,
                    &mut Vec::new(),
                );
            }
            Terminator::Return(Some(op)) => {
                check_operand_use(
                    mir,
                    func,
                    op,
                    term_pos,
                    term_span,
                    term_line,
                    &mut state,
                    &mut reported,
                    errors,
                    &mut Vec::new(),
                );
            }
            Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
        }
    }

    // 4. Insert emitted `CHK-08` `BorrowDistinct` checks in reverse index order so indices stay valid.
    for (bb_idx, stmt_idx, chk) in pending_checks.into_iter().rev() {
        mir.functions[fn_idx].blocks[bb_idx]
            .stmts
            .insert(stmt_idx, chk);
    }
}

/// Maps local IDs holding mutating borrowing closures to the outer places they mutate.
fn collect_closure_mut_captures(func: &MirFn) -> HashMap<MirLocalId, Vec<Place>> {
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
                let mut places = Vec::new();
                for c in captures {
                    if c.mutated {
                        places.push(c.outer_place.clone());
                    }
                }
                if !places.is_empty() {
                    map.insert(id, places);
                }
            }
        }
    }
    map
}

/// Maps locals/temporaries holding views, slices, view structs, or `Option[[]T]` to the
/// underlying source places they borrow (fixed-point propagation across statements).
fn collect_place_borrows(mir: &MirModule, func: &MirFn) -> HashMap<MirLocalId, Vec<Place>> {
    let mut borrows: HashMap<MirLocalId, Vec<Place>> = HashMap::new();

    // Seed from `LoanStart` for `View` and `With` loans.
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
                match stmt {
                    MirStmt::Assign { place, rvalue, .. }
                        if place.projections.is_empty()
                            && let PlaceBase::Local(dest_id) = place.base =>
                    {
                        let found = rvalue_borrowed_places(mir, rvalue, &place.ty, &borrows);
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
                            collect_arg_borrowed_places(mir, arg, &borrows, &mut found);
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
            }
        }
        if !changed {
            break;
        }
    }

    borrows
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
        && let Some(existing) = borrows.get(&id)
    {
        for p in existing {
            push_unique_place(out, p.clone());
        }
    } else {
        push_unique_place(out, place.clone());
    }
}

fn collect_arg_borrowed_places(
    mir: &MirModule,
    arg: &Operand,
    borrows: &HashMap<MirLocalId, Vec<Place>>,
    out: &mut Vec<Place>,
) {
    if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = arg {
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
        | Rvalue::Slice { place, .. } => {
            expand_place_borrows(place, borrows, &mut out);
        }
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
        Rvalue::Use(Operand::AddrOf(p)) => {
            expand_place_borrows(p, borrows, &mut out);
        }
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

fn exact_stmt_span(source: &str, stmt: &MirStmt, cur_line: u32) -> Span {
    let raw = match stmt {
        MirStmt::Assign { span, .. }
        | MirStmt::Check { span, .. }
        | MirStmt::Call { span, .. }
        | MirStmt::CallIndirect { span, .. }
        | MirStmt::ListPush { span, .. }
        | MirStmt::ListClear { span, .. }
        | MirStmt::ListTruncate { span, .. }
        | MirStmt::ListReserve { span, .. }
        | MirStmt::AtomicStore { span, .. }
        | MirStmt::LockSet { span, .. }
        | MirStmt::LoanStart { span, .. } => *span,
        _ => Span::new(0, 0),
    };
    effective_span(source, raw, cur_line)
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
    match stmt {
        MirStmt::Assign {
            place,
            rvalue,
            span,
            line,
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let s = effective_span(source, *span, *cur_line);
            record_rvalue_moves(mir, func, rvalue, pos, s, *cur_line, state);
            if place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
            {
                state.moved.remove(&id);
            }
        }
        MirStmt::Call {
            dest,
            args,
            span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let s = effective_span(source, *span, *cur_line);
            for a in args {
                record_operand_move(mir, func, a, pos, s, *cur_line, state);
            }
            if let Some(d) = dest
                && d.projections.is_empty()
                && let PlaceBase::Local(id) = d.base
            {
                state.moved.remove(&id);
            }
        }
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            span,
            line,
            ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let s = effective_span(source, *span, *cur_line);
            record_operand_move(mir, func, callee, pos, s, *cur_line, state);
            for a in args {
                record_operand_move(mir, func, a, pos, s, *cur_line, state);
            }
            if let Some(d) = dest
                && d.projections.is_empty()
                && let PlaceBase::Local(id) = d.base
            {
                state.moved.remove(&id);
            }
        }
        MirStmt::ListPush {
            value, span, line, ..
        }
        | MirStmt::LockSet {
            value, span, line, ..
        } => {
            if *line > 0 {
                *cur_line = *line;
            }
            let s = effective_span(source, *span, *cur_line);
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
            if *line > 0 {
                *cur_line = *line;
            }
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
        MirStmt::Check { line, .. }
        | MirStmt::ListClear { line, .. }
        | MirStmt::ListTruncate { line, .. }
        | MirStmt::ListReserve { line, .. }
        | MirStmt::AtomicStore { line, .. }
            if *line > 0 =>
        {
            *cur_line = *line;
        }
        _ => {}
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
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::LockReplace { value: op, .. }
        | Rvalue::ListTryPush { value: op, .. } => {
            record_operand_move(mir, func, op, pos, span, line, state);
        }
        Rvalue::ResultOk(Some(op)) => record_operand_move(mir, func, op, pos, span, line, state),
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

#[allow(clippy::too_many_arguments)]
fn verify_and_step_stmt(
    mir: &MirModule,
    func: &MirFn,
    stmt: &MirStmt,
    pos: Pos,
    span: Span,
    line: u32,
    closure_mut_captures: &HashMap<MirLocalId, Vec<Place>>,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    state: &mut FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            // Loan-holder initializers (`with`, `with mut`, `for mut`, `switch` bindings,
            // borrowing closures) already had their target(s) verified by the immediately
            // preceding `LoanStart`.
            let is_loan_holder_init = place.projections.is_empty()
                && matches!(place.base, PlaceBase::Local(id) if state.loans.values().any(|l| l.holder == id))
                && (matches!(
                    rvalue.as_ref(),
                    Rvalue::MakeClosure { is_own: false, .. }
                        | Rvalue::AddrOfPayload { .. }
                        | Rvalue::ReadPayload {
                            move_out: false,
                            ..
                        }
                ) || (matches!(rvalue.as_ref(), Rvalue::Use(Operand::AddrOf(_)))
                    && matches!(place.ty, MirType::Ptr(_)))
                    || matches!(place.base, PlaceBase::Local(id) if func.locals[id.0].is_with_loan || func.locals[id.0].is_borrowed));

            // Check all reads/moves in RHS first (unless this is a loan-holder initializer
            // whose target was already checked by its preceding `LoanStart`).
            if !is_loan_holder_init {
                check_rvalue_uses(
                    mir,
                    func,
                    rvalue,
                    pos,
                    span,
                    line,
                    state,
                    reported,
                    errors,
                    chk08_out,
                );
            }
            // Check mutating rvalues (`ListPop`, `ListTryPush`, `ListTryReserve`).
            match rvalue.as_ref() {
                Rvalue::ListPop { place: lp, .. }
                | Rvalue::ListTryPush { place: lp, .. }
                | Rvalue::ListTryReserve { place: lp, .. } => {
                    check_place_access(
                        mir,
                        func,
                        lp,
                        true,
                        pos,
                        span,
                        line,
                        state,
                        reported,
                        errors,
                        chk08_out,
                    );
                }
                _ => {}
            }
            // Check write to `place`:
            // - Full local assignment `x = ...` re-initializes `x`, but cannot overwrite `x` while loaned.
            // - Projected write `x.f = ...` / `x[i] = ...` / `*p = ...` requires `x` live and unloaned.
            if place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
            {
                if !func.locals[id.0].is_temp {
                    check_loans_for_access(
                        mir,
                        func,
                        place,
                        true,
                        span,
                        line,
                        state,
                        reported,
                        errors,
                        chk08_out,
                    );
                }
                state.moved.remove(&id);
            } else {
                check_place_access(
                    mir,
                    func,
                    place,
                    true,
                    pos,
                    span,
                    line,
                    state,
                    reported,
                    errors,
                    chk08_out,
                );
            }
        }
        MirStmt::Call {
            dest,
            callee,
            args,
            arg_spans,
            ..
        } => {
            let param_modes = mir
                .functions
                .get(callee.0)
                .map(|f| f.param_modes.as_slice())
                .unwrap_or(&[]);
            check_call_aliasing_and_uses(
                mir,
                func,
                args,
                arg_spans,
                param_modes,
                pos,
                span,
                line,
                closure_mut_captures,
                place_borrows,
                state,
                reported,
                errors,
                chk08_out,
            );
            if let Some(d) = dest {
                if d.projections.is_empty()
                    && let PlaceBase::Local(id) = d.base
                {
                    if !func.locals[id.0].is_temp {
                        check_loans_for_access(
                            mir, func, d, true, span, line, state, reported, errors, chk08_out,
                        );
                    }
                    state.moved.remove(&id);
                } else {
                    check_place_access(
                        mir, func, d, true, pos, span, line, state, reported, errors, chk08_out,
                    );
                }
            }
        }
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            arg_spans,
            arg_modes,
            ..
        } => {
            check_operand_use(
                mir, func, callee, pos, span, line, state, reported, errors, chk08_out,
            );
            // Calling a mutating closure counts as writing to its captured variables.
            let mut extra_writes = Vec::new();
            if let Operand::Copy(p) | Operand::Move(p) = callee
                && p.projections.is_empty()
                && let PlaceBase::Local(cid) = p.base
                && let Some(caps) = closure_mut_captures.get(&cid)
            {
                extra_writes.extend(caps.iter().cloned());
            }
            check_call_aliasing_and_uses(
                mir,
                func,
                args,
                arg_spans,
                arg_modes,
                pos,
                span,
                line,
                closure_mut_captures,
                place_borrows,
                state,
                reported,
                errors,
                chk08_out,
            );
            // Verify no argument (or borrowed view behind an argument) aliases a variable
            // mutated by `callee`'s own captures.
            for cap_place in &extra_writes {
                for (arg_idx, arg) in args.iter().enumerate() {
                    if let Some(arg_place) = operand_place(arg) {
                        let arg_is_write = matches!(arg, Operand::AddrOf(_));
                        let mut expanded = vec![arg_place.clone()];
                        if arg_place.projections.is_empty()
                            && let PlaceBase::Local(aid) | PlaceBase::Deref(aid) = arg_place.base
                            && let Some(bps) = place_borrows.get(&aid)
                        {
                            expanded.extend(bps.iter().cloned());
                        }
                        for ap in expanded {
                            check_pair_conflict(
                                mir,
                                func,
                                &Access {
                                    arg_idx: usize::MAX,
                                    place: cap_place.clone(),
                                    is_write: true,
                                    span,
                                    line,
                                },
                                &Access {
                                    arg_idx,
                                    place: ap,
                                    is_write: arg_is_write,
                                    span,
                                    line,
                                },
                                reported,
                                errors,
                                chk08_out,
                            );
                        }
                    }
                }
            }
            if let Some(d) = dest
                && d.projections.is_empty()
                && let PlaceBase::Local(id) = d.base
            {
                state.moved.remove(&id);
            }
        }
        MirStmt::ListPush { place, value, .. } => {
            check_place_access(
                mir, func, place, true, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, value, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        MirStmt::ListClear { place, .. } => {
            check_place_access(
                mir, func, place, true, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            check_place_access(
                mir, func, place, true, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, new_len, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        MirStmt::ListReserve { place, cap, .. } => {
            check_place_access(
                mir, func, place, true, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, cap, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        MirStmt::AtomicStore { place, value, .. } | MirStmt::LockSet { place, value, .. } => {
            check_place_access(
                mir, func, place, false, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, value, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        MirStmt::RefCow { place, .. } => {
            check_place_access(
                mir, func, place, true, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        MirStmt::LoanStart {
            loan_id,
            holder,
            target,
            mutable,
            kind,
            span: lspan,
            line: lline,
        } => {
            // Check target is live and does not conflict with existing active loans.
            check_place_access(
                mir, func, target, *mutable, pos, *lspan, *lline, state, reported, errors,
                chk08_out,
            );
            state.loans.insert(
                *loan_id,
                ActiveLoan {
                    loan_id: *loan_id,
                    holder: *holder,
                    target: target.clone(),
                    mutable: *mutable,
                    kind: *kind,
                    span: *lspan,
                    line: *lline,
                },
            );
        }
        MirStmt::LoanEnd(id) => {
            state.loans.remove(id);
        }
        MirStmt::Check { fact, .. } => {
            check_fact_uses(
                mir, func, fact, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        MirStmt::Print { parts } => {
            for part in parts {
                if let MirPrintPart::Value { operand, .. } = part {
                    check_operand_use(
                        mir, func, operand, pos, span, line, state, reported, errors, chk08_out,
                    );
                }
            }
        }
        MirStmt::LiveEnd { .. } | MirStmt::Drop { .. } => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_call_aliasing_and_uses(
    mir: &MirModule,
    func: &MirFn,
    args: &[Operand],
    arg_spans: &[Span],
    param_modes: &[ParamMode],
    pos: Pos,
    span: Span,
    line: u32,
    closure_mut_captures: &HashMap<MirLocalId, Vec<Place>>,
    place_borrows: &HashMap<MirLocalId, Vec<Place>>,
    state: &mut FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) {
    // 1. Collect all accesses in this call (arguments, underlying places borrowed by view/slice
    //    temporaries/locals, and captures of any mutating closure arguments).
    let mut accesses: Vec<Access> = Vec::new();
    for (idx, arg) in args.iter().enumerate() {
        let mode = param_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        let arg_span = arg_spans
            .get(idx)
            .copied()
            .filter(|s| s.end > s.start)
            .unwrap_or(span);
        if let Some(p) = operand_place(arg) {
            let is_write = mode == ParamMode::Mut || matches!(arg, Operand::AddrOf(_));
            accesses.push(Access {
                arg_idx: idx,
                place: p.clone(),
                is_write,
                span: arg_span,
                line,
            });
            // Expand view/slice/with borrows (`f(mut xs, xs)`, `f(xs, mut xs)`,
            // `f(mut s.xs, s.xs[0..1])`, `s.grow(s.xs)`).
            if p.projections.is_empty()
                && let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
                && let Some(borrowed_places) = place_borrows.get(&id)
            {
                for bp in borrowed_places {
                    accesses.push(Access {
                        arg_idx: idx,
                        place: bp.clone(),
                        is_write,
                        span: arg_span,
                        line,
                    });
                }
            }
            // If this argument is a mutating borrowing closure, its mutated captures count as writes!
            if p.projections.is_empty()
                && let PlaceBase::Local(cid) = p.base
                && let Some(caps) = closure_mut_captures.get(&cid)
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
    }

    // 2. Pairwise aliasing check among distinct call arguments (`STM-09`, `CHK-08`).
    for i in 0..accesses.len() {
        for j in (i + 1)..accesses.len() {
            if accesses[i].arg_idx != accesses[j].arg_idx
                && (accesses[i].is_write || accesses[j].is_write)
            {
                check_pair_conflict(
                    mir,
                    func,
                    &accesses[i],
                    &accesses[j],
                    reported,
                    errors,
                    chk08_out,
                );
            }
        }
    }

    // 3. Check each argument operand for use-after-move, active-loan conflict, and move registration.
    for (idx, arg) in args.iter().enumerate() {
        let mode = param_modes.get(idx).copied().unwrap_or(ParamMode::Read);
        if mode == ParamMode::Mut || matches!(arg, Operand::AddrOf(_)) {
            if let Some(p) = operand_place(arg) {
                check_place_access(
                    mir, func, p, true, pos, span, line, state, reported, errors, chk08_out,
                );
            }
        } else {
            check_operand_use(
                mir, func, arg, pos, span, line, state, reported, errors, chk08_out,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_rvalue_uses(
    mir: &MirModule,
    func: &MirFn,
    rv: &Rvalue,
    pos: Pos,
    span: Span,
    line: u32,
    state: &mut FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::LockReplace { value: op, .. }
        | Rvalue::ListTryPush { value: op, .. }
        | Rvalue::ListTryReserve { cap: op, .. }
        | Rvalue::AtomicAdd { delta: op, .. } => {
            check_operand_use(
                mir, func, op, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        Rvalue::ResultOk(Some(op)) => {
            check_operand_use(
                mir, func, op, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            check_operand_use(
                mir, func, lhs, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, rhs, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        // `H-04`: reading `.len` of a container does not alias an element-level `with mut xs[i]`
        // loan (only structural/whole-container mutable loans conflict with `.len`).
        Rvalue::Len { place, .. } => {
            check_place_len_access(mir, func, place, pos, span, line, state, reported, errors);
        }
        // `C-03`: moving out of a payload (`?` / `or` on a non-copy `Option`/`Result`) is a move!
        Rvalue::ReadPayload {
            place,
            move_out: true,
            ..
        } => {
            check_operand_use(
                mir,
                func,
                &Operand::Move(place.clone()),
                pos,
                span,
                line,
                state,
                reported,
                errors,
                chk08_out,
            );
        }
        Rvalue::AddrOfPayload { place, .. } => {
            check_place_access(
                mir, func, place, true, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload {
            place,
            move_out: false,
            ..
        }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. } => {
            check_place_access(
                mir, func, place, false, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        Rvalue::Slice {
            place, start, end, ..
        } => {
            check_place_access(
                mir, func, place, false, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, start, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, end, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                check_operand_use(
                    mir, func, op, pos, span, line, state, reported, errors, chk08_out,
                );
            }
        }
        Rvalue::EnumLit { args, .. } | Rvalue::ArrayLit { elems: args, .. } => {
            for op in args {
                check_operand_use(
                    mir, func, op, pos, span, line, state, reported, errors, chk08_out,
                );
            }
        }
        Rvalue::MakeClosure {
            is_own, captures, ..
        } => {
            for c in captures {
                if *is_own {
                    check_operand_use(
                        mir, func, &c.operand, pos, c.span, line, state, reported, errors,
                        chk08_out,
                    );
                } else {
                    check_place_access(
                        mir,
                        func,
                        &c.outer_place,
                        false,
                        pos,
                        c.span,
                        line,
                        state,
                        reported,
                        errors,
                        chk08_out,
                    );
                }
            }
        }
        Rvalue::ListPop { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None) => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_fact_uses(
    mir: &MirModule,
    func: &MirFn,
    fact: &CheckFact,
    pos: Pos,
    span: Span,
    line: u32,
    state: &mut FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) {
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. }
        | CheckFact::NotEqual { lhs, rhs } => {
            check_operand_use(
                mir, func, lhs, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, rhs, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        CheckFact::NegNoOverflow { operand, .. }
        | CheckFact::NonZero { divisor: operand, .. }
        | CheckFact::ShiftInRange { shift: operand, .. }
        | CheckFact::InIntRange { value: operand, .. }
        | CheckFact::Assert { cond: operand, .. } => {
            check_operand_use(
                mir, func, operand, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        CheckFact::InBounds { index, len } => {
            check_operand_use(
                mir, func, index, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, len, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        CheckFact::SliceInBounds {
            start, end, len, ..
        } => {
            check_operand_use(
                mir, func, start, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, end, pos, span, line, state, reported, errors, chk08_out,
            );
            check_operand_use(
                mir, func, len, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        CheckFact::Panic { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    check_operand_use(
                        mir, func, operand, pos, span, line, state, reported, errors, chk08_out,
                    );
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_operand_use(
    mir: &MirModule,
    func: &MirFn,
    op: &Operand,
    pos: Pos,
    span: Span,
    line: u32,
    state: &mut FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) {
    match op {
        Operand::Copy(p) => {
            check_place_access(
                mir, func, p, false, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        Operand::AddrOf(p) => {
            check_place_access(
                mir, func, p, true, pos, span, line, state, reported, errors, chk08_out,
            );
        }
        Operand::Move(p) => {
            check_place_access(
                mir, func, p, false, pos, span, line, state, reported, errors, chk08_out,
            );
            if mir.is_copy_type(&p.ty) {
                return;
            }
            match p.base {
                PlaceBase::Local(id) if p.projections.is_empty() => {
                    if func.locals[id.0].is_temp {
                        return;
                    }
                    // Cannot move a variable while an active loan borrows it!
                    if let Some(loan) = find_conflicting_loan(state, p, true) {
                        let name = &func.locals[id.0].name;
                        let holder_desc = describe_loan_holder(func, loan);
                        let fix = loan_conflict_fix(func, loan, name, line);
                        push_unique(
                            errors,
                            reported,
                            line,
                            format!("move_while_loaned_{name}"),
                            CheckError::new(
                                format!("cannot move `{name}` while it is borrowed by {holder_desc}"),
                                span,
                            )
                            .with_secondary(loan.span, describe_loan_secondary(func, loan))
                            .with_fix(fix),
                        );
                        return;
                    }
                    // Cannot move out of a `Read` parameter or borrowed binding (`with`/`for`/`switch`).
                    let loc = &func.locals[id.0];
                    if loc.is_param && loc.mode != ParamMode::Own {
                        push_unique(
                            errors,
                            reported,
                            line,
                            format!("move_borrowed_param_{}", loc.name),
                            CheckError::new(
                                format!(
                                    "cannot move out of borrowed parameter `{}`",
                                    loc.name
                                ),
                                span,
                            )
                            .with_secondary(loc.decl_span, "parameter is borrowed (not `own`) here")
                            .with_fix(format!(
                                "mark the parameter `own {}` or call `{}.clone()`",
                                loc.name, loc.name
                            )),
                        );
                        return;
                    }
                    if loc.is_borrowed {
                        push_unique(
                            errors,
                            reported,
                            line,
                            format!("move_borrowed_binding_{}", loc.name),
                            CheckError::new(
                                format!("cannot move out of borrowed binding `{}`", loc.name),
                                span,
                            )
                            .with_secondary(loc.decl_span, "borrowed here")
                            .with_fix(format!("call `{}.clone()` instead", loc.name)),
                        );
                        return;
                    }
                    state
                        .moved
                        .entry(id)
                        .or_insert(MoveInfo { span, line, pos });
                }
                PlaceBase::Deref(id) => {
                    let loc = &func.locals[id.0];
                    let (msg, fix) = if loc.is_temp {
                        (
                            "cannot move out of a borrowed `mut` reference".to_string(),
                            "call `.clone()` or use `.replace(...)` instead".to_string(),
                        )
                    } else {
                        (
                            format!("cannot move out of borrowed `mut` reference `{}`", loc.name),
                            format!("call `{}.clone()` or use `.replace(...)` instead", loc.name),
                        )
                    };
                    push_unique(
                        errors,
                        reported,
                        line,
                        format!("move_deref_{}", id.0),
                        CheckError::new(msg, span).with_fix(fix),
                    );
                }
                PlaceBase::Local(id) => {
                    let loc = &func.locals[id.0];
                    let msg = if loc.is_temp {
                        "cannot move out of a field or element of a temporary value".to_string()
                    } else {
                        format!("cannot move out of a field or element of `{}`", loc.name)
                    };
                    push_unique(
                        errors,
                        reported,
                        line,
                        format!("move_proj_{}", id.0),
                        CheckError::new(msg, span).with_fix("call `.clone()` or `.pop()` instead"),
                    );
                }
                PlaceBase::Global(gid) => {
                    push_unique(
                        errors,
                        reported,
                        line,
                        format!("move_global_{}", gid.0),
                        CheckError::new("cannot move out of a top-level global", span)
                            .with_fix("use `.get()`, `.load()`, or `.replace(...)`"),
                    );
                }
            }
        }
        Operand::ConstInt(_, _)
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_place_access(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    is_write: bool,
    pos: Pos,
    span: Span,
    line: u32,
    state: &FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) {
    // 1. Use-after-move check on root local.
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
        && let Some(&origin) = state.moved.get(&id)
    {
        report_use_after_move(
            func,
            &func.locals[id.0].name,
            span,
            line,
            pos,
            origin,
            reported,
            errors,
        );
        return;
    }

    // 2. Check index expressions inside projections for use-after-move too.
    for proj in &place.projections {
        if let Projection::Index { index, .. } = proj
            && let Some(idx_p) = operand_place(index)
            && let PlaceBase::Local(id) | PlaceBase::Deref(id) = idx_p.base
            && let Some(&origin) = state.moved.get(&id)
        {
            report_use_after_move(
                func,
                &func.locals[id.0].name,
                span,
                line,
                pos,
                origin,
                reported,
                errors,
            );
        }
    }

    // 3. Check active loans (`STM-09`, `CHK-08`).
    check_loans_for_access(
        mir, func, place, is_write, span, line, state, reported, errors, chk08_out,
    );
}

#[allow(clippy::too_many_arguments)]
fn report_use_after_move(
    func: &MirFn,
    name: &str,
    span: Span,
    line: u32,
    cur_pos: Pos,
    origin: MoveInfo,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    let from_prev_pass = (origin.pos.bb == cur_pos.bb && origin.pos.stmt_idx >= cur_pos.stmt_idx)
        || (origin.pos.bb != cur_pos.bb
            && origin.line >= line
            && can_reach(func, cur_pos.bb, origin.pos.bb));
    let (label, secondary, fix) = if from_prev_pass {
        (
            format!("`{name}` was moved in the previous pass of the loop"),
            "moved in the previous pass of the loop".to_string(),
            format!(
                "call `{name}.clone()` on each pass, or move `{name}` after the loop ends"
            ),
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
        errors,
        reported,
        line,
        format!("use_after_move_{name}"),
        err,
    );
}

fn describe_loan_secondary(func: &MirFn, loan: &ActiveLoan) -> String {
    let holder_desc = describe_loan_holder(func, loan);
    if func.locals[loan.holder.0].is_temp {
        format!("borrowed by {holder_desc}")
    } else {
        format!("borrowed by {holder_desc} on line {}", loan.line)
    }
}

fn describe_loan_holder(func: &MirFn, loan: &ActiveLoan) -> String {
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

fn loan_conflict_fix(func: &MirFn, loan: &ActiveLoan, target_name: &str, conflict_line: u32) -> String {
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
            format!("move this after the `with` block, or copy what you need from `{target_name}` first")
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
            format!("move this after the `switch`, or copy what you need from `{target_name}` first")
        }
        (LoanKind::Closure, _) => {
            if holder_loc.is_temp {
                format!(
                    "copy what you need from `{target_name}` before the call, or mutate `{target_name}` after the call"
                )
            } else {
                format!(
                    "move this after {holder_desc} is last called, or copy what you need from `{target_name}` first"
                )
            }
        }
        (LoanKind::View, _) => {
            format!("move this after {holder_desc} is last used, or copy what you need first")
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_loans_for_access(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    is_write: bool,
    span: Span,
    line: u32,
    state: &FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) {
    // Accessing through the loan holder itself is always allowed.
    let access_root = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(id),
        PlaceBase::Global(_) => None,
    };

    for loan in state.loans.values() {
        if access_root == Some(loan.holder) {
            continue;
        }
        // Only conflict if at least one side is a writer!
        if !is_write && !loan.mutable {
            continue;
        }
        match places_overlap(func, &loan.target, place) {
            Overlap::Disjoint => {}
            Overlap::Same => {
                let target_name = place_display(mir, func, &loan.target);
                if func.locals[loan.holder.0].is_temp
                    && loan.line == line
                    && reported.contains(&(line, format!("alias_call_{target_name}")))
                {
                    continue;
                }
                let holder_desc = describe_loan_holder(func, loan);
                let msg = if is_write && loan.mutable {
                    format!("cannot mutate `{target_name}` while it is mutably borrowed by {holder_desc}")
                } else if is_write {
                    format!("cannot mutate `{target_name}` while it is borrowed by {holder_desc}")
                } else {
                    format!("cannot read `{target_name}` while it is mutably borrowed by {holder_desc}")
                };
                let fix = loan_conflict_fix(func, loan, &target_name, line);
                push_unique(
                    errors,
                    reported,
                    line,
                    format!("loan_conflict_{}_{}", loan.loan_id, is_write),
                    CheckError::new(msg, span)
                        .with_secondary(loan.span, describe_loan_secondary(func, loan))
                        .with_fix(fix),
                );
            }
            Overlap::IndexedPair { lhs, rhs } => {
                if operands_statically_equal(func, &lhs, &rhs) {
                    let target_name = place_display(mir, func, &loan.target);
                    push_unique(
                        errors,
                        reported,
                        line,
                        format!("same_idx_loan_{}", loan.loan_id),
                        CheckError::new(
                            format!("cannot access `{target_name}` twice while mutating it"),
                            span,
                        )
                        .with_secondary(loan.span, format!("already borrowed on line {}", loan.line))
                        .with_fix("use two different indices"),
                    );
                } else {
                    // `CHK-08`: emit `BorrowDistinct` (`lhs != rhs`) for `proto-prove` / runtime!
                    chk08_out.push(MirStmt::Check {
                        kind: CheckKind::BorrowDistinct,
                        span,
                        line,
                        fact: Box::new(CheckFact::NotEqual { lhs, rhs }),
                        proved: false,
                    });
                }
            }
        }
    }
}

fn find_conflicting_loan<'a>(
    state: &'a FlowState,
    place: &Place,
    is_write: bool,
) -> Option<&'a ActiveLoan> {
    for loan in state.loans.values() {
        if !is_write && !loan.mutable {
            continue;
        }
        if same_base(loan.target.base, place.base) {
            return Some(loan);
        }
    }
    None
}

fn check_pair_conflict(
    mir: &MirModule,
    func: &MirFn,
    a: &Access,
    b: &Access,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
    chk08_out: &mut Vec<MirStmt>,
) {
    match places_overlap(func, &a.place, &b.place) {
        Overlap::Disjoint => {}
        Overlap::Same => {
            let name = place_display(mir, func, &a.place);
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
            push_unique(
                errors,
                reported,
                primary.line,
                format!("alias_call_{name}"),
                err,
            );
        }
        Overlap::IndexedPair { lhs, rhs } => {
            if operands_statically_equal(func, &lhs, &rhs) {
                let name = place_display(mir, func, &a.place);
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
                    errors,
                    reported,
                    a.line,
                    format!("alias_call_same_idx_{name}"),
                    err,
                );
            } else {
                // `CHK-08`: emit `BorrowDistinct` (`lhs != rhs`) for `proto-prove` / runtime!
                chk08_out.push(MirStmt::Check {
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

fn same_base(a: PlaceBase, b: PlaceBase) -> bool {
    match (a, b) {
        (PlaceBase::Local(x) | PlaceBase::Deref(x), PlaceBase::Local(y) | PlaceBase::Deref(y)) => {
            x == y
        }
        (PlaceBase::Global(x), PlaceBase::Global(y)) => x == y,
        _ => false,
    }
}

fn places_overlap(_func: &MirFn, a: &Place, b: &Place) -> Overlap {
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
            ) => {
                if fa != fb {
                    return Overlap::Disjoint;
                }
            }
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
            (Projection::RefDeref { .. }, Projection::RefDeref { .. }) => {}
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

fn operands_statically_equal(func: &MirFn, a: &Operand, b: &Operand) -> bool {
    match (a, b) {
        (Operand::ConstInt(x, _), Operand::ConstInt(y, _)) => x == y,
        (Operand::Copy(pa) | Operand::Move(pa), Operand::Copy(pb) | Operand::Move(pb)) => {
            if pa.base == pb.base && pa.projections.is_empty() && pb.projections.is_empty() {
                return true;
            }
            // Also compare resolved `source_expr` ONLY when the underlying named variable is
            // immutable (`!is_mut`) so reassigning a `mut` index inside `with mut` is never
            // mistaken for the same index (`M-02`).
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

fn operand_place(op: &Operand) -> Option<&Place> {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => Some(p),
        _ => None,
    }
}

fn place_display(mir: &MirModule, func: &MirFn, place: &Place) -> String {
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

fn push_unique(
    errors: &mut Vec<CheckError>,
    reported: &mut HashSet<(u32, String)>,
    line: u32,
    key: String,
    err: CheckError,
) {
    if reported.insert((line, key)) {
        errors.push(err);
    }
}

/// `H-04`: Reading `.len` of a container checks use-after-move and conflicts ONLY with
/// whole-container mutable loans (e.g. `for mut x in xs`, `with mut whole := xs`), NOT
/// element-level loans like `with mut p := xs[i]` (which cannot change `.len`).
#[allow(clippy::too_many_arguments)]
fn check_place_len_access(
    mir: &MirModule,
    func: &MirFn,
    place: &Place,
    pos: Pos,
    span: Span,
    line: u32,
    state: &FlowState,
    reported: &mut HashSet<(u32, String)>,
    errors: &mut Vec<CheckError>,
) {
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
        && let Some(&origin) = state.moved.get(&id)
    {
        report_use_after_move(
            func,
            &func.locals[id.0].name,
            span,
            line,
            pos,
            origin,
            reported,
            errors,
        );
        return;
    }

    let access_root = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(id),
        PlaceBase::Global(_) => None,
    };
    for loan in state.loans.values() {
        if !loan.mutable || access_root == Some(loan.holder) {
            continue;
        }
        // Element-level mutable loan (`xs[i]`) does not change `xs.len`.
        let is_element_loan = loan.target.base == place.base
            && loan.target.projections.len() > place.projections.len()
            && matches!(
                loan.target.projections.get(place.projections.len()),
                Some(Projection::Index { .. })
            );
        if is_element_loan {
            continue;
        }
        if matches!(places_overlap(func, &loan.target, place), Overlap::Same) {
            let target_name = place_display(mir, func, &loan.target);
            let holder_desc = describe_loan_holder(func, loan);
            let fix = loan_conflict_fix(func, loan, &target_name, line);
            push_unique(
                errors,
                reported,
                line,
                format!("loan_conflict_{}_len", loan.loan_id),
                CheckError::new(
                    format!("cannot read `{target_name}` while it is mutably borrowed by {holder_desc}"),
                    span,
                )
                .with_secondary(loan.span, describe_loan_secondary(func, loan))
                .with_fix(fix),
            );
        }
    }
}

fn expire_dead_view_loans(state: &mut FlowState, live_holders: &HashSet<MirLocalId>) {
    state.loans.retain(|_, loan| {
        !matches!(loan.kind, LoanKind::View | LoanKind::Closure)
            || live_holders.contains(&loan.holder)
    });
}
