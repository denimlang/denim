#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use denim_mir::{
    AssertOrigin, BlockId, CheckFact, MirFn, MirModule, MirStmt, Operand, Place, PlaceBase,
    Projection, Rvalue, Span, Terminator,
};

use crate::{CheckError, effective_span};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum BaseKey {
    Local(usize),
    Deref(usize),
    Global(usize),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct StructKey {
    base: BaseKey,
    fields: Vec<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
struct DirtyState {
    direct: BTreeMap<StructKey, usize>,
    indirect: BTreeSet<usize>,
}

impl DirtyState {
    fn join_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (k, &sid) in &other.direct {
            if self.direct.insert(k.clone(), sid).is_none() {
                changed = true;
            }
        }
        for &sid in &other.indirect {
            if self.indirect.insert(sid) {
                changed = true;
            }
        }
        changed
    }
}

pub(crate) fn check_fn_struct_rules(
    source: &str,
    mir: &MirModule,
    fn_idx: usize,
    errors: &mut Vec<CheckError>,
) {
    let Some(func) = mir.functions.get(fn_idx) else {
        return;
    };
    if func.is_generic_template || func.blocks.is_empty() {
        return;
    }
    if func.rule_check_struct.is_some() {
        crate::rule_check_fns::verify_struct_rule_check_fn(source, mir, func, errors);
        return;
    }
    if !mir.structs.iter().any(|s| s.rule_check_fn.is_some()) {
        return;
    }

    let in_states = compute_entry_states(mir, func);
    let mut reported: BTreeSet<(u32, usize)> = BTreeSet::new();
    for (bb_idx, bb) in func.blocks.iter().enumerate() {
        let Some(mut state) = in_states[bb_idx].clone() else {
            continue;
        };
        let mut cur_line = func.decl_line;
        for (stmt_idx, stmt) in bb.stmts.iter().enumerate() {
            let (raw_span, l) = stmt_span_and_line(stmt);
            if l > 0 {
                cur_line = l;
            }
            let span = effective_span(source, raw_span, cur_line);
            step_stmt(
                mir,
                func,
                &bb.stmts,
                stmt_idx,
                stmt,
                &mut state,
                Some((span, cur_line, &mut reported, errors)),
            );
        }
        let term_span = effective_span(source, func.span, cur_line);
        check_terminator(
            mir,
            &bb.terminator,
            &state,
            term_span,
            cur_line,
            &mut reported,
            errors,
        );
    }
}

fn compute_entry_states(mir: &MirModule, func: &MirFn) -> Vec<Option<DirtyState>> {
    let mut in_states: Vec<Option<DirtyState>> = vec![None; func.blocks.len()];
    in_states[0] = Some(DirtyState::default());
    let mut worklist = vec![BlockId(0)];
    while let Some(bb_id) = worklist.pop() {
        let Some(mut state) = in_states[bb_id.0].clone() else {
            continue;
        };
        for (stmt_idx, stmt) in func.blocks[bb_id.0].stmts.iter().enumerate() {
            step_stmt(
                mir,
                func,
                &func.blocks[bb_id.0].stmts,
                stmt_idx,
                stmt,
                &mut state,
                None,
            );
        }
        for succ in successors(&func.blocks[bb_id.0].terminator) {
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

fn successors(term: &Terminator) -> Vec<BlockId> {
    match term {
        Terminator::Goto(t) => vec![*t],
        Terminator::Branch {
            then_bb, else_bb, ..
        } => vec![*then_bb, *else_bb],
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

fn stmt_span_and_line(stmt: &MirStmt) -> (Span, u32) {
    match stmt {
        MirStmt::Assign { span, line, .. }
        | MirStmt::Call { span, line, .. }
        | MirStmt::CallIndirect { span, line, .. }
        | MirStmt::ConceptCall { span, line, .. }
        | MirStmt::ListPush { span, line, .. }
        | MirStmt::ListInsert { span, line, .. }
        | MirStmt::ListClear { span, line, .. }
        | MirStmt::ListTruncate { span, line, .. }
        | MirStmt::ListReserve { span, line, .. }
        | MirStmt::Swap { span, line, .. }
        | MirStmt::Sort { span, line, .. }
        | MirStmt::AtomicStore { span, line, .. }
        | MirStmt::LockSet { span, line, .. }
        | MirStmt::LoanStart { span, line, .. }
        | MirStmt::Check { span, line, .. }
        | MirStmt::Print { span, line, .. } => (*span, *line),
        MirStmt::ContextPush { .. }
        | MirStmt::ContextPop { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::LiveEnd { .. }
        | MirStmt::Drop { .. } => (Span::new(0, 0), 0),
    }
}

fn base_key(base: PlaceBase) -> BaseKey {
    match base {
        PlaceBase::Local(id) => BaseKey::Local(id.0),
        PlaceBase::Deref(id) => BaseKey::Deref(id.0),
        PlaceBase::Global(id) => BaseKey::Global(id.0),
    }
}

fn struct_key_of_place(place: &Place) -> Option<StructKey> {
    let mut fields = Vec::with_capacity(place.projections.len());
    for proj in &place.projections {
        match proj {
            Projection::Field { field_idx, .. } => fields.push(*field_idx),
            _ => return None,
        }
    }
    Some(StructKey {
        base: base_key(place.base),
        fields,
    })
}

fn key_exposes_dirty(op_key: &StructKey, dirty_key: &StructKey) -> bool {
    let same_root = op_key.base == dirty_key.base
        || matches!(
            (op_key.base, dirty_key.base),
            (BaseKey::Local(a), BaseKey::Deref(b)) | (BaseKey::Deref(a), BaseKey::Local(b))
                if a == b
        );
    same_root && dirty_key.fields.starts_with(&op_key.fields)
}

fn operand_exposed_dirty(op: &Operand, state: &DirtyState) -> Option<usize> {
    let (Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = op else {
        return None;
    };
    let ok = struct_key_of_place(p)?;
    for (dk, &sid) in &state.direct {
        if key_exposes_dirty(&ok, dk) {
            return Some(sid);
        }
    }
    None
}

fn rvalue_exposed_dirty(rv: &Rvalue, state: &DirtyState) -> Option<usize> {
    match rv {
        Rvalue::Use(op) | Rvalue::OptionSome(op) | Rvalue::ResultErr(op) => {
            operand_exposed_dirty(op, state)
        }
        Rvalue::ResultOk(Some(op)) => operand_exposed_dirty(op, state),
        Rvalue::ArrayLit { elems, .. }
        | Rvalue::ListLit { elems, .. }
        | Rvalue::TryListLit { elems, .. } => {
            elems.iter().find_map(|e| operand_exposed_dirty(e, state))
        }
        Rvalue::StructLit { fields, .. } => fields
            .iter()
            .find_map(|(_, e)| operand_exposed_dirty(e, state)),
        Rvalue::EnumLit { args, .. } => args.iter().find_map(|e| operand_exposed_dirty(e, state)),
        Rvalue::MakeClosure { captures, .. } => captures
            .iter()
            .find_map(|c| operand_exposed_dirty(&c.operand, state)),
        Rvalue::RefNew { value, .. }
        | Rvalue::LockNew { value, .. }
        | Rvalue::LockReplace { value, .. } => operand_exposed_dirty(value, state),
        Rvalue::ValueClone { place, .. } => {
            let ok = struct_key_of_place(place)?;
            state
                .direct
                .iter()
                .find_map(|(dk, &sid)| key_exposes_dirty(&ok, dk).then_some(sid))
        }
        _ => None,
    }
}

fn has_preceding_field_rule_check(bb_stmts: &[MirStmt], stmt_idx: usize, sid: usize) -> bool {
    for prev in bb_stmts[..stmt_idx].iter().rev() {
        match prev {
            MirStmt::Check { fact, .. } => {
                if matches!(
                    fact.as_ref(),
                    CheckFact::Assert {
                        origin: AssertOrigin::StructInvariant { struct_id, .. },
                        ..
                    } if struct_id.0 == sid
                ) {
                    return true;
                }
            }
            MirStmt::Assign { place, .. } if place.projections.is_empty() => {}
            MirStmt::Drop { .. } => {}
            _ => return false,
        }
    }
    false
}

fn mark_ruled_enclosing_dirty_with_precheck(
    mir: &MirModule,
    place: &Place,
    bb_stmts: &[MirStmt],
    stmt_idx: usize,
    state: &mut DirtyState,
) {
    let mut prefix = Vec::new();
    let mut behind_indirect = false;
    let last_idx = place.projections.len().saturating_sub(1);
    for (pidx, proj) in place.projections.iter().enumerate() {
        match proj {
            Projection::Field {
                struct_id,
                field_idx,
                ..
            } => {
                if let Some(st) = mir.structs.get(struct_id.0)
                    && st.rule_check_fn.is_some()
                    && st.is_ruled_field(*field_idx)
                {
                    let prechecked = pidx == last_idx
                        && !st.is_cross_ruled_field(*field_idx)
                        && has_preceding_field_rule_check(bb_stmts, stmt_idx, struct_id.0);
                    if !prechecked {
                        if behind_indirect {
                            state.indirect.insert(struct_id.0);
                        } else {
                            state.direct.insert(
                                StructKey {
                                    base: base_key(place.base),
                                    fields: prefix.clone(),
                                },
                                struct_id.0,
                            );
                        }
                    }
                }
                if !behind_indirect {
                    prefix.push(*field_idx);
                }
            }
            Projection::Index { .. }
            | Projection::RefDeref { .. }
            | Projection::PtrDeref { .. } => {
                behind_indirect = true;
            }
        }
    }
}

fn mark_ruled_enclosing_dirty(mir: &MirModule, place: &Place, state: &mut DirtyState) {
    let mut prefix = Vec::new();
    let mut behind_indirect = false;
    for proj in &place.projections {
        match proj {
            Projection::Field {
                struct_id,
                field_idx,
                ..
            } => {
                if mir
                    .structs
                    .get(struct_id.0)
                    .is_some_and(|s| s.rule_check_fn.is_some() && s.is_ruled_field(*field_idx))
                {
                    if behind_indirect {
                        state.indirect.insert(struct_id.0);
                    } else {
                        state.direct.insert(
                            StructKey {
                                base: base_key(place.base),
                                fields: prefix.clone(),
                            },
                            struct_id.0,
                        );
                    }
                }
                if !behind_indirect {
                    prefix.push(*field_idx);
                }
            }
            Projection::Index { .. }
            | Projection::RefDeref { .. }
            | Projection::PtrDeref { .. } => {
                behind_indirect = true;
            }
        }
    }
}

fn clear_place_and_children(place: &Place, state: &mut DirtyState) {
    if let Some(pk) = struct_key_of_place(place) {
        state.direct.retain(|dk, _| !key_exposes_dirty(&pk, dk));
    }
}

type ReportCtx<'a> = (
    Span,
    u32,
    &'a mut BTreeSet<(u32, usize)>,
    &'a mut Vec<CheckError>,
);

fn report_dirty(mir: &MirModule, sid: usize, ctx: &mut Option<ReportCtx<'_>>) {
    if let Some((span, line, reported, errors)) = ctx.as_mut()
        && reported.insert((*line, sid))
    {
        let name = mir.structs.get(sid).map_or("struct", |s| s.name.as_str());
        errors.push(CheckError::new(
            format!(
                "changed struct `{name}` must reach its rule check before it can be seen elsewhere"
            ),
            *span,
        ));
    }
}

fn check_global_and_indirect_dirty(
    mir: &MirModule,
    state: &DirtyState,
    ctx: &mut Option<ReportCtx<'_>>,
) {
    for (dk, &sid) in &state.direct {
        if matches!(dk.base, BaseKey::Global(_)) {
            report_dirty(mir, sid, ctx);
        }
    }
    for &sid in &state.indirect {
        report_dirty(mir, sid, ctx);
    }
}

fn step_call_exposure(
    mir: &MirModule,
    dest: Option<&Place>,
    args: &[Operand],
    state: &mut DirtyState,
    ctx: &mut Option<ReportCtx<'_>>,
) {
    for arg in args {
        if let Some(sid) = operand_exposed_dirty(arg, state) {
            report_dirty(mir, sid, ctx);
        }
    }
    check_global_and_indirect_dirty(mir, state, ctx);
    if let Some(d) = dest {
        clear_place_and_children(d, state);
        mark_ruled_enclosing_dirty(mir, d, state);
    }
}

fn step_stmt(
    mir: &MirModule,
    _func: &MirFn,
    bb_stmts: &[MirStmt],
    stmt_idx: usize,
    stmt: &MirStmt,
    state: &mut DirtyState,
    mut ctx: Option<ReportCtx<'_>>,
) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            if let Some(sid) = rvalue_exposed_dirty(rvalue, state) {
                report_dirty(mir, sid, &mut ctx);
            }
            if let Rvalue::ListPop { place: lp, .. }
            | Rvalue::Replace { place: lp, .. }
            | Rvalue::ListTryPush { place: lp, .. }
            | Rvalue::ListTryInsert { place: lp, .. }
            | Rvalue::ListTryReserve { place: lp, .. }
            | Rvalue::TrySort { place: lp, .. } = rvalue.as_ref()
            {
                mark_ruled_enclosing_dirty(mir, lp, state);
            }
            clear_place_and_children(place, state);
            mark_ruled_enclosing_dirty_with_precheck(mir, place, bb_stmts, stmt_idx, state);
        }
        MirStmt::Call {
            dest, callee, args, ..
        } => {
            if let Some(sid) = mir
                .functions
                .get(callee.0)
                .and_then(|f| f.rule_check_struct)
            {
                if let Some(Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = args.first()
                {
                    if let Some(pk) = struct_key_of_place(p) {
                        if state.direct.remove(&pk).is_none() {
                            state.indirect.remove(&sid.0);
                        }
                    } else {
                        state.indirect.remove(&sid.0);
                    }
                }
                return;
            }
            step_call_exposure(mir, dest.as_ref(), args, state, &mut ctx);
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            if let Some(sid) = operand_exposed_dirty(callee, state) {
                report_dirty(mir, sid, &mut ctx);
            }
            step_call_exposure(mir, dest.as_ref(), args, state, &mut ctx);
        }
        MirStmt::ConceptCall { dest, args, .. } => {
            step_call_exposure(mir, dest.as_ref(), args, state, &mut ctx);
        }
        MirStmt::ListPush { place, value, .. } | MirStmt::ListInsert { place, value, .. } => {
            if let Some(sid) = operand_exposed_dirty(value, state) {
                report_dirty(mir, sid, &mut ctx);
            }
            mark_ruled_enclosing_dirty(mir, place, state);
        }
        MirStmt::ListClear { place, .. }
        | MirStmt::ListTruncate { place, .. }
        | MirStmt::ListReserve { place, .. } => {
            mark_ruled_enclosing_dirty(mir, place, state);
        }
        MirStmt::Swap { a, b, .. } => {
            mark_ruled_enclosing_dirty(mir, a, state);
            mark_ruled_enclosing_dirty(mir, b, state);
        }
        MirStmt::Sort { place, less, .. } => {
            if let Some(op) = less
                && let Some(sid) = operand_exposed_dirty(op, state)
            {
                report_dirty(mir, sid, &mut ctx);
            }
            mark_ruled_enclosing_dirty(mir, place, state);
        }
        MirStmt::LockSet { value, .. } | MirStmt::AtomicStore { value, .. } => {
            if let Some(sid) = operand_exposed_dirty(value, state) {
                report_dirty(mir, sid, &mut ctx);
            }
        }
        MirStmt::Drop { place, .. } => {
            clear_place_and_children(place, state);
        }
        MirStmt::LoanStart {
            target, mutable, ..
        } => {
            if let Some(ok) = struct_key_of_place(target) {
                for (dk, &sid) in &state.direct {
                    if key_exposes_dirty(&ok, dk) {
                        report_dirty(mir, sid, &mut ctx);
                    }
                }
                if *mutable {
                    mark_ruled_enclosing_dirty(mir, target, state);
                }
            }
        }
        _ => {}
    }
}

fn check_terminator(
    mir: &MirModule,
    term: &Terminator,
    state: &DirtyState,
    span: Span,
    line: u32,
    reported: &mut BTreeSet<(u32, usize)>,
    errors: &mut Vec<CheckError>,
) {
    let Terminator::Return(opt_op) = term else {
        return;
    };
    let mut ctx = Some((span, line, reported, errors));
    if let Some(op) = opt_op
        && let Some(sid) = operand_exposed_dirty(op, state)
    {
        report_dirty(mir, sid, &mut ctx);
    }
    for (dk, &sid) in &state.direct {
        if matches!(dk.base, BaseKey::Deref(_) | BaseKey::Global(_)) {
            report_dirty(mir, sid, &mut ctx);
        }
    }
    for &sid in &state.indirect {
        report_dirty(mir, sid, &mut ctx);
    }
}
