//! Backward liveness for `LoanKind::View` holders (`TYP-09`, `C-08`).
//!
//! Keeps view-local loans active until the view's last live use on any reachable path
//! (including through `switch` loans targeting an `Option[[]T]` view local) and expires
//! them cleanly once dead.

use std::collections::{HashMap, HashSet};

use proto_mir::{
    BlockId, CheckFact, LoanKind, MirFn, MirLocalId, MirPrintPart, MirStmt, Operand, Place,
    PlaceBase, Projection, Rvalue, Terminator,
};

pub(crate) fn block_successors(term: &Terminator) -> Vec<BlockId> {
    match term {
        Terminator::Goto(bb) => vec![*bb],
        Terminator::Branch {
            then_bb, else_bb, ..
        } => vec![*then_bb, *else_bb],
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

/// Returns `true` if `goal` is reachable from `start` along 1 or more CFG edges.
pub(crate) fn can_reach(func: &MirFn, start: BlockId, goal: BlockId) -> bool {
    let mut visited = vec![false; func.blocks.len()];
    let mut stack = block_successors(&func.blocks[start.0].terminator);
    while let Some(bb) = stack.pop() {
        if bb == goal {
            return true;
        }
        if visited[bb.0] {
            continue;
        }
        visited[bb.0] = true;
        stack.extend(block_successors(&func.blocks[bb.0].terminator));
    }
    false
}

/// Finds the latest source line (at or after `after_line`) where `target` is read in `func`.
pub(crate) fn find_last_use_line(func: &MirFn, target: MirLocalId, after_line: u32) -> Option<u32> {
    let mut tracked = HashSet::new();
    tracked.insert(target);
    let empty_switch = HashMap::new();
    let mut last_line: Option<u32> = None;

    for bb in &func.blocks {
        let mut cur_line = 0u32;
        for stmt in &bb.stmts {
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
            if cur_line < after_line {
                continue;
            }
            let mut reads = HashSet::new();
            step_stmt_liveness_backward(stmt, &tracked, &empty_switch, &mut reads);
            if reads.contains(&target) {
                last_line = Some(last_line.map_or(cur_line, |prev| prev.max(cur_line)));
            }
        }
        let term_line = if bb.term_line > 0 {
            bb.term_line
        } else {
            cur_line
        };
        if term_line >= after_line {
            let mut reads = HashSet::new();
            add_term_uses(&bb.terminator, &tracked, &mut reads);
            if reads.contains(&target) {
                last_line = Some(last_line.map_or(term_line, |prev| prev.max(term_line)));
            }
        }
    }
    last_line
}

/// Standard backward liveness restricted to locals that hold a `LoanKind::View` loan.
/// Returns `live_before[bb_idx][stmt_idx]` (plus one trailing entry for terminator entry).
pub(crate) fn compute_view_holder_liveness(func: &MirFn) -> Vec<Vec<HashSet<MirLocalId>>> {
    let mut tracked: HashSet<MirLocalId> = HashSet::new();
    let mut switch_loan_targets: HashMap<u32, MirLocalId> = HashMap::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LoanStart {
                loan_id,
                holder,
                target,
                kind,
                ..
            } = stmt
            {
                if matches!(*kind, LoanKind::View | LoanKind::Closure) {
                    tracked.insert(*holder);
                } else if *kind == LoanKind::Switch
                    && let PlaceBase::Local(tid) | PlaceBase::Deref(tid) = target.base
                {
                    switch_loan_targets.insert(*loan_id, tid);
                }
            }
        }
    }
    if tracked.is_empty() {
        return func
            .blocks
            .iter()
            .map(|bb| vec![HashSet::new(); bb.stmts.len() + 1])
            .collect();
    }

    let n = func.blocks.len();
    let mut live_in: Vec<HashSet<MirLocalId>> = vec![HashSet::new(); n];
    let mut live_out: Vec<HashSet<MirLocalId>> = vec![HashSet::new(); n];

    loop {
        let mut changed = false;
        for bb_idx in (0..n).rev() {
            let bb = &func.blocks[bb_idx];
            let mut out_set: HashSet<MirLocalId> = HashSet::new();
            for succ in block_successors(&bb.terminator) {
                out_set.extend(&live_in[succ.0]);
            }
            let mut cur = out_set.clone();
            add_term_uses(&bb.terminator, &tracked, &mut cur);
            for stmt in bb.stmts.iter().rev() {
                step_stmt_liveness_backward(stmt, &tracked, &switch_loan_targets, &mut cur);
            }
            if out_set != live_out[bb_idx] || cur != live_in[bb_idx] {
                live_out[bb_idx] = out_set;
                live_in[bb_idx] = cur;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Reconstruct per-statement `live_before` snapshots.
    let mut result = Vec::with_capacity(n);
    for (bb, out_live) in func.blocks.iter().zip(live_out.iter()) {
        let mut per_stmt = vec![HashSet::new(); bb.stmts.len() + 1];
        let mut cur = out_live.clone();
        add_term_uses(&bb.terminator, &tracked, &mut cur);
        per_stmt[bb.stmts.len()] = cur.clone();
        for (i, stmt) in bb.stmts.iter().enumerate().rev() {
            step_stmt_liveness_backward(stmt, &tracked, &switch_loan_targets, &mut cur);
            per_stmt[i] = cur.clone();
        }
        result.push(per_stmt);
    }
    result
}

fn add_term_uses(term: &Terminator, tracked: &HashSet<MirLocalId>, live: &mut HashSet<MirLocalId>) {
    match term {
        Terminator::Branch { cond, .. } => add_op_uses(cond, tracked, live),
        Terminator::Return(Some(op)) => add_op_uses(op, tracked, live),
        Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
    }
}

fn step_stmt_liveness_backward(
    stmt: &MirStmt,
    tracked: &HashSet<MirLocalId>,
    switch_targets: &HashMap<u32, MirLocalId>,
    live: &mut HashSet<MirLocalId>,
) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            if place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
            {
                live.remove(&id);
            } else {
                add_place_uses(place, tracked, live);
            }
            add_rvalue_uses(rvalue, tracked, live);
        }
        MirStmt::Call { dest, args, .. } => {
            if let Some(d) = dest {
                if d.projections.is_empty()
                    && let PlaceBase::Local(id) = d.base
                {
                    live.remove(&id);
                } else {
                    add_place_uses(d, tracked, live);
                }
            }
            for a in args {
                add_op_uses(a, tracked, live);
            }
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            if let Some(d) = dest
                && d.projections.is_empty()
                && let PlaceBase::Local(id) = d.base
            {
                live.remove(&id);
            }
            add_op_uses(callee, tracked, live);
            for a in args {
                add_op_uses(a, tracked, live);
            }
        }
        MirStmt::ListPush { place, value, .. }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            add_place_uses(place, tracked, live);
            add_op_uses(value, tracked, live);
        }
        MirStmt::ListClear { place, .. } | MirStmt::RefCow { place, .. } => {
            add_place_uses(place, tracked, live);
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            add_place_uses(place, tracked, live);
            add_op_uses(new_len, tracked, live);
        }
        MirStmt::ListReserve { place, cap, .. } => {
            add_place_uses(place, tracked, live);
            add_op_uses(cap, tracked, live);
        }
        MirStmt::Print { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    add_op_uses(operand, tracked, live);
                }
            }
        }
        MirStmt::Check { fact, .. } => match fact.as_ref() {
            CheckFact::ArithNoOverflow { lhs, rhs, .. }
            | CheckFact::DivNoOverflow { lhs, rhs, .. }
            | CheckFact::ShlNoOverflow { lhs, rhs, .. }
            | CheckFact::NotEqual { lhs, rhs } => {
                add_op_uses(lhs, tracked, live);
                add_op_uses(rhs, tracked, live);
            }
            CheckFact::NegNoOverflow { operand, .. }
            | CheckFact::NonZero { divisor: operand, .. }
            | CheckFact::ShiftInRange { shift: operand, .. }
            | CheckFact::InIntRange { value: operand, .. }
            | CheckFact::Assert { cond: operand, .. } => add_op_uses(operand, tracked, live),
            CheckFact::InBounds { index, len } => {
                add_op_uses(index, tracked, live);
                add_op_uses(len, tracked, live);
            }
            CheckFact::SliceInBounds {
                start, end, len, ..
            } => {
                add_op_uses(start, tracked, live);
                add_op_uses(end, tracked, live);
                add_op_uses(len, tracked, live);
            }
            CheckFact::Panic { parts } => {
                for p in parts {
                    if let MirPrintPart::Value { operand, .. } = p {
                        add_op_uses(operand, tracked, live);
                    }
                }
            }
        },
        MirStmt::LoanEnd(id) => {
            if let Some(&tid) = switch_targets.get(id)
                && tracked.contains(&tid)
            {
                live.insert(tid);
            }
        }
        MirStmt::LoanStart { target, kind, .. } => {
            if *kind != LoanKind::View {
                add_place_uses(target, tracked, live);
            }
        }
        MirStmt::LiveEnd { .. } | MirStmt::Drop { .. } => {}
    }
}

fn add_place_uses(p: &Place, tracked: &HashSet<MirLocalId>, live: &mut HashSet<MirLocalId>) {
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base
        && tracked.contains(&id)
    {
        live.insert(id);
    }
    for proj in &p.projections {
        if let Projection::Index { index, .. } = proj {
            add_op_uses(index, tracked, live);
        }
    }
}

fn add_op_uses(op: &Operand, tracked: &HashSet<MirLocalId>, live: &mut HashSet<MirLocalId>) {
    if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = op {
        add_place_uses(p, tracked, live);
    }
}

fn add_rvalue_uses(rv: &Rvalue, tracked: &HashSet<MirLocalId>, live: &mut HashSet<MirLocalId>) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => add_op_uses(op, tracked, live),
        Rvalue::ResultOk(Some(op)) => add_op_uses(op, tracked, live),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            add_op_uses(lhs, tracked, live);
            add_op_uses(rhs, tracked, live);
        }
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::Len { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. } => add_place_uses(place, tracked, live),
        Rvalue::ListTryPush { place, value, .. }
        | Rvalue::LockReplace { place, value, .. } => {
            add_place_uses(place, tracked, live);
            add_op_uses(value, tracked, live);
        }
        Rvalue::ListTryReserve { place, cap, .. } => {
            add_place_uses(place, tracked, live);
            add_op_uses(cap, tracked, live);
        }
        Rvalue::AtomicAdd { place, delta, .. } => {
            add_place_uses(place, tracked, live);
            add_op_uses(delta, tracked, live);
        }
        Rvalue::Slice {
            place, start, end, ..
        } => {
            add_place_uses(place, tracked, live);
            add_op_uses(start, tracked, live);
            add_op_uses(end, tracked, live);
        }
        Rvalue::ArrayLit { elems, .. } | Rvalue::EnumLit { args: elems, .. } => {
            for e in elems {
                add_op_uses(e, tracked, live);
            }
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                add_op_uses(op, tracked, live);
            }
        }
        Rvalue::MakeClosure { captures, .. } => {
            for c in captures {
                add_op_uses(&c.operand, tracked, live);
            }
        }
        Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None) => {}
    }
}
