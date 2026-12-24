//! Control flow and liveness queries: block successors, reachability, last uses and live view holders.

use std::collections::{HashMap, HashSet};

use denim_mir::{
    BlockId, CheckFact, LoanKind, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt, MirType,
    Operand, ParamMode, Place, PlaceBase, Rvalue, Terminator,
};

use crate::views::strip_ptr;

pub(crate) fn block_successors(term: &Terminator) -> Vec<BlockId> {
    match term {
        Terminator::Goto(bb) => vec![*bb],
        Terminator::Branch {
            then_bb, else_bb, ..
        } => vec![*then_bb, *else_bb],
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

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

pub(crate) fn find_last_use_line(func: &MirFn, target: MirLocalId, after_line: u32) -> Option<u32> {
    let mut tracked = HashSet::new();
    tracked.insert(target);
    let empty_switch = HashMap::new();
    let mut last_line: Option<u32> = None;

    for bb in &func.blocks {
        let mut cur_line = 0u32;
        for stmt in &bb.stmts {
            let line = stmt.loc().1;
            if line > 0 {
                cur_line = line;
            }
            if cur_line < after_line {
                continue;
            }
            let mut reads = HashSet::new();
            step_stmt_liveness_backward(None, stmt, &tracked, &empty_switch, &mut reads);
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
            add_term_uses(func, &bb.terminator, &tracked, &mut reads);
            if reads.contains(&target) {
                last_line = Some(last_line.map_or(term_line, |prev| prev.max(term_line)));
            }
        }
    }
    last_line
}

pub(crate) fn compute_view_holder_liveness(
    mir: &MirModule,
    func: &MirFn,
    extra_tracked: &HashSet<MirLocalId>,
) -> Vec<Vec<HashSet<MirLocalId>>> {
    let mut tracked: HashSet<MirLocalId> = extra_tracked.clone();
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
            add_term_uses(func, &bb.terminator, &tracked, &mut cur);
            for stmt in bb.stmts.iter().rev() {
                step_stmt_liveness_backward(
                    Some((mir, func)),
                    stmt,
                    &tracked,
                    &switch_loan_targets,
                    &mut cur,
                );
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

    let mut result = Vec::with_capacity(n);
    for (bb, out_live) in func.blocks.iter().zip(live_out.iter()) {
        let mut per_stmt = vec![HashSet::new(); bb.stmts.len() + 1];
        let mut cur = out_live.clone();
        add_term_uses(func, &bb.terminator, &tracked, &mut cur);
        per_stmt[bb.stmts.len()] = cur.clone();
        for (i, stmt) in bb.stmts.iter().enumerate().rev() {
            step_stmt_liveness_backward(
                Some((mir, func)),
                stmt,
                &tracked,
                &switch_loan_targets,
                &mut cur,
            );
            per_stmt[i] = cur.clone();
        }
        result.push(per_stmt);
    }
    result
}

fn add_term_uses(
    func: &MirFn,
    term: &Terminator,
    tracked: &HashSet<MirLocalId>,
    live: &mut HashSet<MirLocalId>,
) {
    let mut reads = HashSet::new();
    match term {
        Terminator::Branch { cond, .. } => collect_operand_locals(cond, &mut reads),
        Terminator::Return(opt) => {
            if let Some(op) = opt {
                collect_operand_locals(op, &mut reads);
            }
            for (k, &pid) in func.params.iter().enumerate() {
                let is_mut_fn = matches!(
                    strip_ptr(&func.locals[pid.0].ty),
                    MirType::Fn { is_mut: true, .. }
                );
                if func.param_modes.get(k) == Some(&ParamMode::Mut) || is_mut_fn {
                    reads.insert(pid);
                }
            }
            reads.extend(
                func.closure_captures
                    .iter()
                    .filter(|c| c.mutable)
                    .map(|c| c.local),
            );
        }
        Terminator::Goto(_) | Terminator::Unreachable => {}
    }
    extend_tracked(reads, tracked, live);
}

fn extend_tracked(
    reads: HashSet<MirLocalId>,
    tracked: &HashSet<MirLocalId>,
    live: &mut HashSet<MirLocalId>,
) {
    for id in reads {
        if tracked.contains(&id) {
            live.insert(id);
        }
    }
}

fn step_stmt_liveness_backward(
    drops_in: Option<(&MirModule, &MirFn)>,
    stmt: &MirStmt,
    tracked: &HashSet<MirLocalId>,
    switch_targets: &HashMap<u32, MirLocalId>,
    live: &mut HashSet<MirLocalId>,
) {
    let mut reads = HashSet::new();
    if let Some((mir, func)) = drops_in {
        reads.extend(template_drop_read(mir, func, stmt));
    }
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            if place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
            {
                live.remove(&id);
            } else {
                collect_place_locals(place, &mut reads);
            }
            collect_rvalue_locals(rvalue, &mut reads);
        }
        MirStmt::Call { dest, args, .. } | MirStmt::ConceptCall { dest, args, .. } => {
            if let Some(d) = dest {
                if d.projections.is_empty()
                    && let PlaceBase::Local(id) = d.base
                {
                    live.remove(&id);
                } else {
                    collect_place_locals(d, &mut reads);
                }
            }
            for a in args {
                collect_operand_locals(a, &mut reads);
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
            collect_operand_locals(callee, &mut reads);
            for a in args {
                collect_operand_locals(a, &mut reads);
            }
        }
        MirStmt::ListPush { place, value, .. }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            collect_place_locals(place, &mut reads);
            collect_operand_locals(value, &mut reads);
        }
        MirStmt::ListInsert {
            place,
            index,
            value,
            ..
        } => {
            collect_place_locals(place, &mut reads);
            collect_operand_locals(index, &mut reads);
            collect_operand_locals(value, &mut reads);
        }
        MirStmt::ListClear { place, .. } => {
            collect_place_locals(place, &mut reads);
        }
        MirStmt::Swap { a, b, .. } => {
            collect_place_locals(a, &mut reads);
            collect_place_locals(b, &mut reads);
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            collect_place_locals(place, &mut reads);
            collect_operand_locals(new_len, &mut reads);
        }
        MirStmt::ListReserve { place, cap, .. } => {
            collect_place_locals(place, &mut reads);
            collect_operand_locals(cap, &mut reads);
        }
        MirStmt::Print { parts, .. } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    collect_operand_locals(operand, &mut reads);
                }
            }
        }
        MirStmt::Check { fact, .. } => collect_fact_locals(fact, &mut reads),
        MirStmt::LoanEnd(id) => {
            if let Some(&tid) = switch_targets.get(id) {
                reads.insert(tid);
            }
        }
        MirStmt::LoanStart { target, kind, .. } => {
            if *kind != LoanKind::View {
                collect_place_locals(target, &mut reads);
            }
        }
        MirStmt::ContextPush { value, .. } => collect_operand_locals(value, &mut reads),
        MirStmt::RawWrite { ptr, value, .. } => {
            collect_operand_locals(ptr, &mut reads);
            collect_operand_locals(value, &mut reads);
        }
        MirStmt::Drop { place, ty } => {
            if drops_in.is_some_and(|(mir, _)| mir.drop_runs_user_code(ty)) {
                collect_place_locals(place, &mut reads);
            }
        }
        MirStmt::ContextPop { .. } | MirStmt::LiveEnd { .. } | MirStmt::RefMakeMutEnd { .. } => {}
    }
    extend_tracked(reads, tracked, live);
}

fn template_drop_read(mir: &MirModule, func: &MirFn, stmt: &MirStmt) -> Option<MirLocalId> {
    let (id, overwrite) = match stmt {
        MirStmt::LiveEnd { local } => (*local, false),
        MirStmt::Assign { place, .. }
        | MirStmt::Call {
            dest: Some(place), ..
        }
        | MirStmt::CallIndirect {
            dest: Some(place), ..
        } => match place.base {
            PlaceBase::Local(id) if place.projections.is_empty() => (id, true),
            _ => return None,
        },
        _ => return None,
    };
    let local = func.locals.get(id.0)?;
    let drops = !overwrite || (func.is_generic_template && local.is_mut);
    (drops && mir.drop_runs_user_code(&local.ty)).then_some(id)
}

pub(crate) fn collect_place_locals(p: &Place, out: &mut HashSet<MirLocalId>) {
    p.visit_locals(&mut |id| {
        out.insert(id);
    });
}

pub(crate) fn collect_operand_locals(op: &Operand, out: &mut HashSet<MirLocalId>) {
    op.visit_locals(&mut |id| {
        out.insert(id);
    });
}

pub(crate) fn collect_rvalue_locals(rv: &Rvalue, out: &mut HashSet<MirLocalId>) {
    rv.visit_locals(&mut |id| {
        out.insert(id);
    });
}

pub(crate) fn collect_fact_locals(fact: &CheckFact, out: &mut HashSet<MirLocalId>) {
    fact.visit_locals(true, &mut |id| {
        out.insert(id);
    });
}
