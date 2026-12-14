//! Ghost local erasure when all dependent assertions are proved or erased.

use std::collections::{HashMap, HashSet};

use denim_mir::{
    BlockId, CheckFact, CheckKind, MirFn, MirLocalId, MirPrintPart, MirStmt, Operand, Place,
    PlaceBase, Rvalue, Terminator,
};

pub(crate) fn erase_proved_ghosts(f: &mut MirFn) {
    let ghost_candidates: HashSet<MirLocalId> = f
        .locals
        .iter()
        .filter(|loc| loc.is_ghost)
        .map(|loc| loc.id)
        .collect();
    if ghost_candidates.is_empty() {
        return;
    }

    let reachable = compute_reachable_blocks(f, None);
    let runtime_live = compute_ghost_runtime_live(f, &reachable, &ghost_candidates);

    let mut erasable: HashSet<MirLocalId> = ghost_candidates
        .into_iter()
        .filter(|id| !runtime_live.contains(id))
        .collect();
    if erasable.is_empty() {
        return;
    }

    let erased_ghost_lines: HashSet<u32> = erasable
        .iter()
        .map(|id| f.locals[id.0].decl_line)
        .filter(|&l| l > 0)
        .collect();
    for loc in &f.locals {
        if loc.is_temp
            && !runtime_live.contains(&loc.id)
            && erased_ghost_lines.contains(&loc.decl_line)
        {
            erasable.insert(loc.id);
        }
    }

    strip_erased_ghost_stmts(f, &erasable, &erased_ghost_lines);
}

/// Returns user ghost locals (`is_ghost && !is_temp`) transitively referenced by `fact`
/// through temporary and ghost definitions in `f`, ordered by declaration position.
#[must_use]
pub fn kept_ghost_locals_for_check(f: &MirFn, fact: &CheckFact) -> Vec<MirLocalId> {
    let ghosts: HashSet<MirLocalId> = f
        .locals
        .iter()
        .filter(|loc| loc.is_ghost && !loc.is_temp)
        .map(|loc| loc.id)
        .collect();
    if ghosts.is_empty() {
        return Vec::new();
    }

    let mut needed = HashSet::new();
    collect_fact_locals(fact, &mut needed);
    if needed.is_empty() {
        return Vec::new();
    }

    let mut deps: Vec<(MirLocalId, HashSet<MirLocalId>)> = Vec::new();
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. }
                    if place.projections.is_empty()
                        && let PlaceBase::Local(id) = place.base
                        && (f.locals[id.0].is_temp || f.locals[id.0].is_ghost) =>
                {
                    let mut rhs = HashSet::new();
                    collect_rvalue_locals(rvalue, &mut rhs);
                    deps.push((id, rhs));
                }
                MirStmt::Call {
                    dest: Some(d),
                    args,
                    ..
                } if d.projections.is_empty()
                    && let PlaceBase::Local(id) = d.base
                    && (f.locals[id.0].is_temp || f.locals[id.0].is_ghost) =>
                {
                    let mut arg_locals = HashSet::new();
                    for a in args {
                        collect_operand_locals(a, &mut arg_locals);
                    }
                    deps.push((id, arg_locals));
                }
                _ => {}
            }
        }
    }
    propagate_live_deps(&mut needed, &deps);

    let mut kept: Vec<MirLocalId> = ghosts
        .into_iter()
        .filter(|id| needed.contains(id))
        .collect();
    kept.sort_by_key(|id| (f.locals[id.0].decl_span.start, id.0));
    kept
}

pub(crate) fn compute_ghost_runtime_live(
    f: &MirFn,
    reachable: &[bool],
    ghost_candidates: &HashSet<MirLocalId>,
) -> HashSet<MirLocalId> {
    // Backward slice of everything needed at runtime (real effects + unproved checks/asserts).
    let (mut runtime_live, deps) = collect_runtime_live_and_deps(f, reachable, ghost_candidates);
    propagate_live_deps(&mut runtime_live, &deps);
    runtime_live
}

pub(crate) fn compute_reachable_blocks(
    f: &MirFn,
    skip_test: Option<&[(BlockId, BlockId)]>,
) -> Vec<bool> {
    // Compute reachable blocks from entry so bypassed `test assert` regions do not keep
    // ghost locals alive in non-test builds.
    let mut reachable = vec![false; f.blocks.len()];
    if f.blocks.is_empty() {
        return reachable;
    }
    let bypass: HashMap<BlockId, BlockId> = skip_test
        .map(|r| r.iter().copied().collect())
        .unwrap_or_default();

    let mut stack = vec![BlockId(0)];
    while let Some(bb_id) = stack.pop() {
        if reachable[bb_id.0] {
            continue;
        }
        reachable[bb_id.0] = true;
        if let Some(&after_bb) = bypass.get(&bb_id) {
            stack.push(after_bb);
            continue;
        }
        match f.blocks[bb_id.0].terminator {
            Terminator::Goto(t) => stack.push(t),
            Terminator::Branch {
                then_bb, else_bb, ..
            } => {
                stack.push(then_bb);
                stack.push(else_bb);
            }
            Terminator::Return(_) | Terminator::Unreachable => {}
        }
    }
    reachable
}

fn collect_runtime_live_and_deps(
    f: &MirFn,
    reachable: &[bool],
    ghost_candidates: &HashSet<MirLocalId>,
) -> (HashSet<MirLocalId>, Vec<(MirLocalId, HashSet<MirLocalId>)>) {
    let mut runtime_live = HashSet::new();
    let mut deps = Vec::new();

    for (bb_idx, bb) in f.blocks.iter().enumerate() {
        if !reachable[bb_idx] {
            continue;
        }
        for stmt in &bb.stmts {
            collect_stmt_liveness(f, stmt, ghost_candidates, &mut runtime_live, &mut deps);
        }
        match &bb.terminator {
            Terminator::Branch { cond, .. } => collect_operand_locals(cond, &mut runtime_live),
            Terminator::Return(Some(op)) => collect_operand_locals(op, &mut runtime_live),
            Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
        }
    }

    (runtime_live, deps)
}

fn collect_stmt_liveness(
    f: &MirFn,
    stmt: &MirStmt,
    ghost_candidates: &HashSet<MirLocalId>,
    runtime_live: &mut HashSet<MirLocalId>,
    deps: &mut Vec<(MirLocalId, HashSet<MirLocalId>)>,
) {
    match stmt {
        MirStmt::Check {
            fact, certified, ..
        } => {
            if !*certified {
                collect_fact_locals(fact, runtime_live);
            }
        }
        MirStmt::Assign { place, rvalue, .. } => {
            let mut rhs = HashSet::new();
            collect_rvalue_locals(rvalue, &mut rhs);
            if place.projections.is_empty()
                && let PlaceBase::Local(id) = place.base
            {
                let is_side_effect_fmt = matches!(
                    rvalue.as_ref(),
                    Rvalue::Format {
                        kind: denim_mir::FormatKind::BuilderWrite { .. }
                            | denim_mir::FormatKind::StreamWrite { .. }
                            | denim_mir::FormatKind::FmtWriter { .. },
                        ..
                    } | Rvalue::TrySort { .. }
                );
                if (ghost_candidates.contains(&id) || f.locals[id.0].is_temp) && !is_side_effect_fmt
                {
                    // Record dependency for ghosts and temps (a temp may feed an unproved assert
                    // or a ghost local).
                    deps.push((id, rhs));
                } else {
                    runtime_live.insert(id);
                    runtime_live.extend(rhs);
                }
            } else {
                collect_place_locals(place, runtime_live);
                runtime_live.extend(rhs);
            }
        }
        MirStmt::Call { dest, args, .. } | MirStmt::ConceptCall { dest, args, .. } => {
            let mut arg_locals = HashSet::new();
            for a in args {
                collect_operand_locals(a, &mut arg_locals);
            }
            if let Some(d) = dest
                && d.projections.is_empty()
                && let PlaceBase::Local(id) = d.base
                && ghost_candidates.contains(&id)
            {
                deps.push((id, arg_locals));
            } else {
                if let Some(d) = dest {
                    collect_place_locals(d, runtime_live);
                }
                runtime_live.extend(arg_locals);
            }
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            if let Some(d) = dest {
                collect_place_locals(d, runtime_live);
            }
            collect_operand_locals(callee, runtime_live);
            for a in args {
                collect_operand_locals(a, runtime_live);
            }
        }
        _ => collect_side_effect_stmt_locals(stmt, runtime_live),
    }
}

fn collect_side_effect_stmt_locals(stmt: &MirStmt, runtime_live: &mut HashSet<MirLocalId>) {
    match stmt {
        MirStmt::ListPush { place, value, .. }
        | MirStmt::ListInsert { place, value, .. }
        | MirStmt::ListTruncate {
            place,
            new_len: value,
            ..
        }
        | MirStmt::ListReserve {
            place, cap: value, ..
        }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            collect_place_locals(place, runtime_live);
            collect_operand_locals(value, runtime_live);
            if let MirStmt::ListInsert { index, .. } = stmt {
                collect_operand_locals(index, runtime_live);
            }
        }
        MirStmt::ListClear { place, .. } => {
            collect_place_locals(place, runtime_live);
        }
        MirStmt::Swap { a, b, .. } => {
            collect_place_locals(a, runtime_live);
            collect_place_locals(b, runtime_live);
        }
        MirStmt::Sort { place, less, .. } => {
            collect_place_locals(place, runtime_live);
            if let Some(op) = less {
                collect_operand_locals(op, runtime_live);
            }
        }
        MirStmt::Print { parts, .. } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    collect_operand_locals(operand, runtime_live);
                }
            }
        }
        MirStmt::ContextPush { value, .. } => collect_operand_locals(value, runtime_live),
        _ => {}
    }
}

fn propagate_live_deps(
    runtime_live: &mut HashSet<MirLocalId>,
    deps: &[(MirLocalId, HashSet<MirLocalId>)],
) {
    loop {
        let mut changed = false;
        for (dest, rhs) in deps {
            if runtime_live.contains(dest) {
                for &src in rhs {
                    if runtime_live.insert(src) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

fn strip_erased_ghost_stmts(
    f: &mut MirFn,
    erasable: &HashSet<MirLocalId>,
    erased_ghost_lines: &HashSet<u32>,
) {
    for bb in &mut f.blocks {
        bb.stmts.retain(|stmt| match stmt {
            MirStmt::Assign { place, .. } | MirStmt::Drop { place, .. }
                if place.projections.is_empty()
                    && matches!(place.base, PlaceBase::Local(id) if erasable.contains(&id)) =>
            {
                false
            }
            MirStmt::Call { dest: Some(d), .. }
                if d.projections.is_empty()
                    && matches!(d.base, PlaceBase::Local(id) if erasable.contains(&id)) =>
            {
                false
            }
            MirStmt::Check { kind, line, .. }
                if !matches!(
                    kind,
                    CheckKind::Assert | CheckKind::TestAssert | CheckKind::Panic
                ) && erased_ghost_lines.contains(line) =>
            {
                false
            }
            MirStmt::LiveEnd { local } if erasable.contains(local) => false,
            MirStmt::LoanStart { holder, .. } if erasable.contains(holder) => false,
            _ => true,
        });
    }
}

fn collect_place_locals(p: &Place, out: &mut HashSet<MirLocalId>) {
    p.visit_locals(&mut |id| {
        out.insert(id);
    });
}

fn collect_operand_locals(op: &Operand, out: &mut HashSet<MirLocalId>) {
    op.visit_locals(&mut |id| {
        out.insert(id);
    });
}

fn collect_rvalue_locals(rv: &Rvalue, out: &mut HashSet<MirLocalId>) {
    rv.visit_locals(&mut |id| {
        out.insert(id);
    });
}

fn collect_fact_locals(fact: &CheckFact, out: &mut HashSet<MirLocalId>) {
    fact.visit_locals(true, &mut |id| {
        out.insert(id);
    });
}
