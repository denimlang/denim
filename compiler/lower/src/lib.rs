//! ARC/destructor insertion, overwrite drops, and ghost / `test assert` erasure (`TYP-18`, `CNT-05`).

use std::collections::HashSet;

use proto_mir::{
    BlockId, CheckFact, CheckKind, MirFn, MirLocal, MirLocalId, MirModule, MirPrintPart, MirStmt,
    MirType, Operand, ParamMode, Place, PlaceBase, Projection, Rvalue, Span, Terminator,
};

/// Options controlling MIR lowering (`proto-lower`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LowerOptions {
    /// When `true` (`proto test`), keep `test assert(...)` checks; otherwise erase them.
    pub is_test_build: bool,
}

/// Lowers a `MirModule` in place before C code generation:
/// 1. Erases `test assert(...)` checks in non-test builds.
/// 2. Erases `is_ghost` locals whose assertions have all been proved or erased (`CNT-05`).
/// 3. Converts `MirStmt::LiveEnd` into `MirStmt::Drop` for owning types (`TYP-18`).
/// 4. Inserts `MirStmt::Drop` before overwrites of owning places (evaluating self-referential
///    or aliasing right-hand sides into a fresh temporary first to prevent UAF).
/// 5. Drops discarded owning return values from calls with `dest: None`.
/// 6. Strips borrow-checker-only `LoanStart` / `LoanEnd` markers.
pub fn lower_module(mir: &mut MirModule, opts: LowerOptions) {
    let mut functions = std::mem::take(&mut mir.functions);
    let fn_ret_types: Vec<MirType> = functions.iter().map(|f| f.return_type.clone()).collect();

    for f in &mut functions {
        lower_fn(mir, &fn_ret_types, f, opts);
    }

    mir.functions = functions;
}

fn lower_fn(mir: &MirModule, fn_ret_types: &[MirType], f: &mut MirFn, opts: LowerOptions) {
    // 1. Erase entire `test assert` regions (condition evaluation + checks) in non-test builds (`H-02`).
    if !opts.is_test_build {
        for &(entry_bb, after_bb) in &f.test_assert_regions {
            if let Some(bb) = f.blocks.get_mut(entry_bb.0) {
                bb.stmts.clear();
                bb.terminator = Terminator::Goto(after_bb);
            }
        }
        for bb in &mut f.blocks {
            bb.stmts
                .retain(|stmt| !matches!(stmt, MirStmt::Check { kind: CheckKind::TestAssert, .. }));
        }
    }

    // 2. Erase ghost locals only when no remaining unproved runtime assert depends on them.
    erase_proved_ghosts(f);

    // 3. Identify owning locals before replacing `LiveEnd` with `Drop`.
    let mut owning_locals: HashSet<MirLocalId> = HashSet::new();
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::LiveEnd { local } = stmt {
                owning_locals.insert(*local);
            }
        }
    }
    if f.is_own_closure {
        for cap in &f.closure_captures {
            owning_locals.insert(cap.local);
        }
    }

    // Track locals guaranteed to still be zero-initialized at entry of bb0 (when bb0 has no
    // incoming back-edges) so straight-line first initializations avoid a redundant no-op drop.
    let bb0_has_preds = f.blocks.iter().any(|bb| match &bb.terminator {
        Terminator::Goto(t) => *t == BlockId(0),
        Terminator::Branch {
            then_bb, else_bb, ..
        } => *then_bb == BlockId(0) || *else_bb == BlockId(0),
        Terminator::Return(_) | Terminator::Unreachable => false,
    });
    let capture_locals: HashSet<MirLocalId> =
        f.closure_captures.iter().map(|c| c.local).collect();
    let mut definitely_zero_in_bb0: HashSet<MirLocalId> = if bb0_has_preds {
        HashSet::new()
    } else {
        f.locals
            .iter()
            .filter(|loc| !loc.is_param && !capture_locals.contains(&loc.id))
            .map(|loc| loc.id)
            .collect()
    };

    // 4. Lower statements block by block.
    let num_blocks = f.blocks.len();
    for bb_idx in 0..num_blocks {
        let old_stmts = std::mem::take(&mut f.blocks[bb_idx].stmts);
        let mut new_stmts = Vec::with_capacity(old_stmts.len());
        let in_entry_bb = bb_idx == 0 && !bb0_has_preds;

        for stmt in old_stmts {
            match stmt {
                MirStmt::LoanStart { .. } | MirStmt::LoanEnd(_) => {
                    // Borrow-checker-only markers are stripped before codegen.
                }
                MirStmt::LiveEnd { local } => {
                    if in_entry_bb {
                        definitely_zero_in_bb0.remove(&local);
                    }
                    let ty = f.locals[local.0].ty.clone();
                    if mir.needs_drop(&ty) {
                        new_stmts.push(MirStmt::Drop {
                            place: Place::local(local, ty.clone()),
                            ty,
                        });
                    }
                }
                MirStmt::Assign {
                    place,
                    rvalue,
                    span,
                    line,
                } => {
                    let first_init = in_entry_bb
                        && place.projections.is_empty()
                        && matches!(place.base, PlaceBase::Local(id) if definitely_zero_in_bb0.remove(&id));

                    if !first_init && place_needs_overwrite_drop(mir, &owning_locals, &place) {
                        if rvalue_is_trivial_no_read(&rvalue)
                            || can_drop_before_assign_in_place(&place, &rvalue)
                        {
                            new_stmts.push(MirStmt::Drop {
                                place: place.clone(),
                                ty: place.ty.clone(),
                            });
                            new_stmts.push(MirStmt::Assign {
                                place,
                                rvalue,
                                span,
                                line,
                            });
                        } else {
                            // Evaluate potentially self-referential/aliasing RHS into a fresh temp
                            // before dropping the old value at `place` (zero UAF on `xs = xs.clone()`,
                            // `r = r.clone()`, `x = x`, `a[i] = a[j]`).
                            let ty = place.ty.clone();
                            let tmp = alloc_lower_temp(f, ty.clone());
                            let tmp_place = Place::local(tmp, ty.clone());
                            new_stmts.push(MirStmt::Assign {
                                place: tmp_place.clone(),
                                rvalue,
                                span,
                                line,
                            });
                            new_stmts.push(MirStmt::Drop {
                                place: place.clone(),
                                ty,
                            });
                            new_stmts.push(MirStmt::Assign {
                                place,
                                rvalue: Box::new(Rvalue::Use(Operand::Move(tmp_place))),
                                span,
                                line,
                            });
                        }
                    } else {
                        new_stmts.push(MirStmt::Assign {
                            place,
                            rvalue,
                            span,
                            line,
                        });
                    }
                }
                MirStmt::Call {
                    dest,
                    callee,
                    args,
                    arg_spans,
                    span,
                    line,
                } => {
                    if let Some(place) = dest {
                        let first_init = in_entry_bb
                            && place.projections.is_empty()
                            && matches!(place.base, PlaceBase::Local(id) if definitely_zero_in_bb0.remove(&id));

                        if !first_init && place_needs_overwrite_drop(mir, &owning_locals, &place) {
                            let ty = place.ty.clone();
                            let tmp = alloc_lower_temp(f, ty.clone());
                            let tmp_place = Place::local(tmp, ty.clone());
                            new_stmts.push(MirStmt::Call {
                                dest: Some(tmp_place.clone()),
                                callee,
                                args,
                                arg_spans,
                                span,
                                line,
                            });
                            new_stmts.push(MirStmt::Drop {
                                place: place.clone(),
                                ty,
                            });
                            new_stmts.push(MirStmt::Assign {
                                place,
                                rvalue: Box::new(Rvalue::Use(Operand::Move(tmp_place))),
                                span,
                                line: 0,
                            });
                        } else {
                            new_stmts.push(MirStmt::Call {
                                dest: Some(place),
                                callee,
                                args,
                                arg_spans,
                                span,
                                line,
                            });
                        }
                    } else {
                        let ret_ty = fn_ret_types
                            .get(callee.0)
                            .cloned()
                            .unwrap_or(MirType::Void);
                        if mir.needs_drop(&ret_ty) {
                            let tmp = alloc_lower_temp(f, ret_ty.clone());
                            let tmp_place = Place::local(tmp, ret_ty.clone());
                            new_stmts.push(MirStmt::Call {
                                dest: Some(tmp_place.clone()),
                                callee,
                                args,
                                arg_spans,
                                span,
                                line,
                            });
                            new_stmts.push(MirStmt::Drop {
                                place: tmp_place,
                                ty: ret_ty,
                            });
                        } else {
                            new_stmts.push(MirStmt::Call {
                                dest: None,
                                callee,
                                args,
                                arg_spans,
                                span,
                                line,
                            });
                        }
                    }
                }
                MirStmt::CallIndirect {
                    dest,
                    callee,
                    args,
                    arg_spans,
                    arg_modes,
                    ret_ty,
                    span,
                    line,
                } => {
                    if let Some(place) = dest {
                        let first_init = in_entry_bb
                            && place.projections.is_empty()
                            && matches!(place.base, PlaceBase::Local(id) if definitely_zero_in_bb0.remove(&id));

                        if !first_init && place_needs_overwrite_drop(mir, &owning_locals, &place) {
                            let ty = place.ty.clone();
                            let tmp = alloc_lower_temp(f, ty.clone());
                            let tmp_place = Place::local(tmp, ty.clone());
                            new_stmts.push(MirStmt::CallIndirect {
                                dest: Some(tmp_place.clone()),
                                callee,
                                args,
                                arg_spans,
                                arg_modes,
                                ret_ty,
                                span,
                                line,
                            });
                            new_stmts.push(MirStmt::Drop {
                                place: place.clone(),
                                ty,
                            });
                            new_stmts.push(MirStmt::Assign {
                                place,
                                rvalue: Box::new(Rvalue::Use(Operand::Move(tmp_place))),
                                span,
                                line: 0,
                            });
                        } else {
                            new_stmts.push(MirStmt::CallIndirect {
                                dest: Some(place),
                                callee,
                                args,
                                arg_spans,
                                arg_modes,
                                ret_ty,
                                span,
                                line,
                            });
                        }
                    } else if mir.needs_drop(&ret_ty) {
                        let tmp = alloc_lower_temp(f, ret_ty.clone());
                        let tmp_place = Place::local(tmp, ret_ty.clone());
                        new_stmts.push(MirStmt::CallIndirect {
                            dest: Some(tmp_place.clone()),
                            callee,
                            args,
                            arg_spans,
                            arg_modes,
                            ret_ty: ret_ty.clone(),
                            span,
                            line,
                        });
                        new_stmts.push(MirStmt::Drop {
                            place: tmp_place,
                            ty: ret_ty,
                        });
                    } else {
                        new_stmts.push(MirStmt::CallIndirect {
                            dest: None,
                            callee,
                            args,
                            arg_spans,
                            arg_modes,
                            ret_ty,
                            span,
                            line,
                        });
                    }
                }
                other => {
                    if in_entry_bb {
                        // Any mutation or address-taken use of a local in bb0 clears its
                        // guaranteed-zero status.
                        clear_zero_on_other_stmt(&other, &mut definitely_zero_in_bb0);
                    }
                    new_stmts.push(other);
                }
            }
        }

        f.blocks[bb_idx].stmts = new_stmts;
    }
}

fn clear_zero_on_other_stmt(stmt: &MirStmt, zero_set: &mut HashSet<MirLocalId>) {
    match stmt {
        MirStmt::ListPush { place, .. }
        | MirStmt::ListClear { place, .. }
        | MirStmt::ListTruncate { place, .. }
        | MirStmt::ListReserve { place, .. }
        | MirStmt::AtomicStore { place, .. }
        | MirStmt::LockSet { place, .. }
        | MirStmt::RefCow { place, .. }
        | MirStmt::Drop { place, .. } => {
            if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base {
                zero_set.remove(&id);
            }
        }
        _ => {}
    }
}

fn alloc_lower_temp(f: &mut MirFn, ty: MirType) -> MirLocalId {
    let id = MirLocalId(f.locals.len());
    f.locals.push(MirLocal {
        id,
        name: format!("_lt{}", id.0),
        ty,
        is_param: false,
        is_temp: true,
        is_mut: false,
        mode: ParamMode::Read,
        is_ghost: false,
        is_with_loan: false,
        is_borrowed: false,
        scope_depth: 0,
        source_expr: None,
        decl_span: Span::new(0, 0),
        decl_line: 0,
    });
    id
}

fn place_needs_overwrite_drop(
    mir: &MirModule,
    owning_locals: &HashSet<MirLocalId>,
    place: &Place,
) -> bool {
    if !mir.needs_drop(&place.ty) {
        return false;
    }
    match place.base {
        PlaceBase::Local(id) => {
            // Projected writes (`s.field = ...`, `arr[i] = ...`, `r.field = ...`) always overwrite
            // an owning slot. Whole-local writes only overwrite an owning slot if the local itself
            // owns its value (not a read-only `for x in xs` / `with` / non-moving `switch` alias).
            !place.projections.is_empty() || owning_locals.contains(&id)
        }
        PlaceBase::Deref(_) => true,
        PlaceBase::Global(_) => false,
    }
}

fn rvalue_is_trivial_no_read(rv: &Rvalue) -> bool {
    match rv {
        Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None) => true,
        Rvalue::Use(op) => matches!(
            op,
            Operand::ConstInt(_, _)
                | Operand::ConstBool(_)
                | Operand::ConstString(_)
                | Operand::ConstRef(_)
                | Operand::FnRef(_)
        ),
        _ => false,
    }
}

fn can_drop_before_assign_in_place(place: &Place, rv: &Rvalue) -> bool {
    if !place.projections.is_empty() {
        return false;
    }
    let PlaceBase::Local(id) = place.base else {
        return false;
    };
    !rvalue_mentions_local_or_indirection(rv, id)
}

fn place_mentions_local_or_indirection(p: &Place, target: MirLocalId) -> bool {
    match p.base {
        PlaceBase::Local(id) if id == target => return true,
        PlaceBase::Deref(_) | PlaceBase::Global(_) => return true,
        PlaceBase::Local(_) => {}
    }
    for proj in &p.projections {
        match proj {
            Projection::Index { index, .. } => {
                if operand_mentions_local_or_indirection(index, target) {
                    return true;
                }
            }
            Projection::RefDeref { .. } => return true,
            Projection::Field { .. } => {}
        }
    }
    false
}

fn operand_mentions_local_or_indirection(op: &Operand, target: MirLocalId) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => {
            place_mentions_local_or_indirection(p, target)
        }
        Operand::ConstInt(_, _)
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => false,
    }
}

fn rvalue_mentions_local_or_indirection(rv: &Rvalue, target: MirLocalId) -> bool {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => operand_mentions_local_or_indirection(op, target),
        Rvalue::ResultOk(Some(op)) => operand_mentions_local_or_indirection(op, target),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            operand_mentions_local_or_indirection(lhs, target)
                || operand_mentions_local_or_indirection(rhs, target)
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
        | Rvalue::LockGet { place, .. } => place_mentions_local_or_indirection(place, target),
        Rvalue::ListTryPush { place, value, .. } | Rvalue::LockReplace { place, value, .. } => {
            place_mentions_local_or_indirection(place, target)
                || operand_mentions_local_or_indirection(value, target)
        }
        Rvalue::ListTryReserve { place, cap, .. } => {
            place_mentions_local_or_indirection(place, target)
                || operand_mentions_local_or_indirection(cap, target)
        }
        Rvalue::AtomicAdd { place, delta, .. } => {
            place_mentions_local_or_indirection(place, target)
                || operand_mentions_local_or_indirection(delta, target)
        }
        Rvalue::Slice {
            place, start, end, ..
        } => {
            place_mentions_local_or_indirection(place, target)
                || operand_mentions_local_or_indirection(start, target)
                || operand_mentions_local_or_indirection(end, target)
        }
        Rvalue::StructLit { fields, .. } => fields
            .iter()
            .any(|(_, op)| operand_mentions_local_or_indirection(op, target)),
        Rvalue::EnumLit { args, .. } | Rvalue::ArrayLit { elems: args, .. } => args
            .iter()
            .any(|op| operand_mentions_local_or_indirection(op, target)),
        Rvalue::MakeClosure { captures, .. } => captures
            .iter()
            .any(|c| operand_mentions_local_or_indirection(&c.operand, target)),
        Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None) => false,
    }
}

fn erase_proved_ghosts(f: &mut MirFn) {
    let ghost_candidates: HashSet<MirLocalId> = f
        .locals
        .iter()
        .filter(|loc| loc.is_ghost)
        .map(|loc| loc.id)
        .collect();
    if ghost_candidates.is_empty() {
        return;
    }

    // Backward slice of everything needed at runtime (real effects + unproved checks/asserts).
    // Compute reachable blocks from entry (so bypassed `test assert` regions do not keep
    // ghost locals alive in non-test builds).
    let mut reachable = vec![false; f.blocks.len()];
    if !f.blocks.is_empty() {
        let mut stack = vec![BlockId(0)];
        while let Some(bb_id) = stack.pop() {
            if reachable[bb_id.0] {
                continue;
            }
            reachable[bb_id.0] = true;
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
    }

    let mut runtime_live: HashSet<MirLocalId> = HashSet::new();
    let mut deps: Vec<(MirLocalId, HashSet<MirLocalId>)> = Vec::new();

    for (bb_idx, bb) in f.blocks.iter().enumerate() {
        if !reachable[bb_idx] {
            continue;
        }
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Check { fact, proved, .. } => {
                    if !*proved {
                        collect_fact_locals(fact, &mut runtime_live);
                    }
                }
                MirStmt::Assign { place, rvalue, .. } => {
                    let mut rhs = HashSet::new();
                    collect_rvalue_locals(rvalue, &mut rhs);
                    if place.projections.is_empty()
                        && let PlaceBase::Local(id) = place.base
                    {
                        if ghost_candidates.contains(&id) {
                            deps.push((id, rhs));
                        } else {
                            // Keep non-ghost assignments live (a non-ghost temp may feed an
                            // unproved assert or a ghost local, so record dependency when temp).
                            if f.locals[id.0].is_temp {
                                deps.push((id, rhs));
                            } else {
                                runtime_live.insert(id);
                                runtime_live.extend(rhs);
                            }
                        }
                    } else {
                        collect_place_locals(place, &mut runtime_live);
                        runtime_live.extend(rhs);
                    }
                }
                MirStmt::Call { dest, args, .. } => {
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
                            collect_place_locals(d, &mut runtime_live);
                        }
                        runtime_live.extend(arg_locals);
                    }
                }
                MirStmt::CallIndirect {
                    dest, callee, args, ..
                } => {
                    if let Some(d) = dest {
                        collect_place_locals(d, &mut runtime_live);
                    }
                    collect_operand_locals(callee, &mut runtime_live);
                    for a in args {
                        collect_operand_locals(a, &mut runtime_live);
                    }
                }
                MirStmt::ListPush { place, value, .. }
                | MirStmt::AtomicStore { place, value, .. }
                | MirStmt::LockSet { place, value, .. } => {
                    collect_place_locals(place, &mut runtime_live);
                    collect_operand_locals(value, &mut runtime_live);
                }
                MirStmt::ListTruncate { place, new_len, .. } => {
                    collect_place_locals(place, &mut runtime_live);
                    collect_operand_locals(new_len, &mut runtime_live);
                }
                MirStmt::ListReserve { place, cap, .. } => {
                    collect_place_locals(place, &mut runtime_live);
                    collect_operand_locals(cap, &mut runtime_live);
                }
                MirStmt::ListClear { place, .. } | MirStmt::RefCow { place, .. } => {
                    collect_place_locals(place, &mut runtime_live);
                }
                MirStmt::Print { parts } => {
                    for p in parts {
                        if let MirPrintPart::Value { operand, .. } = p {
                            collect_operand_locals(operand, &mut runtime_live);
                        }
                    }
                }
                MirStmt::LoanStart { .. }
                | MirStmt::LoanEnd(_)
                | MirStmt::LiveEnd { .. }
                | MirStmt::Drop { .. } => {}
            }
        }
        match &bb.terminator {
            Terminator::Branch { cond, .. } => collect_operand_locals(cond, &mut runtime_live),
            Terminator::Return(Some(op)) => collect_operand_locals(op, &mut runtime_live),
            Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
        }
    }

    loop {
        let mut changed = false;
        for (dest, rhs) in &deps {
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

    let erasable: HashSet<MirLocalId> = ghost_candidates
        .into_iter()
        .filter(|id| !runtime_live.contains(id))
        .collect();
    if erasable.is_empty() {
        return;
    }

    // Collect declaration lines belonging exclusively to erased ghost locals so checks inside
    // an erased ghost's initializer (e.g. `g := a[idx]; test assert(g >= 0)`) are also erased.
    let erased_ghost_lines: HashSet<u32> = erasable
        .iter()
        .map(|id| f.locals[id.0].decl_line)
        .filter(|&l| l > 0)
        .collect();

    for bb in &mut f.blocks {
        bb.stmts.retain(|stmt| match stmt {
            MirStmt::Assign { place, .. }
            | MirStmt::Drop { place, .. }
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
                if !matches!(kind, CheckKind::Assert | CheckKind::TestAssert | CheckKind::Panic)
                    && erased_ghost_lines.contains(line) =>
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
    if let PlaceBase::Local(id) | PlaceBase::Deref(id) = p.base {
        out.insert(id);
    }
    for proj in &p.projections {
        if let Projection::Index { index, .. } = proj {
            collect_operand_locals(index, out);
        }
    }
}

fn collect_operand_locals(op: &Operand, out: &mut HashSet<MirLocalId>) {
    if let Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) = op {
        collect_place_locals(p, out);
    }
}

fn collect_rvalue_locals(rv: &Rvalue, out: &mut HashSet<MirLocalId>) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => collect_operand_locals(op, out),
        Rvalue::ResultOk(Some(op)) => collect_operand_locals(op, out),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            collect_operand_locals(lhs, out);
            collect_operand_locals(rhs, out);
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
        | Rvalue::LockGet { place, .. } => collect_place_locals(place, out),
        Rvalue::ListTryPush { place, value, .. } | Rvalue::LockReplace { place, value, .. } => {
            collect_place_locals(place, out);
            collect_operand_locals(value, out);
        }
        Rvalue::ListTryReserve { place, cap, .. } => {
            collect_place_locals(place, out);
            collect_operand_locals(cap, out);
        }
        Rvalue::AtomicAdd { place, delta, .. } => {
            collect_place_locals(place, out);
            collect_operand_locals(delta, out);
        }
        Rvalue::Slice {
            place, start, end, ..
        } => {
            collect_place_locals(place, out);
            collect_operand_locals(start, out);
            collect_operand_locals(end, out);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_locals(op, out);
            }
        }
        Rvalue::EnumLit { args, .. } | Rvalue::ArrayLit { elems: args, .. } => {
            for op in args {
                collect_operand_locals(op, out);
            }
        }
        Rvalue::MakeClosure { captures, .. } => {
            for c in captures {
                collect_operand_locals(&c.operand, out);
            }
        }
        Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None) => {}
    }
}

fn collect_fact_locals(fact: &CheckFact, out: &mut HashSet<MirLocalId>) {
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. }
        | CheckFact::NotEqual { lhs, rhs } => {
            collect_operand_locals(lhs, out);
            collect_operand_locals(rhs, out);
        }
        CheckFact::NegNoOverflow { operand, .. }
        | CheckFact::NonZero { divisor: operand, .. }
        | CheckFact::ShiftInRange { shift: operand, .. }
        | CheckFact::InIntRange { value: operand, .. }
        | CheckFact::Assert { cond: operand, .. } => collect_operand_locals(operand, out),
        CheckFact::InBounds { index, len } => {
            collect_operand_locals(index, out);
            collect_operand_locals(len, out);
        }
        CheckFact::SliceInBounds {
            start, end, len, ..
        } => {
            collect_operand_locals(start, out);
            collect_operand_locals(end, out);
            collect_operand_locals(len, out);
        }
        CheckFact::Panic { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    collect_operand_locals(operand, out);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use proto_check::check_module;
    use proto_mir::{CheckKind, MirModule, MirStmt, PlaceBase, lower};
    use proto_prove::prove_module;
    use proto_sema::{check, render_errors};

    use crate::{LowerOptions, lower_module};

    fn compile_and_lower(src: &str, run_prove: bool, opts: LowerOptions) -> MirModule {
        let checked = check(src);
        assert!(
            checked.errors.is_empty(),
            "unexpected sema errors:\n{}",
            render_errors("test.pk", src, &checked.errors)
        );
        let mut mir = lower("test.pk", src, &checked.module);
        let check_errs = check_module(src, &mut mir);
        assert!(check_errs.is_empty(), "unexpected check errors: {check_errs:?}");
        if run_prove {
            let _ = prove_module(&mut mir);
        }
        lower_module(&mut mir, opts);
        mir
    }

    #[test]
    fn lifo_drop_insertion_and_loan_stripping() {
        let src = "\
fn main() {
    a := [..]int{}
    b := [..]int{}
    with s := a {
        _ := s.len
    }
    _ := b.len
}
";
        let mir = compile_and_lower(src, false, LowerOptions { is_test_build: false });
        let f = &mir.functions[0];
        let mut dropped_names = Vec::new();
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                assert!(
                    !matches!(
                        stmt,
                        MirStmt::LiveEnd { .. }
                            | MirStmt::LoanStart { .. }
                            | MirStmt::LoanEnd(_)
                    ),
                    "unexpected marker after lowering: {stmt:?}"
                );
                if let MirStmt::Drop { place, .. } = stmt
                    && let PlaceBase::Local(id) = place.base
                {
                    dropped_names.push(f.locals[id.0].name.clone());
                }
            }
        }
        // `b` was declared after `a`, so `b` drops before `a` (LIFO), and borrowing `with s` is NOT dropped.
        assert_eq!(dropped_names, vec!["b", "a"]);
    }

    #[test]
    fn overwrite_drop_uses_temp_for_self_referential_clone() {
        let src = "\
fn main() {
    mut xs := [..]int{}
    xs.push(1)
    xs = xs.clone()
}
";
        let mir = compile_and_lower(src, false, LowerOptions { is_test_build: false });
        let f = &mir.functions[0];
        let mut found_clone_then_drop = false;
        for bb in &f.blocks {
            for win in bb.stmts.windows(3) {
                if let [
                    MirStmt::Assign { place: p1, rvalue, .. },
                    MirStmt::Drop { place: p2, .. },
                    MirStmt::Assign { place: p3, .. },
                ] = win
                    && matches!(**rvalue, proto_mir::Rvalue::ListClone { .. })
                    && p1.base != p2.base
                    && p2.base == p3.base
                {
                    found_clone_then_drop = true;
                }
            }
        }
        assert!(
            found_clone_then_drop,
            "expected `tmp = xs.clone(); Drop(xs); xs = Move(tmp)` sequence"
        );
    }

    #[test]
    fn test_assert_erased_in_non_test_build_and_kept_in_test_build() {
        let src = "\
fn check_val(x: int) -> int {
    test assert(x > 0)
    return x
}

fn main() {
    _ := check_val(1)
}
";
        let non_test = compile_and_lower(src, false, LowerOptions { is_test_build: false });
        let has_test_assert_non_test = non_test.functions[0].blocks.iter().any(|bb| {
            bb.stmts
                .iter()
                .any(|s| matches!(s, MirStmt::Check { kind: CheckKind::TestAssert, .. }))
        });
        assert!(!has_test_assert_non_test, "test assert should be erased in non-test build");

        let test_build = compile_and_lower(src, false, LowerOptions { is_test_build: true });
        let has_test_assert_in_test = test_build.functions[0].blocks.iter().any(|bb| {
            bb.stmts
                .iter()
                .any(|s| matches!(s, MirStmt::Check { kind: CheckKind::TestAssert, .. }))
        });
        assert!(has_test_assert_in_test, "test assert should remain in test build");
    }

    #[test]
    fn ghost_local_erased_when_assert_proved_or_test_erased_and_kept_when_unproved() {
        let src_proved = "\
fn inc(x: int) -> int {
    old := x
    if x < 100 {
        y := x + 1
        assert(y > old)
        return y
    }
    return x
}

fn main() {
    _ := inc(5)
}
";
        // Without proving: `assert` is unproved, so ghost `old` MUST be kept.
        let unproved = compile_and_lower(src_proved, false, LowerOptions { is_test_build: false });
        let old_id = unproved.functions[0]
            .locals
            .iter()
            .find(|l| l.name == "old")
            .expect("old local")
            .id;
        assert!(unproved.functions[0].locals[old_id.0].is_ghost);
        let assigns_old_unproved = unproved.functions[0].blocks.iter().any(|bb| {
            bb.stmts.iter().any(|s| {
                matches!(
                    s,
                    MirStmt::Assign { place, .. } if place.base == PlaceBase::Local(old_id)
                )
            })
        });
        assert!(assigns_old_unproved, "ghost local must stay when assert is unproved");

        // With proving: `assert(y == old + 1)` is proved, so ghost `old` MUST be erased!
        let proved = compile_and_lower(src_proved, true, LowerOptions { is_test_build: false });
        let old_id_p = proved.functions[0]
            .locals
            .iter()
            .find(|l| l.name == "old")
            .expect("old local")
            .id;
        let assigns_old_proved = proved.functions[0].blocks.iter().any(|bb| {
            bb.stmts.iter().any(|s| {
                matches!(
                    s,
                    MirStmt::Assign { place, .. } if place.base == PlaceBase::Local(old_id_p)
                )
            })
        });
        assert!(!assigns_old_proved, "ghost local should be erased once assert is proved");

        // Ghost used only by `test assert`: erased in non-test build, kept in test build.
        let src_test_ghost = "\
fn f(x: int) -> int {
    snap := x
    test assert(snap >= 0)
    return x
}

fn main() {
    _ := f(1)
}
";
        let non_test = compile_and_lower(src_test_ghost, false, LowerOptions { is_test_build: false });
        let snap_id = non_test.functions[0]
            .locals
            .iter()
            .find(|l| l.name == "snap")
            .expect("snap local")
            .id;
        let assigns_snap_non_test = non_test.functions[0].blocks.iter().any(|bb| {
            bb.stmts.iter().any(|s| {
                matches!(
                    s,
                    MirStmt::Assign { place, .. } if place.base == PlaceBase::Local(snap_id)
                )
            })
        });
        assert!(!assigns_snap_non_test, "ghost feeding only erased test assert should be erased");

        let test_b = compile_and_lower(src_test_ghost, false, LowerOptions { is_test_build: true });
        let snap_id_t = test_b.functions[0]
            .locals
            .iter()
            .find(|l| l.name == "snap")
            .expect("snap local")
            .id;
        let assigns_snap_test = test_b.functions[0].blocks.iter().any(|bb| {
            bb.stmts.iter().any(|s| {
                matches!(
                    s,
                    MirStmt::Assign { place, .. } if place.base == PlaceBase::Local(snap_id_t)
                )
            })
        });
        assert!(assigns_snap_test, "ghost feeding unproved test assert in test build must stay");
    }
}
