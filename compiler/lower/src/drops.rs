//! ARC/destructor insertion, overwrite drops, and borrow-marker stripping.

use std::collections::HashSet;

use denim_mir::{
    BlockId, FnId, MirFn, MirLocal, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode,
    Place, PlaceBase, Projection, Rvalue, Span, Terminator,
};

pub(crate) fn insert_drops(mir: &MirModule, fn_ret_types: &[MirType], f: &mut MirFn) {
    let owning_locals = collect_owning_locals(f);
    let non_owning_fn_locals = collect_non_owning_fn_locals(f);
    let bb0_has_preds = bb0_has_predecessors(f);
    let definitely_zero_in_bb0 = initial_zero_locals(f, bb0_has_preds);

    let mut lowerer = DropLowerer {
        mir,
        fn_ret_types,
        f,
        owning_locals,
        non_owning_fn_locals,
        bb0_has_preds,
        definitely_zero_in_bb0,
    };
    lowerer.lower_all_blocks();
}

pub(crate) fn strip_loans(f: &mut MirFn) {
    for bb in &mut f.blocks {
        bb.stmts
            .retain(|s| !matches!(s, MirStmt::LoanStart { .. } | MirStmt::LoanEnd(_)));
    }
}

struct DropLowerer<'a> {
    mir: &'a MirModule,
    fn_ret_types: &'a [MirType],
    f: &'a mut MirFn,
    owning_locals: HashSet<MirLocalId>,
    non_owning_fn_locals: HashSet<MirLocalId>,
    bb0_has_preds: bool,
    definitely_zero_in_bb0: HashSet<MirLocalId>,
}

impl DropLowerer<'_> {
    fn lower_all_blocks(&mut self) {
        let num_blocks = self.f.blocks.len();
        for bb_idx in 0..num_blocks {
            let old_stmts = std::mem::take(&mut self.f.blocks[bb_idx].stmts);
            let in_entry_bb = bb_idx == 0 && !self.bb0_has_preds;
            let new_stmts = self.lower_block_stmts(old_stmts, in_entry_bb);
            self.f.blocks[bb_idx].stmts = new_stmts;
        }
    }

    fn take_first_init(&mut self, in_entry_bb: bool, place: &Place) -> bool {
        in_entry_bb
            && place.projections.is_empty()
            && matches!(place.base, PlaceBase::Local(id) if self.definitely_zero_in_bb0.remove(&id))
    }

    fn lower_block_stmts(&mut self, old_stmts: Vec<MirStmt>, in_entry_bb: bool) -> Vec<MirStmt> {
        let mut new_stmts = Vec::with_capacity(old_stmts.len());

        for stmt in old_stmts {
            match stmt {
                MirStmt::LoanStart { .. } | MirStmt::LoanEnd(_) => {
                    new_stmts.push(stmt);
                }
                MirStmt::LiveEnd { local } => {
                    if in_entry_bb {
                        self.definitely_zero_in_bb0.remove(&local);
                    }
                    let ty = self.f.locals[local.0].ty.clone();
                    if self.mir.needs_drop(&ty) && !self.non_owning_fn_locals.contains(&local) {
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
                    let first_init = self.take_first_init(in_entry_bb, &place);
                    self.lower_assign(first_init, place, rvalue, span, line, &mut new_stmts);
                }
                MirStmt::Call {
                    dest,
                    callee,
                    args,
                    arg_spans,
                    span,
                    line,
                } => {
                    self.lower_call(
                        in_entry_bb,
                        CallParts {
                            dest,
                            callee,
                            args,
                            arg_spans,
                            span,
                            line,
                        },
                        &mut new_stmts,
                    );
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
                    self.lower_call_indirect(
                        in_entry_bb,
                        CallIndirectParts {
                            dest,
                            callee,
                            args,
                            arg_spans,
                            arg_modes,
                            ret_ty,
                            span,
                            line,
                        },
                        &mut new_stmts,
                    );
                }
                other => {
                    if in_entry_bb {
                        // Any mutation or address-taken use of a local in bb0 clears its
                        // guaranteed-zero status.
                        clear_zero_on_other_stmt(&other, &mut self.definitely_zero_in_bb0);
                    }
                    new_stmts.push(other);
                }
            }
        }

        new_stmts
    }

    fn lower_assign(
        &mut self,
        first_init: bool,
        place: Place,
        rvalue: Box<Rvalue>,
        span: Span,
        line: u32,
        new_stmts: &mut Vec<MirStmt>,
    ) {
        if first_init
            || !place_needs_overwrite_drop(
                self.mir,
                &self.owning_locals,
                &self.non_owning_fn_locals,
                &place,
            )
        {
            new_stmts.push(MirStmt::Assign {
                place,
                rvalue,
                span,
                line,
            });
            return;
        }

        if rvalue_is_trivial_no_read(&rvalue)
            || can_drop_before_assign_in_place(self.mir, self.f, &place, &rvalue)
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
            let tmp = alloc_lower_temp(self.f, ty.clone(), place_root_local(&place));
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
    }

    fn lower_call(&mut self, in_entry_bb: bool, call: CallParts, new_stmts: &mut Vec<MirStmt>) {
        let CallParts {
            dest,
            callee,
            args,
            arg_spans,
            span,
            line,
        } = call;

        if let Some(place) = dest {
            let first_init = self.take_first_init(in_entry_bb, &place);
            if !first_init
                && place_needs_overwrite_drop(
                    self.mir,
                    &self.owning_locals,
                    &self.non_owning_fn_locals,
                    &place,
                )
            {
                let ty = place.ty.clone();
                let tmp = alloc_lower_temp(self.f, ty.clone(), place_root_local(&place));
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
            return;
        }

        let ret_ty = self
            .fn_ret_types
            .get(callee.0)
            .cloned()
            .unwrap_or(MirType::Void);
        if self.mir.needs_drop(&ret_ty) {
            let tmp = alloc_lower_temp(self.f, ret_ty.clone(), None);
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

    fn lower_call_indirect(
        &mut self,
        in_entry_bb: bool,
        call: CallIndirectParts,
        new_stmts: &mut Vec<MirStmt>,
    ) {
        let CallIndirectParts {
            dest,
            callee,
            args,
            arg_spans,
            arg_modes,
            ret_ty,
            span,
            line,
        } = call;

        if let Some(place) = dest {
            let first_init = self.take_first_init(in_entry_bb, &place);
            if !first_init
                && place_needs_overwrite_drop(
                    self.mir,
                    &self.owning_locals,
                    &self.non_owning_fn_locals,
                    &place,
                )
            {
                let ty = place.ty.clone();
                let tmp = alloc_lower_temp(self.f, ty.clone(), place_root_local(&place));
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
        } else if self.mir.needs_drop(&ret_ty) {
            let tmp = alloc_lower_temp(self.f, ret_ty.clone(), None);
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
}

struct CallParts {
    dest: Option<Place>,
    callee: FnId,
    args: Vec<Operand>,
    arg_spans: Vec<Span>,
    span: Span,
    line: u32,
}

struct CallIndirectParts {
    dest: Option<Place>,
    callee: Operand,
    args: Vec<Operand>,
    arg_spans: Vec<Span>,
    arg_modes: Vec<ParamMode>,
    ret_ty: MirType,
    span: Span,
    line: u32,
}

fn collect_owning_locals(f: &MirFn) -> HashSet<MirLocalId> {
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
    owning_locals
}

fn bb0_has_predecessors(f: &MirFn) -> bool {
    // Track whether bb0 has incoming back-edges; when it does not, locals start zero-initialized.
    f.blocks.iter().any(|bb| match &bb.terminator {
        Terminator::Goto(t) => *t == BlockId(0),
        Terminator::Branch {
            then_bb, else_bb, ..
        } => *then_bb == BlockId(0) || *else_bb == BlockId(0),
        Terminator::Return(_) | Terminator::Unreachable => false,
    })
}

fn initial_zero_locals(f: &MirFn, bb0_has_preds: bool) -> HashSet<MirLocalId> {
    if bb0_has_preds {
        return HashSet::new();
    }
    let capture_locals: HashSet<MirLocalId> = f.closure_captures.iter().map(|c| c.local).collect();
    f.locals
        .iter()
        .filter(|loc| !loc.is_param && !capture_locals.contains(&loc.id))
        .map(|loc| loc.id)
        .collect()
}

fn clear_zero_on_other_stmt(stmt: &MirStmt, zero_set: &mut HashSet<MirLocalId>) {
    match stmt {
        MirStmt::ListPush { place, .. }
        | MirStmt::ListInsert { place, .. }
        | MirStmt::ListClear { place, .. }
        | MirStmt::ListTruncate { place, .. }
        | MirStmt::ListReserve { place, .. }
        | MirStmt::AtomicStore { place, .. }
        | MirStmt::LockSet { place, .. }
        | MirStmt::Swap { a: place, .. }
        | MirStmt::Drop { place, .. } => {
            if let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base {
                zero_set.remove(&id);
            }
        }
        MirStmt::RawWrite { .. } => {
            zero_set.clear();
        }
        _ => {}
    }
}

fn place_root_local(place: &Place) -> Option<MirLocalId> {
    match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(id),
        PlaceBase::Global(_) => None,
    }
}

fn alloc_lower_temp(f: &mut MirFn, ty: MirType, root_local: Option<MirLocalId>) -> MirLocalId {
    let (decl_line, is_ghost) = root_local
        .and_then(|rid| f.locals.get(rid.0))
        .map_or((0, false), |loc| (loc.decl_line, loc.is_ghost));
    let id = MirLocalId(f.locals.len());
    f.locals.push(MirLocal {
        id,
        name: format!("_lt{}", id.0),
        ty,
        is_param: false,
        is_temp: true,
        is_mut: false,
        mode: ParamMode::Read,
        is_ghost,
        is_with_loan: false,
        is_borrowed: false,
        decl_depth: 0,
        source_expr: None,
        elem_rule: None,
        decl_span: Span::new(0, 0),
        decl_line,
    });
    id
}

/// Collects `fn` locals that only ever hold non-owning closures (borrowing closures or `FnRef`s).
/// Such locals always have `.drop == NULL` and need no drop call or drop helper.
fn collect_non_owning_fn_locals(f: &MirFn) -> HashSet<MirLocalId> {
    let capture_locals: HashSet<MirLocalId> = f.closure_captures.iter().map(|c| c.local).collect();
    let mut non_owning: HashSet<MirLocalId> = f
        .locals
        .iter()
        .filter(|loc| {
            !loc.is_param
                && !capture_locals.contains(&loc.id)
                && matches!(loc.ty, MirType::Fn { .. })
        })
        .map(|loc| loc.id)
        .collect();
    if non_owning.is_empty() {
        return non_owning;
    }

    // Any local whose address is taken or written by a call could receive an `own` closure.
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Call { dest: Some(d), .. }
                | MirStmt::CallIndirect { dest: Some(d), .. } => {
                    if let PlaceBase::Local(id) = d.base {
                        non_owning.remove(&id);
                    }
                }
                _ => {}
            }
            remove_addr_taken_locals(stmt, &mut non_owning);
        }
    }

    // Fixpoint: remove any local assigned from something not proven non-owning.
    loop {
        let before = non_owning.len();
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Assign { place, rvalue, .. } = stmt
                    && place.projections.is_empty()
                    && let PlaceBase::Local(id) = place.base
                    && non_owning.contains(&id)
                    && !rvalue_is_non_owning_fn(rvalue, &non_owning)
                {
                    non_owning.remove(&id);
                }
            }
        }
        if non_owning.len() == before {
            break;
        }
    }
    non_owning
}

fn rvalue_is_non_owning_fn(rv: &Rvalue, non_owning: &HashSet<MirLocalId>) -> bool {
    match rv {
        Rvalue::MakeClosure { is_own: false, .. } => true,
        Rvalue::Use(Operand::FnRef(_)) => true,
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => {
            p.projections.is_empty()
                && matches!(p.base, PlaceBase::Local(src) if non_owning.contains(&src))
        }
        _ => false,
    }
}

fn remove_addr_taken_locals(stmt: &MirStmt, set: &mut HashSet<MirLocalId>) {
    let check_op = |op: &Operand, set: &mut HashSet<MirLocalId>| {
        if let Operand::AddrOf(p) = op
            && let PlaceBase::Local(id) = p.base
        {
            set.remove(&id);
        }
    };
    match stmt {
        MirStmt::Assign { rvalue, .. } => {
            if let Rvalue::MakeClosure { captures, .. } = rvalue.as_ref() {
                for c in captures {
                    check_op(&c.operand, set);
                }
            } else if let Rvalue::Use(op) = rvalue.as_ref() {
                check_op(op, set);
            }
        }
        MirStmt::Call { args, .. } | MirStmt::CallIndirect { args, .. } => {
            for a in args {
                check_op(a, set);
            }
        }
        _ => {}
    }
}

fn place_needs_overwrite_drop(
    mir: &MirModule,
    owning_locals: &HashSet<MirLocalId>,
    non_owning_fn_locals: &HashSet<MirLocalId>,
    place: &Place,
) -> bool {
    if !mir.needs_drop(&place.ty) {
        return false;
    }
    match place.base {
        PlaceBase::Local(id) => {
            if place.projections.is_empty() && non_owning_fn_locals.contains(&id) {
                return false;
            }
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
        Rvalue::ConstFloat { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None) => true,
        Rvalue::Use(op) => matches!(
            op,
            Operand::ConstInt(_, _)
                | Operand::ConstIntLimit { .. }
                | Operand::ConstBool(_)
                | Operand::ConstString(_)
                | Operand::ConstRef(_)
                | Operand::FnRef(_)
        ),
        _ => false,
    }
}

fn can_drop_before_assign_in_place(mir: &MirModule, f: &MirFn, place: &Place, rv: &Rvalue) -> bool {
    if !place.projections.is_empty() {
        return false;
    }
    let PlaceBase::Local(id) = place.base else {
        return false;
    };
    !rvalue_mentions_local_or_indirection(rv, id) && !may_read_behind_view(mir, f, rv)
}

/// Whether computing `rv` may read memory that one of its locals only views. That memory can
/// belong to the assigned place, as in `s = s[1..].clone()`, where the clone reads a view of `s`.
fn may_read_behind_view(mir: &MirModule, f: &MirFn, rv: &Rvalue) -> bool {
    let only_moves_values = matches!(
        rv,
        Rvalue::Use(_)
            | Rvalue::OptionSome(_)
            | Rvalue::ResultOk(_)
            | Rvalue::ResultErr(_)
            | Rvalue::StructLit { .. }
            | Rvalue::EnumLit { .. }
            | Rvalue::ArrayLit { .. }
            | Rvalue::ListLit { .. }
    );
    let mut reads_view = false;
    if !only_moves_values {
        rv.visit_locals(&mut |id| reads_view |= mir.ty_may_borrow(&f.locals[id.0].ty));
    }
    reads_view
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
            Projection::RefDeref { .. } | Projection::PtrDeref { .. } => return true,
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
        | Operand::ConstIntLimit { .. }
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
        | Rvalue::IntFits { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => operand_mentions_local_or_indirection(op, target),
        Rvalue::ResultOk(Some(op)) => operand_mentions_local_or_indirection(op, target),
        Rvalue::Binary { lhs, rhs, .. }
        | Rvalue::RefSame { lhs, rhs, .. }
        | Rvalue::PtrSame { lhs, rhs } => {
            operand_mentions_local_or_indirection(lhs, target)
                || operand_mentions_local_or_indirection(rhs, target)
        }
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::ViewAddrOf { place, .. }
        | Rvalue::ReadString(place)
        | Rvalue::Len { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::Replace { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::RefMakeMut { place, .. }
        | Rvalue::RefTryMakeMut { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. }
        | Rvalue::CloneIn { place, .. }
        | Rvalue::TryCloneIn { place, .. } => place_mentions_local_or_indirection(place, target),
        Rvalue::ListTryPush { place, value, .. } | Rvalue::LockReplace { place, value, .. } => {
            place_mentions_local_or_indirection(place, target)
                || operand_mentions_local_or_indirection(value, target)
        }
        Rvalue::ListTryInsert {
            place,
            index,
            value,
            ..
        } => {
            place_mentions_local_or_indirection(place, target)
                || operand_mentions_local_or_indirection(index, target)
                || operand_mentions_local_or_indirection(value, target)
        }
        Rvalue::ListTryReserve { place, cap, .. } => {
            place_mentions_local_or_indirection(place, target)
                || operand_mentions_local_or_indirection(cap, target)
        }
        Rvalue::AtomicCompareExchange {
            place,
            current,
            new,
            ..
        } => {
            place_mentions_local_or_indirection(place, target)
                || operand_mentions_local_or_indirection(current, target)
                || operand_mentions_local_or_indirection(new, target)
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
        Rvalue::EnumLit { args, .. }
        | Rvalue::ArrayLit { elems: args, .. }
        | Rvalue::ListLit { elems: args, .. }
        | Rvalue::StdIntrinsic { args, .. } => args
            .iter()
            .any(|op| operand_mentions_local_or_indirection(op, target)),
        Rvalue::MakeClosure { captures, .. } => captures
            .iter()
            .any(|c| operand_mentions_local_or_indirection(&c.operand, target)),
        Rvalue::Format { .. } => {
            let mut found = false;
            rv.visit_format_operands(|op| {
                if operand_mentions_local_or_indirection(op, target) {
                    found = true;
                }
            });
            found
        }
        Rvalue::RawRead { .. } => true,
        Rvalue::PtrCast { operand, .. } => operand_mentions_local_or_indirection(operand, target),
        Rvalue::RawSlice { ptr, len, .. } => {
            operand_mentions_local_or_indirection(ptr, target)
                || operand_mentions_local_or_indirection(len, target)
        }
        Rvalue::ConstFloat { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None)
        | Rvalue::SizeOf(_)
        | Rvalue::AlignOf(_) => false,
    }
}
