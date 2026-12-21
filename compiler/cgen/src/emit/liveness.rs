//! Reachability, local liveness, and zero-length array analysis for C11 emission.

use std::collections::HashSet;

use denim_mir::{
    CheckFact, IndexContainer, LenContainer, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt,
    Operand, Place, PlaceBase, Projection, Rvalue, Terminator,
};
use denim_sema::FnId;

pub(super) fn rvalue_has_side_effect(rv: &Rvalue) -> bool {
    match rv {
        Rvalue::ListLit { .. }
        | Rvalue::TryListLit { .. }
        | Rvalue::ListPop { .. }
        | Rvalue::Replace { .. }
        | Rvalue::ListTryPush { .. }
        | Rvalue::ListTryInsert { .. }
        | Rvalue::ListTryReserve { .. }
        | Rvalue::RefMakeMut { .. }
        | Rvalue::RefTryMakeMut { .. }
        | Rvalue::AtomicAdd { .. }
        | Rvalue::LockReplace { .. }
        | Rvalue::Format {
            kind: denim_mir::FormatKind::Writer { .. },
            ..
        } => true,
        Rvalue::StdIntrinsic { kind, .. } => !kind.is_pure_int_op(),
        _ => false,
    }
}

pub(super) fn place_indexes_zero_array(place: &Place) -> bool {
    place.projections.iter().any(|p| {
        matches!(
            p,
            Projection::Index {
                container: IndexContainer::FixedArray(0),
                ..
            }
        )
    })
}

fn operand_indexes_zero_array(op: &Operand) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => place_indexes_zero_array(p),
        _ => false,
    }
}

pub(super) fn rvalue_indexes_zero_array(rv: &Rvalue) -> bool {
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
        | Rvalue::LockNew { value: op, .. } => operand_indexes_zero_array(op),
        Rvalue::ResultOk(opt) => opt.as_ref().is_some_and(operand_indexes_zero_array),
        Rvalue::Binary { lhs, rhs, .. }
        | Rvalue::RefSame { lhs, rhs, .. }
        | Rvalue::PtrSame { lhs, rhs } => {
            operand_indexes_zero_array(lhs) || operand_indexes_zero_array(rhs)
        }
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ViewAddrOf { place, .. }
        | Rvalue::ListToView { place, .. }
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
        | Rvalue::TryCloneIn { place, .. } => place_indexes_zero_array(place),
        Rvalue::ListTryPush { place, value, .. } | Rvalue::LockReplace { place, value, .. } => {
            place_indexes_zero_array(place) || operand_indexes_zero_array(value)
        }
        Rvalue::ListTryInsert {
            place,
            index,
            value,
            ..
        } => {
            place_indexes_zero_array(place)
                || operand_indexes_zero_array(index)
                || operand_indexes_zero_array(value)
        }
        Rvalue::ListTryReserve { place, cap, .. } => {
            place_indexes_zero_array(place) || operand_indexes_zero_array(cap)
        }
        Rvalue::AtomicAdd { place, delta, .. } => {
            place_indexes_zero_array(place) || operand_indexes_zero_array(delta)
        }
        Rvalue::Slice {
            place, start, end, ..
        } => {
            place_indexes_zero_array(place)
                || operand_indexes_zero_array(start)
                || operand_indexes_zero_array(end)
        }
        Rvalue::ArrayLit { elems, .. }
        | Rvalue::ListLit { elems, .. }
        | Rvalue::TryListLit { elems, .. }
        | Rvalue::EnumLit { args: elems, .. }
        | Rvalue::StdIntrinsic { args: elems, .. } => elems.iter().any(operand_indexes_zero_array),
        Rvalue::StructLit { fields, .. } => {
            fields.iter().any(|(_, op)| operand_indexes_zero_array(op))
        }
        Rvalue::MakeClosure { captures, .. } => captures
            .iter()
            .any(|c| operand_indexes_zero_array(&c.operand)),
        Rvalue::Format { .. } => {
            let mut found = false;
            rv.visit_format_operands(|op| {
                if operand_indexes_zero_array(op) {
                    found = true;
                }
            });
            found
        }
        Rvalue::RawRead { ptr: op, .. } | Rvalue::PtrCast { operand: op, .. } => {
            operand_indexes_zero_array(op)
        }
        Rvalue::RawSlice { ptr, len, .. } => {
            operand_indexes_zero_array(ptr) || operand_indexes_zero_array(len)
        }
        Rvalue::ConstFloat { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::OptionNone
        | Rvalue::SizeOf(_)
        | Rvalue::AlignOf(_) => false,
    }
}

pub(super) fn collect_reachable_fns(mir: &MirModule, roots: &[FnId]) -> HashSet<FnId> {
    let mut reachable = HashSet::new();
    let mut stack: Vec<FnId> = roots.to_vec();
    for g in &mir.globals {
        stack.push(g.init_fn);
        mir.push_drop_fns_in_type(&g.ty, &mut stack, &reachable);
    }
    while let Some(fid) = stack.pop() {
        if !reachable.insert(fid) {
            continue;
        }
        let f = &mir.functions[fid.0];
        mir.push_drop_fns_in_type(&f.return_type, &mut stack, &reachable);
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Call { callee, args, .. } => {
                        if !reachable.contains(callee) {
                            stack.push(*callee);
                        }
                        for a in args {
                            collect_operand_fn_refs(a, &reachable, &mut stack);
                        }
                    }
                    MirStmt::CallIndirect { callee, args, .. } => {
                        collect_operand_fn_refs(callee, &reachable, &mut stack);
                        for a in args {
                            collect_operand_fn_refs(a, &reachable, &mut stack);
                        }
                    }
                    MirStmt::Assign { place, rvalue, .. } => {
                        mir.push_drop_fns_in_type(&place.ty, &mut stack, &reachable);
                        collect_rvalue_fn_refs(mir, rvalue, &reachable, &mut stack);
                    }
                    MirStmt::Drop { place, .. } | MirStmt::ListClear { place, .. } => {
                        mir.push_drop_fns_in_type(&place.ty, &mut stack, &reachable);
                    }
                    MirStmt::ListPush { value, .. }
                    | MirStmt::ListInsert { value, .. }
                    | MirStmt::AtomicStore { value, .. }
                    | MirStmt::LockSet { value, .. } => {
                        collect_operand_fn_refs(value, &reachable, &mut stack);
                    }
                    MirStmt::ListTruncate { place, new_len, .. } => {
                        mir.push_drop_fns_in_type(&place.ty, &mut stack, &reachable);
                        collect_operand_fn_refs(new_len, &reachable, &mut stack);
                    }
                    MirStmt::ListReserve { cap, .. } => {
                        collect_operand_fn_refs(cap, &reachable, &mut stack);
                    }
                    MirStmt::Print { parts, .. } => {
                        for p in parts {
                            if let MirPrintPart::Value {
                                operand, format_fn, ..
                            } = p
                            {
                                collect_operand_fn_refs(operand, &reachable, &mut stack);
                                if let Some(fid) = format_fn
                                    && !reachable.contains(fid)
                                {
                                    stack.push(*fid);
                                }
                            }
                        }
                    }
                    MirStmt::Check {
                        fact, certified, ..
                    } if !*certified => {
                        if let CheckFact::Panic { parts }
                        | CheckFact::Assert { message: parts, .. } = fact.as_ref()
                        {
                            for p in parts {
                                if let MirPrintPart::Value {
                                    operand, format_fn, ..
                                } = p
                                {
                                    collect_operand_fn_refs(operand, &reachable, &mut stack);
                                    if let Some(fid) = format_fn
                                        && !reachable.contains(fid)
                                    {
                                        stack.push(*fid);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Terminator::Return(Some(op)) = &bb.terminator {
                collect_operand_fn_refs(op, &reachable, &mut stack);
            }
        }
    }
    reachable
}

fn collect_operand_fn_refs(op: &Operand, reachable: &HashSet<FnId>, stack: &mut Vec<FnId>) {
    if let Operand::FnRef(fid) = op
        && !reachable.contains(fid)
    {
        stack.push(*fid);
    }
}

fn collect_rvalue_fn_refs(
    mir: &MirModule,
    rv: &Rvalue,
    reachable: &HashSet<FnId>,
    stack: &mut Vec<FnId>,
) {
    match rv {
        Rvalue::MakeClosure {
            fn_id, captures, ..
        } => {
            if !reachable.contains(fn_id) {
                stack.push(*fn_id);
            }
            for c in captures {
                collect_operand_fn_refs(&c.operand, reachable, stack);
            }
        }
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::ListTryPush { value: op, .. }
        | Rvalue::ListTryInsert { value: op, .. }
        | Rvalue::LockReplace { value: op, .. } => {
            collect_operand_fn_refs(op, reachable, stack);
        }
        Rvalue::ResultOk(Some(op)) => collect_operand_fn_refs(op, reachable, stack),
        Rvalue::Binary {
            op,
            lhs,
            rhs,
            operand_ty,
            ..
        } => {
            collect_operand_fn_refs(lhs, reachable, stack);
            collect_operand_fn_refs(rhs, reachable, stack);
            if matches!(op, denim_sema::BinaryOp::Eq | denim_sema::BinaryOp::NotEq) {
                mir.push_eq_fns_in_type(operand_ty, stack, reachable);
            }
        }
        Rvalue::RefSame { lhs, rhs, .. } => {
            collect_operand_fn_refs(lhs, reachable, stack);
            collect_operand_fn_refs(rhs, reachable, stack);
        }
        Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::CloneIn { place, .. }
        | Rvalue::TryCloneIn { place, .. } => {
            mir.push_clone_fns_in_type(&place.ty, stack, reachable);
            mir.push_drop_fns_in_type(&place.ty, stack, reachable);
        }
        Rvalue::RefMakeMut { inner_ty, .. } | Rvalue::RefTryMakeMut { inner_ty, .. } => {
            mir.push_clone_fns_in_type(inner_ty, stack, reachable);
            mir.push_drop_fns_in_type(inner_ty, stack, reachable);
        }
        Rvalue::TryListLit { elems, elem_ty, .. } => {
            mir.push_drop_fns_in_type(elem_ty, stack, reachable);
            for e in elems {
                collect_operand_fn_refs(e, reachable, stack);
            }
        }
        Rvalue::ArrayLit { elems, .. }
        | Rvalue::ListLit { elems, .. }
        | Rvalue::EnumLit { args: elems, .. } => {
            for e in elems {
                collect_operand_fn_refs(e, reachable, stack);
            }
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                collect_operand_fn_refs(op, reachable, stack);
            }
        }
        Rvalue::Format { kind, parts } => {
            if let denim_mir::FormatKind::Writer { write_fn, .. } = kind
                && !reachable.contains(write_fn)
            {
                stack.push(*write_fn);
            }
            for p in parts {
                if let MirPrintPart::Value {
                    operand, format_fn, ..
                } = p
                {
                    collect_operand_fn_refs(operand, reachable, stack);
                    if let Some(fid) = format_fn
                        && !reachable.contains(fid)
                    {
                        stack.push(*fid);
                    }
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_live_locals(f: &MirFn) -> HashSet<MirLocalId> {
    let mut live = HashSet::new();
    let own_caps: HashSet<MirLocalId> = if f.is_own_closure {
        f.closure_captures.iter().map(|c| c.local).collect()
    } else {
        HashSet::new()
    };

    // Seed with all locals read by root side effects (calls, checks, prints, drops, mutations,
    // terminators, and writes through pointers, globals, projections, or own-closure captures).
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            seed_stmt_liveness(stmt, &own_caps, &mut live);
        }
        match &bb.terminator {
            Terminator::Branch { cond, .. } => visit_operand(cond, &mut live),
            Terminator::Return(Some(op)) => visit_operand(op, &mut live),
            Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
        }
    }

    // Propagate liveness backward through plain local assignments.
    loop {
        let before = live.len();
        for bb in &f.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Assign { place, rvalue, .. } = stmt
                    && place.projections.is_empty()
                    && let PlaceBase::Local(id) = place.base
                    && live.contains(&id)
                {
                    visit_rvalue(rvalue, &mut live);
                }
            }
        }
        if live.len() == before {
            break;
        }
    }

    live
}

fn is_root_write_place(place: &Place, own_caps: &HashSet<MirLocalId>) -> bool {
    match place.base {
        PlaceBase::Deref(_) | PlaceBase::Global(_) => true,
        PlaceBase::Local(id) => !place.projections.is_empty() || own_caps.contains(&id),
    }
}

fn seed_stmt_liveness(
    stmt: &MirStmt,
    own_caps: &HashSet<MirLocalId>,
    live: &mut HashSet<MirLocalId>,
) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            if is_root_write_place(place, own_caps) {
                visit_place(place, live);
                visit_rvalue(rvalue, live);
            } else if rvalue_has_side_effect(rvalue) {
                visit_rvalue(rvalue, live);
            }
        }
        MirStmt::Check {
            fact, certified, ..
        } => {
            if !*certified {
                visit_check_fact(fact, live);
            }
        }
        MirStmt::Call { dest, args, .. } | MirStmt::ConceptCall { dest, args, .. } => {
            if let Some(d) = dest
                && is_root_write_place(d, own_caps)
            {
                visit_place(d, live);
            }
            for a in args {
                visit_operand(a, live);
            }
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            if let Some(d) = dest
                && is_root_write_place(d, own_caps)
            {
                visit_place(d, live);
            }
            visit_operand(callee, live);
            for a in args {
                visit_operand(a, live);
            }
        }
        MirStmt::ListPush { place, value, .. }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            visit_place(place, live);
            visit_operand(value, live);
        }
        MirStmt::ListInsert {
            place,
            index,
            value,
            ..
        } => {
            visit_place(place, live);
            visit_operand(index, live);
            visit_operand(value, live);
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            visit_place(place, live);
            visit_operand(new_len, live);
        }
        MirStmt::ListReserve { place, cap, .. } => {
            visit_place(place, live);
            visit_operand(cap, live);
        }
        MirStmt::Swap { a, b, .. } => {
            visit_place(a, live);
            visit_place(b, live);
        }
        MirStmt::ListClear { place, .. } | MirStmt::Drop { place, .. } => {
            visit_place(place, live);
        }
        MirStmt::ContextPush { value, .. } => visit_operand(value, live),
        MirStmt::RawWrite { ptr, value, .. } => {
            visit_operand(ptr, live);
            visit_operand(value, live);
        }
        MirStmt::ContextPop { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::LiveEnd { .. } => {}
        MirStmt::Print { parts, .. } => {
            for part in parts {
                if let MirPrintPart::Value { operand, .. } = part {
                    visit_operand(operand, live);
                }
            }
        }
    }
}

fn visit_place(place: &Place, set: &mut HashSet<MirLocalId>) {
    if place_indexes_zero_array(place) {
        return;
    }
    match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            set.insert(id);
        }
        PlaceBase::Global(_) => {}
    }
    for proj in &place.projections {
        if let Projection::Index { index, .. } = proj {
            visit_operand(index, set);
        }
    }
}

fn visit_operand(op: &Operand, set: &mut HashSet<MirLocalId>) {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => visit_place(p, set),
        Operand::ConstInt(_, _)
        | Operand::ConstIntLimit { .. }
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => {}
    }
}

fn visit_rvalue(rv: &Rvalue, set: &mut HashSet<MirLocalId>) {
    match rv {
        Rvalue::ArrayToView { place, len, .. } => {
            if *len > 0 {
                visit_place(place, set);
            }
        }
        Rvalue::Len { place, container } => {
            if !matches!(container, LenContainer::FixedArray(_)) {
                visit_place(place, set);
            }
        }
        Rvalue::Slice {
            place,
            container,
            start,
            end,
            ..
        } => {
            if !matches!(container, IndexContainer::FixedArray(0)) {
                visit_place(place, set);
            }
            visit_operand(start, set);
            visit_operand(end, set);
        }
        _ => {
            rv.visit_operands(|op| visit_operand(op, set));
            rv.visit_places(|p| visit_place(p, set));
        }
    }
}

fn visit_check_fact(fact: &CheckFact, set: &mut HashSet<MirLocalId>) {
    if matches!(
        fact,
        CheckFact::Assert {
            origin: denim_mir::AssertOrigin::EntryAssume,
            ..
        }
    ) {
        return;
    }
    for op in fact.operands() {
        visit_operand(op, set);
    }
    match fact {
        CheckFact::Assert { message: parts, .. } | CheckFact::Panic { parts } => {
            for part in parts {
                if let MirPrintPart::Value { operand, .. } = part {
                    visit_operand(operand, set);
                }
            }
        }
        _ => {}
    }
}
