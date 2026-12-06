//! Reachability, local liveness, and zero-length array analysis for C11 emission.

use std::collections::HashSet;

use proto_mir::{
    CheckFact, IndexContainer, LenContainer, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt,
    Operand, Place, PlaceBase, Projection, Rvalue, Terminator,
};
use proto_sema::FnId;

pub(super) fn rvalue_has_side_effect(rv: &Rvalue) -> bool {
    matches!(
        rv,
        Rvalue::ListLit { .. }
            | Rvalue::TryListLit { .. }
            | Rvalue::ListPop { .. }
            | Rvalue::ListTryPush { .. }
            | Rvalue::ListTryReserve { .. }
            | Rvalue::AtomicAdd { .. }
            | Rvalue::LockReplace { .. }
            | Rvalue::StdIntrinsic { .. }
            | Rvalue::Format {
                kind: proto_mir::FormatKind::StreamWrite { .. },
                ..
            }
    )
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
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => operand_indexes_zero_array(op),
        Rvalue::ResultOk(opt) => opt.as_ref().is_some_and(operand_indexes_zero_array),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            operand_indexes_zero_array(lhs) || operand_indexes_zero_array(rhs)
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
        | Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. } => place_indexes_zero_array(place),
        Rvalue::ListTryPush { place, value, .. }
        | Rvalue::LockReplace { place, value, .. }
        | Rvalue::CloneIn {
            place,
            alloc: value,
            ..
        }
        | Rvalue::TryCloneIn {
            place,
            alloc: value,
            ..
        } => place_indexes_zero_array(place) || operand_indexes_zero_array(value),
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
        Rvalue::ArrayZero { .. } | Rvalue::ListZero { .. } | Rvalue::OptionNone => false,
    }
}

pub(super) fn collect_reachable_fns(mir: &MirModule, roots: &[FnId]) -> HashSet<FnId> {
    let mut reachable = HashSet::new();
    let mut stack: Vec<FnId> = roots.to_vec();
    for g in &mir.globals {
        stack.push(g.init_fn);
    }
    while let Some(fid) = stack.pop() {
        if !reachable.insert(fid) {
            continue;
        }
        let f = &mir.functions[fid.0];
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
                    MirStmt::Assign { rvalue, .. } => {
                        collect_rvalue_fn_refs(rvalue, &reachable, &mut stack);
                    }
                    MirStmt::ListPush { value, .. }
                    | MirStmt::AtomicStore { value, .. }
                    | MirStmt::LockSet { value, .. } => {
                        collect_operand_fn_refs(value, &reachable, &mut stack);
                    }
                    MirStmt::ListTruncate { new_len, .. } => {
                        collect_operand_fn_refs(new_len, &reachable, &mut stack);
                    }
                    MirStmt::ListReserve { cap, .. } => {
                        collect_operand_fn_refs(cap, &reachable, &mut stack);
                    }
                    MirStmt::Print { parts } => {
                        for p in parts {
                            if let MirPrintPart::Value { operand, .. } = p {
                                collect_operand_fn_refs(operand, &reachable, &mut stack);
                            }
                        }
                    }
                    MirStmt::Check {
                        fact, certified, ..
                    } if !*certified => {
                        if let CheckFact::Panic { parts } = fact.as_ref() {
                            for p in parts {
                                if let MirPrintPart::Value { operand, .. } = p {
                                    collect_operand_fn_refs(operand, &reachable, &mut stack);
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

fn collect_rvalue_fn_refs(rv: &Rvalue, reachable: &HashSet<FnId>, stack: &mut Vec<FnId>) {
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
        | Rvalue::LockReplace { value: op, .. }
        | Rvalue::CloneIn { alloc: op, .. }
        | Rvalue::TryCloneIn { alloc: op, .. } => {
            collect_operand_fn_refs(op, reachable, stack);
        }
        Rvalue::ResultOk(Some(op)) => collect_operand_fn_refs(op, reachable, stack),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            collect_operand_fn_refs(lhs, reachable, stack);
            collect_operand_fn_refs(rhs, reachable, stack);
        }
        Rvalue::ArrayLit { elems, .. }
        | Rvalue::ListLit { elems, .. }
        | Rvalue::TryListLit { elems, .. }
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
        MirStmt::Call { dest, args, .. } => {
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
        MirStmt::ListTruncate { place, new_len, .. } => {
            visit_place(place, live);
            visit_operand(new_len, live);
        }
        MirStmt::ListReserve { place, cap, .. } => {
            visit_place(place, live);
            visit_operand(cap, live);
        }
        MirStmt::ListClear { place, .. }
        | MirStmt::RefCow { place, .. }
        | MirStmt::Drop { place, .. } => {
            visit_place(place, live);
        }
        MirStmt::ContextPush { value, .. } => visit_operand(value, live),
        MirStmt::ContextPop { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::LiveEnd { .. } => {}
        MirStmt::Print { parts } => {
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
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => {}
    }
}

fn visit_rvalue(rv: &Rvalue, set: &mut HashSet<MirLocalId>) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::LockNew { value: op, .. } => visit_operand(op, set),
        Rvalue::ResultOk(opt_op) => {
            if let Some(op) = opt_op {
                visit_operand(op, set);
            }
        }
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            visit_operand(lhs, set);
            visit_operand(rhs, set);
        }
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
        Rvalue::ArrayLit { elems, .. }
        | Rvalue::ListLit { elems, .. }
        | Rvalue::TryListLit { elems, .. }
        | Rvalue::EnumLit { args: elems, .. }
        | Rvalue::StdIntrinsic { args: elems, .. } => {
            for e in elems {
                visit_operand(e, set);
            }
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                visit_operand(op, set);
            }
        }
        Rvalue::ArrayZero { .. } | Rvalue::ListZero { .. } | Rvalue::OptionNone => {}
        _ => visit_place_or_closure_rvalue(rv, set),
    }
}

fn visit_place_or_closure_rvalue(rv: &Rvalue, set: &mut HashSet<MirLocalId>) {
    match rv {
        Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::LockGet { place, .. } => visit_place(place, set),
        Rvalue::ListTryPush { place, value, .. }
        | Rvalue::LockReplace { place, value, .. }
        | Rvalue::CloneIn {
            place,
            alloc: value,
            ..
        }
        | Rvalue::TryCloneIn {
            place,
            alloc: value,
            ..
        }
        | Rvalue::ListTryReserve {
            place, cap: value, ..
        }
        | Rvalue::AtomicAdd {
            place,
            delta: value,
            ..
        } => {
            visit_place(place, set);
            visit_operand(value, set);
        }
        Rvalue::MakeClosure { captures, .. } => {
            for c in captures {
                visit_operand(&c.operand, set);
            }
        }
        Rvalue::Format { .. } => {
            rv.visit_format_operands(|op| visit_operand(op, set));
        }
        _ => {}
    }
}

fn visit_check_fact(fact: &CheckFact, set: &mut HashSet<MirLocalId>) {
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. }
        | CheckFact::NotEqual { lhs, rhs } => {
            visit_operand(lhs, set);
            visit_operand(rhs, set);
        }
        CheckFact::NegNoOverflow { operand, .. }
        | CheckFact::NonZero {
            divisor: operand, ..
        }
        | CheckFact::ShiftInRange { shift: operand, .. }
        | CheckFact::InIntRange { value: operand, .. } => visit_operand(operand, set),
        CheckFact::Assert {
            cond,
            message,
            origin,
            ..
        } => {
            if *origin != proto_mir::AssertOrigin::EntryAssume {
                visit_operand(cond, set);
                for p in message {
                    if let MirPrintPart::Value { operand, .. } = p {
                        visit_operand(operand, set);
                    }
                }
            }
        }
        CheckFact::InBounds { index, len } => {
            visit_operand(index, set);
            visit_operand(len, set);
        }
        CheckFact::SliceInBounds {
            start, end, len, ..
        } => {
            visit_operand(start, set);
            visit_operand(end, set);
            visit_operand(len, set);
        }
        CheckFact::Panic { parts } => {
            for part in parts {
                if let MirPrintPart::Value { operand, .. } = part {
                    visit_operand(operand, set);
                }
            }
        }
    }
}
