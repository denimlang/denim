//! Function environment setup, closure mutation target tracking, and MIR liveness analysis.

use std::collections::{BTreeMap, HashSet};

use proto_mir::{
    CheckFact, LenContainer, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt, MirType, Operand,
    Place, PlaceBase, Projection, Rvalue, Terminator,
};
use proto_sema::{EnumId, StructId};

use crate::domain::FnEnv;

pub(super) fn build_fn_env<'a>(module: &'a MirModule, func: &'a MirFn) -> FnEnv<'a> {
    let mut addr_taken_locals = HashSet::new();
    let ptr_local_count = func
        .locals
        .iter()
        .filter(|l| matches!(l.ty, MirType::Ptr(_)))
        .count();

    let mut temp_len_candidates: BTreeMap<MirLocalId, Option<String>> = BTreeMap::new();

    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { place, rvalue, .. } => {
                    scan_rvalue_addr_of(rvalue, &mut addr_taken_locals);
                    if place.projections.is_empty()
                        && let PlaceBase::Local(lid) = place.base
                        && func.locals[lid.0].is_temp
                    {
                        if let Rvalue::Len {
                            place: src_place,
                            container: LenContainer::View | LenContainer::List | LenContainer::String,
                        } = rvalue.as_ref()
                        {
                            let alias = format_simple_place(src_place, func, module);
                            let entry = temp_len_candidates
                                .entry(lid)
                                .or_insert_with(|| Some(format!("{alias}.len")));
                            // If reassigned differently, drop the alias.
                            if entry.as_deref() != Some(&format!("{alias}.len")) {
                                *entry = None;
                            }
                        } else {
                            temp_len_candidates.insert(lid, None);
                        }
                    }
                }
                MirStmt::Call { args, .. } | MirStmt::CallIndirect { args, .. } => {
                    for a in args {
                        scan_operand_addr_of(a, &mut addr_taken_locals);
                    }
                }
                MirStmt::Check { .. }
                | MirStmt::Print { .. }
                | MirStmt::ListPush { .. }
                | MirStmt::ListClear { .. }
                | MirStmt::ListTruncate { .. }
                | MirStmt::ListReserve { .. }
                | MirStmt::AtomicStore { .. }
                | MirStmt::LockSet { .. }
                | MirStmt::RefCow { .. }
                | MirStmt::LoanStart { .. }
                | MirStmt::LoanEnd(_)
                | MirStmt::ContextPush { .. }
                | MirStmt::ContextPop { .. }
                | MirStmt::LiveEnd { .. }
                | MirStmt::Drop { .. } => {}
            }
        }
    }

    let temp_len_names = temp_len_candidates
        .into_iter()
        .filter_map(|(k, v)| v.map(|s| (k, s)))
        .collect();
    let closure_mut_targets = collect_closure_mut_targets(module, func);

    FnEnv {
        module,
        func,
        addr_taken_locals,
        ptr_local_count,
        temp_len_names,
        closure_mut_targets,
    }
}

/// Computes, for each local that holds a `mut fn` value, the exact outer places it can mutate.
/// `Some(places)` means every assignment came from known local `MakeClosure` sites (empty for
/// `own` closures); `None` means unknown origin (parameter, field, `Option`, or call result).
fn collect_closure_mut_targets(
    module: &MirModule,
    func: &MirFn,
) -> BTreeMap<MirLocalId, Option<Vec<Place>>> {
    let mut targets: BTreeMap<MirLocalId, Option<Vec<Place>>> = BTreeMap::new();
    for &pid in &func.params {
        if mir_type_contains_mut_fn(module, &func.locals[pid.0].ty) {
            targets.insert(pid, None);
        }
    }
    for _ in 0..8 {
        let mut changed = false;
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                match stmt {
                    MirStmt::Assign { place, rvalue, .. }
                        if place.projections.is_empty()
                            && let PlaceBase::Local(dest) = place.base =>
                    {
                        if let Some(found) =
                            rvalue_closure_mut_targets(module, rvalue, &place.ty, &targets)
                            && merge_closure_targets(&mut targets, dest, found)
                        {
                            changed = true;
                        }
                    }
                    MirStmt::Call { dest: Some(d), .. }
                    | MirStmt::CallIndirect { dest: Some(d), .. }
                        if d.projections.is_empty()
                            && let PlaceBase::Local(dest) = d.base
                            && mir_type_contains_mut_fn(module, &d.ty)
                            && merge_closure_targets(&mut targets, dest, None) =>
                    {
                        changed = true;
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }
    targets
}

fn rvalue_closure_mut_targets(
    module: &MirModule,
    rv: &Rvalue,
    dest_ty: &MirType,
    known: &BTreeMap<MirLocalId, Option<Vec<Place>>>,
) -> Option<Option<Vec<Place>>> {
    match rv {
        Rvalue::MakeClosure {
            is_own, captures, ..
        } => {
            if *is_own {
                return Some(Some(Vec::new()));
            }
            let mut places = Vec::new();
            for c in captures {
                if !c.mutated {
                    continue;
                }
                if c.outer_place.projections.is_empty()
                    && let PlaceBase::Local(cid) = c.outer_place.base
                    && mir_type_contains_mut_fn(module, &c.ty)
                {
                    match known.get(&cid) {
                        Some(Some(nested)) => {
                            for np in nested {
                                if !places.contains(np) {
                                    places.push(np.clone());
                                }
                            }
                        }
                        _ => return Some(None),
                    }
                }
                if !places.contains(&c.outer_place) {
                    places.push(c.outer_place.clone());
                }
            }
            Some(Some(places))
        }
        Rvalue::Use(Operand::Copy(p) | Operand::Move(p))
            if p.projections.is_empty()
                && let PlaceBase::Local(src) = p.base
                && mir_type_contains_mut_fn(module, dest_ty) =>
        {
            if !mir_type_contains_mut_fn(module, &p.ty) {
                Some(Some(Vec::new()))
            } else {
                known.get(&src).cloned()
            }
        }
        Rvalue::Use(Operand::FnRef(_)) if mir_type_contains_mut_fn(module, dest_ty) => {
            Some(Some(Vec::new()))
        }
        _ if mir_type_contains_mut_fn(module, dest_ty) => Some(None),
        _ => None,
    }
}

fn merge_closure_targets(
    map: &mut BTreeMap<MirLocalId, Option<Vec<Place>>>,
    dest: MirLocalId,
    incoming: Option<Vec<Place>>,
) -> bool {
    match (map.get_mut(&dest), incoming) {
        (None, v) => {
            map.insert(dest, v);
            true
        }
        (Some(None), _) => false,
        (Some(slot), None) => {
            *slot = None;
            true
        }
        (Some(Some(existing)), Some(added)) => {
            let mut changed = false;
            for p in added {
                if !existing.contains(&p) {
                    existing.push(p);
                    changed = true;
                }
            }
            changed
        }
    }
}

pub(super) fn mir_type_contains_mut_fn(module: &MirModule, ty: &MirType) -> bool {
    let mut visited_structs = HashSet::new();
    let mut visited_enums = HashSet::new();
    mir_type_contains_mut_fn_inner(module, ty, &mut visited_structs, &mut visited_enums)
}

fn mir_type_contains_mut_fn_inner(
    module: &MirModule,
    ty: &MirType,
    visited_structs: &mut HashSet<StructId>,
    visited_enums: &mut HashSet<EnumId>,
) -> bool {
    match ty {
        MirType::Fn { is_mut, .. } => *is_mut,
        MirType::Array { elem, .. }
        | MirType::View { elem }
        | MirType::List { elem }
        | MirType::Option(elem)
        | MirType::Ptr(elem) => {
            mir_type_contains_mut_fn_inner(module, elem, visited_structs, visited_enums)
        }
        MirType::Ref { inner }
        | MirType::Weak { inner }
        | MirType::Atomic { inner }
        | MirType::Lock { inner } => {
            mir_type_contains_mut_fn_inner(module, inner, visited_structs, visited_enums)
        }
        MirType::Result { ok, err } => {
            mir_type_contains_mut_fn_inner(module, ok, visited_structs, visited_enums)
                || mir_type_contains_mut_fn_inner(module, err, visited_structs, visited_enums)
        }
        MirType::Struct(sid) => {
            if !visited_structs.insert(*sid) {
                return false;
            }
            module.structs.get(sid.0).is_some_and(|st| {
                st.fields.iter().any(|f| {
                    mir_type_contains_mut_fn_inner(module, &f.ty, visited_structs, visited_enums)
                })
            })
        }
        MirType::Enum(eid) => {
            if !visited_enums.insert(*eid) {
                return false;
            }
            module.enums.get(eid.0).is_some_and(|en| {
                en.variants.iter().any(|v| {
                    v.fields.iter().any(|f| {
                        mir_type_contains_mut_fn_inner(
                            module,
                            &f.ty,
                            visited_structs,
                            visited_enums,
                        )
                    })
                })
            })
        }
        _ => false,
    }
}

fn format_simple_place(place: &Place, func: &MirFn, module: &MirModule) -> String {
    let mut s = match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => func.locals[id.0].name.clone(),
        PlaceBase::Global(gid) => module
            .globals
            .get(gid.0)
            .map_or_else(|| format!("global#{}", gid.0), |g| g.name.clone()),
    };
    for proj in &place.projections {
        match proj {
            Projection::Field {
                struct_id,
                field_idx,
                ..
            } => {
                if let Some(st) = module.structs.get(struct_id.0)
                    && let Some(f) = st.fields.get(*field_idx)
                {
                    s.push('.');
                    s.push_str(&f.name);
                } else {
                    s.push_str(&format!(".{field_idx}"));
                }
            }
            Projection::Index { .. } => s.push_str("[_]"),
            Projection::RefDeref { .. } => {}
        }
    }
    s
}

fn scan_operand_addr_of(op: &Operand, out: &mut HashSet<MirLocalId>) {
    if let Operand::AddrOf(place) = op
        && let PlaceBase::Local(id) = place.base
    {
        out.insert(id);
    }
}

fn scan_rvalue_addr_of(rv: &Rvalue, out: &mut HashSet<MirLocalId>) {
    for_each_rvalue_operand(rv, &mut |op| scan_operand_addr_of(op, out));
    if let Rvalue::AddrOfPayload { place, .. } = rv
        && let PlaceBase::Local(id) | PlaceBase::Deref(id) = place.base
    {
        out.insert(id);
    }
}

fn for_each_rvalue_operand(rv: &Rvalue, visit: &mut impl FnMut(&Operand)) {
    match rv {
        Rvalue::Use(op)
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Widen { operand: op, .. }
        | Rvalue::Convert { operand: op, .. }
        | Rvalue::OptionSome(op)
        | Rvalue::ResultErr(op)
        | Rvalue::ResultOk(Some(op))
        | Rvalue::ListTryPush { value: op, .. }
        | Rvalue::ListTryReserve { cap: op, .. }
        | Rvalue::RefNew { value: op, .. }
        | Rvalue::RefTryNew { value: op, .. }
        | Rvalue::CloneIn { alloc: op, .. }
        | Rvalue::TryCloneIn { alloc: op, .. }
        | Rvalue::AtomicNew { value: op, .. }
        | Rvalue::AtomicAdd { delta: op, .. }
        | Rvalue::LockNew { value: op, .. }
        | Rvalue::LockReplace { value: op, .. } => visit(op),
        Rvalue::Binary { lhs, rhs, .. } | Rvalue::RefSame { lhs, rhs, .. } => {
            visit(lhs);
            visit(rhs);
        }
        Rvalue::Slice { start, end, .. } => {
            visit(start);
            visit(end);
        }
        Rvalue::ArrayLit { elems, .. } => elems.iter().for_each(visit),
        Rvalue::StructLit { fields, .. } => fields.iter().for_each(|(_, op)| visit(op)),
        Rvalue::EnumLit { args, .. } | Rvalue::StdIntrinsic { args, .. } => {
            args.iter().for_each(visit);
        }
        Rvalue::MakeClosure { captures, .. } => {
            captures.iter().for_each(|c| visit(&c.operand));
        }
        Rvalue::Format { .. } => rv.visit_format_operands(visit),
        Rvalue::ArrayToView { .. }
        | Rvalue::ListToView { .. }
        | Rvalue::ListZero { .. }
        | Rvalue::ListPop { .. }
        | Rvalue::ListClone { .. }
        | Rvalue::ListTryClone { .. }
        | Rvalue::ValueClone { .. }
        | Rvalue::ValueTryClone { .. }
        | Rvalue::RefClone { .. }
        | Rvalue::RefGet { .. }
        | Rvalue::WeakNew { .. }
        | Rvalue::WeakUpgrade { .. }
        | Rvalue::WeakClone { .. }
        | Rvalue::AtomicLoad { .. }
        | Rvalue::LockGet { .. }
        | Rvalue::Len { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::OptionNone
        | Rvalue::ResultOk(None)
        | Rvalue::ReadTag(_)
        | Rvalue::ReadPayload { .. }
        | Rvalue::AddrOfPayload { .. } => {}
    }
}

pub(super) fn compute_liveness(func: &MirFn) -> (Vec<HashSet<MirLocalId>>, Vec<HashSet<MirLocalId>>) {
    let n = func.blocks.len();
    let mut live_in: Vec<HashSet<MirLocalId>> = vec![HashSet::new(); n];

    loop {
        let mut changed = false;
        for bb_idx in (0..n).rev() {
            let bb = &func.blocks[bb_idx];
            let mut live = HashSet::new();
            match &bb.terminator {
                Terminator::Goto(t) => live.extend(&live_in[t.0]),
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    ..
                } => {
                    live.extend(&live_in[then_bb.0]);
                    live.extend(&live_in[else_bb.0]);
                    collect_operand_locals(cond, &mut live);
                }
                Terminator::Return(Some(op)) => collect_operand_locals(op, &mut live),
                Terminator::Return(None) | Terminator::Unreachable => {}
            }

            for stmt in bb.stmts.iter().rev() {
                step_liveness_stmt(stmt, &mut live);
            }

            if live != live_in[bb_idx] {
                live_in[bb_idx] = live;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let live_bools_in: Vec<HashSet<MirLocalId>> = live_in
        .iter()
        .map(|set| {
            set.iter()
                .copied()
                .filter(|id| func.locals[id.0].ty == MirType::Bool)
                .collect()
        })
        .collect();

    (live_in, live_bools_in)
}

fn kill_or_use_dest(dest: &Place, live: &mut HashSet<MirLocalId>) {
    if dest.projections.is_empty()
        && let PlaceBase::Local(id) = dest.base
    {
        live.remove(&id);
    } else {
        collect_place_locals(dest, live);
    }
}

fn step_liveness_stmt(stmt: &MirStmt, live: &mut HashSet<MirLocalId>) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            kill_or_use_dest(place, live);
            collect_rvalue_locals(rvalue, live);
        }
        MirStmt::Check { fact, .. } => collect_check_fact_locals(fact, live),
        MirStmt::Call { dest, args, .. } => {
            if let Some(d) = dest {
                kill_or_use_dest(d, live);
            }
            for a in args {
                collect_operand_locals(a, live);
            }
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            if let Some(d) = dest {
                kill_or_use_dest(d, live);
            }
            collect_operand_locals(callee, live);
            for a in args {
                collect_operand_locals(a, live);
            }
        }
        MirStmt::Print { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    collect_operand_locals(operand, live);
                }
            }
        }
        MirStmt::ListPush { place, value, .. }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            collect_place_locals(place, live);
            collect_operand_locals(value, live);
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            collect_place_locals(place, live);
            collect_operand_locals(new_len, live);
        }
        MirStmt::ListReserve { place, cap, .. } => {
            collect_place_locals(place, live);
            collect_operand_locals(cap, live);
        }
        MirStmt::ListClear { place, .. }
        | MirStmt::RefCow { place, .. }
        | MirStmt::Drop { place, .. } => collect_place_locals(place, live),
        MirStmt::ContextPush { value, .. } => collect_operand_locals(value, live),
        MirStmt::ContextPop { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::LiveEnd { .. } => {}
    }
}

fn collect_place_locals(p: &Place, out: &mut HashSet<MirLocalId>) {
    match p.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => {
            out.insert(id);
        }
        PlaceBase::Global(_) => {}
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
    for_each_rvalue_operand(rv, &mut |op| collect_operand_locals(op, out));
    match rv {
        Rvalue::ArrayToView { place, .. }
        | Rvalue::Len { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::Slice { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::CloneIn { place, .. }
        | Rvalue::TryCloneIn { place, .. }
        | Rvalue::ListTryPush { place, .. }
        | Rvalue::ListTryReserve { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::AtomicAdd { place, .. }
        | Rvalue::LockGet { place, .. }
        | Rvalue::LockReplace { place, .. } => collect_place_locals(place, out),
        _ => {}
    }
}

fn collect_check_fact_locals(fact: &CheckFact, out: &mut HashSet<MirLocalId>) {
    match fact {
        CheckFact::ArithNoOverflow { lhs, rhs, .. }
        | CheckFact::DivNoOverflow { lhs, rhs, .. }
        | CheckFact::ShlNoOverflow { lhs, rhs, .. }
        | CheckFact::NotEqual { lhs, rhs } => {
            collect_operand_locals(lhs, out);
            collect_operand_locals(rhs, out);
        }
        CheckFact::NegNoOverflow { operand, .. } => collect_operand_locals(operand, out),
        CheckFact::NonZero { divisor, .. } => collect_operand_locals(divisor, out),
        CheckFact::ShiftInRange { shift, .. } => collect_operand_locals(shift, out),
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
        CheckFact::InIntRange { value, .. } => collect_operand_locals(value, out),
        CheckFact::Panic { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, .. } = p {
                    collect_operand_locals(operand, out);
                }
            }
        }
        CheckFact::Assert { cond, .. } => collect_operand_locals(cond, out),
    }
}
