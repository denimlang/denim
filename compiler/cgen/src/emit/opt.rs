//! Local C11 codegen optimizations that preserve exact Denim MIR semantics.
//!
//! All passes here live strictly inside `denim-cgen` so MIR and the trusted
//! core (`check/`, `prove/`, `certify/`) stay unchanged.

use std::collections::{HashMap, HashSet};

use denim_mir::{
    CheckFact, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, Place, PlaceBase, Rvalue,
    Terminator,
};
use denim_sema::{ConstId, IntKind, StructId};

/// Minimum estimated struct size (in bytes) to pass a read-only Copy struct
/// parameter as `const T *` instead of copying it by value.
///
/// On 64-bit ABIs (AAPCS64 / System V AMD64), structs up to 16 bytes pass in
/// two registers, while larger structs copy on the stack or via hidden pointer.
const CONST_PTR_PARAM_MIN_BYTES: usize = 17;

/// Computes, for every `MirFn` in `mir`, which parameters pass by `const T *`.
///
/// # Safety / Aliasing Argument
/// Passing a read-only struct parameter `p: T` as `const T *` instead of a
/// by-value copy is observationally identical when ALL of the following hold:
/// 1. **Non-closure direct ABI:** `!f.is_closure` (closures are called via
///    `CallIndirect` using `MirType::Fn`'s uniform by-value ABI; direct
///    functions taken as `FnRef` go through `ensure_fn_thunk`, which passes
///    `&a_i` from its own by-value parameter).
/// 2. **Copy-only read-only parameter:** `p` has type `MirType::Struct(_)`
///    (not `MirType::Ptr`, i.e., not a `mut` parameter), `!mir.needs_drop(&ty)`
///    (so the callee never drops or zeroes it on move), and the callee body
///    never mutates, slices into a mutable view, takes the address of, or
///    passes `p` to any helper expecting a non-`const` pointer.
/// 3. **No aliasing at the call site:**
///    - **Projected read-only arguments** (e.g., `use_both(ws[0], mut ws)` or
///      `use_both(o.inner, mut o)` in either argument order): `denim-check`
///      permits these calls, and they stay safe because MIR lowering
///      (`FnBuilder::lower_expr_operand` in `mir/src/lower/expr.rs`) only
///      passes bare `Local`, `SelfRef`, and `Global` expressions directly as
///      `Operand::Copy`; every projected expression (`Index`, `Field`, etc.) is
///      copied into a fresh caller temporary via `lower_expr_into` before the
///      call, so `cgen` takes the address of that independent temporary rather
///      than the mutated container or struct.
///    - **Unprojected read-only locals/parameters** (`Local` / `SelfRef`):
///      these stay `Operand::Copy(Local/Deref)` in `MirStmt::Call`, where
///      `denim-check` (`check_call_aliasing_and_uses` in
///      `check/src/ownership/borrows.rs`) enforces the one-writer
///      loan rule and rejects passing the same or an overlapping place as
///      `mut`, or passing it alongside a `mut` closure that captures it (the
///      closure holds an active `LoanKind::Mut` loan while live).
///    - **Globals, `RefDeref`, and rvalues:** At `MirStmt::Call`, we pass
///      `&place` directly only for `PlaceBase::Local` / `PlaceBase::Deref`
///      without `Projection::RefDeref`, for `Operand::ConstRef` (`static const`),
///      or when forwarding an existing `const T *` parameter; arguments rooted
///      at `PlaceBase::Global`, projected through `RefDeref`, or arbitrary
///      rvalues copy into a caller temporary before taking `&`, preventing
///      aliasing with global or shared-`ref` mutations inside the callee.
pub(super) fn param_passes_by_borrow_ptr(
    mir: &MirModule,
    mode: denim_sema::ParamMode,
    param_ty: &MirType,
    ret_ty: &MirType,
) -> bool {
    mode == denim_sema::ParamMode::Read
        && (mir.holds_cell(param_ty)
            || (matches!(param_ty, MirType::Struct(_) | MirType::Array { .. })
                && mir.ty_may_borrow(ret_ty)))
}

pub(super) fn compute_const_ptr_params(mir: &MirModule) -> Vec<Vec<bool>> {
    mir.functions
        .iter()
        .map(|f| {
            let disqualified = if f.is_closure {
                HashSet::new()
            } else {
                collect_disqualified_const_ptr_locals(f)
            };
            f.params
                .iter()
                .enumerate()
                .map(|(idx, &pid)| {
                    let loc = &f.locals[pid.0];
                    let mode = f
                        .param_modes
                        .get(idx)
                        .copied()
                        .unwrap_or(denim_sema::ParamMode::Read);
                    if param_passes_by_borrow_ptr(mir, mode, &loc.ty, &f.return_type) {
                        return true;
                    }
                    !f.is_closure
                        && matches!(loc.ty, MirType::Struct(_))
                        && (mode == denim_sema::ParamMode::Read || !mir.needs_drop(&loc.ty))
                        && approx_type_bytes(mir, &loc.ty, 0) >= CONST_PTR_PARAM_MIN_BYTES
                        && !disqualified.contains(&pid)
                })
                .collect()
        })
        .collect()
}

/// Conservative byte-size estimate of a `MirType` on a 64-bit target.
pub(super) fn approx_type_bytes(mir: &MirModule, ty: &MirType, depth: usize) -> usize {
    if depth > 16 {
        return 8;
    }
    match ty {
        MirType::Void => 0,
        MirType::Bool => 1,
        MirType::Int(k) => match k {
            IntKind::I8 | IntKind::U8 | IntKind::W8 => 1,
            IntKind::I16 | IntKind::U16 | IntKind::W16 => 2,
            IntKind::I32 | IntKind::U32 | IntKind::W32 => 4,
            IntKind::I64 | IntKind::U64 | IntKind::W64 | IntKind::Int => 8,
            IntKind::CChar => 1,
            IntKind::CLong | IntKind::CULong | IntKind::CSize | IntKind::CSSize => 8,
        },
        MirType::Float(denim_sema::FloatKind::F32) => 4,
        MirType::Float(denim_sema::FloatKind::F64) => 8,
        MirType::Ptr(_)
        | MirType::ViewPtr { .. }
        | MirType::RawPtr(_)
        | MirType::RawMutPtr(_)
        | MirType::Ref { .. }
        | MirType::Weak { .. }
        | MirType::Atomic { .. }
        | MirType::Lock { .. }
        | MirType::Cap(_) => 8,
        MirType::View { .. } => 16,
        MirType::String => 24,
        MirType::List { .. } | MirType::Fn { .. } => 32,
        MirType::Array { len, elem } => len.saturating_mul(approx_type_bytes(mir, elem, depth + 1)),
        MirType::Struct(sid) => approx_struct_bytes(mir, *sid, depth + 1),
        MirType::Enum(eid) => {
            let max_v = mir.enums[eid.0]
                .variants
                .iter()
                .map(|v| {
                    v.fields
                        .iter()
                        .map(|f| approx_type_bytes(mir, &f.ty, depth + 1))
                        .fold(0usize, usize::saturating_add)
                })
                .max()
                .unwrap_or(0);
            if max_v == 0 {
                1
            } else {
                8usize.saturating_add(max_v)
            }
        }
        MirType::Option(inner) => 8usize.saturating_add(approx_type_bytes(mir, inner, depth + 1)),
        MirType::TypeParam { .. } => 8,
        MirType::Result { ok, err } => {
            let payload =
                approx_type_bytes(mir, ok, depth + 1).max(approx_type_bytes(mir, err, depth + 1));
            8usize.saturating_add(payload)
        }
    }
}

fn approx_struct_bytes(mir: &MirModule, sid: StructId, depth: usize) -> usize {
    let fields = &mir.structs[sid.0].fields;
    let mut offset = 0usize;
    let mut max_align = 1usize;
    for f in fields {
        let size = approx_type_bytes(mir, &f.ty, depth);
        let align = size.clamp(1, 8).next_power_of_two().min(8);
        max_align = max_align.max(align);
        let rem = offset % align;
        if rem != 0 {
            offset = offset.saturating_add(align - rem);
        }
        offset = offset.saturating_add(size);
    }
    let rem = offset % max_align;
    if rem != 0 {
        offset = offset.saturating_add(max_align - rem);
    }
    offset
}

/// Finds non-parameter, non-capture Copy locals whose sole write in `f` is
/// `local = ConstRef(cid)` and which are never mutated, sliced into a non-const
/// view, or address-taken.
///
/// Emitting reads of such locals directly against the `static const` C symbol
/// eliminates stack zero-initialization and whole-table copies before indexing
/// (e.g. `_t65 = denim_c_LEN_EXTRA; _t64 = _t65.data[i]` -> `denim_c_LEN_EXTRA.data[i]`).
pub(super) fn compute_const_ref_aliases(f: &MirFn) -> HashMap<MirLocalId, ConstId> {
    let mut candidate: HashMap<MirLocalId, ConstId> = HashMap::new();
    let mut bad = HashSet::new();
    for cap in &f.closure_captures {
        bad.insert(cap.local);
    }
    for loc in &f.locals {
        if loc.is_param {
            bad.insert(loc.id);
        }
    }
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            if let MirStmt::Assign { place, rvalue, .. } = stmt {
                if place.projections.is_empty()
                    && let PlaceBase::Local(id) = place.base
                    && let Rvalue::Use(Operand::ConstRef(cid)) = rvalue.as_ref()
                {
                    if candidate.insert(id, *cid).is_some() {
                        bad.insert(id);
                    }
                    continue;
                }
                mark_place_root(place, &mut bad);
                visit_rvalue_for_disqualified(rvalue, &mut bad);
            } else {
                visit_stmt_for_disqualified(stmt, &mut bad);
            }
        }
        match &bb.terminator {
            Terminator::Return(Some(op)) | Terminator::Branch { cond: op, .. } => {
                visit_operand_for_addr(op, &mut bad);
            }
            Terminator::Return(None) | Terminator::Goto(_) | Terminator::Unreachable => {}
        }
    }
    candidate.retain(|id, _| !bad.contains(id));
    candidate
}

/// Collects every local whose root appears in a write, mutable address-of,
/// view/slice creation, or non-const helper call inside `f`.
fn collect_disqualified_const_ptr_locals(f: &MirFn) -> HashSet<MirLocalId> {
    let mut bad = HashSet::new();
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            visit_stmt_for_disqualified(stmt, &mut bad);
        }
        match &bb.terminator {
            Terminator::Return(Some(op)) | Terminator::Branch { cond: op, .. } => {
                visit_operand_for_addr(op, &mut bad);
            }
            Terminator::Return(None) | Terminator::Goto(_) | Terminator::Unreachable => {}
        }
    }
    bad
}

fn mark_place_root(place: &Place, bad: &mut HashSet<MirLocalId>) {
    if let PlaceBase::Local(id) = place.base {
        bad.insert(id);
    }
    for proj in &place.projections {
        if let denim_mir::Projection::Index { index, .. } = proj {
            visit_operand_for_addr(index, bad);
        }
    }
}

fn visit_operand_for_addr(op: &Operand, bad: &mut HashSet<MirLocalId>) {
    match op {
        Operand::AddrOf(place) | Operand::Move(place) => mark_place_root(place, bad),
        Operand::Copy(place) => {
            for proj in &place.projections {
                if let denim_mir::Projection::Index { index, .. } = proj {
                    visit_operand_for_addr(index, bad);
                }
            }
        }
        Operand::ConstInt(_, _)
        | Operand::ConstIntLimit { .. }
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => {}
    }
}

fn visit_stmt_for_disqualified(stmt: &MirStmt, bad: &mut HashSet<MirLocalId>) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            mark_place_root(place, bad);
            visit_rvalue_for_disqualified(rvalue, bad);
        }
        MirStmt::Call { dest, args, .. } | MirStmt::ConceptCall { dest, args, .. } => {
            if let Some(p) = dest {
                mark_place_root(p, bad);
            }
            for a in args {
                visit_operand_for_addr(a, bad);
            }
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            if let Some(p) = dest {
                mark_place_root(p, bad);
            }
            visit_operand_for_addr(callee, bad);
            for a in args {
                visit_operand_for_addr(a, bad);
            }
        }
        MirStmt::ListPush { place, value, .. }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            mark_place_root(place, bad);
            visit_operand_for_addr(value, bad);
        }
        MirStmt::ListInsert {
            place,
            index,
            value,
            ..
        } => {
            mark_place_root(place, bad);
            visit_operand_for_addr(index, bad);
            visit_operand_for_addr(value, bad);
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            mark_place_root(place, bad);
            visit_operand_for_addr(new_len, bad);
        }
        MirStmt::ListReserve { place, cap, .. } => {
            mark_place_root(place, bad);
            visit_operand_for_addr(cap, bad);
        }
        MirStmt::Swap { a, b, .. } => {
            mark_place_root(a, bad);
            mark_place_root(b, bad);
        }
        MirStmt::ListClear { place, .. } | MirStmt::Drop { place, .. } => {
            mark_place_root(place, bad);
        }
        MirStmt::Check { fact, .. } => visit_check_for_addr(fact, bad),
        MirStmt::ContextPush { value, .. } => visit_operand_for_addr(value, bad),
        MirStmt::RawWrite { ptr, value, .. } => {
            visit_operand_for_addr(ptr, bad);
            visit_operand_for_addr(value, bad);
        }
        MirStmt::Print { parts, .. } => {
            for p in parts {
                if let denim_mir::MirPrintPart::Value { operand, .. } = p {
                    visit_operand_for_addr(operand, bad);
                }
            }
        }
        MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::RefMakeMutEnd { .. }
        | MirStmt::LiveEnd { .. }
        | MirStmt::ContextPop { .. } => {}
    }
}

fn visit_rvalue_for_disqualified(rv: &Rvalue, bad: &mut HashSet<MirLocalId>) {
    rv.visit_operands(|op| visit_operand_for_addr(op, bad));
    match rv {
        // Read-only place uses that never take a non-const pointer:
        Rvalue::Len { place, .. }
        | Rvalue::ReadString(place)
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload {
            place,
            move_out: false,
            ..
        } => {
            for proj in &place.projections {
                if let denim_mir::Projection::Index { index, .. } = proj {
                    visit_operand_for_addr(index, bad);
                }
            }
        }
        // Any other place-taking Rvalue may take a non-const pointer or mutate:
        Rvalue::ArrayToView { place, .. }
        | Rvalue::ViewAddrOf { place, .. }
        | Rvalue::Slice { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::Replace { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::ListTryPush { place, .. }
        | Rvalue::ListTryInsert { place, .. }
        | Rvalue::ListTryReserve { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::CloneIn { place, .. }
        | Rvalue::TryCloneIn { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::RefMakeMut { place, .. }
        | Rvalue::RefTryMakeMut { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::AtomicAdd { place, .. }
        | Rvalue::AtomicCompareExchange { place, .. }
        | Rvalue::LockGet { place, .. }
        | Rvalue::LockReplace { place, .. }
        | Rvalue::ReadPayload {
            place,
            move_out: true,
            ..
        } => mark_place_root(place, bad),
        Rvalue::Use(_)
        | Rvalue::ConstFloat { .. }
        | Rvalue::Unary { .. }
        | Rvalue::Binary { .. }
        | Rvalue::Widen { .. }
        | Rvalue::Convert { .. }
        | Rvalue::IntFits { .. }
        | Rvalue::ArrayLit { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::StructLit { .. }
        | Rvalue::EnumLit { .. }
        | Rvalue::OptionSome(_)
        | Rvalue::OptionNone
        | Rvalue::ResultOk(_)
        | Rvalue::ResultErr(_)
        | Rvalue::ListZero { .. }
        | Rvalue::ListLit { .. }
        | Rvalue::RefNew { .. }
        | Rvalue::RefTryNew { .. }
        | Rvalue::RefSame { .. }
        | Rvalue::PtrSame { .. }
        | Rvalue::AtomicNew { .. }
        | Rvalue::LockNew { .. }
        | Rvalue::StdIntrinsic { .. }
        | Rvalue::MakeClosure { .. }
        | Rvalue::Format { .. }
        | Rvalue::SizeOf(_)
        | Rvalue::AlignOf(_)
        | Rvalue::RawRead { .. }
        | Rvalue::RawSlice { .. }
        | Rvalue::PtrCast { .. } => {}
    }
}

fn visit_check_for_addr(fact: &CheckFact, bad: &mut HashSet<MirLocalId>) {
    for op in fact.operands() {
        visit_operand_for_addr(op, bad);
    }
    if let CheckFact::Panic { parts } | CheckFact::Assert { message: parts, .. } = fact {
        for p in parts {
            if let denim_mir::MirPrintPart::Value { operand, .. } = p {
                visit_operand_for_addr(operand, bad);
            }
        }
    }
}

/// Parameters and `mut self` struct fields whose `{data, len}` header is never modified or
/// passed by mutable pointer inside `f`, so `cgen` can copy the header into a stack local
/// at function entry and avoid reloading `data` on every element write.
pub(super) struct LocalContainerCopies {
    pub(super) view_params: Vec<MirLocalId>,
    pub(super) field_containers: Vec<(MirLocalId, usize)>,
}

pub(super) fn compute_local_container_copies(
    mir: &MirModule,
    f: &MirFn,
    live_locals: &HashSet<MirLocalId>,
    captures: &HashMap<MirLocalId, usize>,
) -> LocalContainerCopies {
    let mut cand_views: HashSet<MirLocalId> = HashSet::new();
    let mut cand_struct_params: HashMap<MirLocalId, StructId> = HashMap::new();
    for &pid in &f.params {
        if !live_locals.contains(&pid) || captures.contains_key(&pid) {
            continue;
        }
        if let MirType::Ptr(inner) = &f.locals[pid.0].ty {
            match inner.as_ref() {
                MirType::View { .. } | MirType::List { .. } => {
                    cand_views.insert(pid);
                }
                MirType::Struct(sid) => {
                    let has_container = mir.structs[sid.0]
                        .fields
                        .iter()
                        .any(|fld| matches!(fld.ty, MirType::List { .. } | MirType::View { .. }));
                    if has_container {
                        cand_struct_params.insert(pid, *sid);
                    }
                }
                _ => {}
            }
        }
    }
    if cand_views.is_empty() && cand_struct_params.is_empty() {
        return LocalContainerCopies {
            view_params: Vec::new(),
            field_containers: Vec::new(),
        };
    }

    let mut bad_params: HashSet<MirLocalId> = HashSet::new();
    let mut bad_fields: HashSet<(MirLocalId, usize)> = HashSet::new();
    let mut used_fields: HashSet<(MirLocalId, usize)> = HashSet::new();

    for blk in &f.blocks {
        for stmt in &blk.stmts {
            visit_stmt_for_container_copies(
                stmt,
                &cand_struct_params,
                &mut bad_params,
                &mut bad_fields,
                &mut used_fields,
            );
        }
        match &blk.terminator {
            Terminator::Return(Some(op)) => {
                visit_operand_for_container_copies(
                    op,
                    &cand_struct_params,
                    &mut bad_params,
                    &mut bad_fields,
                    &mut used_fields,
                );
            }
            Terminator::Branch { cond, .. } => {
                visit_operand_for_container_copies(
                    cond,
                    &cand_struct_params,
                    &mut bad_params,
                    &mut bad_fields,
                    &mut used_fields,
                );
            }
            Terminator::Return(None) | Terminator::Goto(_) | Terminator::Unreachable => {}
        }
    }

    let view_params: Vec<MirLocalId> = f
        .params
        .iter()
        .copied()
        .filter(|pid| cand_views.contains(pid) && !bad_params.contains(pid))
        .collect();

    let mut field_containers = Vec::new();
    for &pid in &f.params {
        if bad_params.contains(&pid) {
            continue;
        }
        let Some(&sid) = cand_struct_params.get(&pid) else {
            continue;
        };
        for (fidx, fld) in mir.structs[sid.0].fields.iter().enumerate() {
            if matches!(fld.ty, MirType::List { .. } | MirType::View { .. })
                && used_fields.contains(&(pid, fidx))
                && !bad_fields.contains(&(pid, fidx))
            {
                field_containers.push((pid, fidx));
            }
        }
    }

    LocalContainerCopies {
        view_params,
        field_containers,
    }
}

fn note_place_read(
    place: &Place,
    cand_structs: &HashMap<MirLocalId, StructId>,
    bad_params: &mut HashSet<MirLocalId>,
    bad_fields: &mut HashSet<(MirLocalId, usize)>,
    used_fields: &mut HashSet<(MirLocalId, usize)>,
) {
    match place.base {
        PlaceBase::Local(id) => {
            bad_params.insert(id);
        }
        PlaceBase::Deref(id) => {
            if cand_structs.contains_key(&id)
                && let Some(denim_mir::Projection::Field { field_idx, .. }) =
                    place.projections.first()
            {
                used_fields.insert((id, *field_idx));
            }
        }
        PlaceBase::Global(_) => {}
    }
    for proj in &place.projections {
        if let denim_mir::Projection::Index { index, .. } = proj {
            visit_operand_for_container_copies(
                index,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
        }
    }
}

fn note_place_header_mut(
    place: &Place,
    cand_structs: &HashMap<MirLocalId, StructId>,
    bad_params: &mut HashSet<MirLocalId>,
    bad_fields: &mut HashSet<(MirLocalId, usize)>,
    used_fields: &mut HashSet<(MirLocalId, usize)>,
) {
    note_place_read(place, cand_structs, bad_params, bad_fields, used_fields);
    if let PlaceBase::Deref(id) = place.base {
        if place.projections.is_empty() {
            bad_params.insert(id);
        } else if place.projections.len() == 1
            && let denim_mir::Projection::Field { field_idx, .. } = place.projections[0]
        {
            bad_fields.insert((id, field_idx));
        }
    }
}

fn visit_operand_for_container_copies(
    op: &Operand,
    cand_structs: &HashMap<MirLocalId, StructId>,
    bad_params: &mut HashSet<MirLocalId>,
    bad_fields: &mut HashSet<(MirLocalId, usize)>,
    used_fields: &mut HashSet<(MirLocalId, usize)>,
) {
    match op {
        Operand::Copy(p) => note_place_read(p, cand_structs, bad_params, bad_fields, used_fields),
        Operand::Move(p) => {
            note_place_header_mut(p, cand_structs, bad_params, bad_fields, used_fields)
        }
        _ => {}
    }
}

fn visit_rvalue_for_container_copies(
    rvalue: &Rvalue,
    cand_structs: &HashMap<MirLocalId, StructId>,
    bad_params: &mut HashSet<MirLocalId>,
    bad_fields: &mut HashSet<(MirLocalId, usize)>,
    used_fields: &mut HashSet<(MirLocalId, usize)>,
) {
    rvalue.visit_operands(|op| {
        visit_operand_for_container_copies(op, cand_structs, bad_params, bad_fields, used_fields)
    });
    match rvalue {
        Rvalue::Len { place, .. }
        | Rvalue::ReadString(place)
        | Rvalue::ReadTag(place)
        | Rvalue::Slice { place, .. }
        | Rvalue::ListToView { place, .. }
        | Rvalue::ArrayToView { place, .. }
        | Rvalue::ReadPayload {
            place,
            move_out: false,
            ..
        } => {
            note_place_read(place, cand_structs, bad_params, bad_fields, used_fields);
        }
        Rvalue::ViewAddrOf { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ListPop { place, .. }
        | Rvalue::Replace { place, .. }
        | Rvalue::ListClone { place, .. }
        | Rvalue::ListTryClone { place, .. }
        | Rvalue::ListTryPush { place, .. }
        | Rvalue::ListTryInsert { place, .. }
        | Rvalue::ListTryReserve { place, .. }
        | Rvalue::RefClone { place, .. }
        | Rvalue::ValueClone { place, .. }
        | Rvalue::ValueTryClone { place, .. }
        | Rvalue::CloneIn { place, .. }
        | Rvalue::TryCloneIn { place, .. }
        | Rvalue::RefGet { place, .. }
        | Rvalue::RefMakeMut { place, .. }
        | Rvalue::RefTryMakeMut { place, .. }
        | Rvalue::WeakNew { place, .. }
        | Rvalue::WeakUpgrade { place, .. }
        | Rvalue::WeakClone { place, .. }
        | Rvalue::AtomicLoad { place, .. }
        | Rvalue::AtomicAdd { place, .. }
        | Rvalue::AtomicCompareExchange { place, .. }
        | Rvalue::LockGet { place, .. }
        | Rvalue::LockReplace { place, .. }
        | Rvalue::ReadPayload {
            place,
            move_out: true,
            ..
        } => {
            note_place_header_mut(place, cand_structs, bad_params, bad_fields, used_fields);
        }
        _ => {}
    }
}

fn visit_stmt_for_container_copies(
    stmt: &MirStmt,
    cand_structs: &HashMap<MirLocalId, StructId>,
    bad_params: &mut HashSet<MirLocalId>,
    bad_fields: &mut HashSet<(MirLocalId, usize)>,
    used_fields: &mut HashSet<(MirLocalId, usize)>,
) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            note_place_header_mut(place, cand_structs, bad_params, bad_fields, used_fields);
            visit_rvalue_for_container_copies(
                rvalue,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
        }
        MirStmt::Call { dest, args, .. } | MirStmt::ConceptCall { dest, args, .. } => {
            if let Some(p) = dest {
                note_place_header_mut(p, cand_structs, bad_params, bad_fields, used_fields);
            }
            for a in args {
                visit_operand_for_container_copies(
                    a,
                    cand_structs,
                    bad_params,
                    bad_fields,
                    used_fields,
                );
            }
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            if let Some(p) = dest {
                note_place_header_mut(p, cand_structs, bad_params, bad_fields, used_fields);
            }
            visit_operand_for_container_copies(
                callee,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
            for a in args {
                visit_operand_for_container_copies(
                    a,
                    cand_structs,
                    bad_params,
                    bad_fields,
                    used_fields,
                );
            }
        }
        MirStmt::ListPush { place, value, .. }
        | MirStmt::AtomicStore { place, value, .. }
        | MirStmt::LockSet { place, value, .. } => {
            note_place_header_mut(place, cand_structs, bad_params, bad_fields, used_fields);
            visit_operand_for_container_copies(
                value,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
        }
        MirStmt::ListInsert {
            place,
            index,
            value,
            ..
        } => {
            note_place_header_mut(place, cand_structs, bad_params, bad_fields, used_fields);
            visit_operand_for_container_copies(
                index,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
            visit_operand_for_container_copies(
                value,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
        }
        MirStmt::ListTruncate { place, new_len, .. } => {
            note_place_header_mut(place, cand_structs, bad_params, bad_fields, used_fields);
            visit_operand_for_container_copies(
                new_len,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
        }
        MirStmt::ListReserve { place, cap, .. } => {
            note_place_header_mut(place, cand_structs, bad_params, bad_fields, used_fields);
            visit_operand_for_container_copies(
                cap,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
        }
        MirStmt::Swap { a, b, .. } => {
            note_place_header_mut(a, cand_structs, bad_params, bad_fields, used_fields);
            note_place_header_mut(b, cand_structs, bad_params, bad_fields, used_fields);
        }
        MirStmt::ListClear { place, .. } | MirStmt::Drop { place, .. } => {
            note_place_header_mut(place, cand_structs, bad_params, bad_fields, used_fields);
        }
        MirStmt::Check { fact, .. } => {
            for op in fact.operands() {
                visit_operand_for_container_copies(
                    op,
                    cand_structs,
                    bad_params,
                    bad_fields,
                    used_fields,
                );
            }
            if let CheckFact::Panic { parts } | CheckFact::Assert { message: parts, .. } =
                fact.as_ref()
            {
                for p in parts {
                    if let denim_mir::MirPrintPart::Value { operand, .. } = p {
                        visit_operand_for_container_copies(
                            operand,
                            cand_structs,
                            bad_params,
                            bad_fields,
                            used_fields,
                        );
                    }
                }
            }
        }
        MirStmt::ContextPush { value, .. } => {
            visit_operand_for_container_copies(
                value,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
        }
        MirStmt::RawWrite { ptr, value, .. } => {
            visit_operand_for_container_copies(
                ptr,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
            visit_operand_for_container_copies(
                value,
                cand_structs,
                bad_params,
                bad_fields,
                used_fields,
            );
        }
        MirStmt::Print { parts, .. } => {
            for p in parts {
                if let denim_mir::MirPrintPart::Value { operand, .. } = p {
                    visit_operand_for_container_copies(
                        operand,
                        cand_structs,
                        bad_params,
                        bad_fields,
                        used_fields,
                    );
                }
            }
        }
        MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::RefMakeMutEnd { .. }
        | MirStmt::LiveEnd { .. }
        | MirStmt::ContextPop { .. } => {}
    }
}
