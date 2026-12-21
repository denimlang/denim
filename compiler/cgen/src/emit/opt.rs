//! Local C11 codegen optimizations that preserve exact Denim MIR semantics.
//!
//! All passes here live strictly inside `denim-cgen` so MIR and the trusted
//! core (`check/`, `prove/`, `certify/`) stay unchanged.

use std::collections::{HashMap, HashSet};

use denim_mir::{
    CheckFact, MirFn, MirLocalId, MirModule, MirStmt, MirType, Operand, ParamMode, Place,
    PlaceBase, Rvalue, Terminator,
};
use denim_sema::{ConstId, IntKind, StructId};

/// Minimum estimated struct size (in bytes) to pass a read-only Copy struct
/// parameter as `const T *` instead of copying it by value.
///
/// On 64-bit ABIs (AAPCS64 / System V AMD64), structs up to 16 bytes pass in
/// two registers, while larger structs copy on the stack or via hidden pointer.
const CONST_PTR_PARAM_MIN_BYTES: usize = 17;

/// Returns true if a return value of `ty` may borrow from a parameter (either
/// via a view/`Ptr` type or via a borrowed `string` such as `bytes.to_str`).
pub(super) fn fn_ret_may_borrow(mir: &MirModule, ty: &MirType) -> bool {
    mir.ty_may_borrow(ty)
}

/// Returns true when a read-only struct or array parameter must be passed by
/// `const T *` so any returned view or `Ptr` points into the caller's value
/// rather than a dead callee parameter copy.
///
/// Depends solely on the function signature (`mode`, `param_ty`, `ret_ty`), so
/// direct calls, methods, generics, closures, `fn` values, and thunks agree on
/// the exact same C11 ABI.
pub(super) fn param_passes_by_borrow_ptr(
    mir: &MirModule,
    mode: ParamMode,
    param_ty: &MirType,
    ret_ty: &MirType,
) -> bool {
    mode == ParamMode::Read
        && matches!(param_ty, MirType::Struct(_) | MirType::Array { .. })
        && fn_ret_may_borrow(mir, ret_ty)
}

/// Computes, for every `MirFn` in `mir`, which parameters pass by `const T *`.
///
/// Two disjoint reasons qualify a parameter:
/// - **Borrow-preserving ABI** (`param_passes_by_borrow_ptr`): any `Read`
///   struct or fixed-array parameter of a function/closure whose return type
///   may borrow (`[]T`, `Ptr[T]`, `string`, or an `Option`/`Result`/struct/enum
///   containing one). Passing by `const T *` guarantees returned views point
///   into the caller's storage instead of a dead callee stack frame.
/// - **Copy-elision optimization** (`!f.is_closure`): read-only Copy structs
///   >= 17 bytes whose parameter is never mutated or address-taken.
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
                .map(|(i, &pid)| {
                    let loc = &f.locals[pid.0];
                    let mode = f.param_modes.get(i).copied().unwrap_or(ParamMode::Read);
                    if param_passes_by_borrow_ptr(mir, mode, &loc.ty, &f.return_type) {
                        return true;
                    }
                    !f.is_closure
                        && matches!(loc.ty, MirType::Struct(_))
                        && !mir.needs_drop(&loc.ty)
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
        },
        MirType::Float(denim_sema::FloatKind::F32) => 4,
        MirType::Float(denim_sema::FloatKind::F64) => 8,
        MirType::Ptr(_)
        | MirType::ViewPtr { .. }
        | MirType::Ref { .. }
        | MirType::Weak { .. }
        | MirType::Atomic { .. }
        | MirType::Lock { .. }
        | MirType::Cap(_) => 8,
        MirType::View { .. } => 16,
        MirType::String | MirType::Fn { .. } => 24,
        MirType::List { .. } => 32,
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
        MirStmt::Print { parts, .. } => {
            for p in parts {
                if let denim_mir::MirPrintPart::Value { operand, .. } = p {
                    visit_operand_for_addr(operand, bad);
                }
            }
        }
        MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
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
        | Rvalue::TryListLit { .. }
        | Rvalue::RefNew { .. }
        | Rvalue::RefTryNew { .. }
        | Rvalue::RefSame { .. }
        | Rvalue::PtrSame { .. }
        | Rvalue::AtomicNew { .. }
        | Rvalue::LockNew { .. }
        | Rvalue::StdIntrinsic { .. }
        | Rvalue::MakeClosure { .. }
        | Rvalue::Format { .. } => {}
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
