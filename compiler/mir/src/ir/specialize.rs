//! Specialization of `[T: Int]` generic MIR templates across trapping integer types.

use denim_sema::{ConceptBound, IntKind, Span, TypeParamId};

use super::{
    CheckFact, CheckKind, MirFn, MirPrintPart, MirStmt, MirType, Operand, Place, Projection,
    Rvalue, Terminator,
};

/// Returns all `TypeParamId`s on `func` bounded by built-in `Int`.
#[must_use]
pub fn int_bound_type_params(func: &MirFn) -> Vec<(TypeParamId, String)> {
    func.type_params
        .iter()
        .filter(|tp| tp.bound == Some(ConceptBound::Int))
        .map(|tp| (tp.id, tp.name.clone()))
        .collect()
}

/// Generates all trapping `IntKind` assignments for a function's `[T: Int]` parameters.
/// Uses `i8` first so narrow-width failures surface cleanly with `when T is i8`.
#[must_use]
pub fn int_kind_specializations(
    params: &[(TypeParamId, String)],
) -> Vec<Vec<(TypeParamId, IntKind)>> {
    if params.is_empty() {
        return Vec::new();
    }
    const ORDER: [IntKind; 9] = [
        IntKind::I8,
        IntKind::I16,
        IntKind::I32,
        IntKind::I64,
        IntKind::Int,
        IntKind::U8,
        IntKind::U16,
        IntKind::U32,
        IntKind::U64,
    ];
    let mut combos: Vec<Vec<(TypeParamId, IntKind)>> = vec![Vec::new()];
    for &(tp_id, _) in params {
        let mut next = Vec::with_capacity(combos.len() * ORDER.len());
        for prefix in &combos {
            for &k in &ORDER {
                let mut item = prefix.clone();
                item.push((tp_id, k));
                next.push(item);
            }
        }
        combos = next;
    }
    combos
}

/// Key matching a check in a generic template with the corresponding check in a copy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TemplateCheckKey {
    Indexed(Span, CheckKind, u32),
    RuleInvariant { call_span: Span, rule_span: Span },
}

/// Collects `(bb_idx, stmt_idx, TemplateCheckKey)` for template-originated checks in `func`.
#[must_use]
pub fn collect_template_check_keys(func: &MirFn) -> Vec<(usize, usize, TemplateCheckKey)> {
    use super::AssertOrigin;
    use std::collections::HashMap;
    let mut counts: HashMap<(Span, CheckKind), u32> = HashMap::new();
    let mut out = Vec::new();
    for (bi, bb) in func.blocks.iter().enumerate() {
        for (si, stmt) in bb.stmts.iter().enumerate() {
            let MirStmt::Check {
                kind,
                span,
                fact,
                template_check_idx,
                ..
            } = stmt
            else {
                continue;
            };
            if let CheckFact::Assert {
                origin:
                    AssertOrigin::StructInvariant { rule_span, .. }
                    | AssertOrigin::ElemRule { rule_span },
                ..
            } = fact.as_ref()
                && (template_check_idx.is_some()
                    || func.is_generic_template
                    || func.instantiated_from.is_some())
            {
                out.push((
                    bi,
                    si,
                    TemplateCheckKey::RuleInvariant {
                        call_span: *span,
                        rule_span: *rule_span,
                    },
                ));
                continue;
            }
            if template_check_idx.is_some() {
                let occ = counts.entry((*span, *kind)).or_insert(0);
                let key = TemplateCheckKey::Indexed(*span, *kind, *occ);
                *occ += 1;
                out.push((bi, si, key));
            }
        }
    }
    out
}

/// Clones `func` with each `(TypeParamId, IntKind)` in `mapping` substituted concretely.
#[must_use]
pub fn specialize_fn_for_int_kinds(func: &MirFn, mapping: &[(TypeParamId, IntKind)]) -> MirFn {
    let mut out = func.clone();
    out.is_generic_template = false;
    let ret_tp_kind = match out.return_type {
        MirType::TypeParam { id, .. } => lookup_kind(mapping, id),
        _ => None,
    };

    for bb in &mut out.blocks {
        for stmt in &mut bb.stmts {
            specialize_stmt(stmt, mapping);
        }
        specialize_terminator(&mut bb.terminator, ret_tp_kind, mapping);
    }

    for loc in &mut out.locals {
        subst_mir_type(&mut loc.ty, mapping);
        if let Some(ref mut rule) = loc.elem_rule {
            subst_elem_rule(rule, mapping);
        }
    }
    subst_mir_type(&mut out.return_type, mapping);
    if let Some(ref mut rule) = out.return_elem_rule {
        subst_elem_rule(rule, mapping);
    }
    for cap in &mut out.closure_captures {
        subst_mir_type(&mut cap.ty, mapping);
    }
    out
}

fn subst_elem_rule(rule: &mut super::MirElemRule, mapping: &[(TypeParamId, IntKind)]) {
    let subst_bound = |b: &mut super::MirRuleBound| {
        if let super::MirRuleBound::Place(p) = b {
            subst_place(p, mapping);
        }
    };
    match rule {
        super::MirElemRule::Range { lo, hi, .. } => {
            subst_bound(lo);
            subst_bound(hi);
        }
        super::MirElemRule::Cmp { rhs, .. } => subst_bound(rhs),
        super::MirElemRule::Nested { inner, .. } => subst_elem_rule(inner, mapping),
    }
}

fn lookup_kind(mapping: &[(TypeParamId, IntKind)], id: TypeParamId) -> Option<IntKind> {
    mapping.iter().find_map(|&(tp, k)| (tp == id).then_some(k))
}

fn place_tp_kind(place: &Place, mapping: &[(TypeParamId, IntKind)]) -> Option<IntKind> {
    match place.ty {
        MirType::TypeParam { id, .. } => lookup_kind(mapping, id),
        _ => None,
    }
}

fn operand_tp_kind(op: &Operand, mapping: &[(TypeParamId, IntKind)]) -> Option<IntKind> {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => place_tp_kind(p, mapping),
        _ => None,
    }
}

fn subst_const_int(op: &mut Operand, k: IntKind) {
    if let Operand::ConstInt(v, _) = op {
        *op = Operand::ConstInt(*v, k);
    }
}

fn subst_mir_type(ty: &mut MirType, mapping: &[(TypeParamId, IntKind)]) {
    match ty {
        MirType::TypeParam { id, .. } => {
            if let Some(k) = lookup_kind(mapping, *id) {
                *ty = MirType::Int(k);
            }
        }
        MirType::Array { elem, .. }
        | MirType::View { elem }
        | MirType::List { elem }
        | MirType::Ref { inner: elem }
        | MirType::Weak { inner: elem }
        | MirType::Atomic { inner: elem }
        | MirType::Lock { inner: elem }
        | MirType::Option(elem)
        | MirType::Ptr(elem)
        | MirType::ViewPtr { inner: elem, .. }
        | MirType::RawPtr(elem)
        | MirType::RawMutPtr(elem) => subst_mir_type(elem, mapping),
        MirType::Result { ok: a, err: b } => {
            subst_mir_type(a, mapping);
            subst_mir_type(b, mapping);
        }
        MirType::Fn { params, ret, .. } => {
            for p in params {
                subst_mir_type(&mut p.ty, mapping);
            }
            subst_mir_type(ret, mapping);
        }
        MirType::Int(_)
        | MirType::Float(_)
        | MirType::Bool
        | MirType::String
        | MirType::Void
        | MirType::Struct(_)
        | MirType::Enum(_)
        | MirType::Cap(_) => {}
    }
}

fn subst_place(place: &mut Place, mapping: &[(TypeParamId, IntKind)]) {
    subst_mir_type(&mut place.ty, mapping);
    for proj in &mut place.projections {
        if let Projection::Index { index, .. } = proj {
            subst_operand(index, mapping);
        }
    }
}

fn subst_operand(op: &mut Operand, mapping: &[(TypeParamId, IntKind)]) {
    match op {
        Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p) => subst_place(p, mapping),
        Operand::ConstIntLimit {
            is_max,
            type_param: Some(tp_id),
        } => {
            if let Some(k) = lookup_kind(mapping, *tp_id) {
                if k == IntKind::Int {
                    *op = Operand::ConstIntLimit {
                        is_max: *is_max,
                        type_param: None,
                    };
                } else {
                    let v = if *is_max {
                        k.max_value()
                    } else {
                        k.min_value()
                    };
                    *op = Operand::ConstInt(v, k);
                }
            }
        }
        Operand::ConstInt(..)
        | Operand::ConstIntLimit {
            type_param: None, ..
        }
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_)
        | Operand::FnRef(_) => {}
    }
}

fn specialize_stmt(stmt: &mut MirStmt, mapping: &[(TypeParamId, IntKind)]) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            let dest_k = place_tp_kind(place, mapping);
            specialize_rvalue(rvalue, dest_k, mapping);
            subst_place(place, mapping);
        }
        MirStmt::Check { fact, .. } => specialize_check_fact(fact, mapping),
        MirStmt::Call { dest, args, .. } | MirStmt::ConceptCall { dest, args, .. } => {
            if let Some(d) = dest {
                subst_place(d, mapping);
            }
            for a in args {
                subst_operand(a, mapping);
            }
        }
        MirStmt::CallIndirect {
            dest,
            callee,
            args,
            ret_ty,
            ..
        } => {
            if let Some(d) = dest {
                subst_place(d, mapping);
            }
            subst_operand(callee, mapping);
            for a in args {
                subst_operand(a, mapping);
            }
            subst_mir_type(ret_ty, mapping);
        }
        MirStmt::ListPush {
            place,
            elem_ty,
            value,
            ..
        }
        | MirStmt::ListInsert {
            place,
            elem_ty,
            value,
            ..
        } => {
            if let MirType::TypeParam { id, .. } = elem_ty
                && let Some(k) = lookup_kind(mapping, *id)
            {
                subst_const_int(value, k);
            }
            subst_place(place, mapping);
            subst_mir_type(elem_ty, mapping);
            subst_operand(value, mapping);
            if let MirStmt::ListInsert { index, .. } = stmt {
                subst_operand(index, mapping);
            }
        }
        MirStmt::ListClear { place, elem_ty, .. }
        | MirStmt::ListTruncate { place, elem_ty, .. }
        | MirStmt::ListReserve { place, elem_ty, .. } => {
            subst_place(place, mapping);
            subst_mir_type(elem_ty, mapping);
        }
        MirStmt::Swap { a, b, ty, .. } => {
            subst_place(a, mapping);
            subst_place(b, mapping);
            subst_mir_type(ty, mapping);
        }
        MirStmt::AtomicStore { place, value, .. } => {
            subst_place(place, mapping);
            subst_operand(value, mapping);
        }
        MirStmt::LockSet {
            place,
            inner_ty,
            value,
            ..
        } => {
            subst_place(place, mapping);
            subst_mir_type(inner_ty, mapping);
            subst_operand(value, mapping);
        }
        MirStmt::Drop { place, ty } => {
            subst_place(place, mapping);
            subst_mir_type(ty, mapping);
        }
        MirStmt::LoanStart { target, .. } => subst_place(target, mapping),
        MirStmt::ContextPush { value, .. } => subst_operand(value, mapping),
        MirStmt::Print { parts, .. } => {
            for p in parts {
                if let MirPrintPart::Value { operand, ty, .. } = p {
                    subst_operand(operand, mapping);
                    subst_mir_type(ty, mapping);
                }
            }
        }
        MirStmt::RefMakeMutEnd { value } => subst_operand(value, mapping),
        MirStmt::RawWrite { ptr, value, ty, .. } => {
            subst_operand(ptr, mapping);
            subst_operand(value, mapping);
            subst_mir_type(ty, mapping);
        }
        MirStmt::LoanEnd(_) | MirStmt::LiveEnd { .. } | MirStmt::ContextPop { .. } => {}
    }
}

fn specialize_rvalue(rv: &mut Rvalue, dest_k: Option<IntKind>, mapping: &[(TypeParamId, IntKind)]) {
    match rv {
        Rvalue::Use(op) => {
            if let Some(k) = dest_k {
                subst_const_int(op, k);
            }
            subst_operand(op, mapping);
        }
        Rvalue::Unary { operand, ty, .. } => {
            let k = match ty {
                MirType::TypeParam { id, .. } => lookup_kind(mapping, *id),
                _ => dest_k,
            };
            if let Some(k) = k {
                subst_const_int(operand, k);
            }
            subst_operand(operand, mapping);
            subst_mir_type(ty, mapping);
        }
        Rvalue::Binary {
            lhs,
            rhs,
            operand_ty,
            result_ty,
            ..
        } => {
            if let MirType::TypeParam { id, .. } = operand_ty
                && let Some(k) = lookup_kind(mapping, *id)
            {
                subst_const_int(lhs, k);
                subst_const_int(rhs, k);
            }
            subst_operand(lhs, mapping);
            subst_operand(rhs, mapping);
            subst_mir_type(operand_ty, mapping);
            subst_mir_type(result_ty, mapping);
        }
        Rvalue::Widen { operand, .. }
        | Rvalue::Convert { operand, .. }
        | Rvalue::IntFits { operand, .. } => {
            subst_operand(operand, mapping);
        }
        Rvalue::ConstFloat { .. } | Rvalue::OptionNone | Rvalue::ResultOk(None) => {}
        Rvalue::Len { place, .. }
        | Rvalue::ReadTag(place)
        | Rvalue::ReadPayload { place, .. }
        | Rvalue::AddrOfPayload { place, .. }
        | Rvalue::ReadString(place) => subst_place(place, mapping),
        Rvalue::ArrayToView { place, elem_ty, .. }
        | Rvalue::ListToView { place, elem_ty }
        | Rvalue::ListPop { place, elem_ty }
        | Rvalue::ListClone { place, elem_ty }
        | Rvalue::ListTryClone { place, elem_ty, .. }
        | Rvalue::RefClone {
            place,
            inner_ty: elem_ty,
        }
        | Rvalue::RefGet {
            place,
            inner_ty: elem_ty,
        }
        | Rvalue::RefMakeMut {
            place,
            inner_ty: elem_ty,
        }
        | Rvalue::RefTryMakeMut {
            place,
            inner_ty: elem_ty,
            ..
        }
        | Rvalue::WeakNew {
            place,
            inner_ty: elem_ty,
        }
        | Rvalue::WeakUpgrade {
            place,
            inner_ty: elem_ty,
        }
        | Rvalue::WeakClone {
            place,
            inner_ty: elem_ty,
        }
        | Rvalue::LockGet {
            place,
            inner_ty: elem_ty,
        }
        | Rvalue::ValueClone { place, ty: elem_ty }
        | Rvalue::ValueTryClone {
            place, ty: elem_ty, ..
        }
        | Rvalue::CloneIn { place, ty: elem_ty }
        | Rvalue::TryCloneIn {
            place, ty: elem_ty, ..
        } => {
            subst_place(place, mapping);
            subst_mir_type(elem_ty, mapping);
        }
        _ => specialize_rvalue_tail(rv, mapping),
    }
}

fn specialize_rvalue_tail(rv: &mut Rvalue, mapping: &[(TypeParamId, IntKind)]) {
    match rv {
        Rvalue::ListTryPush {
            place,
            elem_ty,
            value,
            ..
        }
        | Rvalue::ListTryInsert {
            place,
            elem_ty,
            value,
            ..
        }
        | Rvalue::ListTryReserve {
            place,
            elem_ty,
            cap: value,
            ..
        }
        | Rvalue::LockReplace {
            place,
            inner_ty: elem_ty,
            value,
        }
        | Rvalue::Replace {
            place,
            ty: elem_ty,
            value,
        } => {
            subst_place(place, mapping);
            subst_mir_type(elem_ty, mapping);
            subst_operand(value, mapping);
            if let Rvalue::ListTryInsert { index, .. } = rv {
                subst_operand(index, mapping);
            }
        }
        Rvalue::AtomicLoad { place, .. } => subst_place(place, mapping),
        Rvalue::AtomicCompareExchange {
            place,
            inner_ty,
            current,
            new,
        } => {
            subst_place(place, mapping);
            subst_mir_type(inner_ty, mapping);
            subst_operand(current, mapping);
            subst_operand(new, mapping);
        }
        Rvalue::AtomicAdd { place, delta, .. } => {
            subst_place(place, mapping);
            subst_operand(delta, mapping);
        }
        Rvalue::RefSame { lhs, rhs, inner_ty } => {
            subst_operand(lhs, mapping);
            subst_operand(rhs, mapping);
            subst_mir_type(inner_ty, mapping);
        }
        Rvalue::ViewAddrOf { place, .. } => {
            subst_place(place, mapping);
        }
        Rvalue::PtrSame { lhs, rhs } => {
            subst_operand(lhs, mapping);
            subst_operand(rhs, mapping);
        }
        Rvalue::Slice {
            place, start, end, ..
        } => {
            subst_place(place, mapping);
            subst_operand(start, mapping);
            subst_operand(end, mapping);
        }
        Rvalue::ArrayLit { elems, elem_ty } | Rvalue::ListLit { elems, elem_ty } => {
            for e in elems {
                subst_operand(e, mapping);
            }
            subst_mir_type(elem_ty, mapping);
        }
        Rvalue::ArrayZero { elem_ty, .. } | Rvalue::ListZero { elem_ty } => {
            subst_mir_type(elem_ty, mapping);
        }
        Rvalue::StructLit { fields, .. } => {
            for (_, op) in fields {
                subst_operand(op, mapping);
            }
        }
        Rvalue::EnumLit { args, .. } | Rvalue::StdIntrinsic { args, .. } => {
            for a in args {
                subst_operand(a, mapping);
            }
        }
        Rvalue::OptionSome(op) | Rvalue::ResultOk(Some(op)) | Rvalue::ResultErr(op) => {
            subst_operand(op, mapping);
        }
        Rvalue::RefNew { value, inner_ty }
        | Rvalue::RefTryNew {
            value, inner_ty, ..
        }
        | Rvalue::LockNew { value, inner_ty } => {
            subst_operand(value, mapping);
            subst_mir_type(inner_ty, mapping);
        }
        Rvalue::AtomicNew { value, .. } => subst_operand(value, mapping),
        Rvalue::MakeClosure { captures, .. } => {
            for c in captures {
                subst_operand(&mut c.operand, mapping);
                subst_place(&mut c.outer_place, mapping);
                subst_mir_type(&mut c.ty, mapping);
            }
        }
        Rvalue::Format { parts, .. } => {
            for p in parts {
                if let MirPrintPart::Value { operand, ty, .. } = p {
                    subst_operand(operand, mapping);
                    subst_mir_type(ty, mapping);
                }
            }
        }
        Rvalue::SizeOf(ty) | Rvalue::AlignOf(ty) => subst_mir_type(ty, mapping),
        Rvalue::RawRead { ptr, ty } => {
            subst_operand(ptr, mapping);
            subst_mir_type(ty, mapping);
        }
        Rvalue::RawSlice {
            ptr, len, elem_ty, ..
        } => {
            subst_operand(ptr, mapping);
            subst_operand(len, mapping);
            subst_mir_type(elem_ty, mapping);
        }
        Rvalue::PtrCast { operand, from, to } => {
            subst_operand(operand, mapping);
            subst_mir_type(from, mapping);
            subst_mir_type(to, mapping);
        }
        _ => {}
    }
}

fn specialize_check_fact(fact: &mut CheckFact, mapping: &[(TypeParamId, IntKind)]) {
    match fact {
        CheckFact::ArithNoOverflow { kind, lhs, rhs, .. }
        | CheckFact::DivNoOverflow { kind, lhs, rhs }
        | CheckFact::ShlNoOverflow { kind, lhs, rhs } => {
            if let Some(k) = operand_tp_kind(lhs, mapping).or_else(|| operand_tp_kind(rhs, mapping))
            {
                *kind = k;
                subst_const_int(lhs, k);
                subst_const_int(rhs, k);
            }
            subst_operand(lhs, mapping);
            subst_operand(rhs, mapping);
        }
        CheckFact::NonZero { kind, divisor, .. } => {
            if let Some(k) = operand_tp_kind(divisor, mapping) {
                *kind = k;
                subst_const_int(divisor, k);
            }
            subst_operand(divisor, mapping);
        }
        CheckFact::ShiftInRange { kind, shift } => {
            if let Some(k) = operand_tp_kind(shift, mapping) {
                *kind = k;
                subst_const_int(shift, k);
            }
            subst_operand(shift, mapping);
        }
        CheckFact::NegNoOverflow { kind, operand } => {
            if let Some(k) = operand_tp_kind(operand, mapping) {
                *kind = k;
                subst_const_int(operand, k);
            }
            subst_operand(operand, mapping);
        }
        CheckFact::InIntRange { value, from, .. } => {
            if let Some(k) = operand_tp_kind(value, mapping) {
                *from = k;
                subst_const_int(value, k);
            }
            subst_operand(value, mapping);
        }
        CheckFact::InBounds { index, len } => {
            subst_operand(index, mapping);
            subst_operand(len, mapping);
        }
        CheckFact::SliceInBounds {
            start, end, len, ..
        } => {
            subst_operand(start, mapping);
            subst_operand(end, mapping);
            subst_operand(len, mapping);
        }
        CheckFact::DisjointRanges {
            a_start,
            a_end,
            b_start,
            b_end,
            ..
        } => {
            subst_operand(a_start, mapping);
            subst_operand(a_end, mapping);
            subst_operand(b_start, mapping);
            subst_operand(b_end, mapping);
        }
        CheckFact::Assert { cond, message, .. } => {
            subst_operand(cond, mapping);
            for p in message {
                if let MirPrintPart::Value { operand, ty, .. } = p {
                    subst_operand(operand, mapping);
                    subst_mir_type(ty, mapping);
                }
            }
        }
        CheckFact::Panic { parts } => {
            for p in parts {
                if let MirPrintPart::Value { operand, ty, .. } = p {
                    subst_operand(operand, mapping);
                    subst_mir_type(ty, mapping);
                }
            }
        }
        CheckFact::StackDepth { .. } => {}
    }
}

fn specialize_terminator(
    term: &mut Terminator,
    ret_tp_kind: Option<IntKind>,
    mapping: &[(TypeParamId, IntKind)],
) {
    match term {
        Terminator::Branch { cond, .. } => subst_operand(cond, mapping),
        Terminator::Return(Some(op)) => {
            if let Some(k) = ret_tp_kind {
                subst_const_int(op, k);
            }
            subst_operand(op, mapping);
        }
        Terminator::Goto(_) | Terminator::Return(None) | Terminator::Unreachable => {}
    }
}
