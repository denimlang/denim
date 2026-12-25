//! What each MIR statement and branch does to the known facts: which it adds and which it forgets.

use std::collections::BTreeSet;

use denim_mir::{
    CheckFact, MirConstInit, MirFn, MirModule, MirStmt, MirType, Operand, Place, PlaceBase,
    Projection, Rvalue, Terminator,
};
use denim_sema::{BinaryOp, IntKind, UnaryOp};

use super::facts::{Affine, FactBank, Ineq, NeFact, int_kind_bounds_ineqs};
use super::goals::{operand_affine, operand_const_int};
use super::summary::{SummaryLookup, apply_call, is_mut_fn_operand};
use super::vars::{BaseVar, ElemIndex, PlacePath, Var, VarLeaf, deref_mir_type, payload_tag};

#[must_use]
pub fn build_entry_bank(func: &MirFn, mir: &MirModule) -> FactBank {
    let mut bank = FactBank::new_for_width(func.int_width);
    for (p_idx, &local_id) in func.params.iter().enumerate() {
        let Some(local) = func.locals.get(local_id.0) else {
            continue;
        };
        let (path, ty) = match &local.ty {
            MirType::Ptr(inner) => (PlacePath::deref(local_id.0), inner.as_ref()),
            other => (PlacePath::local(local_id.0), other),
        };
        bank.add_type_bounds(&path, ty, mir);
        bind_entry_param_snapshots(&mut bank, p_idx, &path, ty, mir, 0);
    }
    bank
}

fn bind_entry_param_snapshots(
    bank: &mut FactBank,
    param_idx: usize,
    path: &PlacePath,
    ty: &MirType,
    mir: &MirModule,
    depth: usize,
) {
    if depth > 16 {
        return;
    }
    match ty {
        MirType::Int(_) | MirType::Bool => {
            let cur = bank.current_var(&BaseVar::place_val(path.clone()));
            let snap = Var::new(
                BaseVar::EntryParam {
                    param_idx,
                    fields: path.fields.clone(),
                    leaf: VarLeaf::Value,
                },
                0,
            );
            if let Some(eq) = Affine::var(cur).eq_ineq(&Affine::var(snap)) {
                bank.add_eq(eq);
            }
        }
        MirType::View { .. } | MirType::List { .. } | MirType::String | MirType::Array { .. } => {
            let cur = bank.current_var(&BaseVar::place_len(path.clone()));
            let snap = Var::new(
                BaseVar::EntryParam {
                    param_idx,
                    fields: path.fields.clone(),
                    leaf: VarLeaf::Len,
                },
                0,
            );
            if let Some(eq) = Affine::var(cur).eq_ineq(&Affine::var(snap)) {
                bank.add_eq(eq);
            }
        }
        MirType::Option(_) | MirType::Result { .. } | MirType::Enum(_) => {
            let cur = bank.current_var(&BaseVar::place_tag(path.clone()));
            let snap = Var::new(
                BaseVar::EntryParam {
                    param_idx,
                    fields: path.fields.clone(),
                    leaf: VarLeaf::Tag,
                },
                0,
            );
            if let Some(eq) = Affine::var(cur).eq_ineq(&Affine::var(snap)) {
                bank.add_eq(eq);
            }
        }
        MirType::Struct(sid) => {
            if let Some(sdef) = mir.structs.get(sid.0) {
                for (f_idx, field) in sdef.fields.iter().enumerate() {
                    let fpath = path.field(f_idx);
                    bind_entry_param_snapshots(bank, param_idx, &fpath, &field.ty, mir, depth + 1);
                }
            }
        }
        _ => {}
    }
}

#[must_use]
pub fn collect_addr_taken_locals(func: &MirFn) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for bb in &func.blocks {
        for stmt in &bb.stmts {
            match stmt {
                MirStmt::Assign { rvalue, .. } => {
                    rvalue.visit_operands(|op| record_addr_of(op, &mut out));
                    if let Rvalue::AddrOfPayload { place, .. } | Rvalue::ViewAddrOf { place, .. } =
                        rvalue.as_ref()
                        && let PlaceBase::Local(id) = place.base
                    {
                        out.insert(id.0);
                    }
                }
                MirStmt::Call { args, .. } | MirStmt::CallIndirect { args, .. } => {
                    for op in args {
                        record_addr_of(op, &mut out);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

fn record_addr_of(op: &Operand, out: &mut BTreeSet<usize>) {
    if let Operand::AddrOf(place) = op
        && let PlaceBase::Local(id) = place.base
    {
        out.insert(id.0);
    }
}

pub fn step_stmt(
    bank: &mut FactBank,
    stmt: &MirStmt,
    func: &MirFn,
    sums: &SummaryLookup<'_>,
    addr_taken: &BTreeSet<usize>,
    mir: &MirModule,
) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            if rvalue.stops_the_program() {
                bank.add_contradiction();
            } else {
                step_assign(bank, place, rvalue, mir);
            }
        }
        MirStmt::Check { fact, .. } => assume_check_fact(bank, fact, mir),
        MirStmt::ListPush { place, .. } | MirStmt::ListInsert { place, .. } => {
            step_list_push(bank, place)
        }
        MirStmt::ListClear { place, .. } => step_list_clear(bank, place),
        MirStmt::ListTruncate { place, new_len, .. } => {
            step_list_truncate(bank, place, new_len, mir)
        }
        MirStmt::Call {
            dest, callee, args, ..
        } => {
            apply_call(bank, dest.as_ref(), callee.0, args, sums, mir);
            forget_mut_ptr_call_args(bank, args, func, addr_taken, mir);
        }
        MirStmt::CallIndirect {
            dest, callee, args, ..
        } => {
            step_call_indirect(bank, dest.as_ref(), callee, args, func, addr_taken, mir);
            forget_mut_ptr_call_args(bank, args, func, addr_taken, mir);
        }
        MirStmt::ConceptCall { dest, args, .. } => {
            step_concept_call(bank, dest.as_ref(), args, mir);
            forget_mut_ptr_call_args(bank, args, func, addr_taken, mir);
        }
        MirStmt::ListReserve { .. }
        | MirStmt::Swap { .. }
        | MirStmt::AtomicStore { .. }
        | MirStmt::LockSet { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::RefMakeMutEnd { .. }
        | MirStmt::LiveEnd { .. }
        | MirStmt::Drop { .. }
        | MirStmt::ContextPush { .. }
        | MirStmt::ContextPop { .. }
        | MirStmt::Print { .. } => {}
        MirStmt::RawWrite { .. } => {
            forget_all_addr_taken(bank, func, addr_taken, mir);
        }
    }
    let exposed = mir.exposure.forget_after(func, stmt);
    if let Some(exposed) = exposed {
        forget_all_addr_taken(bank, func, exposed, mir);
    }
    if exposed.is_some() || !keeps_elements(stmt) {
        bank.forget_elem_lens(|_| true);
    } else if let Some(written) = written_local(stmt) {
        bank.forget_elem_lens(|steps| {
            steps
                .iter()
                .any(|step| step.index == ElemIndex::Local(written))
        });
    }
}

#[must_use]
pub fn keeps_elements(stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Check { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::LiveEnd { .. }
        | MirStmt::ContextPush { .. }
        | MirStmt::ContextPop { .. }
        | MirStmt::Drop { .. }
        | MirStmt::Print { .. } => true,
        MirStmt::Assign { place, rvalue, .. } => {
            (is_own_storage(place) || is_number(&place.ty)) && rvalue_only_reads(rvalue)
        }
        MirStmt::Call { dest, args, .. } => {
            dest.as_ref().is_none_or(is_own_storage) && args.iter().all(is_plain_argument)
        }
        _ => false,
    }
}

#[must_use]
pub fn written_local(stmt: &MirStmt) -> Option<usize> {
    let place = match stmt {
        MirStmt::Assign { place, .. } => place,
        MirStmt::Call { dest, .. } => dest.as_ref()?,
        _ => return None,
    };
    match place.base {
        PlaceBase::Local(id) => Some(id.0),
        PlaceBase::Deref(_) | PlaceBase::Global(_) => None,
    }
}

fn is_own_storage(place: &Place) -> bool {
    matches!(place.base, PlaceBase::Local(_))
        && place
            .projections
            .iter()
            .all(|proj| matches!(proj, Projection::Field { .. }))
}

fn rvalue_only_reads(rvalue: &Rvalue) -> bool {
    let only_reads = matches!(
        rvalue,
        Rvalue::Use(_)
            | Rvalue::ConstFloat { .. }
            | Rvalue::Unary { .. }
            | Rvalue::Binary { .. }
            | Rvalue::Widen { .. }
            | Rvalue::Convert { .. }
            | Rvalue::IntFits { .. }
            | Rvalue::Len { .. }
            | Rvalue::ArrayToView { .. }
            | Rvalue::ListToView { .. }
            | Rvalue::Slice { .. }
            | Rvalue::ReadString(_)
            | Rvalue::ReadTag(_)
            | Rvalue::ReadPayload {
                move_out: false,
                ..
            }
            | Rvalue::ArrayLit { .. }
            | Rvalue::ArrayZero { .. }
            | Rvalue::ListLit { .. }
            | Rvalue::ListZero { .. }
            | Rvalue::StructLit { .. }
            | Rvalue::EnumLit { .. }
            | Rvalue::OptionSome(_)
            | Rvalue::OptionNone
            | Rvalue::ResultOk(_)
            | Rvalue::ResultErr(_)
    );
    let mut takes_address = false;
    rvalue.visit_operands(|op| takes_address |= matches!(op, Operand::AddrOf(_)));
    only_reads && !takes_address
}

fn is_plain_argument(arg: &Operand) -> bool {
    match arg {
        Operand::ConstInt(..)
        | Operand::ConstIntLimit { .. }
        | Operand::ConstBool(_)
        | Operand::ConstString(_)
        | Operand::ConstRef(_) => true,
        Operand::Copy(place) | Operand::Move(place) => match &place.ty {
            MirType::View { elem } => is_plain_type(elem),
            ty => is_plain_type(ty),
        },
        Operand::AddrOf(_) | Operand::FnRef(_) => false,
    }
}

const fn is_number(ty: &MirType) -> bool {
    matches!(ty, MirType::Int(_) | MirType::Bool | MirType::Float(_))
}

const fn is_plain_type(ty: &MirType) -> bool {
    is_number(ty) || matches!(ty, MirType::String)
}

#[must_use]
pub fn step_terminator_edges(
    bank: FactBank,
    term: &Terminator,
    mir: &MirModule,
) -> Vec<(usize, FactBank)> {
    match term {
        Terminator::Goto(target) => vec![(target.0, bank)],
        Terminator::Branch {
            cond,
            then_bb,
            else_bb,
            ..
        } => {
            let mut then_bank = bank.clone();
            let mut else_bank = bank;
            match cond {
                Operand::ConstBool(true) => {
                    else_bank.add_contradiction();
                }
                Operand::ConstBool(false) => {
                    then_bank.add_contradiction();
                }
                _ => {
                    if let Some(c) = operand_affine(&then_bank, cond, mir) {
                        if let Some(eq1) = c.eq_ineq(&Affine::constant(1)) {
                            then_bank.add_eq(eq1);
                        }
                        if let Some(eq0) = c.eq_ineq(&Affine::constant(0)) {
                            else_bank.add_eq(eq0);
                        }
                    }
                }
            }
            vec![(then_bb.0, then_bank), (else_bb.0, else_bank)]
        }
        Terminator::Return(_) | Terminator::Unreachable => Vec::new(),
    }
}

pub fn assume_check_fact(bank: &mut FactBank, fact: &CheckFact, mir: &MirModule) {
    if matches!(fact, CheckFact::Assert { is_test: true, .. }) {
        return;
    }
    match fact {
        CheckFact::NonZero { divisor, .. } => {
            if let Some(b) = operand_affine(bank, divisor, mir) {
                bank.add_ne(NeFact {
                    guards: Vec::new(),
                    lhs: b,
                    rhs: Affine::constant(0),
                });
            }
            return;
        }
        CheckFact::DisjointRanges { .. } => {
            if let Some((lhs, rhs)) = fact.as_point_pair()
                && let (Some(a), Some(b)) = (
                    operand_affine(bank, lhs, mir),
                    operand_affine(bank, rhs, mir),
                )
            {
                bank.add_ne(NeFact {
                    guards: Vec::new(),
                    lhs: a,
                    rhs: b,
                });
            }
            return;
        }
        _ => {}
    }
    let Some(goal) = super::goals::check_goal(bank, fact, mir) else {
        return;
    };
    match goal {
        super::goals::Goal::All(ineqs) => {
            for ineq in ineqs {
                bank.add_ineq(ineq);
            }
        }
        super::goals::Goal::Dead => {
            bank.add_contradiction();
        }
        super::goals::Goal::Any(_) | super::goals::Goal::AnyAll(_) => {}
    }
}

fn step_list_push(bank: &mut FactBank, place: &Place) {
    let Some(path) = PlacePath::from_place(place) else {
        return;
    };
    let base = BaseVar::place_len(path);
    let old_len = bank.current_var(&base);
    let new_len = bank.bump_var(&base);
    if let Some(ge0) = Ineq::var_ge(new_len.clone(), 0) {
        bank.add_ineq(ge0);
    }
    bank.add_ineq(Ineq::diff_le(new_len.clone(), Var::max_int(), 0));
    if let Some(rhs) = Affine::var(old_len).checked_add(&Affine::constant(1))
        && let Some(eq) = Affine::var(new_len).eq_ineq(&rhs)
    {
        bank.add_eq(eq);
    }
}

fn step_list_clear(bank: &mut FactBank, place: &Place) {
    let Some(path) = PlacePath::from_place(place) else {
        return;
    };
    let new_len = bank.bump_var(&BaseVar::place_len(path));
    bank.add_eq(Ineq::var_le(new_len, 0));
}

fn step_list_truncate(bank: &mut FactBank, place: &Place, new_len_op: &Operand, mir: &MirModule) {
    let Some(path) = PlacePath::from_place(place) else {
        return;
    };
    let n_aff = operand_affine(bank, new_len_op, mir);
    let base = BaseVar::place_len(path);
    let old_len = bank.current_var(&base);
    let new_len = bank.bump_var(&base);
    if let Some(ge0) = Ineq::var_ge(new_len.clone(), 0) {
        bank.add_ineq(ge0);
    }
    bank.add_ineq(Ineq::diff_le(new_len.clone(), Var::max_int(), 0));
    if let Some(n) = n_aff {
        let old_aff = Affine::var(old_len);
        let new_aff = Affine::var(new_len);
        if let (Some(g), Some(eq)) = (n.le(&old_aff), new_aff.eq_ineq(&n)) {
            bank.add_guarded(vec![g], eq, true);
        }
        if let (Some(g), Some(eq)) = (old_aff.le(&n), new_aff.eq_ineq(&old_aff)) {
            bank.add_guarded(vec![g], eq, true);
        }
    }
}

fn step_concept_call(bank: &mut FactBank, dest: Option<&Place>, args: &[Operand], mir: &MirModule) {
    if let Some(d) = dest
        && let Some(dp) = PlacePath::from_place(d)
    {
        bank.forget_path(&dp);
        bank.add_type_bounds(&dp, &d.ty, mir);
    }
    for arg in args {
        if let Operand::AddrOf(p) = arg
            && let Some(path) = PlacePath::from_place(p)
        {
            bank.forget_path(&path);
            bank.add_type_bounds(&path, &p.ty, mir);
        }
    }
}

fn step_call_indirect(
    bank: &mut FactBank,
    dest: Option<&Place>,
    callee: &Operand,
    args: &[Operand],
    func: &MirFn,
    addr_taken: &BTreeSet<usize>,
    mir: &MirModule,
) {
    if let Some(d) = dest
        && let Some(dp) = PlacePath::from_place(d)
    {
        bank.forget_path(&dp);
        bank.add_type_bounds(&dp, &d.ty, mir);
    }
    for arg in args {
        if let Operand::AddrOf(p) = arg
            && let Some(path) = PlacePath::from_place(p)
        {
            bank.forget_path(&path);
            bank.add_type_bounds(&path, &p.ty, mir);
        }
    }
    if is_mut_fn_operand(func, callee) {
        for &param_id in &func.params {
            if let Some(loc) = func.locals.get(param_id.0)
                && let MirType::Ptr(inner) = &loc.ty
            {
                let path = PlacePath::deref(param_id.0);
                bank.forget_path(&path);
                bank.add_type_bounds(&path, inner, mir);
            }
        }
        for &lid in addr_taken {
            if let Some(loc) = func.locals.get(lid) {
                let path = PlacePath::local(lid);
                bank.forget_path(&path);
                bank.add_type_bounds(&path, &loc.ty, mir);
            }
        }
    }
}

fn step_value_clone(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    src: &Place,
    mir: &MirModule,
) {
    if matches!(src.ty, MirType::View { .. }) && matches!(dst_ty, MirType::List { .. }) {
        step_copy_len(bank, dst, dst_ty, src, mir);
    } else {
        let op = Operand::Copy(src.clone());
        step_use(bank, dst, dst_ty, &op, mir);
    }
}

fn step_assign(bank: &mut FactBank, place: &Place, rvalue: &Rvalue, mir: &MirModule) {
    let dst_path = PlacePath::from_place(place);
    match rvalue {
        Rvalue::Use(op) => step_use(bank, dst_path.as_ref(), &place.ty, op, mir),
        Rvalue::Widen { operand, .. } => {
            step_scalar_copy(bank, dst_path.as_ref(), &place.ty, operand, mir);
        }
        Rvalue::Convert { operand, to, .. } => {
            step_convert(bank, dst_path.as_ref(), &place.ty, operand, *to, mir);
        }
        Rvalue::Unary { op, operand, ty } => {
            step_unary(bank, dst_path.as_ref(), &place.ty, *op, operand, ty, mir);
        }
        Rvalue::Binary {
            op,
            lhs,
            rhs,
            operand_ty,
            ..
        } => step_binary(
            bank,
            dst_path.as_ref(),
            &place.ty,
            *op,
            lhs,
            rhs,
            operand_ty,
            mir,
        ),
        Rvalue::Len { place: src, .. } => step_len(bank, dst_path.as_ref(), &place.ty, src, mir),
        Rvalue::ReadTag(src) => step_read_tag(bank, dst_path.as_ref(), &place.ty, src, mir),
        Rvalue::ReadPayload {
            place: src,
            kind,
            field_idx,
            ..
        } => step_read_payload(
            bank,
            dst_path.as_ref(),
            &place.ty,
            src,
            payload_tag(*kind),
            *field_idx,
            mir,
        ),
        Rvalue::ArrayLit { elems, .. } | Rvalue::ListLit { elems, .. } => {
            step_fixed_len(bank, dst_path.as_ref(), &place.ty, elems.len(), mir);
        }
        Rvalue::ArrayZero { len, .. } | Rvalue::ArrayToView { len, .. } => {
            step_fixed_len(bank, dst_path.as_ref(), &place.ty, *len, mir);
        }
        Rvalue::ListZero { .. } => step_fixed_len(bank, dst_path.as_ref(), &place.ty, 0, mir),
        Rvalue::ListToView { place: src, .. }
        | Rvalue::ReadString(src)
        | Rvalue::ListClone { place: src, .. } => {
            step_copy_len(bank, dst_path.as_ref(), &place.ty, src, mir);
        }
        Rvalue::ValueClone { place: src, .. } | Rvalue::CloneIn { place: src, .. } => {
            step_value_clone(bank, dst_path.as_ref(), &place.ty, src, mir);
        }
        Rvalue::Slice {
            start,
            end,
            inclusive,
            ..
        } => step_slice(
            bank,
            dst_path.as_ref(),
            &place.ty,
            start,
            end,
            *inclusive,
            mir,
        ),
        Rvalue::RawSlice { len, .. } => {
            forget_addressed_operands(bank, rvalue, mir);
            step_raw_slice(bank, dst_path.as_ref(), &place.ty, len, mir);
        }
        Rvalue::StructLit { fields, .. } => {
            step_struct_lit(bank, dst_path.as_ref(), &place.ty, fields, mir);
        }
        Rvalue::OptionSome(_)
        | Rvalue::OptionNone
        | Rvalue::ResultOk(_)
        | Rvalue::ResultErr(_)
        | Rvalue::EnumLit { .. } => {
            step_tagged_rvalue(bank, dst_path.as_ref(), &place.ty, rvalue, mir);
        }
        Rvalue::ListPop { place: src, .. }
        | Rvalue::Replace { place: src, .. }
        | Rvalue::ListTryPush { place: src, .. }
        | Rvalue::ListTryInsert { place: src, .. } => {
            if let Some(sp) = PlacePath::from_place(src) {
                let new_len = bank.bump_var(&BaseVar::place_len(sp));
                bank.add_var_leaf_bounds(new_len, VarLeaf::Len, &src.ty, mir);
            }
            reset_dst(bank, dst_path.as_ref(), &place.ty, mir);
        }
        other => {
            forget_addressed_operands(bank, other, mir);
            reset_dst(bank, dst_path.as_ref(), &place.ty, mir);
        }
    }
}

fn step_tagged_rvalue(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    rvalue: &Rvalue,
    mir: &MirModule,
) {
    match rvalue {
        Rvalue::OptionSome(val) => {
            step_tagged_lit(bank, dst, dst_ty, 1, std::slice::from_ref(val), mir);
        }
        Rvalue::OptionNone => step_tagged_lit(bank, dst, dst_ty, 0, &[], mir),
        Rvalue::ResultOk(opt) => {
            let args = opt.as_ref().map_or(&[][..], std::slice::from_ref);
            step_tagged_lit(bank, dst, dst_ty, 0, args, mir);
        }
        Rvalue::ResultErr(err) => {
            step_tagged_lit(bank, dst, dst_ty, 1, std::slice::from_ref(err), mir);
        }
        Rvalue::EnumLit {
            variant_idx, args, ..
        } => step_tagged_lit(bank, dst, dst_ty, *variant_idx as i128, args, mir),
        _ => {}
    }
}

fn forget_mut_ptr_call_args(
    bank: &mut FactBank,
    args: &[Operand],
    func: &MirFn,
    addr_taken: &BTreeSet<usize>,
    mir: &MirModule,
) {
    let mut any_mut_ptr = false;
    for arg in args {
        let place = match arg {
            Operand::AddrOf(p) | Operand::Copy(p) | Operand::Move(p) => p,
            _ => continue,
        };
        let base_ty = match &place.ty {
            MirType::Ptr(inner) => inner.as_ref(),
            other => other,
        };
        if mir.contains_mut_ptr(base_ty) {
            any_mut_ptr = true;
            if let Some(path) = PlacePath::from_place(place) {
                bank.forget_path(&path);
                bank.add_type_bounds(&path, &place.ty, mir);
                if !path.deref && path.fields.is_empty() {
                    let deref_path = PlacePath::deref(path.local);
                    bank.forget_path(&deref_path);
                }
            }
        }
    }
    if any_mut_ptr {
        forget_all_addr_taken(bank, func, addr_taken, mir);
    }
}

fn forget_all_addr_taken(
    bank: &mut FactBank,
    func: &MirFn,
    addr_taken: &BTreeSet<usize>,
    mir: &MirModule,
) {
    for &id in addr_taken {
        let path = PlacePath::local(id);
        bank.forget_path(&path);
        if let Some(loc) = func.locals.get(id) {
            bank.add_type_bounds(&path, &loc.ty, mir);
        }
    }
    for &param_id in &func.params {
        if let Some(loc) = func.locals.get(param_id.0)
            && let MirType::Ptr(inner) = &loc.ty
        {
            let path = PlacePath::deref(param_id.0);
            bank.forget_path(&path);
            bank.add_type_bounds(&path, inner, mir);
        }
    }
}

fn forget_addressed_operands(bank: &mut FactBank, rvalue: &Rvalue, mir: &MirModule) {
    if let Rvalue::AddrOfPayload { place, .. }
    | Rvalue::ViewAddrOf {
        place,
        mutable: true,
    } = rvalue
        && let Some(p) = PlacePath::from_place(place)
    {
        bank.forget_path(&p);
        bank.add_type_bounds(&p, &place.ty, mir);
    }
    rvalue.visit_operands(|op| {
        if let Operand::AddrOf(place) = op
            && let Some(p) = PlacePath::from_place(place)
        {
            bank.forget_path(&p);
            bank.add_type_bounds(&p, &place.ty, mir);
        }
    });
}

fn reset_dst(bank: &mut FactBank, dst: Option<&PlacePath>, ty: &MirType, mir: &MirModule) {
    if let Some(p) = dst {
        bank.reset_typed_path(p, ty, mir);
        if !p.deref
            && p.fields.is_empty()
            && matches!(ty, MirType::ViewPtr { .. } | MirType::Option(_))
        {
            bank.forget_path(&PlacePath::deref(p.local));
        }
    }
}

fn step_use(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    op: &Operand,
    mir: &MirModule,
) {
    if let Operand::AddrOf(target) = op {
        if let Some(tp) = PlacePath::from_place(target) {
            bank.forget_path(&tp);
            bank.add_type_bounds(&tp, &target.ty, mir);
        }
        reset_dst(bank, dst, dst_ty, mir);
        return;
    }
    let Some(dst) = dst else {
        return;
    };
    match op {
        Operand::ConstInt(c, _) => {
            reset_dst(bank, Some(dst), dst_ty, mir);
            let p = bank.current_var(&BaseVar::place_val(dst.clone()));
            bank.add_eq(Ineq::var_le(p, *c));
        }
        Operand::ConstIntLimit { is_max, .. } => {
            reset_dst(bank, Some(dst), dst_ty, mir);
            let p = bank.current_var(&BaseVar::place_val(dst.clone()));
            let lim = if *is_max {
                Var::max_int()
            } else {
                Var::min_int()
            };
            if let Some(eq) = Affine::var(p).eq_ineq(&Affine::var(lim)) {
                bank.add_eq(eq);
            }
        }
        Operand::ConstBool(b) => {
            reset_dst(bank, Some(dst), dst_ty, mir);
            let p = bank.current_var(&BaseVar::place_val(dst.clone()));
            bank.add_eq(Ineq::var_le(p, i128::from(*b)));
        }
        Operand::ConstString(s) => {
            step_fixed_len(bank, Some(dst), dst_ty, s.len(), mir);
        }
        Operand::ConstRef(cid) => {
            reset_dst(bank, Some(dst), dst_ty, mir);
            if let Some(cdef) = mir.consts.get(cid.0) {
                match &cdef.init {
                    MirConstInit::Int(c, _) => {
                        let p = bank.current_var(&BaseVar::place_val(dst.clone()));
                        bank.add_eq(Ineq::var_le(p, *c));
                    }
                    MirConstInit::Bool(b) => {
                        let p = bank.current_var(&BaseVar::place_val(dst.clone()));
                        bank.add_eq(Ineq::var_le(p, i128::from(*b)));
                    }
                    MirConstInit::String(s) => {
                        if let Ok(n) = i128::try_from(s.len()) {
                            let len = bank.current_var(&BaseVar::place_len(dst.clone()));
                            bank.add_eq(Ineq::var_le(len, n));
                        }
                    }
                    MirConstInit::Array { elems, .. } => {
                        if let Ok(n) = i128::try_from(elems.len()) {
                            let len = bank.current_var(&BaseVar::place_len(dst.clone()));
                            bank.add_eq(Ineq::var_le(len, n));
                        }
                    }
                    MirConstInit::ArrayZero { len: n_usize, .. } => {
                        if let Ok(n) = i128::try_from(*n_usize) {
                            let len = bank.current_var(&BaseVar::place_len(dst.clone()));
                            bank.add_eq(Ineq::var_le(len, n));
                        }
                    }
                    _ => {}
                }
            }
        }
        Operand::Copy(src) | Operand::Move(src) => {
            let Some(src_path) = PlacePath::from_place(src) else {
                reset_dst(bank, Some(dst), dst_ty, mir);
                return;
            };
            let pairs = collect_copy_source_vars(bank, &src_path, dst, dst_ty, mir, 0);
            reset_dst(bank, Some(dst), dst_ty, mir);
            for (dst_base, src_var) in pairs {
                let dst_var = bank.current_var(&dst_base);
                if let Some(eq) = Affine::var(dst_var).eq_ineq(&Affine::var(src_var)) {
                    bank.add_eq(eq);
                }
            }
        }
        Operand::FnRef(_) | Operand::AddrOf(_) => reset_dst(bank, Some(dst), dst_ty, mir),
    }
}

fn collect_copy_source_vars(
    bank: &FactBank,
    src_path: &PlacePath,
    dst_path: &PlacePath,
    ty: &MirType,
    mir: &MirModule,
    depth: usize,
) -> Vec<(BaseVar, Var)> {
    if depth > 16 {
        return Vec::new();
    }
    let mut pairs = Vec::new();
    match ty {
        MirType::Int(_) | MirType::Bool => {
            let s = bank.current_var(&BaseVar::place_val(src_path.clone()));
            pairs.push((BaseVar::place_val(dst_path.clone()), s));
        }
        MirType::View { .. } | MirType::List { .. } | MirType::String | MirType::Array { .. } => {
            let s = bank.current_var(&BaseVar::place_len(src_path.clone()));
            pairs.push((BaseVar::place_len(dst_path.clone()), s));
        }
        MirType::Option(_) | MirType::Result { .. } | MirType::Enum(_) => {
            let s = bank.current_var(&BaseVar::place_tag(src_path.clone()));
            pairs.push((BaseVar::place_tag(dst_path.clone()), s));
            for base in bank.known_vars() {
                if let BaseVar::Payload {
                    path,
                    tag,
                    field_idx,
                    subfields,
                    leaf,
                } = base
                    && path == src_path
                {
                    let sv = bank.current_var(base);
                    pairs.push((
                        BaseVar::Payload {
                            path: dst_path.clone(),
                            tag: *tag,
                            field_idx: *field_idx,
                            subfields: subfields.clone(),
                            leaf: *leaf,
                        },
                        sv,
                    ));
                }
            }
        }
        MirType::Struct(sid) => {
            if let Some(sdef) = mir.structs.get(sid.0) {
                for (f_idx, field) in sdef.fields.iter().enumerate() {
                    let sub = collect_copy_source_vars(
                        bank,
                        &src_path.field(f_idx),
                        &dst_path.field(f_idx),
                        &field.ty,
                        mir,
                        depth + 1,
                    );
                    pairs.extend(sub);
                }
            }
        }
        _ => {}
    }
    pairs
}

fn step_scalar_copy(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    operand: &Operand,
    mir: &MirModule,
) {
    let a = operand_affine(bank, operand, mir);
    reset_dst(bank, dst, dst_ty, mir);
    if let (Some(dst), Some(a)) = (dst, a) {
        let p = bank.current_var(&BaseVar::place_val(dst.clone()));
        if let Some(eq) = Affine::var(p).eq_ineq(&a) {
            bank.add_eq(eq);
        }
    }
}

fn step_convert(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    operand: &Operand,
    to: IntKind,
    mir: &MirModule,
) {
    let a = operand_affine(bank, operand, mir);
    reset_dst(bank, dst, dst_ty, mir);
    if let (Some(dst), Some(a)) = (dst, a) {
        let p = bank.current_var(&BaseVar::place_val(dst.clone()));
        let guards = int_kind_bounds_ineqs(&a, to);
        if let Some(eq) = Affine::var(p).eq_ineq(&a) {
            bank.add_guarded(guards, eq, true);
        }
    }
}

fn step_unary(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    op: UnaryOp,
    operand: &Operand,
    ty: &MirType,
    mir: &MirModule,
) {
    let a = operand_affine(bank, operand, mir);
    reset_dst(bank, dst, dst_ty, mir);
    let (Some(dst), Some(a)) = (dst, a) else {
        return;
    };
    let p = Affine::var(bank.current_var(&BaseVar::place_val(dst.clone())));
    match op {
        UnaryOp::Deref => {}
        UnaryOp::Neg => {
            let Some(neg_a) = a.checked_scale(-1) else {
                return;
            };
            let Some(eq) = p.eq_ineq(&neg_a) else {
                return;
            };
            if let MirType::Int(kind) = ty
                && kind.is_wrapping()
            {
                let guards = int_kind_bounds_ineqs(&neg_a, *kind);
                bank.add_guarded(guards, eq, true);
            } else {
                bank.add_eq(eq);
            }
        }
        UnaryOp::Not => {
            if let Some(one_minus_a) = Affine::constant(1).checked_sub(&a)
                && let Some(eq) = p.eq_ineq(&one_minus_a)
            {
                bank.add_eq(eq);
            }
        }
        UnaryOp::BitNot => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn step_binary(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    op: BinaryOp,
    lhs: &Operand,
    rhs: &Operand,
    operand_ty: &MirType,
    mir: &MirModule,
) {
    let a = operand_affine(bank, lhs, mir);
    let b = operand_affine(bank, rhs, mir);
    let lhs_const = operand_const_int(lhs, mir);
    let rhs_const = operand_const_int(rhs, mir);
    reset_dst(bank, dst, dst_ty, mir);
    let (Some(dst), Some(a), Some(b)) = (dst, a, b) else {
        return;
    };
    let p = Affine::var(bank.current_var(&BaseVar::place_val(dst.clone())));
    let wrapping = operand_ty.as_int().filter(|k| k.is_wrapping());

    match op {
        BinaryOp::Add => {
            if let Some(sum) = a.checked_add(&b) {
                emit_arith_eq(bank, &p, &sum, wrapping);
            }
        }
        BinaryOp::Sub => {
            if let Some(diff) = a.checked_sub(&b) {
                emit_arith_eq(bank, &p, &diff, wrapping);
            }
        }
        BinaryOp::Mul => {
            let prod = if let Some(k) = lhs_const {
                b.checked_scale(k)
            } else if let Some(k) = rhs_const {
                a.checked_scale(k)
            } else if let (Some(va), Some(vb)) = (a.as_single_var(), b.as_single_var()) {
                Var::prod(va, vb).map(Affine::var)
            } else {
                None
            };
            if let Some(prod) = prod {
                emit_arith_eq(bank, &p, &prod, wrapping);
            }
        }
        BinaryOp::Div => step_div(bank, &p, &a, &b, rhs_const),
        BinaryOp::Rem => step_rem(bank, &p, &a, &b),
        BinaryOp::BitAnd => step_bitand(bank, &p, &a, &b),
        BinaryOp::Shr => step_shr(bank, &p, &a, &b, rhs_const),
        BinaryOp::Shl => step_shl(bank, &p, &a, &b, rhs_const, operand_ty.as_int()),
        BinaryOp::BitOr | BinaryOp::BitXor => step_bitor(bank, &p, &a, &b, operand_ty.as_int()),
        BinaryOp::Lt
        | BinaryOp::LtEq
        | BinaryOp::Gt
        | BinaryOp::GtEq
        | BinaryOp::Eq
        | BinaryOp::NotEq => {
            step_comparison(bank, op, &p, &a, &b);
        }
        BinaryOp::And => step_bool_and(bank, &p, &a, &b),
        BinaryOp::Or => step_bool_or(bank, &p, &a, &b),
    }
}

fn emit_arith_eq(bank: &mut FactBank, p: &Affine, rhs: &Affine, wrapping: Option<IntKind>) {
    let Some(eq) = p.eq_ineq(rhs) else {
        return;
    };
    if let Some(kind) = wrapping {
        let guards = int_kind_bounds_ineqs(rhs, kind);
        bank.add_guarded(guards, eq, true);
    } else {
        bank.add_eq(eq);
    }
}

fn step_div(bank: &mut FactBank, p: &Affine, a: &Affine, b: &Affine, rhs_const: Option<i128>) {
    if let Some(k) = rhs_const
        && k > 0
        && let Some(kp) = p.checked_scale(k)
        && let Some(k_minus_1) = k.checked_sub(1)
    {
        if let Some(a_ge0) = Affine::constant(0).le(a) {
            if let Some(lo) = kp.le(a) {
                bank.add_guarded(vec![a_ge0.clone()], lo, false);
            }
            if let Some(hi_rhs) = kp.checked_add(&Affine::constant(k_minus_1))
                && let Some(hi) = a.le(&hi_rhs)
            {
                bank.add_guarded(vec![a_ge0], hi, false);
            }
        }
        if let Some(a_le0) = a.le(&Affine::constant(0)) {
            if let Some(lo) = a.le(&kp) {
                bank.add_guarded(vec![a_le0.clone()], lo, false);
            }
            if let Some(hi_lhs) = kp.checked_sub(&Affine::constant(k_minus_1))
                && let Some(hi) = hi_lhs.le(a)
            {
                bank.add_guarded(vec![a_le0], hi, false);
            }
        }
    }
    if let (Some(a_ge0), Some(b_ge1)) = (Affine::constant(0).le(a), Affine::constant(1).le(b)) {
        if let Some(p_ge0) = Affine::constant(0).le(p) {
            bank.add_guarded(vec![a_ge0.clone(), b_ge1.clone()], p_ge0, false);
        }
        if let Some(p_le_a) = p.le(a) {
            bank.add_guarded(vec![a_ge0, b_ge1], p_le_a, false);
        }
    }
    if let (Some(a_ge1), Some(b_ge2), Some(a_minus_1)) = (
        Affine::constant(1).le(a),
        Affine::constant(2).le(b),
        a.checked_sub(&Affine::constant(1)),
    ) && let Some(p_lt_a) = p.le(&a_minus_1)
    {
        bank.add_guarded(vec![a_ge1, b_ge2], p_lt_a, false);
    }
    if let (Some(vp), Some(vb)) = (p.as_single_var(), b.as_single_var())
        && let Some(prod) = Var::prod(vp, vb).map(Affine::var)
    {
        if let Some(a_ge0) = Affine::constant(0).le(a)
            && let Some(prod_le_a) = prod.le(a)
        {
            if let Some(b_ge1) = Affine::constant(1).le(b) {
                bank.add_guarded(vec![a_ge0.clone(), b_ge1], prod_le_a.clone(), false);
            }
            if let Some(b_le_neg1) = b.le(&Affine::constant(-1)) {
                bank.add_guarded(vec![a_ge0, b_le_neg1], prod_le_a, false);
            }
        }
        if let Some(a_le0) = a.le(&Affine::constant(0))
            && let Some(a_le_prod) = a.le(&prod)
        {
            if let Some(b_ge1) = Affine::constant(1).le(b) {
                bank.add_guarded(vec![a_le0.clone(), b_ge1], a_le_prod.clone(), false);
            }
            if let Some(b_le_neg1) = b.le(&Affine::constant(-1)) {
                bank.add_guarded(vec![a_le0, b_le_neg1], a_le_prod, false);
            }
        }
    }
}

fn step_rem(bank: &mut FactBank, p: &Affine, a: &Affine, b: &Affine) {
    if let (Some(b_le_neg1), Some(neg1_le_b), Some(p_eq0)) = (
        b.le(&Affine::constant(-1)),
        Affine::constant(-1).le(b),
        p.eq_ineq(&Affine::constant(0)),
    ) {
        bank.add_guarded(vec![b_le_neg1, neg1_le_b], p_eq0, true);
    }
    let Some(b_ge1) = Affine::constant(1).le(b) else {
        return;
    };
    if let Some(one_minus_b) = Affine::constant(1).checked_sub(b)
        && let Some(lo_le_p) = one_minus_b.le(p)
    {
        bank.add_guarded(vec![b_ge1.clone()], lo_le_p, false);
    }
    if let Some(b_minus_1) = b.checked_sub(&Affine::constant(1))
        && let Some(p_lt_b) = p.le(&b_minus_1)
    {
        bank.add_guarded(vec![b_ge1.clone()], p_lt_b, false);
    }
    let Some(a_ge0) = Affine::constant(0).le(a) else {
        return;
    };
    if let Some(p_ge0) = Affine::constant(0).le(p) {
        bank.add_guarded(vec![a_ge0.clone(), b_ge1.clone()], p_ge0, false);
    }
    if let Some(p_le_a) = p.le(a) {
        bank.add_guarded(vec![a_ge0, b_ge1], p_le_a, false);
    }
}

fn step_bitand(bank: &mut FactBank, p: &Affine, a: &Affine, b: &Affine) {
    if let Some(b_ge0) = Affine::constant(0).le(b) {
        if let Some(p_ge0) = Affine::constant(0).le(p) {
            bank.add_guarded(vec![b_ge0.clone()], p_ge0, false);
        }
        if let Some(p_le_b) = p.le(b) {
            bank.add_guarded(vec![b_ge0], p_le_b, false);
        }
    }
    if let Some(a_ge0) = Affine::constant(0).le(a) {
        if let Some(p_ge0) = Affine::constant(0).le(p) {
            bank.add_guarded(vec![a_ge0.clone()], p_ge0, false);
        }
        if let Some(p_le_a) = p.le(a) {
            bank.add_guarded(vec![a_ge0], p_le_a, false);
        }
    }
}

fn step_bitor(bank: &mut FactBank, p: &Affine, a: &Affine, b: &Affine, kind: Option<IntKind>) {
    let (Some(a_ge0), Some(b_ge0), Some(p_ge0)) = (
        Affine::constant(0).le(a),
        Affine::constant(0).le(b),
        Affine::constant(0).le(p),
    ) else {
        return;
    };
    let nonneg = vec![a_ge0, b_ge0];
    bank.add_guarded(nonneg.clone(), p_ge0, false);
    if let Some(p_le_sum) = a.checked_add(b).and_then(|sum| p.le(&sum)) {
        bank.add_guarded(nonneg.clone(), p_le_sum, false);
    }
    let Some(kind) = kind else {
        return;
    };
    for bits in 1..kind.bit_width_for(bank.int_width()) {
        let Some(max) = 1i128
            .checked_shl(bits)
            .map(|limit| Affine::constant(limit - 1))
        else {
            break;
        };
        if let (Some(a_fits), Some(b_fits), Some(p_fits)) = (a.le(&max), b.le(&max), p.le(&max)) {
            let mut guards = nonneg.clone();
            guards.extend([a_fits, b_fits]);
            bank.add_guarded(guards, p_fits, false);
        }
    }
}

fn step_shl(
    bank: &mut FactBank,
    p: &Affine,
    a: &Affine,
    b: &Affine,
    rhs_const: Option<i128>,
    kind: Option<IntKind>,
) {
    let wrapping = kind.filter(|k| k.is_wrapping());
    if let Some(k) = rhs_const
        && (0..126).contains(&k)
        && let Ok(ku) = u32::try_from(k)
        && let Some(factor) = 1i128.checked_shl(ku)
        && let Some(shifted) = a.checked_scale(factor)
    {
        emit_arith_eq(bank, p, &shifted, wrapping);
        return;
    }
    let Some(k) = kind else {
        return;
    };
    let (Some(a_ge0), Some(b_ge0), Some(a_le_p)) = (
        Affine::constant(0).le(a),
        Affine::constant(0).le(b),
        a.le(p),
    ) else {
        return;
    };
    for upper in 0..k.bit_width_for(bank.int_width()) {
        let Some(factor) = 1i128.checked_shl(upper) else {
            break;
        };
        let Some(scaled_a) = a.checked_scale(factor) else {
            continue;
        };
        let Some(b_le_upper) = b.le(&Affine::constant(i128::from(upper))) else {
            continue;
        };
        let Some(p_le_scaled) = p.le(&scaled_a) else {
            continue;
        };
        let mut guards = vec![a_ge0.clone(), b_ge0.clone(), b_le_upper];
        if let Some(wkind) = wrapping {
            let Some(no_wrap) = scaled_a.le(&Affine::constant(wkind.max_value())) else {
                continue;
            };
            guards.push(no_wrap);
        }
        bank.add_guarded(guards.clone(), a_le_p.clone(), false);
        bank.add_guarded(guards, p_le_scaled, false);
    }
}

fn step_shr(bank: &mut FactBank, p: &Affine, a: &Affine, b: &Affine, rhs_const: Option<i128>) {
    if let Some(k) = rhs_const
        && (0..126).contains(&k)
        && let Ok(ku) = u32::try_from(k)
        && let Some(pow2) = 1i128.checked_shl(ku)
        && let Some(pow2_p) = p.checked_scale(pow2)
        && let Some(a_ge0) = Affine::constant(0).le(a)
    {
        if let Some(lo) = pow2_p.le(a) {
            bank.add_guarded(vec![a_ge0.clone()], lo, false);
        }
        if let Some(rem) = pow2.checked_sub(1)
            && let Some(hi_rhs) = pow2_p.checked_add(&Affine::constant(rem))
            && let Some(hi) = a.le(&hi_rhs)
        {
            bank.add_guarded(vec![a_ge0], hi, false);
        }
    }
    if let (Some(a_ge0), Some(b_ge0)) = (Affine::constant(0).le(a), Affine::constant(0).le(b)) {
        if let Some(p_ge0) = Affine::constant(0).le(p) {
            bank.add_guarded(vec![a_ge0.clone(), b_ge0.clone()], p_ge0, false);
        }
        if let Some(p_le_a) = p.le(a) {
            bank.add_guarded(vec![a_ge0, b_ge0], p_le_a, false);
        }
    }
}

fn step_comparison(bank: &mut FactBank, op: BinaryOp, p: &Affine, a: &Affine, b: &Affine) {
    let (Some(p_true), Some(p_false)) = (Affine::constant(1).le(p), p.le(&Affine::constant(0)))
    else {
        return;
    };
    match op {
        BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
            let (true_ineq, false_ineq) = match op {
                BinaryOp::Lt => (a.lt(b), b.le(a)),
                BinaryOp::LtEq => (a.le(b), b.lt(a)),
                BinaryOp::Gt => (b.lt(a), a.le(b)),
                BinaryOp::GtEq => (b.le(a), a.lt(b)),
                _ => unreachable!(),
            };
            if let (Some(t_ineq), Some(f_ineq)) = (true_ineq, false_ineq) {
                bank.add_guarded(vec![p_true.clone()], t_ineq.clone(), false);
                bank.add_guarded(vec![p_false.clone()], f_ineq.clone(), false);
                bank.add_guarded(vec![t_ineq], p_true, false);
                bank.add_guarded(vec![f_ineq], p_false, false);
            }
        }
        BinaryOp::Eq => emit_eq_comparison(bank, &p_true, &p_false, a, b),
        BinaryOp::NotEq => emit_eq_comparison(bank, &p_false, &p_true, a, b),
        _ => {}
    }
}

fn emit_eq_comparison(
    bank: &mut FactBank,
    when_equal: &Ineq,
    when_diff: &Ineq,
    a: &Affine,
    b: &Affine,
) {
    if let Some(eq) = a.eq_ineq(b) {
        bank.add_guarded(vec![when_equal.clone()], eq, true);
    }
    if let (Some(a_le_b), Some(b_le_a)) = (a.le(b), b.le(a)) {
        bank.add_guarded(
            vec![a_le_b.clone(), b_le_a.clone()],
            when_equal.clone(),
            false,
        );
        if let Some(a_lt_b) = a.lt(b) {
            bank.add_guarded(vec![when_diff.clone(), a_le_b], a_lt_b, false);
        }
        if let Some(b_lt_a) = b.lt(a) {
            bank.add_guarded(vec![when_diff.clone(), b_le_a], b_lt_a, false);
        }
    }
    if let Some(a_lt_b) = a.lt(b) {
        bank.add_guarded(vec![a_lt_b], when_diff.clone(), false);
    }
    if let Some(b_lt_a) = b.lt(a) {
        bank.add_guarded(vec![b_lt_a], when_diff.clone(), false);
    }
    bank.add_ne(NeFact {
        guards: vec![when_diff.clone()],
        lhs: a.clone(),
        rhs: b.clone(),
    });
}

fn step_bool_and(bank: &mut FactBank, p: &Affine, a: &Affine, b: &Affine) {
    if let Some(p_le_a) = p.le(a) {
        bank.add_ineq(p_le_a);
    }
    if let Some(p_le_b) = p.le(b) {
        bank.add_ineq(p_le_b);
    }
    if let Some(sum) = a.checked_add(b)
        && let Some(rhs) = sum.checked_sub(&Affine::constant(1))
        && let Some(p_ge) = rhs.le(p)
    {
        bank.add_ineq(p_ge);
    }
}

fn step_bool_or(bank: &mut FactBank, p: &Affine, a: &Affine, b: &Affine) {
    if let Some(p_ge_a) = a.le(p) {
        bank.add_ineq(p_ge_a);
    }
    if let Some(p_ge_b) = b.le(p) {
        bank.add_ineq(p_ge_b);
    }
    if let Some(sum) = a.checked_add(b)
        && let Some(p_le) = p.le(&sum)
    {
        bank.add_ineq(p_le);
    }
}

fn step_len(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    src: &Place,
    mir: &MirModule,
) {
    let src_lens = if let MirType::Array { len, .. } = src.ty {
        i128::try_from(len)
            .ok()
            .map(Affine::constant)
            .into_iter()
            .collect()
    } else if let Some(path) = PlacePath::from_place(src) {
        vec![Affine::var(bank.current_var(&BaseVar::place_len(path)))]
    } else {
        elem_lens(bank, src)
    };
    reset_dst(bank, dst, dst_ty, mir);
    if let Some(dst) = dst {
        let p = bank.current_var(&BaseVar::place_val(dst.clone()));
        for len_aff in src_lens {
            if let Some(eq) = Affine::var(p.clone()).eq_ineq(&len_aff) {
                bank.add_eq(eq);
            }
        }
    }
}

fn elem_lens(bank: &mut FactBank, src: &Place) -> Vec<Affine> {
    let Some(BaseVar::ElemLen { root, steps }) = BaseVar::elem_len(src) else {
        return Vec::new();
    };
    let mut names = vec![steps.clone()];
    for (pos, step) in steps.iter().enumerate() {
        let ElemIndex::Local(index) = step.index else {
            continue;
        };
        for equal in equal_locals(bank, index) {
            let mut renamed = names.clone();
            for name in &mut renamed {
                name[pos].index = ElemIndex::Local(equal);
            }
            names.extend(renamed);
        }
    }
    let mut lens = Vec::new();
    for steps in names {
        let len = bank.current_var(&BaseVar::ElemLen {
            root: root.clone(),
            steps,
        });
        if let Some(ge0) = Ineq::var_ge(len.clone(), 0) {
            bank.add_ineq(ge0);
        }
        bank.add_ineq(Ineq::diff_le(len.clone(), Var::max_int(), 0));
        lens.push(Affine::var(len));
    }
    lens
}

fn equal_locals(bank: &FactBank, local: usize) -> BTreeSet<usize> {
    let var = bank.current_var(&BaseVar::place_val(PlacePath::local(local)));
    let mut equal = BTreeSet::new();
    for fact in &bank.facts {
        if !fact.guards.is_empty()
            || !fact.is_eq
            || fact.body.rhs != 0
            || fact.body.lhs.terms.len() != 2
            || fact.body.lhs.terms.values().sum::<i128>() != 0
            || !fact.body.lhs.terms.contains_key(&var)
        {
            continue;
        }
        for other in fact.body.lhs.terms.keys() {
            if let Some(atom) = other.as_single()
                && let BaseVar::Place {
                    path,
                    leaf: VarLeaf::Value,
                } = &atom.base
                && !path.deref
                && path.fields.is_empty()
                && path.local != local
                && bank.current_var(&atom.base) == *other
            {
                equal.insert(path.local);
            }
        }
    }
    equal
}

fn step_read_tag(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    src: &Place,
    mir: &MirModule,
) {
    let src_tag =
        PlacePath::from_place(src).map(|p| Affine::var(bank.current_var(&BaseVar::place_tag(p))));
    reset_dst(bank, dst, dst_ty, mir);
    if let (Some(dst), Some(tag_aff)) = (dst, src_tag) {
        let p = bank.current_var(&BaseVar::place_val(dst.clone()));
        if let Some(eq) = Affine::var(p).eq_ineq(&tag_aff) {
            bank.add_eq(eq);
        }
    }
}

fn step_read_payload(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    src: &Place,
    tag: i128,
    field_idx: usize,
    mir: &MirModule,
) {
    let pairs = if let (Some(dst), Some(src_path)) = (dst, PlacePath::from_place(src)) {
        collect_payload_to_place_vars(bank, &src_path, tag, field_idx, &[], dst, dst_ty, mir, 0)
    } else {
        Vec::new()
    };
    reset_dst(bank, dst, dst_ty, mir);
    for (dst_base, src_var) in pairs {
        let dst_var = bank.current_var(&dst_base);
        if let Some(eq) = Affine::var(dst_var).eq_ineq(&Affine::var(src_var)) {
            bank.add_eq(eq);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_payload_to_place_vars(
    bank: &FactBank,
    src_path: &PlacePath,
    tag: i128,
    field_idx: usize,
    subfields: &[usize],
    dst_path: &PlacePath,
    ty: &MirType,
    mir: &MirModule,
    depth: usize,
) -> Vec<(BaseVar, Var)> {
    if depth > 16 {
        return Vec::new();
    }
    let mut pairs = Vec::new();
    let leaf = match ty {
        MirType::Int(_) | MirType::Bool => Some(VarLeaf::Value),
        MirType::View { .. } | MirType::List { .. } | MirType::String | MirType::Array { .. } => {
            Some(VarLeaf::Len)
        }
        MirType::Option(_) | MirType::Result { .. } | MirType::Enum(_) => Some(VarLeaf::Tag),
        MirType::Struct(sid) => {
            if let Some(sdef) = mir.structs.get(sid.0) {
                for (sub_idx, field) in sdef.fields.iter().enumerate() {
                    let mut next_sub = subfields.to_vec();
                    next_sub.push(sub_idx);
                    pairs.extend(collect_payload_to_place_vars(
                        bank,
                        src_path,
                        tag,
                        field_idx,
                        &next_sub,
                        &dst_path.field(sub_idx),
                        &field.ty,
                        mir,
                        depth + 1,
                    ));
                }
            }
            None
        }
        _ => None,
    };
    if let Some(leaf) = leaf {
        let src_var = bank.current_var(&BaseVar::Payload {
            path: src_path.clone(),
            tag,
            field_idx,
            subfields: subfields.to_vec(),
            leaf,
        });
        pairs.push((
            BaseVar::Place {
                path: dst_path.clone(),
                leaf,
            },
            src_var,
        ));
    }
    pairs
}

fn step_fixed_len(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    len: usize,
    mir: &MirModule,
) {
    reset_dst(bank, dst, dst_ty, mir);
    if let Some(dst) = dst
        && let Ok(n) = i128::try_from(len)
    {
        let v = bank.current_var(&BaseVar::place_len(dst.clone()));
        bank.add_eq(Ineq::var_le(v, n));
    }
}

fn step_copy_len(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    src: &Place,
    mir: &MirModule,
) {
    let src_len = PlacePath::from_place(src).map(|p| bank.current_var(&BaseVar::place_len(p)));
    reset_dst(bank, dst, dst_ty, mir);
    if let (Some(dst), Some(sl)) = (dst, src_len) {
        let dl = bank.current_var(&BaseVar::place_len(dst.clone()));
        if let Some(eq) = Affine::var(dl).eq_ineq(&Affine::var(sl)) {
            bank.add_eq(eq);
        }
    }
}

fn step_slice(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    start: &Operand,
    end: &Operand,
    inclusive: bool,
    mir: &MirModule,
) {
    let s = operand_affine(bank, start, mir);
    let e = operand_affine(bank, end, mir);
    reset_dst(bank, dst, dst_ty, mir);
    if let (Some(dst), Some(s), Some(e)) = (dst, s, e)
        && let Some(mut diff) = e.checked_sub(&s)
    {
        if inclusive {
            let Some(plus1) = diff.checked_add(&Affine::constant(1)) else {
                return;
            };
            diff = plus1;
        }
        let len_v = bank.current_var(&BaseVar::place_len(dst.clone()));
        if let Some(eq) = Affine::var(len_v).eq_ineq(&diff) {
            bank.add_eq(eq);
        }
    }
}

fn step_raw_slice(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    count: &Operand,
    mir: &MirModule,
) {
    if let Operand::ConstInt(n, _) = count
        && let Ok(n) = usize::try_from(*n)
    {
        step_fixed_len(bank, dst, dst_ty, n, mir);
        return;
    }
    let count = operand_affine(bank, count, mir);
    reset_dst(bank, dst, dst_ty, mir);
    if let (Some(dst), Some(count)) = (dst, count) {
        let len = bank.current_var(&BaseVar::place_len(dst.clone()));
        if let Some(at_least) = Affine::var(len).ge(&count) {
            bank.add_ineq(at_least);
        }
    }
}

fn step_struct_lit(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    fields: &[(usize, Operand)],
    mir: &MirModule,
) {
    let Some(dst) = dst else {
        return;
    };
    let mut bindings: Vec<(BaseVar, Affine)> = Vec::new();
    for (f_idx, op) in fields {
        collect_operand_bindings_for_path(bank, op, &dst.field(*f_idx), mir, &mut bindings);
    }
    reset_dst(bank, Some(dst), dst_ty, mir);
    for (base, aff) in bindings {
        let v = bank.current_var(&base);
        if let Some(eq) = Affine::var(v).eq_ineq(&aff) {
            bank.add_eq(eq);
        }
    }
}

fn step_tagged_lit(
    bank: &mut FactBank,
    dst: Option<&PlacePath>,
    dst_ty: &MirType,
    tag: i128,
    args: &[Operand],
    mir: &MirModule,
) {
    let Some(dst) = dst else {
        return;
    };
    let mut bindings: Vec<(BaseVar, Affine)> = Vec::new();
    for (field_idx, arg) in args.iter().enumerate() {
        collect_operand_bindings_for_payload(
            bank,
            arg,
            dst,
            tag,
            field_idx,
            &[],
            mir,
            &mut bindings,
        );
    }
    reset_dst(bank, Some(dst), dst_ty, mir);
    let tag_v = bank.current_var(&BaseVar::place_tag(dst.clone()));
    bank.add_eq(Ineq::var_le(tag_v, tag));
    for (base, aff) in bindings {
        let v = bank.current_var(&base);
        if let Some(eq) = Affine::var(v).eq_ineq(&aff) {
            bank.add_eq(eq);
        }
    }
}

fn collect_operand_bindings_for_path(
    bank: &FactBank,
    op: &Operand,
    dst_path: &PlacePath,
    mir: &MirModule,
    out: &mut Vec<(BaseVar, Affine)>,
) {
    if let Some(aff) = operand_affine(bank, op, mir) {
        out.push((BaseVar::place_val(dst_path.clone()), aff));
        return;
    }
    match op {
        Operand::ConstString(s) => {
            if let Ok(n) = i128::try_from(s.len()) {
                out.push((BaseVar::place_len(dst_path.clone()), Affine::constant(n)));
            }
        }
        Operand::Copy(src) | Operand::Move(src) => {
            if let Some(src_path) = PlacePath::from_place(src) {
                for (b, v) in collect_copy_source_vars(bank, &src_path, dst_path, &src.ty, mir, 0) {
                    out.push((b, Affine::var(v)));
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_operand_bindings_for_payload(
    bank: &FactBank,
    op: &Operand,
    dst_path: &PlacePath,
    tag: i128,
    field_idx: usize,
    subfields: &[usize],
    mir: &MirModule,
    out: &mut Vec<(BaseVar, Affine)>,
) {
    if let Some(aff) = operand_affine(bank, op, mir) {
        out.push((
            BaseVar::Payload {
                path: dst_path.clone(),
                tag,
                field_idx,
                subfields: subfields.to_vec(),
                leaf: VarLeaf::Value,
            },
            aff,
        ));
        return;
    }
    match op {
        Operand::ConstString(s) => {
            if let Ok(n) = i128::try_from(s.len()) {
                out.push((
                    BaseVar::Payload {
                        path: dst_path.clone(),
                        tag,
                        field_idx,
                        subfields: subfields.to_vec(),
                        leaf: VarLeaf::Len,
                    },
                    Affine::constant(n),
                ));
            }
        }
        Operand::Copy(src) | Operand::Move(src) => {
            if let Some(src_path) = PlacePath::from_place(src) {
                collect_place_to_payload_vars(
                    bank, &src_path, &src.ty, dst_path, tag, field_idx, subfields, mir, 0, out,
                );
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_place_to_payload_vars(
    bank: &FactBank,
    src_path: &PlacePath,
    ty: &MirType,
    dst_path: &PlacePath,
    tag: i128,
    field_idx: usize,
    subfields: &[usize],
    mir: &MirModule,
    depth: usize,
    out: &mut Vec<(BaseVar, Affine)>,
) {
    if depth > 16 {
        return;
    }
    let leaf = match deref_mir_type(ty) {
        MirType::Int(_) | MirType::Bool => Some(VarLeaf::Value),
        MirType::View { .. } | MirType::List { .. } | MirType::String | MirType::Array { .. } => {
            Some(VarLeaf::Len)
        }
        MirType::Option(_) | MirType::Result { .. } | MirType::Enum(_) => Some(VarLeaf::Tag),
        MirType::Struct(sid) => {
            if let Some(sdef) = mir.structs.get(sid.0) {
                for (sub_idx, field) in sdef.fields.iter().enumerate() {
                    let mut next_sub = subfields.to_vec();
                    next_sub.push(sub_idx);
                    collect_place_to_payload_vars(
                        bank,
                        &src_path.field(sub_idx),
                        &field.ty,
                        dst_path,
                        tag,
                        field_idx,
                        &next_sub,
                        mir,
                        depth + 1,
                        out,
                    );
                }
            }
            None
        }
        _ => None,
    };
    if let Some(leaf) = leaf {
        let src_var = bank.current_var(&BaseVar::Place {
            path: src_path.clone(),
            leaf,
        });
        out.push((
            BaseVar::Payload {
                path: dst_path.clone(),
                tag,
                field_idx,
                subfields: subfields.to_vec(),
                leaf,
            },
            Affine::var(src_var),
        ));
    }
}
