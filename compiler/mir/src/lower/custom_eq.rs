//! Lowering of custom `==` / `!=` calls and synthetic MIR helpers for composite types.

use std::collections::HashSet;

use denim_sema::hir::HirModule;
use denim_sema::{
    BinaryOp, EnumId, FnId, IntKind, IntWidth, ParamMode, Span, StructId, Type, TypeOwner, UnaryOp,
};

use crate::ir::{
    BasicBlock, BlockId, IndexContainer, LenContainer, MirFn, MirLocal, MirLocalId, MirStmt,
    MirType, Operand, PayloadKind, Place, Projection, Rvalue, Terminator,
};

use super::builder::FnBuilder;
use super::lower_type;

impl FnBuilder<'_, '_> {
    pub(super) fn ensure_custom_eq_fn(&mut self, ty: &Type) -> Option<FnId> {
        ensure_custom_eq_fn_in_ctx(
            self.hir_mod,
            self.base_fn_count,
            self.extra_fns,
            self.custom_eq_helpers,
            ty,
        )
    }

    pub(super) fn emit_custom_eq_call(
        &mut self,
        dest: Place,
        op: BinaryOp,
        eq_fn: FnId,
        lhs_op: Operand,
        rhs_op: Operand,
        span: Span,
    ) {
        if op == BinaryOp::Eq {
            self.emit(MirStmt::Call {
                callee: eq_fn,
                args: vec![lhs_op, rhs_op],
                arg_spans: vec![span, span],
                dest: Some(dest),
                span,
                line: self.current_line,
            });
        } else {
            let tmp = self.alloc_temp(MirType::Bool);
            let tmp_place = Place::local(tmp, MirType::Bool);
            self.emit(MirStmt::Call {
                callee: eq_fn,
                args: vec![lhs_op, rhs_op],
                arg_spans: vec![span, span],
                dest: Some(tmp_place.clone()),
                span,
                line: self.current_line,
            });
            self.emit_assign(
                dest,
                Rvalue::Unary {
                    op: UnaryOp::Not,
                    operand: Operand::Copy(tmp_place),
                    ty: MirType::Bool,
                },
            );
        }
    }
}

fn direct_custom_eq_fn(hir: &HirModule, ty: &Type) -> Option<FnId> {
    let owner = match ty.peel_alias() {
        Type::Struct(sid) => TypeOwner::Struct(*sid),
        Type::Enum(eid) => TypeOwner::Enum(*eid),
        Type::Distinct(did) => TypeOwner::Distinct(*did),
        _ => return None,
    };
    hir.custom_eq_fns.get(&owner).copied()
}

fn find_custom_eq_fn(hir: &HirModule, ty: &Type) -> Option<FnId> {
    let mut cur = ty.peel_alias();
    loop {
        if let Some(fid) = direct_custom_eq_fn(hir, cur) {
            return Some(fid);
        }
        if let Type::Distinct(did) = cur {
            cur = hir.distincts[did.0].base_ty.peel_alias();
            continue;
        }
        return None;
    }
}

fn hir_type_contains_custom_eq_inner(
    hir: &HirModule,
    ty: &Type,
    vs: &mut HashSet<StructId>,
    ve: &mut HashSet<EnumId>,
) -> bool {
    if direct_custom_eq_fn(hir, ty).is_some() {
        return true;
    }
    match ty.peel_alias() {
        Type::Array { elem, .. }
        | Type::View(elem)
        | Type::List(elem)
        | Type::Option(elem)
        | Type::Ref(elem)
        | Type::Ptr(elem)
        | Type::MutPtr(elem) => hir_type_contains_custom_eq_inner(hir, elem, vs, ve),
        Type::Result { ok, err } => {
            hir_type_contains_custom_eq_inner(hir, ok, vs, ve)
                || hir_type_contains_custom_eq_inner(hir, err, vs, ve)
        }
        Type::Struct(sid) => {
            if !vs.insert(*sid) {
                return false;
            }
            hir.structs[sid.0]
                .fields
                .iter()
                .any(|f| hir_type_contains_custom_eq_inner(hir, &f.ty, vs, ve))
        }
        Type::Enum(eid) => {
            if !ve.insert(*eid) {
                return false;
            }
            hir.enums[eid.0].variants.iter().any(|v| {
                v.fields
                    .iter()
                    .any(|f| hir_type_contains_custom_eq_inner(hir, &f.ty, vs, ve))
            })
        }
        Type::Distinct(did) => {
            hir_type_contains_custom_eq_inner(hir, &hir.distincts[did.0].base_ty, vs, ve)
        }
        _ => false,
    }
}

fn canonical_eq_key(hir: &HirModule, ty: &Type) -> Type {
    match ty.peel_alias() {
        Type::Array { len, elem } => Type::Array {
            len: *len,
            elem: Box::new(canonical_eq_key(hir, elem)),
        },
        Type::View(elem) => Type::View(Box::new(canonical_eq_key(hir, elem))),
        Type::List(elem) => Type::List(Box::new(canonical_eq_key(hir, elem))),
        Type::Option(elem) => Type::Option(Box::new(canonical_eq_key(hir, elem))),
        Type::Ref(elem) => Type::Ref(Box::new(canonical_eq_key(hir, elem))),
        Type::Ptr(elem) => Type::Ptr(Box::new(canonical_eq_key(hir, elem))),
        Type::MutPtr(elem) => Type::MutPtr(Box::new(canonical_eq_key(hir, elem))),
        Type::Result { ok, err } => Type::Result {
            ok: Box::new(canonical_eq_key(hir, ok)),
            err: Box::new(canonical_eq_key(hir, err)),
        },
        Type::Distinct(did) => {
            if direct_custom_eq_fn(hir, ty).is_some() {
                Type::Distinct(*did)
            } else {
                canonical_eq_key(hir, &hir.distincts[did.0].base_ty)
            }
        }
        other => other.clone(),
    }
}

fn ensure_custom_eq_fn_in_ctx(
    hir: &HirModule,
    base_fn_count: usize,
    extra_fns: &mut Vec<MirFn>,
    helpers: &mut Vec<(Type, FnId)>,
    ty: &Type,
) -> Option<FnId> {
    if let Some(fid) = find_custom_eq_fn(hir, ty) {
        return Some(fid);
    }
    let mut vs = HashSet::new();
    let mut ve = HashSet::new();
    if !hir_type_contains_custom_eq_inner(hir, ty, &mut vs, &mut ve) {
        return None;
    }
    let key = canonical_eq_key(hir, ty);
    if let Some((_, fid)) = helpers.iter().find(|(k, _)| *k == key) {
        return Some(*fid);
    }
    let slot = extra_fns.len();
    let fn_id = FnId(base_fn_count + slot);
    let helper_idx = helpers.len();
    helpers.push((key.clone(), fn_id));
    extra_fns.push(placeholder_eq_fn(fn_id, helper_idx));

    let built = build_composite_eq_fn(
        hir,
        base_fn_count,
        extra_fns,
        helpers,
        fn_id,
        helper_idx,
        &key,
    );
    extra_fns[slot] = built;
    Some(fn_id)
}

fn placeholder_eq_fn(fn_id: FnId, helper_idx: usize) -> MirFn {
    MirFn {
        id: fn_id,
        vis_pub: false,
        pkg: None,
        name: format!("__eq_{helper_idx}"),
        owner: None,
        is_generic_template: false,
        type_params: Vec::new(),
        c_name: None,
        instantiated_from: None,
        params: Vec::new(),
        param_modes: Vec::new(),
        param_enters_type_param: Vec::new(),
        return_type: MirType::Bool,
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: None,
        is_std: false,
        int_width: IntWidth::Portable32Or64,
        is_test: false,
        locals: Vec::new(),
        blocks: Vec::new(),
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        is_custom_eq: true,
        rule_check_struct: None,
        rule_check_elem: None,
        rule_check_coll: None,
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        span: Span::new(0, 0),
        decl_line: 0,
    }
}

struct EqFnBuilder<'a> {
    hir: &'a HirModule,
    base_fn_count: usize,
    extra_fns: &'a mut Vec<MirFn>,
    helpers: &'a mut Vec<(Type, FnId)>,
    locals: Vec<MirLocal>,
    blocks: Vec<BasicBlock>,
}

impl<'a> EqFnBuilder<'a> {
    fn new(
        hir: &'a HirModule,
        base_fn_count: usize,
        extra_fns: &'a mut Vec<MirFn>,
        helpers: &'a mut Vec<(Type, FnId)>,
    ) -> Self {
        Self {
            hir,
            base_fn_count,
            extra_fns,
            helpers,
            locals: Vec::new(),
            blocks: Vec::new(),
        }
    }

    fn alloc_local(
        &mut self,
        name: String,
        ty: MirType,
        is_param: bool,
        is_borrowed: bool,
    ) -> MirLocalId {
        let id = MirLocalId(self.locals.len());
        self.locals.push(MirLocal {
            id,
            name,
            ty,
            is_param,
            is_temp: !is_param,
            is_mut: !is_param && !is_borrowed,
            mode: ParamMode::Read,
            is_ghost: false,
            is_with_loan: false,
            is_borrowed,
            decl_depth: u32::from(!is_param),
            source_expr: None,
            elem_rule: None,
            decl_span: Span::new(0, 0),
            decl_line: 0,
        });
        id
    }

    fn alloc_tmp(&mut self, ty: MirType, is_borrowed: bool) -> Place {
        let name = format!("_t{}", self.locals.len());
        let id = self.alloc_local(name, ty.clone(), false, is_borrowed);
        Place::local(id, ty)
    }

    fn new_block(&mut self) -> BlockId {
        let id = BlockId(self.blocks.len());
        self.blocks.push(BasicBlock {
            id,
            stmts: Vec::new(),
            terminator: Terminator::Unreachable,
            term_line: 0,
            term_span: Span::new(0, 0),
            alloc_holder: None,
            in_alloc_none: false,
        });
        id
    }

    fn push_stmt(&mut self, bb: BlockId, stmt: MirStmt) {
        self.blocks[bb.0].stmts.push(stmt);
    }

    fn set_term(&mut self, bb: BlockId, term: Terminator) {
        self.blocks[bb.0].terminator = term;
    }

    fn emit_assign(&mut self, bb: BlockId, place: Place, rvalue: Rvalue) {
        self.push_stmt(
            bb,
            MirStmt::Assign {
                place,
                rvalue: Box::new(rvalue),
                span: Span::new(0, 0),
                line: 0,
            },
        );
    }

    fn emit_sub_eq(&mut self, bb: BlockId, sub_ty: &Type, a_op: Operand, b_op: Operand) -> Place {
        let res = self.alloc_tmp(MirType::Bool, false);
        if let Some(sub_fid) = ensure_custom_eq_fn_in_ctx(
            self.hir,
            self.base_fn_count,
            self.extra_fns,
            self.helpers,
            sub_ty,
        ) {
            self.push_stmt(
                bb,
                MirStmt::Call {
                    callee: sub_fid,
                    args: vec![a_op, b_op],
                    arg_spans: vec![Span::new(0, 0), Span::new(0, 0)],
                    dest: Some(res.clone()),
                    span: Span::new(0, 0),
                    line: 0,
                },
            );
        } else {
            let mir_ty = lower_type(sub_ty, &self.hir.distincts);
            self.emit_assign(
                bb,
                res.clone(),
                Rvalue::Binary {
                    op: BinaryOp::Eq,
                    lhs: a_op,
                    rhs: b_op,
                    operand_ty: mir_ty,
                    result_ty: MirType::Bool,
                },
            );
        }
        res
    }

    fn emit_tag_eq_guard(
        &mut self,
        entry: BlockId,
        a: &Place,
        b: &Place,
        false_bb: BlockId,
    ) -> (Place, BlockId) {
        let i32_ty = MirType::Int(IntKind::I32);
        let ta = self.alloc_tmp(i32_ty.clone(), false);
        let tb = self.alloc_tmp(i32_ty.clone(), false);
        self.emit_assign(entry, ta.clone(), Rvalue::ReadTag(a.clone()));
        self.emit_assign(entry, tb.clone(), Rvalue::ReadTag(b.clone()));
        let same = self.alloc_tmp(MirType::Bool, false);
        self.emit_assign(
            entry,
            same.clone(),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(ta.clone()),
                rhs: Operand::Copy(tb),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
        let next_bb = self.new_block();
        self.set_term(
            entry,
            Terminator::Branch {
                cond: Operand::Copy(same),
                then_bb: next_bb,
                else_bb: false_bb,
                line: 0,
            },
        );
        (ta, next_bb)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_indexed_loop(
        &mut self,
        entry: BlockId,
        a: &Place,
        b: &Place,
        elem_hir: &Type,
        len_op: Operand,
        container: IndexContainer,
        true_bb: BlockId,
        false_bb: BlockId,
    ) {
        let int_ty = MirType::Int(IntKind::Int);
        let idx = self.alloc_tmp(int_ty.clone(), false);
        self.emit_assign(
            entry,
            idx.clone(),
            Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
        );

        let hdr_bb = self.new_block();
        let body_bb = self.new_block();
        let step_bb = self.new_block();
        self.set_term(entry, Terminator::Goto(hdr_bb));

        let cond = self.alloc_tmp(MirType::Bool, false);
        self.emit_assign(
            hdr_bb,
            cond.clone(),
            Rvalue::Binary {
                op: BinaryOp::Lt,
                lhs: Operand::Copy(idx.clone()),
                rhs: len_op,
                operand_ty: int_ty.clone(),
                result_ty: MirType::Bool,
            },
        );
        self.set_term(
            hdr_bb,
            Terminator::Branch {
                cond: Operand::Copy(cond),
                then_bb: body_bb,
                else_bb: true_bb,
                line: 0,
            },
        );

        let elem_mir = lower_type(elem_hir, &self.hir.distincts);
        let mut a_el = a.clone();
        a_el.projections.push(Projection::Index {
            index: Operand::Copy(idx.clone()),
            elem_ty: elem_mir.clone(),
            container,
        });
        a_el.ty = elem_mir.clone();
        let mut b_el = b.clone();
        b_el.projections.push(Projection::Index {
            index: Operand::Copy(idx.clone()),
            elem_ty: elem_mir.clone(),
            container,
        });
        b_el.ty = elem_mir;

        let ok = self.emit_sub_eq(body_bb, elem_hir, Operand::Copy(a_el), Operand::Copy(b_el));
        self.set_term(
            body_bb,
            Terminator::Branch {
                cond: Operand::Copy(ok),
                then_bb: step_bb,
                else_bb: false_bb,
                line: 0,
            },
        );

        self.emit_assign(
            step_bb,
            idx.clone(),
            Rvalue::Binary {
                op: BinaryOp::Add,
                lhs: Operand::Copy(idx),
                rhs: Operand::ConstInt(1, IntKind::Int),
                operand_ty: int_ty.clone(),
                result_ty: int_ty,
            },
        );
        self.set_term(step_bb, Terminator::Goto(hdr_bb));
    }
}

fn build_composite_eq_fn(
    hir: &HirModule,
    base_fn_count: usize,
    extra_fns: &mut Vec<MirFn>,
    helpers: &mut Vec<(Type, FnId)>,
    fn_id: FnId,
    helper_idx: usize,
    ty: &Type,
) -> MirFn {
    let mir_ty = lower_type(ty, &hir.distincts);
    let mut b = EqFnBuilder::new(hir, base_fn_count, extra_fns, helpers);
    let a_id = b.alloc_local("a".to_string(), mir_ty.clone(), true, false);
    let b_id = b.alloc_local("b".to_string(), mir_ty.clone(), true, false);
    let a = Place::local(a_id, mir_ty.clone());
    let b_pl = Place::local(b_id, mir_ty.clone());

    let entry = b.new_block();
    let true_bb = b.new_block();
    let false_bb = b.new_block();
    b.set_term(true_bb, Terminator::Return(Some(Operand::ConstBool(true))));
    b.set_term(
        false_bb,
        Terminator::Return(Some(Operand::ConstBool(false))),
    );

    match ty.peel_alias() {
        Type::Option(inner) => emit_option_eq(&mut b, entry, &a, &b_pl, inner, true_bb, false_bb),
        Type::Result { ok, err } => {
            emit_result_eq(&mut b, entry, &a, &b_pl, ok, err, true_bb, false_bb);
        }
        Type::Struct(sid) => emit_struct_eq(&mut b, entry, &a, &b_pl, *sid, true_bb, false_bb),
        Type::Enum(eid) => emit_enum_eq(&mut b, entry, &a, &b_pl, *eid, true_bb, false_bb),
        Type::List(elem) => {
            emit_seq_eq(
                &mut b,
                entry,
                &a,
                &b_pl,
                elem,
                LenContainer::List,
                IndexContainer::List,
                true_bb,
                false_bb,
            );
        }
        Type::View(elem) => {
            emit_seq_eq(
                &mut b,
                entry,
                &a,
                &b_pl,
                elem,
                LenContainer::View,
                IndexContainer::View,
                true_bb,
                false_bb,
            );
        }
        Type::Array { len, elem } => {
            if *len == 0 {
                b.set_term(entry, Terminator::Goto(true_bb));
            } else {
                let len_val = i128::try_from(*len).unwrap_or(0);
                b.emit_indexed_loop(
                    entry,
                    &a,
                    &b_pl,
                    elem,
                    Operand::ConstInt(len_val, IntKind::Int),
                    IndexContainer::FixedArray(*len),
                    true_bb,
                    false_bb,
                );
            }
        }
        Type::Ref(inner) => {
            let inner_mir = lower_type(inner, &b.hir.distincts);
            let va = b.alloc_tmp(inner_mir.clone(), true);
            let vb = b.alloc_tmp(inner_mir.clone(), true);
            b.emit_assign(
                entry,
                va.clone(),
                Rvalue::RefGet {
                    place: a,
                    inner_ty: inner_mir.clone(),
                },
            );
            b.emit_assign(
                entry,
                vb.clone(),
                Rvalue::RefGet {
                    place: b_pl,
                    inner_ty: inner_mir,
                },
            );
            let res = b.emit_sub_eq(entry, inner, Operand::Copy(va), Operand::Copy(vb));
            b.set_term(entry, Terminator::Return(Some(Operand::Copy(res))));
        }
        Type::Ptr(inner) | Type::MutPtr(inner) => {
            let inner_mir = lower_type(inner, &b.hir.distincts);
            let mut a_d = a;
            a_d.projections.push(Projection::PtrDeref {
                inner_ty: inner_mir.clone(),
            });
            a_d.ty = inner_mir.clone();
            let mut b_d = b_pl;
            b_d.projections.push(Projection::PtrDeref {
                inner_ty: inner_mir.clone(),
            });
            b_d.ty = inner_mir;
            let res = b.emit_sub_eq(entry, inner, Operand::Copy(a_d), Operand::Copy(b_d));
            b.set_term(entry, Terminator::Return(Some(Operand::Copy(res))));
        }
        _ => {
            let res = b.emit_sub_eq(entry, ty, Operand::Copy(a), Operand::Copy(b_pl));
            b.set_term(entry, Terminator::Return(Some(Operand::Copy(res))));
        }
    }

    MirFn {
        id: fn_id,
        vis_pub: false,
        pkg: None,
        name: format!("__eq_{helper_idx}"),
        owner: None,
        is_generic_template: false,
        type_params: Vec::new(),
        c_name: None,
        instantiated_from: None,
        params: vec![a_id, b_id],
        param_modes: vec![ParamMode::Read, ParamMode::Read],
        param_enters_type_param: vec![false, false],
        return_type: MirType::Bool,
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: None,
        is_std: false,
        int_width: IntWidth::Portable32Or64,
        is_test: false,
        locals: b.locals,
        blocks: b.blocks,
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        is_custom_eq: true,
        rule_check_struct: None,
        rule_check_elem: None,
        rule_check_coll: None,
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        span: Span::new(0, 0),
        decl_line: 0,
    }
}

fn emit_option_eq(
    b: &mut EqFnBuilder<'_>,
    entry: BlockId,
    a: &Place,
    b_pl: &Place,
    inner: &Type,
    true_bb: BlockId,
    false_bb: BlockId,
) {
    let (ta, tag_bb) = b.emit_tag_eq_guard(entry, a, b_pl, false_bb);
    let is_none = b.alloc_tmp(MirType::Bool, false);
    b.emit_assign(
        tag_bb,
        is_none.clone(),
        Rvalue::Binary {
            op: BinaryOp::Eq,
            lhs: Operand::Copy(ta),
            rhs: Operand::ConstInt(0, IntKind::I32),
            operand_ty: MirType::Int(IntKind::I32),
            result_ty: MirType::Bool,
        },
    );
    let some_bb = b.new_block();
    b.set_term(
        tag_bb,
        Terminator::Branch {
            cond: Operand::Copy(is_none),
            then_bb: true_bb,
            else_bb: some_bb,
            line: 0,
        },
    );
    let inner_mir = lower_type(inner, &b.hir.distincts);
    let pa = b.alloc_tmp(inner_mir.clone(), true);
    let pb = b.alloc_tmp(inner_mir, true);
    b.emit_assign(
        some_bb,
        pa.clone(),
        Rvalue::ReadPayload {
            place: a.clone(),
            kind: PayloadKind::OptionSome,
            field_idx: 0,
            move_out: false,
        },
    );
    b.emit_assign(
        some_bb,
        pb.clone(),
        Rvalue::ReadPayload {
            place: b_pl.clone(),
            kind: PayloadKind::OptionSome,
            field_idx: 0,
            move_out: false,
        },
    );
    let res = b.emit_sub_eq(some_bb, inner, Operand::Copy(pa), Operand::Copy(pb));
    b.set_term(some_bb, Terminator::Return(Some(Operand::Copy(res))));
}

#[allow(clippy::too_many_arguments)]
fn emit_result_eq(
    b: &mut EqFnBuilder<'_>,
    entry: BlockId,
    a: &Place,
    b_pl: &Place,
    ok: &Type,
    err: &Type,
    true_bb: BlockId,
    false_bb: BlockId,
) {
    let (ta, tag_bb) = b.emit_tag_eq_guard(entry, a, b_pl, false_bb);
    let is_ok = b.alloc_tmp(MirType::Bool, false);
    b.emit_assign(
        tag_bb,
        is_ok.clone(),
        Rvalue::Binary {
            op: BinaryOp::Eq,
            lhs: Operand::Copy(ta),
            rhs: Operand::ConstInt(0, IntKind::I32),
            operand_ty: MirType::Int(IntKind::I32),
            result_ty: MirType::Bool,
        },
    );
    let ok_bb = b.new_block();
    let err_bb = b.new_block();
    b.set_term(
        tag_bb,
        Terminator::Branch {
            cond: Operand::Copy(is_ok),
            then_bb: ok_bb,
            else_bb: err_bb,
            line: 0,
        },
    );
    emit_payload_return(b, ok_bb, a, b_pl, ok, PayloadKind::ResultOk, true_bb);
    emit_payload_return(b, err_bb, a, b_pl, err, PayloadKind::ResultErr, true_bb);
}

fn emit_payload_return(
    b: &mut EqFnBuilder<'_>,
    bb: BlockId,
    a: &Place,
    b_pl: &Place,
    ty: &Type,
    kind: PayloadKind,
    true_bb: BlockId,
) {
    if *ty.peel_alias() == Type::Void {
        b.set_term(bb, Terminator::Goto(true_bb));
        return;
    }
    let mir_ty = lower_type(ty, &b.hir.distincts);
    let pa = b.alloc_tmp(mir_ty.clone(), true);
    let pb = b.alloc_tmp(mir_ty, true);
    b.emit_assign(
        bb,
        pa.clone(),
        Rvalue::ReadPayload {
            place: a.clone(),
            kind,
            field_idx: 0,
            move_out: false,
        },
    );
    b.emit_assign(
        bb,
        pb.clone(),
        Rvalue::ReadPayload {
            place: b_pl.clone(),
            kind,
            field_idx: 0,
            move_out: false,
        },
    );
    let res = b.emit_sub_eq(bb, ty, Operand::Copy(pa), Operand::Copy(pb));
    b.set_term(bb, Terminator::Return(Some(Operand::Copy(res))));
}

fn emit_struct_eq(
    b: &mut EqFnBuilder<'_>,
    entry: BlockId,
    a: &Place,
    b_pl: &Place,
    sid: StructId,
    true_bb: BlockId,
    false_bb: BlockId,
) {
    let fields: Vec<Type> = b.hir.structs[sid.0]
        .fields
        .iter()
        .map(|f| f.ty.clone())
        .collect();
    if fields.is_empty() {
        b.set_term(entry, Terminator::Goto(true_bb));
        return;
    }
    let mut cur_bb = entry;
    for (fi, fty) in fields.iter().enumerate() {
        let f_mir = lower_type(fty, &b.hir.distincts);
        let mut fa = a.clone();
        fa.projections.push(Projection::Field {
            struct_id: sid,
            field_idx: fi,
            field_ty: f_mir.clone(),
        });
        fa.ty = f_mir.clone();
        let mut fb = b_pl.clone();
        fb.projections.push(Projection::Field {
            struct_id: sid,
            field_idx: fi,
            field_ty: f_mir.clone(),
        });
        fb.ty = f_mir;
        let ok = b.emit_sub_eq(cur_bb, fty, Operand::Copy(fa), Operand::Copy(fb));
        let next_bb = if fi + 1 < fields.len() {
            b.new_block()
        } else {
            true_bb
        };
        b.set_term(
            cur_bb,
            Terminator::Branch {
                cond: Operand::Copy(ok),
                then_bb: next_bb,
                else_bb: false_bb,
                line: 0,
            },
        );
        cur_bb = next_bb;
    }
}

fn emit_enum_eq(
    b: &mut EqFnBuilder<'_>,
    entry: BlockId,
    a: &Place,
    b_pl: &Place,
    eid: EnumId,
    true_bb: BlockId,
    false_bb: BlockId,
) {
    let (ta, mut cur_bb) = b.emit_tag_eq_guard(entry, a, b_pl, false_bb);
    let variants: Vec<Vec<Type>> = b.hir.enums[eid.0]
        .variants
        .iter()
        .map(|v| v.fields.iter().map(|f| f.ty.clone()).collect())
        .collect();
    let i32_ty = MirType::Int(IntKind::I32);

    for (vi, fields) in variants.iter().enumerate() {
        let is_v = b.alloc_tmp(MirType::Bool, false);
        b.emit_assign(
            cur_bb,
            is_v.clone(),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(ta.clone()),
                rhs: Operand::ConstInt(i128::try_from(vi).unwrap_or(0), IntKind::I32),
                operand_ty: i32_ty.clone(),
                result_ty: MirType::Bool,
            },
        );
        let next_v_bb = if vi + 1 < variants.len() {
            b.new_block()
        } else {
            false_bb
        };
        if fields.is_empty() {
            b.set_term(
                cur_bb,
                Terminator::Branch {
                    cond: Operand::Copy(is_v),
                    then_bb: true_bb,
                    else_bb: next_v_bb,
                    line: 0,
                },
            );
            cur_bb = next_v_bb;
            continue;
        }
        let mut field_bb = b.new_block();
        b.set_term(
            cur_bb,
            Terminator::Branch {
                cond: Operand::Copy(is_v),
                then_bb: field_bb,
                else_bb: next_v_bb,
                line: 0,
            },
        );
        let kind = PayloadKind::Enum {
            enum_id: eid,
            variant_idx: vi,
        };
        for (fi, fty) in fields.iter().enumerate() {
            let f_mir = lower_type(fty, &b.hir.distincts);
            let pa = b.alloc_tmp(f_mir.clone(), true);
            let pb = b.alloc_tmp(f_mir, true);
            b.emit_assign(
                field_bb,
                pa.clone(),
                Rvalue::ReadPayload {
                    place: a.clone(),
                    kind,
                    field_idx: fi,
                    move_out: false,
                },
            );
            b.emit_assign(
                field_bb,
                pb.clone(),
                Rvalue::ReadPayload {
                    place: b_pl.clone(),
                    kind,
                    field_idx: fi,
                    move_out: false,
                },
            );
            let ok = b.emit_sub_eq(field_bb, fty, Operand::Copy(pa), Operand::Copy(pb));
            let cont_bb = if fi + 1 < fields.len() {
                b.new_block()
            } else {
                true_bb
            };
            b.set_term(
                field_bb,
                Terminator::Branch {
                    cond: Operand::Copy(ok),
                    then_bb: cont_bb,
                    else_bb: false_bb,
                    line: 0,
                },
            );
            field_bb = cont_bb;
        }
        cur_bb = next_v_bb;
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_seq_eq(
    b: &mut EqFnBuilder<'_>,
    entry: BlockId,
    a: &Place,
    b_pl: &Place,
    elem: &Type,
    len_container: LenContainer,
    index_container: IndexContainer,
    true_bb: BlockId,
    false_bb: BlockId,
) {
    let int_ty = MirType::Int(IntKind::Int);
    let la = b.alloc_tmp(int_ty.clone(), false);
    let lb = b.alloc_tmp(int_ty.clone(), false);
    b.emit_assign(
        entry,
        la.clone(),
        Rvalue::Len {
            place: a.clone(),
            container: len_container,
        },
    );
    b.emit_assign(
        entry,
        lb.clone(),
        Rvalue::Len {
            place: b_pl.clone(),
            container: len_container,
        },
    );
    let same_len = b.alloc_tmp(MirType::Bool, false);
    b.emit_assign(
        entry,
        same_len.clone(),
        Rvalue::Binary {
            op: BinaryOp::Eq,
            lhs: Operand::Copy(la.clone()),
            rhs: Operand::Copy(lb),
            operand_ty: int_ty,
            result_ty: MirType::Bool,
        },
    );
    let loop_init = b.new_block();
    b.set_term(
        entry,
        Terminator::Branch {
            cond: Operand::Copy(same_len),
            then_bb: loop_init,
            else_bb: false_bb,
            line: 0,
        },
    );
    b.emit_indexed_loop(
        loop_init,
        a,
        b_pl,
        elem,
        Operand::Copy(la),
        index_container,
        true_bb,
        false_bb,
    );
}
