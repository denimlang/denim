//! Lowering of MIR `Rvalue` expressions into C11 `CExpr` trees.

use crate::c_ast::CTree;
use crate::c_ast::child;
use crate::print::expr_text;
use denim_mir::{
    BinaryOp, IndexContainer, LenContainer, MirFn, MirType, Operand, PayloadKind, Place, Rvalue,
    UnaryOp,
};
use denim_sema::IntKind;

use crate::c_ast::{
    CBitOp, CCmpOp, CDivOp, CExpr, CExprKind, CFloatOp, CInit, CShiftOp, CType, CWrapOp,
    RuntimeHelper,
};

use super::types::OptionLayout;
use super::{Emitter, field_access};

impl Emitter<'_> {
    pub(super) fn emit_rvalue(
        &mut self,
        f: &MirFn,
        rv: &Rvalue,
        dest_ty: &MirType,
        line: u32,
    ) -> CExpr {
        match rv {
            Rvalue::Use(op) => {
                let value = self.emit_operand(f, op);
                self.literal_as(value, dest_ty)
            }
            Rvalue::ConstFloat { bits, kind } => CExpr::float(*bits, *kind),
            Rvalue::Unary { op, operand, ty } => self.emit_unary_rvalue(f, *op, operand, ty),
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty,
                result_ty,
            } => self.emit_binary_rvalue(f, *op, lhs, rhs, operand_ty, result_ty),
            Rvalue::Widen { operand, from, to } => CExpr::int_cast(
                child(
                    CExpr::read_int(self.emit_operand(f, operand), *from, &mut self.tree),
                    &mut self.tree,
                ),
                *to,
            ),
            Rvalue::Convert { operand, from, to } => {
                let inner = self.emit_operand(f, operand);
                if from == to {
                    inner
                } else {
                    CExpr::int_cast(
                        child(
                            CExpr::read_int(inner, *from, &mut self.tree),
                            &mut self.tree,
                        ),
                        *to,
                    )
                }
            }
            Rvalue::IntFits { operand, from, to } => {
                self.emit_int_fits_rvalue(f, operand, *from, *to)
            }
            Rvalue::ArrayToView { .. }
            | Rvalue::ListToView { .. }
            | Rvalue::ReadString(_)
            | Rvalue::ListZero { .. }
            | Rvalue::ListLit { .. }
            | Rvalue::ListPop { .. }
            | Rvalue::ListClone { .. }
            | Rvalue::ListTryClone { .. }
            | Rvalue::ListTryPush { .. }
            | Rvalue::ListTryInsert { .. }
            | Rvalue::ListTryReserve { .. }
            | Rvalue::Slice { .. }
            | Rvalue::Len { .. } => self.emit_container_rvalue(f, rv, dest_ty, line),
            Rvalue::ValueClone { .. }
            | Rvalue::ValueTryClone { .. }
            | Rvalue::CloneIn { .. }
            | Rvalue::TryCloneIn { .. } => self.emit_clone_rvalue(f, rv, line),
            Rvalue::RefNew { .. }
            | Rvalue::RefTryNew { .. }
            | Rvalue::RefClone { .. }
            | Rvalue::RefGet { .. }
            | Rvalue::RefMakeMut { .. }
            | Rvalue::RefTryMakeMut { .. }
            | Rvalue::RefSame { .. }
            | Rvalue::WeakNew { .. }
            | Rvalue::WeakClone { .. }
            | Rvalue::WeakUpgrade { .. }
            | Rvalue::AtomicNew { .. }
            | Rvalue::LockNew { .. }
            | Rvalue::AtomicLoad { .. }
            | Rvalue::LockGet { .. }
            | Rvalue::AtomicAdd { .. }
            | Rvalue::AtomicCompareExchange { .. }
            | Rvalue::LockReplace { .. }
            | Rvalue::Replace { .. } => self.emit_rc_or_sync_rvalue(f, rv, dest_ty, line),
            Rvalue::StdIntrinsic { kind, args, ret_ty } => {
                self.emit_std_intrinsic_rvalue(f, *kind, args, ret_ty)
            }
            Rvalue::MakeClosure { .. } => self.emit_closure_rvalue(f, rv, line),
            Rvalue::Format { .. } => unreachable!("Format handled directly in emit_assign_stmt"),
            Rvalue::ArrayLit { .. }
            | Rvalue::ArrayZero { .. }
            | Rvalue::StructLit { .. }
            | Rvalue::EnumLit { .. }
            | Rvalue::OptionSome(_)
            | Rvalue::OptionNone
            | Rvalue::ResultOk(_)
            | Rvalue::ResultErr(_) => self.emit_aggregate_rvalue(f, rv, dest_ty),
            Rvalue::ReadTag(place) => {
                let tag = self.emit_read_tag(f, place);
                let ty = self.lower_type(dest_ty);
                CExpr::converted(tag, ty, &mut self.tree)
            }
            Rvalue::ReadPayload {
                place,
                kind,
                field_idx,
                move_out,
            } => self.emit_read_payload(f, place, kind, *field_idx, *move_out, dest_ty),
            Rvalue::AddrOfPayload {
                place,
                kind,
                field_idx,
            } => self.emit_addr_of_payload(f, place, kind, *field_idx, dest_ty),
            Rvalue::ViewAddrOf { place, .. } => {
                let ptr_ty = self.lower_type(dest_ty);
                CExpr::cast(
                    ptr_ty,
                    child(
                        CExpr::addr_of(
                            child(self.emit_place(f, place), &mut self.tree),
                            &mut self.tree,
                        ),
                        &mut self.tree,
                    ),
                )
            }
            Rvalue::PtrSame { lhs, rhs } => self.emit_ptr_same(f, lhs, rhs),
            Rvalue::SizeOf(ty) => {
                let c_ty = self.lower_type(ty);
                CExpr::cast(
                    CType::Int(IntKind::Int),
                    child(CExpr::size_of(c_ty), &mut self.tree),
                )
            }
            Rvalue::AlignOf(ty) => {
                let c_ty = self.lower_type(ty);
                CExpr::cast(
                    CType::Int(IntKind::Int),
                    child(CExpr::align_of(c_ty), &mut self.tree),
                )
            }
            Rvalue::RawRead { ptr, .. } => {
                let p_c = self.emit_operand(f, ptr);
                CExpr::deref(child(p_c, &mut self.tree), &self.tree)
            }
            Rvalue::RawSlice {
                ptr, len, elem_ty, ..
            } => {
                let p_c = self.emit_operand(f, ptr);
                let l_c = self.emit_operand(f, len);
                let view_c_ty = self.lower_type(dest_ty);
                let elem_c_ty = self.lower_type(elem_ty);
                let data_expr = CExpr::cast(
                    CType::Ptr(child(elem_c_ty, &mut self.tree)),
                    child(
                        CExpr::cast(CType::UIntPtr, child(p_c, &mut self.tree)),
                        &mut self.tree,
                    ),
                );
                let len_expr = CExpr::cast(CType::Int(IntKind::Int), child(l_c, &mut self.tree));
                CExpr::compound(
                    view_c_ty,
                    child(
                        crate::c_ast::CInit::StructFields(vec![
                            ("data".to_string(), crate::c_ast::CInit::Expr(data_expr)),
                            ("len".to_string(), crate::c_ast::CInit::Expr(len_expr)),
                        ]),
                        &mut self.tree,
                    ),
                )
            }
            Rvalue::PtrCast { operand, from, to } => {
                let op_c = self.emit_operand(f, operand);
                let to_c = self.lower_type(to);
                match (from, to) {
                    (MirType::View { .. } | MirType::List { .. } | MirType::String, _) => {
                        let data = CExpr::field(
                            child(op_c, &mut self.tree),
                            "data".to_string(),
                            false,
                            &mut self.tree,
                        );
                        CExpr::cast(to_c, child(data, &mut self.tree))
                    }
                    (_, MirType::Int(_)) | (MirType::Int(_), _) => CExpr::cast(
                        to_c,
                        child(
                            CExpr::cast(CType::UIntPtr, child(op_c, &mut self.tree)),
                            &mut self.tree,
                        ),
                    ),
                    _ => CExpr::cast(
                        to_c,
                        child(
                            CExpr::cast(CType::UIntPtr, child(op_c, &mut self.tree)),
                            &mut self.tree,
                        ),
                    ),
                }
            }
        }
    }

    fn emit_int_fits_rvalue(
        &mut self,
        f: &MirFn,
        operand: &Operand,
        from: IntKind,
        to: IntKind,
    ) -> CExpr {
        self.helpers.insert(RuntimeHelper::ConvertFits { from, to });
        CExpr::call(
            format!("denim_rt_int_fits_{}_{}", from.name(), to.name()),
            vec![CExpr::read_int(
                self.emit_operand(f, operand),
                from,
                &mut self.tree,
            )],
            CType::Bool,
        )
    }

    fn emit_unary_rvalue(
        &mut self,
        f: &MirFn,
        op: UnaryOp,
        operand: &Operand,
        ty: &MirType,
    ) -> CExpr {
        let inner = self.emit_operand(f, operand);
        match op {
            UnaryOp::Deref => CExpr::deref(child(inner, &mut self.tree), &self.tree),
            UnaryOp::Not => CExpr::not(child(inner, &mut self.tree)),
            UnaryOp::BitNot => CExpr::bit_not(
                child(inner, &mut self.tree),
                ty.as_int().unwrap_or(IntKind::Int),
            ),
            UnaryOp::Neg => {
                if ty.as_float().is_some() {
                    CExpr::float_neg(child(inner, &mut self.tree), &self.tree)
                } else {
                    CExpr::wrap_neg(
                        ty.as_int().unwrap_or(IntKind::Int),
                        child(inner, &mut self.tree),
                    )
                }
            }
        }
    }

    fn emit_float_binary(op: BinaryOp, lhs_c: CExpr, rhs_c: CExpr, tree: &mut CTree) -> CExpr {
        let fop = match op {
            BinaryOp::Add => CFloatOp::Add,
            BinaryOp::Sub => CFloatOp::Sub,
            BinaryOp::Mul => CFloatOp::Mul,
            BinaryOp::Div => CFloatOp::Div,
            _ => unreachable!("non-arithmetic float op"),
        };
        CExpr::float_arith(fop, child(lhs_c, tree), child(rhs_c, tree), tree)
    }

    fn emit_cmp_rvalue(
        &mut self,
        op: BinaryOp,
        operand_ty: &MirType,
        lhs_c: CExpr,
        rhs_c: CExpr,
    ) -> CExpr {
        let cmp = match op {
            BinaryOp::Lt => CCmpOp::Lt,
            BinaryOp::LtEq => CCmpOp::LtEq,
            BinaryOp::Gt => CCmpOp::Gt,
            BinaryOp::GtEq => CCmpOp::GtEq,
            _ => unreachable!(),
        };
        if *operand_ty == MirType::String {
            let helper = self.ensure_str_cmp_helper();
            return CExpr::cmp(
                cmp,
                child(
                    CExpr::call_in(helper, vec![lhs_c, rhs_c], &self.tree),
                    &mut self.tree,
                ),
                child(CExpr::int(0, IntKind::Int), &mut self.tree),
            );
        }
        CExpr::cmp(
            cmp,
            child(lhs_c, &mut self.tree),
            child(rhs_c, &mut self.tree),
        )
    }

    fn emit_binary_rvalue(
        &mut self,
        f: &MirFn,
        op: BinaryOp,
        lhs: &Operand,
        rhs: &Operand,
        operand_ty: &MirType,
        result_ty: &MirType,
    ) -> CExpr {
        let mut lhs_c = self.emit_operand(f, lhs);
        let mut rhs_c = self.emit_operand(f, rhs);
        // `c_char` is only ever compared, as the byte it holds.
        let byte_ty = MirType::Int(IntKind::U8);
        let mut operand_ty = operand_ty;
        if *operand_ty == MirType::Int(IntKind::CChar) {
            lhs_c = CExpr::read_int(lhs_c, IntKind::CChar, &mut self.tree);
            rhs_c = CExpr::read_int(rhs_c, IntKind::CChar, &mut self.tree);
            operand_ty = &byte_ty;
        }
        // A shift count has a type of its own.
        lhs_c = self.literal_as(lhs_c, operand_ty);
        if !matches!(op, BinaryOp::Shl | BinaryOp::Shr) {
            rhs_c = self.literal_as(rhs_c, operand_ty);
        }
        match op {
            BinaryOp::Eq | BinaryOp::NotEq => {
                let cmp = self.emit_eq_rvalue(op == BinaryOp::NotEq, operand_ty, lhs_c, rhs_c);
                self.hide_self_comparison(cmp, operand_ty)
            }
            BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                let cmp = self.emit_cmp_rvalue(op, operand_ty, lhs_c, rhs_c);
                self.hide_self_comparison(cmp, operand_ty)
            }
            BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => {
                let bop = match op {
                    BinaryOp::BitAnd => CBitOp::And,
                    BinaryOp::BitOr => CBitOp::Or,
                    BinaryOp::BitXor => CBitOp::Xor,
                    _ => unreachable!(),
                };
                CExpr::bitwise(
                    bop,
                    child(lhs_c, &mut self.tree),
                    child(rhs_c, &mut self.tree),
                    result_ty.as_int().unwrap_or(IntKind::Int),
                )
            }
            BinaryOp::Shl | BinaryOp::Shr => CExpr::shift(
                if op == BinaryOp::Shl {
                    CShiftOp::Shl
                } else {
                    CShiftOp::Shr
                },
                result_ty.as_int().unwrap_or(IntKind::Int),
                child(lhs_c, &mut self.tree),
                child(rhs_c, &mut self.tree),
            ),
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                if operand_ty.as_float().is_some() {
                    return Self::emit_float_binary(op, lhs_c, rhs_c, &mut self.tree);
                }
                if matches!(operand_ty, MirType::RawPtr(_) | MirType::RawMutPtr(_))
                    && matches!(op, BinaryOp::Add | BinaryOp::Sub)
                {
                    return CExpr::ptr_arith(
                        child(lhs_c, &mut self.tree),
                        child(rhs_c, &mut self.tree),
                        op == BinaryOp::Sub,
                        &self.tree,
                    );
                }
                let wop = match op {
                    BinaryOp::Add => CWrapOp::Add,
                    BinaryOp::Sub => CWrapOp::Sub,
                    BinaryOp::Mul => CWrapOp::Mul,
                    _ => unreachable!(),
                };
                CExpr::wrap_arith(
                    wop,
                    result_ty.as_int().unwrap_or(IntKind::Int),
                    child(lhs_c, &mut self.tree),
                    child(rhs_c, &mut self.tree),
                )
            }
            BinaryOp::Div | BinaryOp::Rem => {
                if operand_ty.as_float().is_some() {
                    return Self::emit_float_binary(BinaryOp::Div, lhs_c, rhs_c, &mut self.tree);
                }
                let kind = result_ty.as_int().unwrap_or(IntKind::Int);
                if op == BinaryOp::Rem && kind.is_signed() {
                    self.helpers
                        .insert(crate::c_ast::RuntimeHelper::SignedRem(kind));
                }
                CExpr::div_rem(
                    if op == BinaryOp::Div {
                        CDivOp::Div
                    } else {
                        CDivOp::Rem
                    },
                    kind,
                    child(lhs_c, &mut self.tree),
                    child(rhs_c, &mut self.tree),
                )
            }
            BinaryOp::And => CExpr::and(child(lhs_c, &mut self.tree), child(rhs_c, &mut self.tree)),
            BinaryOp::Or => CExpr::or(child(lhs_c, &mut self.tree), child(rhs_c, &mut self.tree)),
        }
    }

    fn emit_eq_rvalue(
        &mut self,
        negate: bool,
        operand_ty: &MirType,
        lhs_c: CExpr,
        rhs_c: CExpr,
    ) -> CExpr {
        let eq_expr = self.emit_value_eq(operand_ty, lhs_c, rhs_c);
        if !negate {
            return eq_expr;
        }
        match eq_expr.kind {
            CExprKind::Cmp {
                op: CCmpOp::Eq,
                lhs,
                rhs,
            } => CExpr::cmp(CCmpOp::NotEq, lhs, rhs),
            _ => CExpr::not(child(eq_expr, &mut self.tree)),
        }
    }

    /// `x == x` is legal Denim, but clang rejects it under `-Wtautological-compare`.
    /// A cast of one side to its own type keeps the meaning and is accepted.
    fn hide_self_comparison(&mut self, cmp: CExpr, operand_ty: &MirType) -> CExpr {
        match cmp.kind {
            CExprKind::Cmp { op, lhs, rhs }
                if expr_text(&self.tree, &self.tree[lhs])
                    == expr_text(&self.tree, &self.tree[rhs]) =>
            {
                // A payload-free enum is compared by its tag.
                let ty = match operand_ty {
                    MirType::Enum(eid) => CType::Int(self.enum_tag_kind_of(*eid)),
                    _ => self.lower_type(operand_ty),
                };
                let rhs = child(CExpr::cast(ty, rhs), &mut self.tree);
                CExpr::cmp(op, lhs, rhs)
            }
            _ => cmp,
        }
    }

    fn emit_container_rvalue(
        &mut self,
        f: &MirFn,
        rv: &Rvalue,
        dest_ty: &MirType,
        line: u32,
    ) -> CExpr {
        match rv {
            Rvalue::ArrayToView {
                place,
                len,
                elem_ty,
            } => {
                let view_ty = self.lower_type(dest_ty);
                let data_init = if *len == 0 {
                    let sentinel = self.ensure_empty_view_sentinel(elem_ty);
                    CInit::Expr(CExpr::addr_of(
                        child(self.sentinel(sentinel), &mut self.tree),
                        &mut self.tree,
                    ))
                } else {
                    let arr_expr = self.emit_place(f, place);
                    let data_ty = CType::Ptr(child(self.lower_type(elem_ty), &mut self.tree));
                    CInit::Expr(CExpr::cast(
                        data_ty,
                        child(
                            field_access(arr_expr, "data", &mut self.tree),
                            &mut self.tree,
                        ),
                    ))
                };
                CExpr::compound(
                    view_ty,
                    child(
                        CInit::StructFields(vec![
                            ("data".to_string(), data_init),
                            (
                                "len".to_string(),
                                CInit::Expr(CExpr::int(
                                    i128::try_from(*len).unwrap_or(0),
                                    IntKind::Int,
                                )),
                            ),
                        ]),
                        &mut self.tree,
                    ),
                )
            }
            Rvalue::ListToView { place, elem_ty } => {
                self.emit_list_to_view_rvalue(f, place, elem_ty, dest_ty)
            }
            Rvalue::ReadString(place) => {
                let helper = self.ensure_str_view_helper();
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(helper, vec![p_expr], &self.tree)
            }
            Rvalue::ListZero { .. } => {
                let list_ty = self.lower_type(dest_ty);
                self.needs_free_fn = true;
                self.needs_stddef_h = true;
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::CurAlloc);
                CExpr::compound(
                    list_ty,
                    child(
                        CInit::StructFields(vec![
                            ("data".to_string(), CInit::Expr(CExpr::null())),
                            ("len".to_string(), CInit::Expr(CExpr::int(0, IntKind::Int))),
                            ("cap".to_string(), CInit::Expr(CExpr::int(0, IntKind::Int))),
                            (
                                "alloc".to_string(),
                                CInit::Expr(CExpr::call(
                                    "denim_rt_cur_alloc".to_string(),
                                    Vec::new(),
                                    CType::VoidPtr,
                                )),
                            ),
                        ]),
                        &mut self.tree,
                    ),
                )
            }
            Rvalue::ListLit { .. }
            | Rvalue::ListPop { .. }
            | Rvalue::ListClone { .. }
            | Rvalue::ListTryClone { .. }
            | Rvalue::ListTryPush { .. }
            | Rvalue::ListTryInsert { .. }
            | Rvalue::ListTryReserve { .. } => self.emit_list_op_rvalue(f, rv, line),
            Rvalue::Slice { .. } => self.emit_slice_rvalue(f, rv, dest_ty),
            Rvalue::Len { place, container } => match container {
                LenContainer::FixedArray(len) => {
                    CExpr::int(i128::try_from(*len).unwrap_or(0), IntKind::Int)
                }
                LenContainer::View | LenContainer::List | LenContainer::String => {
                    let v = self.emit_place(f, place);
                    field_access(v, "len", &mut self.tree)
                }
            },
            _ => unreachable!("only container rvalues dispatched here"),
        }
    }

    fn emit_list_to_view_rvalue(
        &mut self,
        f: &MirFn,
        place: &Place,
        elem_ty: &MirType,
        dest_ty: &MirType,
    ) -> CExpr {
        let view_ty = self.lower_type(dest_ty);
        let list_expr = self.emit_place(f, place);
        let data_f = field_access(list_expr.clone(), "data", &mut self.tree);
        let then_data = if place.ty == MirType::String {
            CExpr::cast(
                CType::Ptr(child(self.lower_type(elem_ty), &mut self.tree)),
                child(data_f.clone(), &mut self.tree),
            )
        } else {
            data_f.clone()
        };
        let sentinel = self.ensure_empty_view_sentinel(elem_ty);
        self.needs_stddef_h = true;
        CExpr::compound(
            view_ty,
            child(
                CInit::StructFields(vec![
                    (
                        "data".to_string(),
                        CInit::Expr(CExpr::ternary(
                            child(
                                CExpr::cmp(
                                    CCmpOp::NotEq,
                                    child(data_f, &mut self.tree),
                                    child(CExpr::null(), &mut self.tree),
                                ),
                                &mut self.tree,
                            ),
                            child(then_data, &mut self.tree),
                            child(
                                CExpr::addr_of(
                                    child(self.sentinel(sentinel), &mut self.tree),
                                    &mut self.tree,
                                ),
                                &mut self.tree,
                            ),
                            &self.tree,
                        )),
                    ),
                    (
                        "len".to_string(),
                        CInit::Expr(field_access(list_expr, "len", &mut self.tree)),
                    ),
                ]),
                &mut self.tree,
            ),
        )
    }

    fn emit_list_op_rvalue(&mut self, f: &MirFn, rv: &Rvalue, line: u32) -> CExpr {
        match rv {
            Rvalue::ListLit { .. } => {
                unreachable!("Rvalue::ListLit is emitted directly in emit_assign_stmt")
            }
            Rvalue::ListPop { place, elem_ty } => {
                let helper = self.ensure_list_pop_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(
                    helper,
                    vec![CExpr::addr_of(
                        child(p_expr, &mut self.tree),
                        &mut self.tree,
                    )],
                    &self.tree,
                )
            }
            Rvalue::ListClone { place, elem_ty } => {
                let list_ty = MirType::List {
                    elem: Box::new(elem_ty.clone()),
                };
                let helper = self.ensure_clone_helper(&list_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(
                    helper,
                    vec![
                        p_expr,
                        CExpr::string(self.cur_file.clone()),
                        CExpr::int(i128::from(line), IntKind::I32),
                    ],
                    &self.tree,
                )
            }
            Rvalue::ListTryClone { .. }
            | Rvalue::ListTryPush { .. }
            | Rvalue::ListTryInsert { .. }
            | Rvalue::ListTryReserve { .. } => self.emit_list_try_op_rvalue(f, rv, line),
            _ => unreachable!("only list op rvalues dispatched here"),
        }
    }

    fn emit_list_try_op_rvalue(&mut self, f: &MirFn, rv: &Rvalue, line: u32) -> CExpr {
        match rv {
            Rvalue::ListTryClone {
                place,
                elem_ty,
                err_enum,
            } => {
                let helper = self.ensure_list_try_clone_helper(elem_ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(helper, vec![p_expr], &self.tree)
            }
            Rvalue::ListTryPush {
                place,
                elem_ty,
                value,
                err_enum,
            } => {
                let helper = self.ensure_list_try_push_helper(elem_ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                CExpr::call_in(
                    helper,
                    vec![
                        CExpr::addr_of(child(p_expr, &mut self.tree), &mut self.tree),
                        v_expr,
                    ],
                    &self.tree,
                )
            }
            Rvalue::ListTryInsert {
                place,
                elem_ty,
                index,
                value,
                err_enum,
            } => {
                let helper = self.ensure_list_try_insert_helper(elem_ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                let i_expr = self.emit_operand(f, index);
                let v_expr = self.emit_operand(f, value);
                CExpr::call_in(
                    helper,
                    vec![
                        CExpr::addr_of(child(p_expr, &mut self.tree), &mut self.tree),
                        i_expr,
                        v_expr,
                    ],
                    &self.tree,
                )
            }
            Rvalue::ListTryReserve {
                place,
                elem_ty,
                cap,
                err_enum,
            } => {
                let helper = self.ensure_list_try_reserve_helper(elem_ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                let cap_expr = self.emit_operand(f, cap);
                CExpr::call_in(
                    helper,
                    vec![
                        CExpr::addr_of(child(p_expr, &mut self.tree), &mut self.tree),
                        cap_expr,
                        CExpr::string(self.cur_file.clone()),
                        CExpr::int(i128::from(line), IntKind::I32),
                    ],
                    &self.tree,
                )
            }
            _ => unreachable!("only fallible list op rvalues dispatched here"),
        }
    }

    fn emit_slice_rvalue(&mut self, f: &MirFn, rv: &Rvalue, dest_ty: &MirType) -> CExpr {
        let Rvalue::Slice {
            place,
            container,
            elem_ty,
            start,
            end,
            inclusive,
        } = rv
        else {
            unreachable!("only Slice dispatched here");
        };
        let view_ty = self.lower_type(dest_ty);
        let is_string = *container == IndexContainer::String;
        let empty_sentinel = if is_string {
            String::new()
        } else {
            self.ensure_empty_view_sentinel(elem_ty)
        };
        self.needs_stddef_h = true;
        let data_ptr = match container {
            IndexContainer::FixedArray(0) => CExpr::null(),
            IndexContainer::FixedArray(_) => {
                let base_expr = self.emit_place(f, place);
                let data_ty = CType::Ptr(child(self.lower_type(elem_ty), &mut self.tree));
                CExpr::cast(
                    data_ty,
                    child(
                        field_access(base_expr, "data", &mut self.tree),
                        &mut self.tree,
                    ),
                )
            }
            IndexContainer::View | IndexContainer::List | IndexContainer::String => {
                let base_expr = self.emit_place(f, place);
                field_access(base_expr, "data", &mut self.tree)
            }
        };
        let start_c = self.emit_operand(f, start);
        let end_c = self.emit_operand(f, end);
        let ty = view_ty.clone();
        let kind = CExprKind::SliceConstruct {
            view_ty,
            data_ptr: child(data_ptr, &mut self.tree),
            empty_sentinel,
            start: child(start_c, &mut self.tree),
            end: child(end_c, &mut self.tree),
            inclusive: *inclusive,
            is_string,
        };
        CExpr { kind, ty }
    }

    fn emit_clone_rvalue(&mut self, f: &MirFn, rv: &Rvalue, line: u32) -> CExpr {
        match rv {
            Rvalue::ValueClone { place, ty } => {
                let helper = self.ensure_clone_helper(ty);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(
                    helper,
                    vec![
                        p_expr,
                        CExpr::string(self.cur_file.clone()),
                        CExpr::int(i128::from(line), IntKind::I32),
                    ],
                    &self.tree,
                )
            }
            Rvalue::ValueTryClone {
                place,
                ty,
                err_enum,
            } => {
                let helper = self.ensure_value_try_clone_helper(ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(helper, vec![p_expr], &self.tree)
            }
            Rvalue::CloneIn { place, ty } => {
                self.needs_alloc_fn = true;
                let helper = self.ensure_clone_in_helper(ty);
                let p_expr = self.emit_place(f, place);
                let heap_alloc = CExpr::cast(
                    CType::VoidPtr,
                    child(
                        CExpr::addr_of(
                            child(
                                CExpr::ident(
                                    "denim_rt_heap_hdr",
                                    CType::Named("denim_rt_alloc_hdr".to_string()),
                                ),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        ),
                        &mut self.tree,
                    ),
                );
                CExpr::call_in(
                    helper,
                    vec![
                        p_expr,
                        heap_alloc,
                        CExpr::string(self.cur_file.clone()),
                        CExpr::int(i128::from(line), IntKind::I32),
                    ],
                    &self.tree,
                )
            }
            Rvalue::TryCloneIn {
                place,
                ty,
                err_enum,
            } => {
                self.needs_alloc_fn = true;
                let helper = self.ensure_try_clone_in_helper(ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                let heap_alloc = CExpr::cast(
                    CType::VoidPtr,
                    child(
                        CExpr::addr_of(
                            child(
                                CExpr::ident(
                                    "denim_rt_heap_hdr",
                                    CType::Named("denim_rt_alloc_hdr".to_string()),
                                ),
                                &mut self.tree,
                            ),
                            &mut self.tree,
                        ),
                        &mut self.tree,
                    ),
                );
                CExpr::call_in(helper, vec![p_expr, heap_alloc], &self.tree)
            }
            _ => unreachable!("only clone rvalues dispatched here"),
        }
    }

    fn emit_rc_or_sync_rvalue(
        &mut self,
        f: &MirFn,
        rv: &Rvalue,
        dest_ty: &MirType,
        line: u32,
    ) -> CExpr {
        match rv {
            Rvalue::RefNew { inner_ty, value } => {
                let helper = self.ensure_ref_new_helper(inner_ty);
                let v_expr = self.emit_operand(f, value);
                CExpr::call_in(
                    helper,
                    vec![
                        v_expr,
                        CExpr::string(self.cur_file.clone()),
                        CExpr::int(i128::from(line), IntKind::I32),
                    ],
                    &self.tree,
                )
            }
            Rvalue::RefTryNew {
                inner_ty,
                value,
                err_enum,
            } => {
                let helper = self.ensure_ref_try_new_helper(inner_ty, *err_enum);
                let v_expr = self.emit_operand(f, value);
                CExpr::call_in(helper, vec![v_expr], &self.tree)
            }
            Rvalue::RefClone { place, inner_ty } => {
                let helper = self.ensure_ref_clone_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(helper, vec![p_expr], &self.tree)
            }
            Rvalue::RefGet { place, .. } => CExpr::field(
                child(self.emit_place(f, place), &mut self.tree),
                "val".to_string(),
                true,
                &mut self.tree,
            ),
            Rvalue::RefMakeMut { place, inner_ty } => {
                let helper = self.ensure_ref_make_mut_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(
                    helper,
                    vec![
                        CExpr::addr_of(child(p_expr, &mut self.tree), &mut self.tree),
                        CExpr::string(self.cur_file.clone()),
                        CExpr::int(i128::from(line), IntKind::I32),
                    ],
                    &self.tree,
                )
            }
            Rvalue::RefTryMakeMut {
                place,
                inner_ty,
                err_enum,
            } => {
                let helper = self.ensure_ref_try_make_mut_helper(inner_ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(
                    helper,
                    vec![CExpr::addr_of(
                        child(p_expr, &mut self.tree),
                        &mut self.tree,
                    )],
                    &self.tree,
                )
            }
            Rvalue::RefSame { lhs, rhs, .. } => {
                let lhs_c = self.emit_operand(f, lhs);
                let rhs_c = self.emit_operand(f, rhs);
                if lhs_c == rhs_c {
                    CExpr::boolean(true)
                } else {
                    CExpr::cmp(
                        CCmpOp::Eq,
                        child(lhs_c, &mut self.tree),
                        child(rhs_c, &mut self.tree),
                    )
                }
            }
            Rvalue::WeakNew { place, inner_ty } | Rvalue::WeakClone { place, inner_ty } => {
                let helper = self.ensure_weak_inc_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(helper, vec![p_expr], &self.tree)
            }
            Rvalue::WeakUpgrade { place, inner_ty } => {
                let helper = self.ensure_weak_upgrade_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::call_in(helper, vec![p_expr], &self.tree)
            }
            Rvalue::AtomicNew { .. }
            | Rvalue::LockNew { .. }
            | Rvalue::AtomicLoad { .. }
            | Rvalue::LockGet { .. }
            | Rvalue::AtomicAdd { .. }
            | Rvalue::AtomicCompareExchange { .. }
            | Rvalue::LockReplace { .. }
            | Rvalue::Replace { .. } => self.emit_sync_rvalue(f, rv, dest_ty, line),
            _ => unreachable!("only ref/weak/atomic/lock rvalues dispatched here"),
        }
    }

    fn emit_sync_rvalue(&mut self, f: &MirFn, rv: &Rvalue, dest_ty: &MirType, line: u32) -> CExpr {
        match rv {
            Rvalue::AtomicNew { value, .. } | Rvalue::LockNew { value, .. } => {
                let c_ty = self.lower_type(dest_ty);
                let v_expr = self.emit_operand(f, value);
                CExpr::compound(
                    c_ty,
                    child(
                        CInit::StructFields(vec![("val".to_string(), CInit::Expr(v_expr))]),
                        &mut self.tree,
                    ),
                )
            }
            Rvalue::AtomicLoad { place, inner_ty } => {
                let val_c_ty = self.lower_type(inner_ty);
                let cell = self.emit_place(f, place);
                let val = field_access(cell, "val", &mut self.tree);
                self.atomic_op("__atomic_load_n", val, Vec::new(), val_c_ty)
            }
            Rvalue::LockGet { place, .. } => {
                field_access(self.emit_place(f, place), "val", &mut self.tree)
            }
            Rvalue::AtomicAdd {
                place,
                inner_ty,
                delta,
            } => {
                let kind = inner_ty.as_int().unwrap_or(IntKind::Int);
                let helper = self.ensure_atomic_add_helper(kind);
                let p_expr = self.emit_place(f, place);
                let d_expr = self.emit_operand(f, delta);
                let mut args = vec![
                    CExpr::addr_of(child(p_expr, &mut self.tree), &mut self.tree),
                    d_expr,
                ];
                if !kind.is_wrapping() {
                    args.push(CExpr::string(self.cur_file.clone()));
                    args.push(CExpr::int(i128::from(line), IntKind::I32));
                }
                CExpr::call_in(helper, args, &self.tree)
            }
            Rvalue::AtomicCompareExchange {
                place,
                inner_ty,
                current,
                new,
            } => {
                let helper = self.ensure_atomic_cas_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                let c_expr = self.emit_operand(f, current);
                let n_expr = self.emit_operand(f, new);
                CExpr::call_in(
                    helper,
                    vec![
                        CExpr::addr_of(child(p_expr, &mut self.tree), &mut self.tree),
                        c_expr,
                        n_expr,
                    ],
                    &self.tree,
                )
            }
            Rvalue::LockReplace {
                place,
                inner_ty,
                value,
            } => {
                let helper = self.ensure_lock_replace_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                CExpr::call_in(
                    helper,
                    vec![
                        CExpr::addr_of(child(p_expr, &mut self.tree), &mut self.tree),
                        v_expr,
                    ],
                    &self.tree,
                )
            }
            Rvalue::Replace { place, ty, value } => {
                let helper = self.ensure_replace_helper(ty);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                CExpr::call_in(
                    helper,
                    vec![
                        CExpr::addr_of(child(p_expr, &mut self.tree), &mut self.tree),
                        v_expr,
                    ],
                    &self.tree,
                )
            }
            _ => unreachable!("only sync rvalues dispatched here"),
        }
    }

    fn emit_closure_rvalue(&mut self, f: &MirFn, rv: &Rvalue, line: u32) -> CExpr {
        let Rvalue::MakeClosure {
            fn_id,
            is_own,
            captures,
            fn_ty,
            ..
        } = rv
        else {
            unreachable!("only MakeClosure dispatched here");
        };
        let c_fn_ty = self.lower_type(fn_ty);
        if captures.is_empty() {
            self.needs_stddef_h = true;
            CExpr::compound(
                c_fn_ty,
                child(
                    CInit::StructFields(vec![
                        (
                            "fn".to_string(),
                            CInit::Expr(CExpr::fn_value(
                                self.fn_c_names[fn_id.0].clone(),
                                &self.tree,
                            )),
                        ),
                        ("env".to_string(), CInit::Expr(CExpr::null())),
                        ("drop".to_string(), CInit::Expr(CExpr::null())),
                        ("clone".to_string(), CInit::Expr(CExpr::null())),
                    ]),
                    &mut self.tree,
                ),
            )
        } else {
            let mk_fn = self.ensure_closure_maker(*fn_id, fn_ty);
            let mut args: Vec<CExpr> = captures
                .iter()
                .enumerate()
                .map(|(i, c)| self.emit_closure_capture_operand(f, *fn_id, *is_own, i, c))
                .collect();
            args.push(CExpr::string(self.cur_file.clone()));
            args.push(CExpr::int(i128::from(line), IntKind::I32));
            CExpr::call_in(mk_fn, args, &self.tree)
        }
    }

    fn emit_aggregate_rvalue(&mut self, f: &MirFn, rv: &Rvalue, dest_ty: &MirType) -> CExpr {
        match rv {
            Rvalue::ArrayLit { elems, .. } => {
                let arr_ty = self.lower_type(dest_ty);
                let init = if elems.is_empty() {
                    CInit::Zero
                } else {
                    let elem_inits = elems
                        .iter()
                        .map(|e| CInit::Expr(self.emit_operand(f, e)))
                        .collect();
                    CInit::StructFields(vec![("data".to_string(), CInit::ArrayElems(elem_inits))])
                };
                CExpr::compound(arr_ty, child(init, &mut self.tree))
            }
            Rvalue::ArrayZero { .. } => {
                CExpr::compound(self.lower_type(dest_ty), child(CInit::Zero, &mut self.tree))
            }
            Rvalue::StructLit { struct_id, fields } => {
                let struct_ty = self.lower_type(dest_ty);
                let init = if fields.is_empty() {
                    CInit::Zero
                } else {
                    let sdef = &self.mir.structs[struct_id.0];
                    let inits: Vec<(String, CInit)> = fields
                        .iter()
                        .map(|(idx, op)| {
                            let fname = format!("f_{}", sdef.fields[*idx].name);
                            (fname, CInit::Expr(self.emit_operand(f, op)))
                        })
                        .collect();
                    CInit::StructFields(inits)
                };
                CExpr::compound(struct_ty, child(init, &mut self.tree))
            }
            Rvalue::EnumLit {
                enum_id,
                variant_idx,
                args,
            } => self.emit_enum_lit_rvalue(f, *enum_id, *variant_idx, args, dest_ty),
            Rvalue::OptionSome(_)
            | Rvalue::OptionNone
            | Rvalue::ResultOk(_)
            | Rvalue::ResultErr(_) => self.emit_option_or_result_rvalue(f, rv, dest_ty),
            _ => unreachable!("only aggregate rvalues dispatched here"),
        }
    }

    fn emit_option_or_result_rvalue(&mut self, f: &MirFn, rv: &Rvalue, dest_ty: &MirType) -> CExpr {
        match rv {
            Rvalue::OptionSome(val) => {
                let val_c = self.emit_operand(f, val);
                self.emit_option_some_expr(dest_ty, val_c)
            }
            Rvalue::OptionNone => self.emit_option_none_expr(dest_ty),
            Rvalue::ResultOk(opt_val) => {
                let res_ty = self.lower_type(dest_ty);
                let mut fields = vec![("tag".to_string(), CInit::Expr(CExpr::int(0, IntKind::U8)))];
                if let Some(val) = opt_val {
                    let val_c = self.emit_operand(f, val);
                    fields.push((
                        "data".to_string(),
                        CInit::StructFields(vec![(
                            "ok".to_string(),
                            CInit::StructFields(vec![("f_0".to_string(), CInit::Expr(val_c))]),
                        )]),
                    ));
                }
                CExpr::compound(res_ty, child(CInit::StructFields(fields), &mut self.tree))
            }
            Rvalue::ResultErr(val) => {
                let res_ty = self.lower_type(dest_ty);
                let val_c = self.emit_operand(f, val);
                CExpr::compound(
                    res_ty,
                    child(
                        CInit::StructFields(vec![
                            ("tag".to_string(), CInit::Expr(CExpr::int(1, IntKind::U8))),
                            (
                                "data".to_string(),
                                CInit::StructFields(vec![(
                                    "err".to_string(),
                                    CInit::StructFields(vec![(
                                        "f_0".to_string(),
                                        CInit::Expr(val_c),
                                    )]),
                                )]),
                            ),
                        ]),
                        &mut self.tree,
                    ),
                )
            }
            _ => unreachable!("only Option/Result rvalues dispatched here"),
        }
    }

    fn emit_read_tag(&mut self, f: &MirFn, place: &Place) -> CExpr {
        let base = self.emit_place(f, place);
        if let MirType::Option(inner) = &place.ty {
            match self.option_layout(inner) {
                OptionLayout::NullPtr => {
                    self.needs_stddef_h = true;
                    return CExpr::int_cast(
                        child(
                            CExpr::cmp(
                                CCmpOp::NotEq,
                                child(base, &mut self.tree),
                                child(CExpr::null(), &mut self.tree),
                            ),
                            &mut self.tree,
                        ),
                        IntKind::Int,
                    );
                }
                OptionLayout::NullView => {
                    self.needs_stddef_h = true;
                    return CExpr::int_cast(
                        child(
                            CExpr::cmp(
                                CCmpOp::NotEq,
                                child(field_access(base, "data", &mut self.tree), &mut self.tree),
                                child(CExpr::null(), &mut self.tree),
                            ),
                            &mut self.tree,
                        ),
                        IntKind::Int,
                    );
                }
                OptionLayout::NullFn => {
                    self.needs_stddef_h = true;
                    return CExpr::int_cast(
                        child(
                            CExpr::cmp(
                                CCmpOp::NotEq,
                                child(field_access(base, "fn", &mut self.tree), &mut self.tree),
                                child(CExpr::null(), &mut self.tree),
                            ),
                            &mut self.tree,
                        ),
                        IntKind::Int,
                    );
                }
                OptionLayout::EnumNiche(enum_id) => {
                    return CExpr::int_cast(
                        child(
                            CExpr::cmp(
                                CCmpOp::NotEq,
                                child(field_access(base, "tag", &mut self.tree), &mut self.tree),
                                child(
                                    CExpr::int(0, self.enum_tag_kind_of(enum_id)),
                                    &mut self.tree,
                                ),
                            ),
                            &mut self.tree,
                        ),
                        IntKind::Int,
                    );
                }
                OptionLayout::Tagged => {}
            }
        }
        let tag_expr = field_access(base, "tag", &mut self.tree);
        if matches!(place.ty, MirType::Enum(_)) {
            // Enum tags in C are 1-based (`1..=N`) so `0` is reserved for `Option[E]` `None`.
            return CExpr::wrap_arith(
                CWrapOp::Sub,
                IntKind::Int,
                child(
                    CExpr::int_cast(child(tag_expr, &mut self.tree), IntKind::Int),
                    &mut self.tree,
                ),
                child(CExpr::int(1, IntKind::Int), &mut self.tree),
            );
        }
        tag_expr
    }

    fn emit_enum_lit_rvalue(
        &mut self,
        f: &MirFn,
        enum_id: denim_mir::EnumId,
        variant_idx: usize,
        args: &[Operand],
        dest_ty: &MirType,
    ) -> CExpr {
        let enum_ty = self.lower_type(dest_ty);
        let tag_kind = self.enum_tag_kind_of(enum_id);
        let mut fields = vec![(
            "tag".to_string(),
            CInit::Expr(CExpr::int(
                i128::try_from(variant_idx + 1).unwrap_or(1),
                tag_kind,
            )),
        )];
        if !args.is_empty() {
            let vdef = &self.mir.enums[enum_id.0].variants[variant_idx];
            let v_fields: Vec<(String, CInit)> = args
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    (
                        format!("f_{}", vdef.fields[i].name),
                        CInit::Expr(self.emit_operand(f, a)),
                    )
                })
                .collect();
            fields.push((
                "data".to_string(),
                CInit::StructFields(vec![(
                    format!("v_{variant_idx}"),
                    CInit::StructFields(v_fields),
                )]),
            ));
        }
        CExpr::compound(enum_ty, child(CInit::StructFields(fields), &mut self.tree))
    }

    fn emit_ptr_same(&mut self, f: &MirFn, lhs: &Operand, rhs: &Operand) -> CExpr {
        let lhs_c = self.emit_operand(f, lhs);
        let rhs_c = self.emit_operand(f, rhs);
        if lhs_c == rhs_c {
            return CExpr::boolean(true);
        }
        CExpr::cmp(
            CCmpOp::Eq,
            child(lhs_c, &mut self.tree),
            child(rhs_c, &mut self.tree),
        )
    }

    fn emit_addr_of_payload(
        &mut self,
        f: &MirFn,
        place: &Place,
        kind: &PayloadKind,
        field_idx: usize,
        dest_ty: &MirType,
    ) -> CExpr {
        let ptr_ty = self.lower_type(dest_ty);
        let field = self.emit_payload_field(f, place, kind, field_idx);
        let address = CExpr::addr_of(child(field, &mut self.tree), &mut self.tree);
        CExpr::cast(ptr_ty, child(address, &mut self.tree))
    }

    fn emit_read_payload(
        &mut self,
        f: &MirFn,
        place: &Place,
        kind: &PayloadKind,
        field_idx: usize,
        move_out: bool,
        dest_ty: &MirType,
    ) -> CExpr {
        let payload_expr = self.emit_payload_field(f, place, kind, field_idx);
        if !move_out || !self.mir.needs_drop(dest_ty) {
            return payload_expr;
        }
        let move_fn = self.ensure_move_helper(dest_ty);
        CExpr::call_in(
            move_fn,
            vec![CExpr::addr_of(
                child(payload_expr, &mut self.tree),
                &mut self.tree,
            )],
            &self.tree,
        )
    }

    fn emit_payload_field(
        &mut self,
        f: &MirFn,
        place: &Place,
        kind: &PayloadKind,
        field_idx: usize,
    ) -> CExpr {
        let base = self.emit_place(f, place);
        if *kind == PayloadKind::OptionSome
            && let MirType::Option(inner) = &place.ty
            && self.option_layout(inner) != OptionLayout::Tagged
        {
            return base;
        }
        let data = field_access(base, "data", &mut self.tree);
        match kind {
            PayloadKind::Enum {
                enum_id,
                variant_idx,
            } => {
                let v_member = field_access(data, &format!("v_{variant_idx}"), &mut self.tree);
                let fname = format!(
                    "f_{}",
                    self.mir.enums[enum_id.0].variants[*variant_idx].fields[field_idx].name
                );
                field_access(v_member, &fname, &mut self.tree)
            }
            PayloadKind::OptionSome => field_access(
                field_access(data, "some", &mut self.tree),
                "f_0",
                &mut self.tree,
            ),
            PayloadKind::ResultOk => field_access(
                field_access(data, "ok", &mut self.tree),
                "f_0",
                &mut self.tree,
            ),
            PayloadKind::ResultErr => field_access(
                field_access(data, "err", &mut self.tree),
                "f_0",
                &mut self.tree,
            ),
        }
    }
}
