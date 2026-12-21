//! Lowering of MIR `Rvalue` expressions into C11 `CExpr` trees.

use denim_mir::{
    BinaryOp, IndexContainer, LenContainer, MirFn, MirType, Operand, PayloadKind, Place, Rvalue,
    UnaryOp,
};
use denim_sema::IntKind;

use crate::c_ast::{
    CBitOp, CCmpOp, CDivOp, CExpr, CFloatOp, CInit, CShiftOp, CType, CWrapOp, RuntimeHelper,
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
            Rvalue::Use(op) => self.emit_operand(f, op),
            Rvalue::ConstFloat { bits, kind } => CExpr::FloatLit {
                bits: *bits,
                kind: *kind,
            },
            Rvalue::Unary { op, operand, ty } => self.emit_unary_rvalue(f, *op, operand, ty),
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty,
                result_ty,
            } => self.emit_binary_rvalue(f, *op, lhs, rhs, operand_ty, result_ty),
            Rvalue::Widen { operand, to, .. } => CExpr::IntCast {
                expr: Box::new(self.emit_operand(f, operand)),
                to: *to,
            },
            Rvalue::Convert { operand, from, to } => {
                let inner = self.emit_operand(f, operand);
                if from == to {
                    inner
                } else {
                    CExpr::IntCast {
                        expr: Box::new(inner),
                        to: *to,
                    }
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
            | Rvalue::TryListLit { .. }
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
            Rvalue::ReadTag(place) => self.emit_read_tag(f, place),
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
            } => {
                let ptr_ty = self.lower_type(dest_ty);
                CExpr::Cast {
                    ty: ptr_ty,
                    expr: Box::new(CExpr::AddrOf(Box::new(
                        self.emit_payload_field(f, place, kind, *field_idx),
                    ))),
                }
            }
            Rvalue::ViewAddrOf { place, .. } => {
                let ptr_ty = self.lower_type(dest_ty);
                CExpr::Cast {
                    ty: ptr_ty,
                    expr: Box::new(CExpr::AddrOf(Box::new(self.emit_place(f, place)))),
                }
            }
            Rvalue::PtrSame { lhs, rhs } => {
                let lhs_c = self.emit_operand(f, lhs);
                let rhs_c = self.emit_operand(f, rhs);
                if lhs_c == rhs_c {
                    CExpr::BoolLit(true)
                } else {
                    CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(lhs_c),
                        rhs: Box::new(rhs_c),
                    }
                }
            }
            Rvalue::SizeOf(ty) => {
                let c_ty = self.lower_type(ty);
                CExpr::Cast {
                    ty: CType::Int(IntKind::Int),
                    expr: Box::new(CExpr::SizeOf(c_ty)),
                }
            }
            Rvalue::AlignOf(ty) => {
                let c_ty = self.lower_type(ty);
                CExpr::Cast {
                    ty: CType::Int(IntKind::Int),
                    expr: Box::new(CExpr::AlignOf(c_ty)),
                }
            }
            Rvalue::RawRead { ptr, .. } => {
                let p_c = self.emit_operand(f, ptr);
                CExpr::Deref(Box::new(p_c))
            }
            Rvalue::RawSlice {
                ptr, len, elem_ty, ..
            } => {
                let p_c = self.emit_operand(f, ptr);
                let l_c = self.emit_operand(f, len);
                let view_c_ty = self.lower_type(dest_ty);
                let elem_c_ty = self.lower_type(elem_ty);
                let data_expr = CExpr::Cast {
                    ty: CType::Ptr(Box::new(elem_c_ty)),
                    expr: Box::new(CExpr::Cast {
                        ty: CType::UIntPtr,
                        expr: Box::new(p_c),
                    }),
                };
                let len_expr = CExpr::Cast {
                    ty: CType::Int(IntKind::Int),
                    expr: Box::new(l_c),
                };
                CExpr::CompoundLit {
                    ty: view_c_ty,
                    init: Box::new(crate::c_ast::CInit::StructFields(vec![
                        ("data".to_string(), crate::c_ast::CInit::Expr(data_expr)),
                        ("len".to_string(), crate::c_ast::CInit::Expr(len_expr)),
                    ])),
                }
            }
            Rvalue::PtrCast { operand, from, to } => {
                let op_c = self.emit_operand(f, operand);
                let to_c = self.lower_type(to);
                match (from, to) {
                    (MirType::View { .. } | MirType::List { .. } | MirType::String, _) => {
                        let data = CExpr::Field {
                            base: Box::new(op_c),
                            name: "data".to_string(),
                            via_ptr: false,
                        };
                        CExpr::Cast {
                            ty: to_c,
                            expr: Box::new(data),
                        }
                    }
                    (_, MirType::Int(_)) | (MirType::Int(_), _) => CExpr::Cast {
                        ty: to_c,
                        expr: Box::new(CExpr::Cast {
                            ty: CType::UIntPtr,
                            expr: Box::new(op_c),
                        }),
                    },
                    _ => CExpr::Cast {
                        ty: to_c,
                        expr: Box::new(CExpr::Cast {
                            ty: CType::UIntPtr,
                            expr: Box::new(op_c),
                        }),
                    },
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
        CExpr::Call {
            callee: format!("denim_rt_int_fits_{}_{}", from.name(), to.name()),
            args: vec![self.emit_operand(f, operand)],
        }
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
            UnaryOp::Deref => CExpr::Deref(Box::new(inner)),
            UnaryOp::Not => CExpr::BoolNot(Box::new(inner)),
            UnaryOp::BitNot => CExpr::BitNot {
                expr: Box::new(inner),
                kind: ty.as_int().unwrap_or(IntKind::Int),
            },
            UnaryOp::Neg => {
                if ty.as_float().is_some() {
                    CExpr::FloatNeg(Box::new(inner))
                } else {
                    CExpr::WrapNeg {
                        kind: ty.as_int().unwrap_or(IntKind::Int),
                        expr: Box::new(inner),
                    }
                }
            }
        }
    }

    fn emit_float_binary(op: BinaryOp, lhs_c: CExpr, rhs_c: CExpr) -> CExpr {
        let fop = match op {
            BinaryOp::Add => CFloatOp::Add,
            BinaryOp::Sub => CFloatOp::Sub,
            BinaryOp::Mul => CFloatOp::Mul,
            BinaryOp::Div => CFloatOp::Div,
            _ => unreachable!("non-arithmetic float op"),
        };
        CExpr::FloatArith {
            op: fop,
            lhs: Box::new(lhs_c),
            rhs: Box::new(rhs_c),
        }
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
            return CExpr::Cmp {
                op: cmp,
                lhs: Box::new(CExpr::Call {
                    callee: helper,
                    args: vec![lhs_c, rhs_c],
                }),
                rhs: Box::new(CExpr::IntLit(0, IntKind::Int)),
            };
        }
        CExpr::Cmp {
            op: cmp,
            lhs: Box::new(lhs_c),
            rhs: Box::new(rhs_c),
        }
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
        let lhs_c = self.emit_operand(f, lhs);
        let rhs_c = self.emit_operand(f, rhs);
        let is_const_c = match &lhs_c {
            CExpr::IntLit(..) | CExpr::BoolLit(_) => true,
            CExpr::Ident(name) => name.starts_with("denim_c_"),
            _ => false,
        };
        if lhs_c == rhs_c && is_const_c && matches!(operand_ty, MirType::Int(_) | MirType::Bool) {
            match op {
                BinaryOp::Eq | BinaryOp::LtEq | BinaryOp::GtEq => return CExpr::BoolLit(true),
                BinaryOp::NotEq | BinaryOp::Lt | BinaryOp::Gt => return CExpr::BoolLit(false),
                _ => {}
            }
        }
        match op {
            BinaryOp::Eq | BinaryOp::NotEq => {
                self.emit_eq_rvalue(op == BinaryOp::NotEq, operand_ty, lhs_c, rhs_c)
            }
            BinaryOp::Lt | BinaryOp::LtEq | BinaryOp::Gt | BinaryOp::GtEq => {
                self.emit_cmp_rvalue(op, operand_ty, lhs_c, rhs_c)
            }
            BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::BitXor => {
                let bop = match op {
                    BinaryOp::BitAnd => CBitOp::And,
                    BinaryOp::BitOr => CBitOp::Or,
                    BinaryOp::BitXor => CBitOp::Xor,
                    _ => unreachable!(),
                };
                CExpr::Bitwise {
                    op: bop,
                    lhs: Box::new(lhs_c),
                    rhs: Box::new(rhs_c),
                    kind: result_ty.as_int().unwrap_or(IntKind::Int),
                }
            }
            BinaryOp::Shl | BinaryOp::Shr => CExpr::Shift {
                op: if op == BinaryOp::Shl {
                    CShiftOp::Shl
                } else {
                    CShiftOp::Shr
                },
                kind: result_ty.as_int().unwrap_or(IntKind::Int),
                lhs: Box::new(lhs_c),
                rhs: Box::new(rhs_c),
            },
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul => {
                if operand_ty.as_float().is_some() {
                    return Self::emit_float_binary(op, lhs_c, rhs_c);
                }
                if matches!(operand_ty, MirType::RawPtr(_) | MirType::RawMutPtr(_))
                    && matches!(op, BinaryOp::Add | BinaryOp::Sub)
                {
                    return CExpr::PtrArith {
                        ptr: Box::new(lhs_c),
                        offset: Box::new(rhs_c),
                        sub: op == BinaryOp::Sub,
                    };
                }
                let wop = match op {
                    BinaryOp::Add => CWrapOp::Add,
                    BinaryOp::Sub => CWrapOp::Sub,
                    BinaryOp::Mul => CWrapOp::Mul,
                    _ => unreachable!(),
                };
                CExpr::WrapArith {
                    op: wop,
                    kind: result_ty.as_int().unwrap_or(IntKind::Int),
                    lhs: Box::new(lhs_c),
                    rhs: Box::new(rhs_c),
                }
            }
            BinaryOp::Div | BinaryOp::Rem => {
                if operand_ty.as_float().is_some() {
                    return Self::emit_float_binary(BinaryOp::Div, lhs_c, rhs_c);
                }
                let kind = result_ty.as_int().unwrap_or(IntKind::Int);
                if op == BinaryOp::Rem && kind.is_signed() {
                    self.helpers
                        .insert(crate::c_ast::RuntimeHelper::SignedRem(kind));
                }
                CExpr::DivRem {
                    op: if op == BinaryOp::Div {
                        CDivOp::Div
                    } else {
                        CDivOp::Rem
                    },
                    kind,
                    lhs: Box::new(lhs_c),
                    rhs: Box::new(rhs_c),
                }
            }
            BinaryOp::And => CExpr::LogicalAnd(Box::new(lhs_c), Box::new(rhs_c)),
            BinaryOp::Or => CExpr::LogicalOr(Box::new(lhs_c), Box::new(rhs_c)),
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
        match eq_expr {
            CExpr::Cmp {
                op: CCmpOp::Eq,
                lhs,
                rhs,
            } => CExpr::Cmp {
                op: CCmpOp::NotEq,
                lhs,
                rhs,
            },
            other => CExpr::BoolNot(Box::new(other)),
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
                    CInit::Expr(CExpr::AddrOf(Box::new(CExpr::Ident(sentinel))))
                } else {
                    let arr_expr = self.emit_place(f, place);
                    let data_ty = CType::Ptr(Box::new(self.lower_type(elem_ty)));
                    CInit::Expr(CExpr::Cast {
                        ty: data_ty,
                        expr: Box::new(field_access(arr_expr, "data")),
                    })
                };
                CExpr::CompoundLit {
                    ty: view_ty,
                    init: Box::new(CInit::StructFields(vec![
                        ("data".to_string(), data_init),
                        (
                            "len".to_string(),
                            CInit::Expr(CExpr::IntLit(
                                i128::try_from(*len).unwrap_or(0),
                                IntKind::Int,
                            )),
                        ),
                    ])),
                }
            }
            Rvalue::ListToView { place, elem_ty } => {
                self.emit_list_to_view_rvalue(f, place, elem_ty, dest_ty)
            }
            Rvalue::ReadString(place) => {
                let helper = self.ensure_str_view_helper();
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
            }
            Rvalue::ListZero { .. } => {
                let list_ty = self.lower_type(dest_ty);
                self.needs_free_fn = true;
                self.needs_stddef_h = true;
                self.std_helpers
                    .insert(crate::c_ast::StdRuntimeHelper::CurAlloc);
                CExpr::CompoundLit {
                    ty: list_ty,
                    init: Box::new(CInit::StructFields(vec![
                        (
                            "data".to_string(),
                            CInit::Expr(CExpr::Ident("NULL".to_string())),
                        ),
                        (
                            "len".to_string(),
                            CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                        ),
                        (
                            "cap".to_string(),
                            CInit::Expr(CExpr::IntLit(0, IntKind::Int)),
                        ),
                        (
                            "alloc".to_string(),
                            CInit::Expr(CExpr::Call {
                                callee: "denim_rt_cur_alloc".to_string(),
                                args: Vec::new(),
                            }),
                        ),
                    ])),
                }
            }
            Rvalue::ListLit { .. }
            | Rvalue::TryListLit { .. }
            | Rvalue::ListPop { .. }
            | Rvalue::ListClone { .. }
            | Rvalue::ListTryClone { .. }
            | Rvalue::ListTryPush { .. }
            | Rvalue::ListTryInsert { .. }
            | Rvalue::ListTryReserve { .. } => self.emit_list_op_rvalue(f, rv, line),
            Rvalue::Slice { .. } => self.emit_slice_rvalue(f, rv, dest_ty),
            Rvalue::Len { place, container } => match container {
                LenContainer::FixedArray(len) => {
                    CExpr::IntLit(i128::try_from(*len).unwrap_or(0), IntKind::Int)
                }
                LenContainer::View | LenContainer::List | LenContainer::String => {
                    let v = self.emit_place(f, place);
                    field_access(v, "len")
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
        let data_f = field_access(list_expr.clone(), "data");
        let then_data = if place.ty == MirType::String {
            CExpr::Cast {
                ty: CType::Ptr(Box::new(self.lower_type(elem_ty))),
                expr: Box::new(data_f.clone()),
            }
        } else {
            data_f.clone()
        };
        let sentinel = self.ensure_empty_view_sentinel(elem_ty);
        self.needs_stddef_h = true;
        CExpr::CompoundLit {
            ty: view_ty,
            init: Box::new(CInit::StructFields(vec![
                (
                    "data".to_string(),
                    CInit::Expr(CExpr::Ternary {
                        cond: Box::new(CExpr::Cmp {
                            op: CCmpOp::NotEq,
                            lhs: Box::new(data_f),
                            rhs: Box::new(CExpr::Ident("NULL".to_string())),
                        }),
                        then_expr: Box::new(then_data),
                        else_expr: Box::new(CExpr::AddrOf(Box::new(CExpr::Ident(sentinel)))),
                    }),
                ),
                (
                    "len".to_string(),
                    CInit::Expr(field_access(list_expr, "len")),
                ),
            ])),
        }
    }

    fn emit_list_lit_items(&mut self, f: &MirFn, elem_ty: &MirType, elems: &[Operand]) -> CExpr {
        let arr_mir_ty = MirType::Array {
            len: elems.len(),
            elem: Box::new(elem_ty.clone()),
        };
        let arr_c_ty = self.lower_type(&arr_mir_ty);
        let elem_inits = elems
            .iter()
            .map(|e| CInit::Expr(self.emit_operand(f, e)))
            .collect();
        let arr_lit = CExpr::CompoundLit {
            ty: arr_c_ty,
            init: Box::new(CInit::StructFields(vec![(
                "data".to_string(),
                CInit::ArrayElems(elem_inits),
            )])),
        };
        field_access(arr_lit, "data")
    }

    fn emit_list_op_rvalue(&mut self, f: &MirFn, rv: &Rvalue, line: u32) -> CExpr {
        match rv {
            Rvalue::ListLit { elem_ty, elems } => {
                let helper = self.ensure_list_lit_helper(elem_ty);
                let items = self.emit_list_lit_items(f, elem_ty, elems);
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        items,
                        CExpr::IntLit(i128::try_from(elems.len()).unwrap_or(0), IntKind::Int),
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
            }
            Rvalue::TryListLit {
                elem_ty,
                elems,
                err_enum,
            } => {
                let helper = self.ensure_try_list_lit_helper(elem_ty, *err_enum);
                let items = self.emit_list_lit_items(f, elem_ty, elems);
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        items,
                        CExpr::IntLit(i128::try_from(elems.len()).unwrap_or(0), IntKind::Int),
                    ],
                }
            }
            Rvalue::ListPop { place, elem_ty } => {
                let helper = self.ensure_list_pop_helper(elem_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr))],
                }
            }
            Rvalue::ListClone { place, elem_ty } => {
                let list_ty = MirType::List {
                    elem: Box::new(elem_ty.clone()),
                };
                let helper = self.ensure_clone_helper(&list_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        p_expr,
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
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
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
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
                CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr)), v_expr],
                }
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
                CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr)), i_expr, v_expr],
                }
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
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        cap_expr,
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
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
            IndexContainer::FixedArray(0) => CExpr::Ident("NULL".to_string()),
            IndexContainer::FixedArray(_) => {
                let base_expr = self.emit_place(f, place);
                let data_ty = CType::Ptr(Box::new(self.lower_type(elem_ty)));
                CExpr::Cast {
                    ty: data_ty,
                    expr: Box::new(field_access(base_expr, "data")),
                }
            }
            IndexContainer::View | IndexContainer::List | IndexContainer::String => {
                let base_expr = self.emit_place(f, place);
                field_access(base_expr, "data")
            }
        };
        let start_c = self.emit_operand(f, start);
        let end_c = self.emit_operand(f, end);
        CExpr::SliceConstruct {
            view_ty,
            data_ptr: Box::new(data_ptr),
            empty_sentinel,
            start: Box::new(start_c),
            end: Box::new(end_c),
            inclusive: *inclusive,
            is_string,
        }
    }

    fn emit_clone_rvalue(&mut self, f: &MirFn, rv: &Rvalue, line: u32) -> CExpr {
        match rv {
            Rvalue::ValueClone { place, ty } => {
                let helper = self.ensure_clone_helper(ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        p_expr,
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
            }
            Rvalue::ValueTryClone {
                place,
                ty,
                err_enum,
            } => {
                let helper = self.ensure_value_try_clone_helper(ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
            }
            Rvalue::CloneIn { place, ty } => {
                self.needs_alloc_fn = true;
                let helper = self.ensure_clone_in_helper(ty);
                let p_expr = self.emit_place(f, place);
                let heap_alloc = CExpr::Cast {
                    ty: CType::VoidPtr,
                    expr: Box::new(CExpr::AddrOf(Box::new(CExpr::Ident(
                        "denim_rt_heap_hdr".to_string(),
                    )))),
                };
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        p_expr,
                        heap_alloc,
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
            }
            Rvalue::TryCloneIn {
                place,
                ty,
                err_enum,
            } => {
                self.needs_alloc_fn = true;
                let helper = self.ensure_try_clone_in_helper(ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                let heap_alloc = CExpr::Cast {
                    ty: CType::VoidPtr,
                    expr: Box::new(CExpr::AddrOf(Box::new(CExpr::Ident(
                        "denim_rt_heap_hdr".to_string(),
                    )))),
                };
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr, heap_alloc],
                }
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
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        v_expr,
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
            }
            Rvalue::RefTryNew {
                inner_ty,
                value,
                err_enum,
            } => {
                let helper = self.ensure_ref_try_new_helper(inner_ty, *err_enum);
                let v_expr = self.emit_operand(f, value);
                CExpr::Call {
                    callee: helper,
                    args: vec![v_expr],
                }
            }
            Rvalue::RefClone { place, inner_ty } => {
                let helper = self.ensure_ref_clone_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
            }
            Rvalue::RefGet { place, .. } => CExpr::Field {
                base: Box::new(self.emit_place(f, place)),
                name: "val".to_string(),
                via_ptr: true,
            },
            Rvalue::RefMakeMut { place, inner_ty } => {
                let helper = self.ensure_ref_make_mut_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![
                        CExpr::AddrOf(Box::new(p_expr)),
                        CExpr::StringLit(self.cur_file.clone()),
                        CExpr::IntLit(i128::from(line), IntKind::I32),
                    ],
                }
            }
            Rvalue::RefTryMakeMut {
                place,
                inner_ty,
                err_enum,
            } => {
                let helper = self.ensure_ref_try_make_mut_helper(inner_ty, *err_enum);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr))],
                }
            }
            Rvalue::RefSame { lhs, rhs, .. } => {
                let lhs_c = self.emit_operand(f, lhs);
                let rhs_c = self.emit_operand(f, rhs);
                if lhs_c == rhs_c {
                    CExpr::BoolLit(true)
                } else {
                    CExpr::Cmp {
                        op: CCmpOp::Eq,
                        lhs: Box::new(lhs_c),
                        rhs: Box::new(rhs_c),
                    }
                }
            }
            Rvalue::WeakNew { place, inner_ty } | Rvalue::WeakClone { place, inner_ty } => {
                let helper = self.ensure_weak_inc_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
            }
            Rvalue::WeakUpgrade { place, inner_ty } => {
                let helper = self.ensure_weak_upgrade_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                CExpr::Call {
                    callee: helper,
                    args: vec![p_expr],
                }
            }
            Rvalue::AtomicNew { .. }
            | Rvalue::LockNew { .. }
            | Rvalue::AtomicLoad { .. }
            | Rvalue::LockGet { .. }
            | Rvalue::AtomicAdd { .. }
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
                CExpr::CompoundLit {
                    ty: c_ty,
                    init: Box::new(CInit::StructFields(vec![(
                        "val".to_string(),
                        CInit::Expr(v_expr),
                    )])),
                }
            }
            Rvalue::AtomicLoad { place, .. } | Rvalue::LockGet { place, .. } => {
                field_access(self.emit_place(f, place), "val")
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
                let mut args = vec![CExpr::AddrOf(Box::new(p_expr)), d_expr];
                if !kind.is_wrapping() {
                    args.push(CExpr::StringLit(self.cur_file.clone()));
                    args.push(CExpr::IntLit(i128::from(line), IntKind::I32));
                }
                CExpr::Call {
                    callee: helper,
                    args,
                }
            }
            Rvalue::LockReplace {
                place,
                inner_ty,
                value,
            } => {
                let helper = self.ensure_lock_replace_helper(inner_ty);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr)), v_expr],
                }
            }
            Rvalue::Replace { place, ty, value } => {
                let helper = self.ensure_replace_helper(ty);
                let p_expr = self.emit_place(f, place);
                let v_expr = self.emit_operand(f, value);
                CExpr::Call {
                    callee: helper,
                    args: vec![CExpr::AddrOf(Box::new(p_expr)), v_expr],
                }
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
            CExpr::CompoundLit {
                ty: c_fn_ty,
                init: Box::new(CInit::StructFields(vec![
                    (
                        "fn".to_string(),
                        CInit::Expr(CExpr::Ident(self.fn_c_names[fn_id.0].clone())),
                    ),
                    (
                        "env".to_string(),
                        CInit::Expr(CExpr::Ident("NULL".to_string())),
                    ),
                    (
                        "drop".to_string(),
                        CInit::Expr(CExpr::Ident("NULL".to_string())),
                    ),
                ])),
            }
        } else {
            let mk_fn = self.ensure_closure_maker(*fn_id, fn_ty);
            let mut args: Vec<CExpr> = captures
                .iter()
                .enumerate()
                .map(|(i, c)| self.emit_closure_capture_operand(f, *fn_id, *is_own, i, c))
                .collect();
            args.push(CExpr::StringLit(self.cur_file.clone()));
            args.push(CExpr::IntLit(i128::from(line), IntKind::I32));
            CExpr::Call {
                callee: mk_fn,
                args,
            }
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
                CExpr::CompoundLit {
                    ty: arr_ty,
                    init: Box::new(init),
                }
            }
            Rvalue::ArrayZero { .. } => CExpr::CompoundLit {
                ty: self.lower_type(dest_ty),
                init: Box::new(CInit::Zero),
            },
            Rvalue::StructLit { struct_id, fields } => {
                let struct_ty = self.lower_type(dest_ty);
                let has_user_drop = self.has_user_drop_struct(*struct_id);
                let init = if fields.is_empty() && !has_user_drop {
                    CInit::Zero
                } else {
                    let sdef = &self.mir.structs[struct_id.0];
                    let mut inits: Vec<(String, CInit)> = fields
                        .iter()
                        .map(|(idx, op)| {
                            let fname = format!("f_{}", sdef.fields[*idx].name);
                            (fname, CInit::Expr(self.emit_operand(f, op)))
                        })
                        .collect();
                    if has_user_drop {
                        inits.push(("_denim_live".to_string(), CInit::Expr(CExpr::BoolLit(true))));
                    }
                    CInit::StructFields(inits)
                };
                CExpr::CompoundLit {
                    ty: struct_ty,
                    init: Box::new(init),
                }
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
                let mut fields = vec![(
                    "tag".to_string(),
                    CInit::Expr(CExpr::IntLit(0, IntKind::U8)),
                )];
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
                CExpr::CompoundLit {
                    ty: res_ty,
                    init: Box::new(CInit::StructFields(fields)),
                }
            }
            Rvalue::ResultErr(val) => {
                let res_ty = self.lower_type(dest_ty);
                let val_c = self.emit_operand(f, val);
                CExpr::CompoundLit {
                    ty: res_ty,
                    init: Box::new(CInit::StructFields(vec![
                        (
                            "tag".to_string(),
                            CInit::Expr(CExpr::IntLit(1, IntKind::U8)),
                        ),
                        (
                            "data".to_string(),
                            CInit::StructFields(vec![(
                                "err".to_string(),
                                CInit::StructFields(vec![("f_0".to_string(), CInit::Expr(val_c))]),
                            )]),
                        ),
                    ])),
                }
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
                    return CExpr::IntCast {
                        to: IntKind::Int,
                        expr: Box::new(CExpr::Cmp {
                            op: CCmpOp::NotEq,
                            lhs: Box::new(base),
                            rhs: Box::new(CExpr::Ident("NULL".to_string())),
                        }),
                    };
                }
                OptionLayout::NullView => {
                    self.needs_stddef_h = true;
                    return CExpr::IntCast {
                        to: IntKind::Int,
                        expr: Box::new(CExpr::Cmp {
                            op: CCmpOp::NotEq,
                            lhs: Box::new(field_access(base, "data")),
                            rhs: Box::new(CExpr::Ident("NULL".to_string())),
                        }),
                    };
                }
                OptionLayout::NullFn => {
                    self.needs_stddef_h = true;
                    return CExpr::IntCast {
                        to: IntKind::Int,
                        expr: Box::new(CExpr::Cmp {
                            op: CCmpOp::NotEq,
                            lhs: Box::new(field_access(base, "fn")),
                            rhs: Box::new(CExpr::Ident("NULL".to_string())),
                        }),
                    };
                }
                OptionLayout::EnumNiche(enum_id) => {
                    return CExpr::IntCast {
                        to: IntKind::Int,
                        expr: Box::new(CExpr::Cmp {
                            op: CCmpOp::NotEq,
                            lhs: Box::new(field_access(base, "tag")),
                            rhs: Box::new(CExpr::IntLit(0, self.enum_tag_kind_of(enum_id))),
                        }),
                    };
                }
                OptionLayout::Tagged => {}
            }
        }
        let tag_expr = field_access(base, "tag");
        if matches!(place.ty, MirType::Enum(_)) {
            // Enum tags in C are 1-based (`1..=N`) so `0` is reserved for `Option[E]` `None`.
            return CExpr::WrapArith {
                op: CWrapOp::Sub,
                kind: IntKind::Int,
                lhs: Box::new(CExpr::IntCast {
                    to: IntKind::Int,
                    expr: Box::new(tag_expr),
                }),
                rhs: Box::new(CExpr::IntLit(1, IntKind::Int)),
            };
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
            CInit::Expr(CExpr::IntLit(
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
        CExpr::CompoundLit {
            ty: enum_ty,
            init: Box::new(CInit::StructFields(fields)),
        }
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
        CExpr::Call {
            callee: move_fn,
            args: vec![CExpr::AddrOf(Box::new(payload_expr))],
        }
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
        let data = field_access(base, "data");
        match kind {
            PayloadKind::Enum {
                enum_id,
                variant_idx,
            } => {
                let v_member = field_access(data, &format!("v_{variant_idx}"));
                let fname = format!(
                    "f_{}",
                    self.mir.enums[enum_id.0].variants[*variant_idx].fields[field_idx].name
                );
                field_access(v_member, &fname)
            }
            PayloadKind::OptionSome => field_access(field_access(data, "some"), "f_0"),
            PayloadKind::ResultOk => field_access(field_access(data, "ok"), "f_0"),
            PayloadKind::ResultErr => field_access(field_access(data, "err"), "f_0"),
        }
    }
}
