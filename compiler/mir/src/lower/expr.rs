//! Expression lowering into operands, moves, and destination places.

use proto_sema::hir::{HirExpr, HirExprKind, HirField, HirFn};
use proto_sema::{BinaryOp, EnumId, IntKind, Span, StructId, UnaryOp};

use crate::ir::{
    CheckFact, CheckKind, IndexContainer, LenContainer, MirLocalId, MirType, Operand, Place,
    Rvalue, Terminator,
};

use super::places::expr_may_mutate;
use super::{FnBuilder, lower_type};

impl FnBuilder<'_, '_> {
    pub(super) fn lower_expr_move(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Operand {
        if expr.ty.is_never() {
            let void_dest = Place::local(MirLocalId(0), MirType::Void);
            self.lower_expr_into(expr, void_dest, hir_fn);
            return Operand::ConstBool(false);
        }
        match &expr.kind {
            HirExprKind::IntLit(v) => {
                let k = expr.ty.as_int().unwrap_or(IntKind::Int);
                Operand::ConstInt(*v, k)
            }
            HirExprKind::BoolLit(b) => Operand::ConstBool(*b),
            HirExprKind::StringLit(s) => Operand::ConstString(s.clone()),
            HirExprKind::Const(cid) => Operand::ConstRef(*cid),
            HirExprKind::FnRef(fid) => Operand::FnRef(*fid),
            HirExprKind::Local(_) | HirExprKind::SelfRef => {
                let p = self.lower_place(expr, hir_fn);
                self.operand_for_move(p)
            }
            _ => {
                let ty = lower_type(&expr.ty);
                let src_name = self.source_expr_for_span(expr.span);
                let temp = self.alloc_temp_named(ty.clone(), src_name);
                let dest = Place::local(temp, ty);
                self.lower_expr_into(expr, dest.clone(), hir_fn);
                self.operand_for_move(dest)
            }
        }
    }

    pub(super) fn lower_expr_operand(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Operand {
        if expr.ty.is_never() {
            let void_dest = Place::local(MirLocalId(0), MirType::Void);
            self.lower_expr_into(expr, void_dest, hir_fn);
            return Operand::ConstBool(false);
        }
        match &expr.kind {
            HirExprKind::IntLit(v) => {
                let k = expr.ty.as_int().unwrap_or(IntKind::Int);
                Operand::ConstInt(*v, k)
            }
            HirExprKind::BoolLit(b) => Operand::ConstBool(*b),
            HirExprKind::StringLit(s) => Operand::ConstString(s.clone()),
            HirExprKind::Const(cid) => Operand::ConstRef(*cid),
            HirExprKind::FnRef(fid) => Operand::FnRef(*fid),
            HirExprKind::Local(_) | HirExprKind::SelfRef | HirExprKind::Global(_) => {
                Operand::Copy(self.lower_place(expr, hir_fn))
            }
            _ => {
                let ty = lower_type(&expr.ty);
                let src_name = self.source_expr_for_span(expr.span);
                let temp = self.alloc_temp_named(ty.clone(), src_name);
                let dest = Place::local(temp, ty);
                self.lower_expr_into(expr, dest.clone(), hir_fn);
                Operand::Copy(dest)
            }
        }
    }

    pub(super) fn lower_expr_into(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        let prev_span = self.current_span;
        self.current_span = expr.span;
        self.lower_expr_into_inner(expr, dest, hir_fn);
        self.current_span = prev_span;
    }

    fn lower_expr_into_inner(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::IntLit(_)
            | HirExprKind::BoolLit(_)
            | HirExprKind::StringLit(_)
            | HirExprKind::Const(_)
            | HirExprKind::FnRef(_)
            | HirExprKind::Local(_)
            | HirExprKind::SelfRef
            | HirExprKind::Global(_)
            | HirExprKind::RefDeref(_)
            | HirExprKind::Index { .. }
            | HirExprKind::Field { .. } => self.lower_leaf_or_field_expr(expr, dest, hir_fn),
            HirExprKind::Unary { op, expr: inner } => {
                self.lower_unary_expr(*op, inner, expr, dest, hir_fn);
            }
            HirExprKind::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => self.lower_short_circuit_and(lhs, rhs, dest, hir_fn),
            HirExprKind::Binary {
                op: BinaryOp::Or,
                lhs,
                rhs,
            } => self.lower_short_circuit_or(lhs, rhs, dest, hir_fn),
            HirExprKind::Binary { op, lhs, rhs } => {
                self.lower_binary_expr(*op, lhs, rhs, expr.span, dest, hir_fn);
            }
            HirExprKind::Widen { .. }
            | HirExprKind::Convert { .. }
            | HirExprKind::ArrayToView(_)
            | HirExprKind::ListToView(_)
            | HirExprKind::ListZero { .. } => self.lower_conversion_expr(expr, dest, hir_fn),
            HirExprKind::Ref(_)
            | HirExprKind::RefTryNew(_)
            | HirExprKind::Weak(_)
            | HirExprKind::RefSame { .. }
            | HirExprKind::AtomicNew(_)
            | HirExprKind::LockNew(_) => self.lower_handle_alloc_expr(expr, dest, hir_fn),
            HirExprKind::Closure(closure) => self.lower_closure_into(closure, dest, hir_fn),
            HirExprKind::Slice {
                object,
                start,
                end,
                inclusive,
            } => self.lower_slice_expr(
                object,
                start.as_deref(),
                end.as_deref(),
                *inclusive,
                expr.span,
                dest,
                hir_fn,
            ),
            HirExprKind::Call { callee, args } => {
                self.lower_direct_call(Some(dest), *callee, args, expr.span, hir_fn);
            }
            HirExprKind::CallIndirect { callee, args } => {
                self.lower_indirect_call(Some(dest), callee, args, expr.span, hir_fn);
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => self.lower_method_call_into(dest, receiver, *method, args, expr.span, hir_fn),
            HirExprKind::ArrayLit(_)
            | HirExprKind::ArrayZero { .. }
            | HirExprKind::StructLit { .. }
            | HirExprKind::EnumVariant { .. }
            | HirExprKind::OptionSome(_)
            | HirExprKind::OptionNone
            | HirExprKind::ResultOk(_)
            | HirExprKind::ResultErr(_) => self.lower_aggregate_expr(expr, dest, hir_fn),
            HirExprKind::If(ie) => self.lower_if_expr(ie, dest, hir_fn),
            HirExprKind::Switch(sw) => {
                let opt_dest = if dest.ty == MirType::Void { None } else { Some(dest) };
                self.lower_switch(sw, opt_dest, hir_fn);
            }
            HirExprKind::Try { expr: inner, kind } => self.lower_try_expr(inner, kind, dest, hir_fn),
            HirExprKind::Or {
                expr: inner,
                fallback,
            } => self.lower_or_expr(inner, fallback, dest, hir_fn),
            HirExprKind::Print { parts } => {
                self.lower_print_parts(parts, hir_fn);
            }
            HirExprKind::StreamWriteFmt { receiver, parts } => {
                self.lower_stream_write_fmt(receiver, parts, dest, hir_fn);
            }
            HirExprKind::StringInterp(parts) => {
                self.lower_string_interp(parts, dest, hir_fn);
            }
            HirExprKind::StdIntrinsic { kind, args } => {
                self.lower_std_intrinsic(*kind, args, dest, hir_fn);
            }
            HirExprKind::Panic { parts } => self.lower_panic_expr(parts, expr.span, hir_fn),
            HirExprKind::Error => {}
        }
    }

    fn lower_leaf_or_field_expr(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::IntLit(v) => {
                let k = expr.ty.as_int().unwrap_or(IntKind::Int);
                self.emit_assign(dest, Rvalue::Use(Operand::ConstInt(*v, k)));
            }
            HirExprKind::BoolLit(b) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(*b)));
            }
            HirExprKind::StringLit(s) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstString(s.clone())));
            }
            HirExprKind::Const(cid) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstRef(*cid)));
            }
            HirExprKind::FnRef(fid) => {
                self.emit_assign(dest, Rvalue::Use(Operand::FnRef(*fid)));
            }
            HirExprKind::Local(_)
            | HirExprKind::SelfRef
            | HirExprKind::Global(_)
            | HirExprKind::RefDeref(_)
            | HirExprKind::Index { .. }
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            } => {
                let src = self.lower_place(expr, hir_fn);
                let op = self.operand_for_move(src.clone());
                self.emit_assign(dest.clone(), Rvalue::Use(op));
                if let HirExprKind::Index { object, .. } = &expr.kind
                    && let Some(erule) = self.expr_elem_rule(object, hir_fn)
                {
                    let dty = dest.ty.clone();
                    self.emit_elem_rule_assume(Operand::Copy(dest), &dty, &erule, hir_fn);
                } else if !self.in_contract_emit
                    && let HirExprKind::Field {
                        object,
                        field: HirField::StructField(_),
                    } = &expr.kind
                    && let proto_sema::Type::Struct(sid) = object.ty
                    && self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
                    && !(matches!(object.kind, HirExprKind::SelfRef)
                        && hir_fn.owner == Some(proto_sema::TypeOwner::Struct(sid))
                        && hir_fn.vis == proto_sema::Visibility::Private
                        && hir_fn.receiver.is_some_and(|r| r.mutable))
                {
                    let mut obj_place = src;
                    let _ = obj_place.projections.pop();
                    obj_place.ty = MirType::Struct(sid);
                    self.emit_struct_field_assumes(sid, &obj_place, hir_fn);
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::Len,
            } => {
                let place = self.lower_as_addressable_place(object, hir_fn);
                let container = match &place.ty {
                    MirType::Array { len, .. } => LenContainer::FixedArray(*len),
                    MirType::View { .. } => LenContainer::View,
                    MirType::List { .. } => LenContainer::List,
                    _ => LenContainer::String,
                };
                self.emit_assign(dest, Rvalue::Len { place, container });
            }
            _ => unreachable!("unexpected expr kind in lower_leaf_or_field_expr"),
        }
    }

    fn lower_unary_expr(
        &mut self,
        op: UnaryOp,
        inner: &HirExpr,
        expr: &HirExpr,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let operand = self.lower_expr_operand(inner, hir_fn);
        let ty = lower_type(&expr.ty);
        if op == UnaryOp::Neg
            && let Some(k) = ty.as_int()
            && !k.is_wrapping()
        {
            self.emit_check(
                CheckKind::Overflow,
                expr.span,
                CheckFact::NegNoOverflow {
                    kind: k,
                    operand: operand.clone(),
                },
            );
        }
        self.emit_assign(dest, Rvalue::Unary { op, operand, ty });
    }

    fn lower_short_circuit_and(
        &mut self,
        lhs: &HirExpr,
        rhs: &HirExpr,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let lhs_op = self.lower_expr_operand(lhs, hir_fn);
        if self.terminated {
            return;
        }
        let rhs_bb = self.new_block();
        let false_bb = self.new_block();
        let join_bb = self.new_block();
        self.terminate_branch(lhs_op, rhs_bb, false_bb);

        self.switch_to(rhs_bb);
        let rhs_op = self.lower_expr_operand(rhs, hir_fn);
        if !self.terminated {
            self.emit_assign(dest.clone(), Rvalue::Use(rhs_op));
            self.terminate(Terminator::Goto(join_bb));
        }

        self.switch_to(false_bb);
        self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(false)));
        self.terminate(Terminator::Goto(join_bb));

        self.switch_to(join_bb);
    }

    fn lower_short_circuit_or(
        &mut self,
        lhs: &HirExpr,
        rhs: &HirExpr,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let lhs_op = self.lower_expr_operand(lhs, hir_fn);
        if self.terminated {
            return;
        }
        let true_bb = self.new_block();
        let rhs_bb = self.new_block();
        let join_bb = self.new_block();
        self.terminate_branch(lhs_op, true_bb, rhs_bb);

        self.switch_to(true_bb);
        self.emit_assign(dest.clone(), Rvalue::Use(Operand::ConstBool(true)));
        self.terminate(Terminator::Goto(join_bb));

        self.switch_to(rhs_bb);
        let rhs_op = self.lower_expr_operand(rhs, hir_fn);
        if !self.terminated {
            self.emit_assign(dest, Rvalue::Use(rhs_op));
            self.terminate(Terminator::Goto(join_bb));
        }

        self.switch_to(join_bb);
    }

    fn lower_binary_expr(
        &mut self,
        op: BinaryOp,
        lhs: &HirExpr,
        rhs: &HirExpr,
        span: Span,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let is_cmp_borrow = matches!(op, BinaryOp::Eq | BinaryOp::NotEq);
        let lower_side = |b: &mut Self, e: &HirExpr| -> Operand {
            let ty = lower_type(&e.ty);
            if is_cmp_borrow
                && !ty.is_copy(b.structs, b.enums)
                && super::calls::is_borrowable_place_expr(e)
            {
                Operand::Copy(b.lower_place(e, hir_fn))
            } else {
                b.lower_expr_operand(e, hir_fn)
            }
        };
        let raw_lhs = lower_side(self, lhs);
        if self.terminated {
            return;
        }
        let lhs_op = if expr_may_mutate(rhs) {
            self.snapshot_operand_if_mutable_place(raw_lhs)
        } else {
            raw_lhs
        };
        let rhs_op = lower_side(self, rhs);
        if self.terminated {
            return;
        }
        let operand_ty = lower_type(&lhs.ty);
        self.emit_checked_binary(dest, op, lhs_op, rhs_op, operand_ty, span);
    }

    fn lower_conversion_expr(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::Widen {
                expr: inner,
                from,
                to,
            } => {
                let operand = self.lower_expr_operand(inner, hir_fn);
                self.emit_assign(
                    dest,
                    Rvalue::Widen {
                        operand,
                        from: *from,
                        to: *to,
                    },
                );
            }
            HirExprKind::Convert {
                expr: inner,
                from,
                to,
            } => {
                let operand = self.lower_expr_operand(inner, hir_fn);
                if from.needs_runtime_conv_check(*to) {
                    self.emit_check(
                        CheckKind::ConvRange,
                        expr.span,
                        CheckFact::InIntRange {
                            value: operand.clone(),
                            from: *from,
                            to: *to,
                        },
                    );
                }
                self.emit_assign(
                    dest,
                    Rvalue::Convert {
                        operand,
                        from: *from,
                        to: *to,
                    },
                );
            }
            HirExprKind::ArrayToView(inner) => {
                let place = self.lower_as_addressable_place(inner, hir_fn);
                let (len, elem_ty) = match &place.ty {
                    MirType::Array { len, elem } => (*len, (**elem).clone()),
                    _ => (0, MirType::Int(IntKind::Int)),
                };
                self.emit_assign(dest, Rvalue::ArrayToView { place, len, elem_ty });
            }
            HirExprKind::ListToView(inner) => {
                let place = self.lower_as_addressable_place(inner, hir_fn);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    _ => MirType::Int(IntKind::Int),
                };
                self.emit_assign(dest, Rvalue::ListToView { place, elem_ty });
            }
            HirExprKind::ListZero { elem, .. } => self.emit_assign(
                dest,
                Rvalue::ListZero {
                    elem_ty: lower_type(elem),
                },
            ),
            _ => unreachable!("unexpected expr kind in lower_conversion_expr"),
        }
    }

    fn lower_handle_alloc_expr(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::Ref(inner) => {
                let inner_ty = lower_type(&inner.ty);
                let value = self.lower_expr_move(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::RefNew { inner_ty, value });
                }
            }
            HirExprKind::RefTryNew(inner) => {
                let inner_ty = lower_type(&inner.ty);
                let err_enum = match &dest.ty {
                    MirType::Result { err, .. } => match err.as_ref() {
                        MirType::Enum(eid) => *eid,
                        _ => proto_sema::EnumId(0),
                    },
                    _ => proto_sema::EnumId(0),
                };
                let value = self.lower_expr_move(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::RefTryNew {
                            inner_ty,
                            value,
                            err_enum,
                        },
                    );
                }
            }
            HirExprKind::Weak(inner) => {
                let place = self.lower_as_addressable_place(inner, hir_fn);
                let inner_ty = match &place.ty {
                    MirType::Ref { inner } => (**inner).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(dest, Rvalue::WeakNew { place, inner_ty });
            }
            HirExprKind::RefSame { lhs, rhs } => {
                let inner_ty = match lower_type(&lhs.ty) {
                    MirType::Ref { inner } => *inner,
                    other => other,
                };
                let l_op = self.lower_expr_operand(lhs, hir_fn);
                let r_op = self.lower_expr_operand(rhs, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::RefSame {
                            lhs: l_op,
                            rhs: r_op,
                            inner_ty,
                        },
                    );
                }
            }
            HirExprKind::AtomicNew(inner) => {
                let inner_ty = lower_type(&inner.ty);
                let value = self.lower_expr_operand(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::AtomicNew { inner_ty, value });
                }
            }
            HirExprKind::LockNew(inner) => {
                let inner_ty = lower_type(&inner.ty);
                let value = self.lower_expr_move(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::LockNew { inner_ty, value });
                }
            }
            _ => unreachable!("unexpected expr kind in lower_handle_alloc_expr"),
        }
    }

    fn lower_aggregate_expr(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::ArrayLit(elems) => self.lower_array_lit(elems, dest, hir_fn),
            HirExprKind::ArrayZero {
                len,
                elem,
                elem_rule,
            } => {
                let elem_ty = lower_type(elem);
                if let Some(erule) = elem_rule
                    && *len > 0
                    && let Some(k) = elem_ty.as_int()
                {
                    self.emit_elem_rule_check_single(
                        &Operand::ConstInt(0, k),
                        &elem_ty,
                        erule,
                        expr.span,
                        hir_fn,
                    );
                }
                self.emit_assign(dest, Rvalue::ArrayZero { len: *len, elem_ty });
            }
            HirExprKind::StructLit { struct_id, fields } => {
                self.lower_struct_lit(*struct_id, fields, dest, expr.span, hir_fn);
            }
            HirExprKind::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => self.lower_enum_variant(*enum_id, *variant_idx, args, dest, hir_fn),
            HirExprKind::OptionSome(inner) => {
                let val = self.lower_expr_move(inner, hir_fn);
                self.emit_assign(dest, Rvalue::OptionSome(val));
            }
            HirExprKind::OptionNone => self.emit_assign(dest, Rvalue::OptionNone),
            HirExprKind::ResultOk(opt_inner) => {
                let val = match opt_inner.as_deref() {
                    Some(e) if e.ty == proto_sema::Type::Void => {
                        let tmp = self.alloc_temp_no_drop(MirType::Void);
                        self.lower_expr_into(e, Place::local(tmp, MirType::Void), hir_fn);
                        None
                    }
                    Some(e) => Some(self.lower_expr_move(e, hir_fn)),
                    None => None,
                };
                self.emit_assign(dest, Rvalue::ResultOk(val));
            }
            HirExprKind::ResultErr(inner) => {
                let val = self.lower_expr_move(inner, hir_fn);
                self.emit_assign(dest, Rvalue::ResultErr(val));
            }
            _ => unreachable!("unexpected expr kind in lower_aggregate_expr"),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_slice_expr(
        &mut self,
        object: &HirExpr,
        start: Option<&HirExpr>,
        end: Option<&HirExpr>,
        inclusive: bool,
        span: Span,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_as_addressable_place(object, hir_fn);
        let (container, elem_ty) = match &place.ty {
            MirType::Array { len, elem } => (IndexContainer::FixedArray(*len), (**elem).clone()),
            MirType::View { elem } => (IndexContainer::View, (**elem).clone()),
            MirType::List { elem } => (IndexContainer::List, (**elem).clone()),
            _ => (IndexContainer::View, MirType::Int(IntKind::Int)),
        };
        let len_op = self.container_len_operand(&place, container);
        let start_op = start.map_or_else(
            || Operand::ConstInt(0, IntKind::Int),
            |s| {
                let op = self.lower_expr_operand(s, hir_fn);
                if end.is_some_and(expr_may_mutate) {
                    self.snapshot_operand_if_mutable_place(op)
                } else {
                    op
                }
            },
        );
        if self.terminated {
            return;
        }
        let end_op = end.map_or_else(|| len_op.clone(), |e| self.lower_expr_operand(e, hir_fn));
        if self.terminated {
            return;
        }
        self.emit_check(
            CheckKind::Bounds,
            span,
            CheckFact::SliceInBounds {
                start: start_op.clone(),
                end: end_op.clone(),
                len: len_op,
                inclusive,
            },
        );
        self.emit_assign(
            dest,
            Rvalue::Slice {
                place,
                container,
                elem_ty,
                start: start_op,
                end: end_op,
                inclusive,
            },
        );
    }

    fn lower_array_lit(&mut self, elems: &[HirExpr], dest: Place, hir_fn: &HirFn) {
        let elem_ty = match &dest.ty {
            MirType::Array { elem, .. } => (**elem).clone(),
            _ => MirType::Int(IntKind::Int),
        };
        let mut lowered = Vec::with_capacity(elems.len());
        for (i, e) in elems.iter().enumerate() {
            let op = self.lower_expr_move(e, hir_fn);
            if self.terminated {
                return;
            }
            let op = if elems[i + 1..].iter().any(expr_may_mutate) {
                self.snapshot_operand_if_mutable_place(op)
            } else {
                op
            };
            lowered.push(op);
        }
        self.emit_assign(
            dest,
            Rvalue::ArrayLit {
                elem_ty,
                elems: lowered,
            },
        );
    }

    fn lower_struct_lit(
        &mut self,
        struct_id: StructId,
        fields: &[(usize, HirExpr)],
        dest: Place,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let mut lowered = Vec::with_capacity(fields.len());
        for (i, (idx, e)) in fields.iter().enumerate() {
            let op = self.lower_expr_move(e, hir_fn);
            if self.terminated {
                return;
            }
            let op = if fields[i + 1..].iter().any(|(_, fe)| expr_may_mutate(fe)) {
                self.snapshot_operand_if_mutable_place(op)
            } else {
                op
            };
            lowered.push((*idx, op));
        }
        self.emit_assign(
            dest.clone(),
            Rvalue::StructLit {
                struct_id,
                fields: lowered,
            },
        );
        if !self.terminated {
            self.emit_struct_checks_for_place(struct_id, &dest, None, Some(fields), span, hir_fn);
        }
    }

    fn lower_enum_variant(
        &mut self,
        enum_id: EnumId,
        variant_idx: usize,
        args: &[HirExpr],
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let mut lowered = Vec::with_capacity(args.len());
        for (i, e) in args.iter().enumerate() {
            let op = self.lower_expr_move(e, hir_fn);
            if self.terminated {
                return;
            }
            let op = if args[i + 1..].iter().any(expr_may_mutate) {
                self.snapshot_operand_if_mutable_place(op)
            } else {
                op
            };
            lowered.push(op);
        }
        self.emit_assign(
            dest,
            Rvalue::EnumLit {
                enum_id,
                variant_idx,
                args: lowered,
            },
        );
    }
}
