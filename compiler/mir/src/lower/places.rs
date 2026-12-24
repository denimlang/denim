//! Place lowering, view-borrow extraction, operand snapshots, and mutation analysis.

use denim_sema::hir::{HirExpr, HirExprKind, HirField, HirFn, HirMethod, HirStringPart};
use denim_sema::{AssignOp, BinaryOp, LocalId, ParamMode, StructId, Type};

use crate::ir::{
    CheckFact, CheckKind, IndexContainer, MirType, Operand, Place, PlaceBase, Projection, Rvalue,
};

use super::FnBuilder;

impl FnBuilder<'_, '_> {
    pub(super) fn resolve_hir_local_place(&self, lid: LocalId, ty: MirType) -> Option<Place> {
        if let Some(place) = self.contract_place_map.get(&lid) {
            return Some(place.clone());
        }
        let &(mir_id, is_deref) = self.hir_local_map.get(&lid)?;
        Some(if is_deref {
            Place::deref(mir_id, ty)
        } else {
            Place::local(mir_id, ty)
        })
    }

    pub(super) fn resolve_self_place(&self) -> Option<Place> {
        if let Some(place) = &self.self_place_override {
            return Some(place.clone());
        }
        let (mir_id, is_mut, ty) = self.self_local.as_ref()?;
        Some(if *is_mut {
            Place::deref(*mir_id, ty.clone())
        } else {
            Place::local(*mir_id, ty.clone())
        })
    }

    pub(super) fn lower_place(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Place {
        match &expr.kind {
            HirExprKind::Own(inner) => self.lower_place(inner, hir_fn),
            HirExprKind::Local(lid) => {
                let ty = self.lower_ty(&expr.ty);
                self.resolve_hir_local_place(*lid, ty)
                    .expect("local must be bound")
            }
            HirExprKind::Global(gid) => Place {
                base: PlaceBase::Global(*gid),
                projections: Vec::new(),
                ty: self.lower_ty(&expr.ty),
            },
            HirExprKind::RefDeref(inner) => {
                let mut base = self.lower_as_addressable_place(inner, hir_fn);
                let inner_ty = self.lower_ty(&expr.ty);
                base.projections.push(Projection::RefDeref {
                    inner_ty: inner_ty.clone(),
                });
                base.ty = inner_ty;
                base
            }
            HirExprKind::Deref(inner) => {
                let mut base = self.lower_as_addressable_place(inner, hir_fn);
                let inner_ty = self.lower_ty(&expr.ty);
                base.projections.push(Projection::PtrDeref {
                    inner_ty: inner_ty.clone(),
                });
                base.ty = inner_ty;
                base
            }
            HirExprKind::SelfRef => self
                .resolve_self_place()
                .expect("SelfRef only valid in method with receiver"),
            HirExprKind::Field {
                object,
                field: HirField::StructField(idx),
            } => {
                let mut base = self.lower_as_addressable_place(object, hir_fn);
                let struct_id = match base.ty {
                    MirType::Struct(sid) => sid,
                    _ => StructId(0),
                };
                let field_ty = self.structs[struct_id.0].fields[*idx].ty.clone();
                base.projections.push(Projection::Field {
                    struct_id,
                    field_idx: *idx,
                    field_ty: field_ty.clone(),
                });
                base.ty = field_ty;
                base
            }
            HirExprKind::Index { object, index } => {
                let mut base = self.lower_as_addressable_place(object, hir_fn);
                let raw_idx = self.lower_expr_operand(index, hir_fn);
                // Always snapshot non-constant index operands into a fresh temp local so
                // subsequent RHS evaluation (e.g. `a[i] = bump(mut i)`) cannot mutate the
                // index after the bounds check has already run.
                let idx_op = self.snapshot_operand_if_mutable_place(raw_idx);
                let (container, elem_ty) = match &base.ty {
                    MirType::Array { len, elem } => {
                        (IndexContainer::FixedArray(*len), (**elem).clone())
                    }
                    MirType::View { elem } => (IndexContainer::View, (**elem).clone()),
                    MirType::List { elem } => (IndexContainer::List, (**elem).clone()),
                    _ => (IndexContainer::View, self.lower_ty(&expr.ty)),
                };
                let len_op = self.container_len_operand(&base, container);
                self.emit_check(
                    CheckKind::Bounds,
                    expr.span,
                    CheckFact::InBounds {
                        index: idx_op.clone(),
                        len: len_op,
                    },
                );
                base.projections.push(Projection::Index {
                    index: idx_op,
                    elem_ty: elem_ty.clone(),
                    container,
                });
                base.ty = elem_ty;
                base
            }
            _ => self.lower_as_addressable_place(expr, hir_fn),
        }
    }

    pub(super) fn lower_as_addressable_place(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Place {
        match &expr.kind {
            HirExprKind::Local(_)
            | HirExprKind::Global(_)
            | HirExprKind::SelfRef
            | HirExprKind::RefDeref(_)
            | HirExprKind::Deref(_)
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            }
            | HirExprKind::Index { .. } => self.lower_place(expr, hir_fn),
            _ => {
                let ty = self.lower_ty(&expr.ty);
                let src_name = self.source_expr_for_span(expr.span);
                let temp = if matches!(expr.kind, HirExprKind::Const(_)) {
                    self.alloc_temp_named_no_drop(ty.clone(), src_name)
                } else {
                    self.alloc_temp_named(ty.clone(), src_name)
                };
                let place = Place::local(temp, ty);
                self.lower_expr_into(expr, place.clone(), hir_fn);
                place
            }
        }
    }

    pub(super) fn is_view_or_opt_view(&self, ty: &MirType) -> bool {
        self.holds_view(ty, true)
    }

    /// As `is_view_or_opt_view`, but a capability such as an `Alloc` does not count. It is
    /// not a view of the place holding it, so binding it out of that place reads it there.
    pub(super) fn holds_slice_or_ptr(&self, ty: &MirType) -> bool {
        self.holds_view(ty, false)
    }

    fn holds_view(&self, ty: &MirType, count_caps: bool) -> bool {
        match ty {
            MirType::View { .. } | MirType::ViewPtr { .. } => true,
            MirType::Cap(_) => count_caps,
            MirType::Option(inner) => matches!(
                inner.as_ref(),
                MirType::View { .. } | MirType::ViewPtr { .. }
            ),
            MirType::Struct(sid) => self.structs[sid.0]
                .fields
                .iter()
                .any(|f| self.holds_view(&f.ty, count_caps)),
            _ => false,
        }
    }

    /// Recursively extracts all underlying source buffer places borrowed by a view-producing
    /// expression (`C-08`: slices, coercions, view-returning calls, `Some`, `if`, `switch`,
    /// view structs) without re-evaluating side effects.
    pub(super) fn extract_view_borrow_places(&self, expr: &HirExpr, hir_fn: &HirFn) -> Vec<Place> {
        let mut out = Vec::new();
        self.collect_view_borrow_places(expr, hir_fn, &mut out);
        out
    }

    fn collect_view_borrow_places(&self, expr: &HirExpr, hir_fn: &HirFn, out: &mut Vec<Place>) {
        match &expr.kind {
            HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::OptionSome(inner)
            | HirExprKind::RefDeref(inner)
            | HirExprKind::Slice { object: inner, .. } => {
                self.collect_view_borrow_places(inner, hir_fn, out);
            }
            // A moved value takes its borrows with it, so the place it left is not lent.
            HirExprKind::Own(inner) => {
                if self.lower_ty(&inner.ty).is_copy(self.structs, self.enums) {
                    self.collect_view_borrow_places(inner, hir_fn, out);
                }
            }
            HirExprKind::Local(lid) => {
                let base_ty = self.lower_ty(&hir_fn.locals[lid.0].ty);
                if let Some(p) = self.resolve_hir_local_place(*lid, base_ty)
                    && !out.contains(&p)
                {
                    out.push(p);
                }
            }
            HirExprKind::SelfRef => {
                if let Some(p) = self.resolve_self_place()
                    && !out.contains(&p)
                {
                    out.push(p);
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::StructField(_),
            } => {
                if let Some(p) = self.try_field_chain_place(expr, hir_fn) {
                    if !out.contains(&p) {
                        out.push(p);
                    }
                } else {
                    self.collect_view_borrow_places(object, hir_fn, out);
                }
            }
            HirExprKind::Index { object, .. } => {
                if !matches!(expr.ty.peel_alias(), Type::View(_)) {
                    self.collect_view_borrow_places(object, hir_fn, out);
                }
            }
            HirExprKind::Call { args, .. } | HirExprKind::CallIndirect { args, .. } => {
                for a in args {
                    if a.mode != ParamMode::Own && self.expr_could_be_view_source(&a.value.ty) {
                        self.collect_view_borrow_places(&a.value, hir_fn, out);
                    }
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                let own_recv = matches!(
                    method,
                    HirMethod::User(fid)
                        if self.fn_sigs.receiver_mode.get(fid) == Some(&ParamMode::Own)
                );
                if !own_recv && self.expr_could_be_view_source(&receiver.ty) {
                    self.collect_view_borrow_places(receiver, hir_fn, out);
                }
                for a in args {
                    if a.mode != ParamMode::Own && self.expr_could_be_view_source(&a.value.ty) {
                        self.collect_view_borrow_places(&a.value, hir_fn, out);
                    }
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for (_, fe) in fields {
                    if self.expr_could_be_view_source(&fe.ty) {
                        self.collect_view_borrow_places(fe, hir_fn, out);
                    }
                }
            }
            HirExprKind::If(ie) => {
                for b in &ie.branches {
                    self.collect_view_borrow_places(&b.value, hir_fn, out);
                }
                self.collect_view_borrow_places(&ie.else_expr, hir_fn, out);
            }
            HirExprKind::Switch(sw) => {
                for c in &sw.cases {
                    if let Some(v) = &c.value {
                        self.collect_view_borrow_places(v, hir_fn, out);
                    }
                }
            }
            _ => {}
        }
    }

    fn try_field_chain_place(&self, expr: &HirExpr, hir_fn: &HirFn) -> Option<Place> {
        match &expr.kind {
            HirExprKind::Own(inner) => self.try_field_chain_place(inner, hir_fn),
            HirExprKind::Local(lid) => {
                let base_ty = self.lower_ty(&hir_fn.locals[lid.0].ty);
                self.resolve_hir_local_place(*lid, base_ty)
            }
            HirExprKind::SelfRef => self.resolve_self_place(),
            HirExprKind::Field {
                object,
                field: HirField::StructField(idx),
            } => {
                let mut base = self.try_field_chain_place(object, hir_fn)?;
                let MirType::Struct(struct_id) = base.ty else {
                    return None;
                };
                let field_ty = self.structs.get(struct_id.0)?.fields.get(*idx)?.ty.clone();
                base.projections.push(Projection::Field {
                    struct_id,
                    field_idx: *idx,
                    field_ty: field_ty.clone(),
                });
                base.ty = field_ty;
                Some(base)
            }
            _ => None,
        }
    }

    fn expr_could_be_view_source(&self, ty: &Type) -> bool {
        match ty {
            Type::View(_) | Type::Array { .. } | Type::List(_) | Type::Cap(_) => true,
            Type::Option(inner) | Type::Ref(inner) => self.expr_could_be_view_source(inner),
            Type::Struct(sid) => {
                self.structs[sid.0].is_resource
                    || self.structs[sid.0].fields.iter().any(|f| {
                        self.is_view_or_opt_view(&f.ty)
                            || matches!(f.ty, MirType::Array { .. } | MirType::List { .. })
                    })
            }
            _ => false,
        }
    }

    pub(super) fn operand_for_move(&self, place: Place) -> Operand {
        if place.ty.is_copy(self.structs, self.enums) {
            Operand::Copy(place)
        } else {
            Operand::Move(place)
        }
    }

    pub(super) fn snapshot_place_to_temp(&mut self, place: Place) -> Operand {
        let ty = place.ty.clone();
        let src_name = self.place_source_name(&place);
        let tmp = self.alloc_temp_named(ty.clone(), src_name);
        let dest = Place::local(tmp, ty);
        self.emit_assign(dest.clone(), Rvalue::Use(Operand::Copy(place)));
        Operand::Copy(dest)
    }

    pub(super) fn snapshot_operand_if_mutable_place(&mut self, op: Operand) -> Operand {
        match op {
            Operand::Copy(place) => {
                if !place.ty.is_copy(self.structs, self.enums) {
                    return Operand::Copy(place);
                }
                let is_immutable_local = matches!(
                    place.base,
                    PlaceBase::Local(id)
                        if self.locals[id.0].is_temp || self.immutable_locals.contains(&id)
                ) && place.projections.is_empty();
                if is_immutable_local {
                    Operand::Copy(place)
                } else {
                    self.snapshot_place_to_temp(place)
                }
            }
            other => other,
        }
    }
}

/// Returns `true` if evaluating `expr` could mutate a local (via a call, `or` block, or `match`).
pub(super) fn expr_may_mutate(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Call { .. }
        | HirExprKind::CallIndirect { .. }
        | HirExprKind::GenericCall { .. }
        | HirExprKind::ConceptMethodCall { .. }
        | HirExprKind::MethodCall { .. }
        | HirExprKind::Switch(_)
        | HirExprKind::Or { .. }
        | HirExprKind::BindElse { .. }
        | HirExprKind::Try { .. }
        | HirExprKind::Print { .. }
        | HirExprKind::StdIntrinsic { .. }
        | HirExprKind::Panic { .. } => true,
        HirExprKind::If(ie) => {
            ie.branches
                .iter()
                .any(|b| expr_may_mutate(&b.cond) || expr_may_mutate(&b.value))
                || expr_may_mutate(&ie.else_expr)
        }
        HirExprKind::Unary { expr: inner, .. }
        | HirExprKind::Widen { expr: inner, .. }
        | HirExprKind::Convert { expr: inner, .. }
        | HirExprKind::FloatConv { expr: inner, .. }
        | HirExprKind::DistinctCast(inner)
        | HirExprKind::ArrayToView(inner)
        | HirExprKind::ListToView(inner)
        | HirExprKind::Ref(inner)
        | HirExprKind::RefTryNew(inner)
        | HirExprKind::Weak(inner)
        | HirExprKind::Own(inner)
        | HirExprKind::RefDeref(inner)
        | HirExprKind::AddrOf { place: inner, .. }
        | HirExprKind::Deref(inner)
        | HirExprKind::AtomicNew(inner)
        | HirExprKind::LockNew(inner)
        | HirExprKind::Field { object: inner, .. }
        | HirExprKind::OptionSome(inner)
        | HirExprKind::ResultErr(inner) => expr_may_mutate(inner),
        HirExprKind::RefSame { lhs, rhs } | HirExprKind::PtrSame { lhs, rhs } => {
            expr_may_mutate(lhs) || expr_may_mutate(rhs)
        }
        HirExprKind::ResultOk(opt) => opt.as_deref().is_some_and(expr_may_mutate),
        HirExprKind::Binary { lhs, rhs, .. } => expr_may_mutate(lhs) || expr_may_mutate(rhs),
        HirExprKind::Index { object, index } => expr_may_mutate(object) || expr_may_mutate(index),
        HirExprKind::Slice {
            object, start, end, ..
        } => {
            expr_may_mutate(object)
                || start.as_deref().is_some_and(expr_may_mutate)
                || end.as_deref().is_some_and(expr_may_mutate)
        }
        HirExprKind::ArrayLit(elems)
        | HirExprKind::ListLit { elems, .. }
        | HirExprKind::EnumVariant { args: elems, .. } => elems.iter().any(expr_may_mutate),
        HirExprKind::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_may_mutate(e)),
        HirExprKind::StringInterp(parts) => parts.iter().any(|p| match p {
            HirStringPart::Expr { expr: e, .. } | HirStringPart::DebugExpr { expr: e, .. } => {
                expr_may_mutate(e)
            }
            HirStringPart::Literal(_) => false,
        }),
        HirExprKind::IntLit(_)
        | HirExprKind::FloatLit { .. }
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Local(_)
        | HirExprKind::Const(_)
        | HirExprKind::Global(_)
        | HirExprKind::SelfRef
        | HirExprKind::FnRef(_)
        | HirExprKind::Closure(_)
        | HirExprKind::ArrayZero { .. }
        | HirExprKind::ListZero { .. }
        | HirExprKind::OptionNone
        | HirExprKind::SizeOf(_)
        | HirExprKind::AlignOf(_)
        | HirExprKind::Error => false,
        HirExprKind::Unsafe { .. } | HirExprKind::RawWrite { .. } => true,
        HirExprKind::RawRead(inner) | HirExprKind::PtrCast { expr: inner, .. } => {
            expr_may_mutate(inner)
        }
        HirExprKind::RawSlice { ptr, len, .. } => expr_may_mutate(ptr) || expr_may_mutate(len),
    }
}

pub(super) const fn assign_to_binary(op: AssignOp) -> BinaryOp {
    match op {
        AssignOp::AddAssign => BinaryOp::Add,
        AssignOp::SubAssign => BinaryOp::Sub,
        AssignOp::MulAssign => BinaryOp::Mul,
        AssignOp::DivAssign => BinaryOp::Div,
        AssignOp::RemAssign => BinaryOp::Rem,
        AssignOp::BitAndAssign => BinaryOp::BitAnd,
        AssignOp::BitOrAssign => BinaryOp::BitOr,
        AssignOp::BitXorAssign => BinaryOp::BitXor,
        AssignOp::ShlAssign => BinaryOp::Shl,
        AssignOp::ShrAssign => BinaryOp::Shr,
        AssignOp::Assign => BinaryOp::Add,
    }
}
