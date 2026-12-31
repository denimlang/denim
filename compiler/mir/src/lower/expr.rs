//! Expression lowering into operands, moves, and destination places.

use denim_sema::hir::{
    ConstValue, HirConst, HirExpr, HirExprKind, HirField, HirFn, HirMethod, HirRule, HirRuleKind,
    HirSwitch,
};
use denim_sema::{BinaryOp, EnumId, IntKind, Span, StructId, Type, UnaryOp};

use crate::ir::{
    AssertOrigin, CheckFact, CheckKind, IndexContainer, LenContainer, MirLocalId, MirStmt, MirType,
    Operand, Place, PlaceBase, Rvalue, Terminator,
};

use super::FnBuilder;
use super::places::expr_may_mutate;

impl FnBuilder<'_, '_> {
    pub(super) fn lower_expr_move_explicit(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Operand {
        if let HirExprKind::Own(inner) = &expr.kind {
            return self.lower_expr_move_explicit(inner, hir_fn);
        }
        self.check_hover_probe(expr.span);
        if expr.ty.is_never() {
            let void_dest = Place::local(MirLocalId(0), MirType::Void);
            self.lower_expr_into(expr, void_dest, hir_fn);
            return Operand::ConstBool(false);
        }
        match &expr.kind {
            HirExprKind::IntLit(lit) => lower_int_lit_operand(*lit, &expr.ty),
            HirExprKind::BoolLit(b) => Operand::ConstBool(*b),
            HirExprKind::StringLit(s) => Operand::ConstString(s.clone()),
            HirExprKind::Const(cid) => Operand::ConstRef(*cid),
            HirExprKind::FnRef(fid) => self.lower_fn_ref_operand(*fid),
            HirExprKind::Local(_) | HirExprKind::SelfRef => {
                let p = self.lower_place(expr, hir_fn);
                self.emit_dirty_struct_checks_for_place(&p, expr.span, hir_fn);
                self.operand_for_move(p)
            }
            HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            } if !self.lower_ty(&expr.ty).is_copy(self.structs, self.enums) => {
                let p = self.lower_place(expr, hir_fn);
                if !self.terminated {
                    self.emit_dirty_struct_checks_for_place(&p, expr.span, hir_fn);
                }
                self.operand_for_move(p)
            }
            _ => {
                let dest = self.lower_expr_into_temp(expr, hir_fn);
                self.operand_for_move(dest)
            }
        }
    }

    pub(super) fn is_owned_return_place(&self, expr: &HirExpr, hir_fn: &HirFn) -> bool {
        if self.lower_ty(&expr.ty).is_copy(self.structs, self.enums) {
            return false;
        }
        let mut cur = expr;
        let mut had_field = false;
        loop {
            match &cur.kind {
                HirExprKind::Local(lid) => {
                    let Some(&(mir_id, is_deref)) = self.hir_local_map.get(lid) else {
                        return false;
                    };
                    if is_deref {
                        return false;
                    }
                    let loc = &self.locals[mir_id.0];
                    return !(loc.is_param && loc.mode != denim_sema::ParamMode::Own)
                        && !loc.is_borrowed
                        && !loc.is_with_loan;
                }
                HirExprKind::SelfRef => {
                    return hir_fn
                        .receiver
                        .is_some_and(|r| r.mode == denim_sema::ParamMode::Own);
                }
                HirExprKind::Field {
                    object,
                    field: HirField::StructField(_),
                } => {
                    had_field = true;
                    cur = object;
                }
                HirExprKind::Global(_)
                | HirExprKind::RefDeref(_)
                | HirExprKind::Deref(_)
                | HirExprKind::Index { .. } => {
                    return false;
                }
                _ => return had_field,
            }
        }
    }

    fn contains_owned_return_place(&self, expr: &HirExpr, hir_fn: &HirFn) -> bool {
        if self.is_owned_return_place(expr, hir_fn) {
            return true;
        }
        match &expr.kind {
            HirExprKind::OptionSome(inner)
            | HirExprKind::ResultOk(Some(inner))
            | HirExprKind::ResultErr(inner) => self.contains_owned_return_place(inner, hir_fn),
            _ => false,
        }
    }

    pub(super) fn lower_return_expr_move(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Operand {
        if self.is_owned_return_place(expr, hir_fn) {
            return self.lower_expr_move_explicit(expr, hir_fn);
        }
        match &expr.kind {
            HirExprKind::OptionSome(inner) if self.contains_owned_return_place(inner, hir_fn) => {
                let val = self.lower_return_expr_move(inner, hir_fn);
                let ty = self.lower_ty(&expr.ty);
                let tmp = self.alloc_temp(ty.clone());
                let dest = Place::local(tmp, ty);
                self.emit_assign(dest.clone(), Rvalue::OptionSome(val));
                return self.operand_for_move(dest);
            }
            HirExprKind::ResultOk(Some(inner))
                if self.contains_owned_return_place(inner, hir_fn) =>
            {
                let val = self.lower_return_expr_move(inner, hir_fn);
                let ty = self.lower_ty(&expr.ty);
                let tmp = self.alloc_temp(ty.clone());
                let dest = Place::local(tmp, ty);
                self.emit_assign(dest.clone(), Rvalue::ResultOk(Some(val)));
                return self.operand_for_move(dest);
            }
            HirExprKind::ResultErr(inner) if self.contains_owned_return_place(inner, hir_fn) => {
                let val = self.lower_return_expr_move(inner, hir_fn);
                let ty = self.lower_ty(&expr.ty);
                let tmp = self.alloc_temp(ty.clone());
                let dest = Place::local(tmp, ty);
                self.emit_assign(dest.clone(), Rvalue::ResultErr(val));
                return self.operand_for_move(dest);
            }
            _ => {}
        }
        self.lower_expr_move(expr, hir_fn)
    }

    pub(super) fn lower_expr_move(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Operand {
        if let HirExprKind::Own(inner) = &expr.kind {
            return self.lower_expr_move_explicit(inner, hir_fn);
        }
        self.check_hover_probe(expr.span);
        if expr.ty.is_never() {
            let void_dest = Place::local(MirLocalId(0), MirType::Void);
            self.lower_expr_into(expr, void_dest, hir_fn);
            return Operand::ConstBool(false);
        }
        let is_string = self.is_string_read_place(expr, hir_fn);
        match &expr.kind {
            HirExprKind::IntLit(lit) => lower_int_lit_operand(*lit, &expr.ty),
            HirExprKind::BoolLit(b) => Operand::ConstBool(*b),
            HirExprKind::StringLit(s) => Operand::ConstString(s.clone()),
            HirExprKind::Const(cid) => Operand::ConstRef(*cid),
            HirExprKind::FnRef(fid) => self.lower_fn_ref_operand(*fid),
            HirExprKind::Local(_) | HirExprKind::SelfRef if !is_string => {
                let p = self.lower_place(expr, hir_fn);
                self.emit_dirty_struct_checks_for_place(&p, expr.span, hir_fn);
                self.operand_for_move(p)
            }
            HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            } if !is_string && !self.lower_ty(&expr.ty).is_copy(self.structs, self.enums) => {
                let p = self.lower_place(expr, hir_fn);
                if !self.terminated {
                    self.emit_dirty_struct_checks_for_place(&p, expr.span, hir_fn);
                }
                self.operand_for_move(p)
            }
            _ => {
                let dest = self.lower_expr_into_temp(expr, hir_fn);
                self.operand_for_move(dest)
            }
        }
    }

    pub(super) fn lower_expr_operand(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Operand {
        self.check_hover_probe(expr.span);
        if expr.ty.is_never() {
            let void_dest = Place::local(MirLocalId(0), MirType::Void);
            self.lower_expr_into(expr, void_dest, hir_fn);
            return Operand::ConstBool(false);
        }
        match &expr.kind {
            HirExprKind::IntLit(lit) => lower_int_lit_operand(*lit, &expr.ty),
            HirExprKind::BoolLit(b) => Operand::ConstBool(*b),
            HirExprKind::StringLit(s) => Operand::ConstString(s.clone()),
            HirExprKind::Const(cid) => Operand::ConstRef(*cid),
            HirExprKind::FnRef(fid) => self.lower_fn_ref_operand(*fid),
            HirExprKind::Local(_) | HirExprKind::SelfRef | HirExprKind::Global(_) => {
                let p = self.lower_place(expr, hir_fn);
                self.emit_dirty_struct_checks_for_place(&p, expr.span, hir_fn);
                Operand::Copy(p)
            }
            _ if super::calls::is_borrowable_place_expr(expr)
                && !self.lower_ty(&expr.ty).is_copy(self.structs, self.enums) =>
            {
                let p = self.lower_place(expr, hir_fn);
                if !self.terminated {
                    self.emit_dirty_struct_checks_for_place(&p, expr.span, hir_fn);
                }
                Operand::Copy(p)
            }
            _ => {
                let dest = self.lower_expr_into_temp(expr, hir_fn);
                Operand::Copy(dest)
            }
        }
    }

    fn lower_expr_into_temp(&mut self, expr: &HirExpr, hir_fn: &HirFn) -> Place {
        let ty = self.lower_ty(&expr.ty);
        let src_name = self.source_expr_for_span(expr.span);
        let temp = self.alloc_temp_named(ty.clone(), src_name);
        let dest = Place::local(temp, ty);
        let is_fresh_collection = matches!(
            &expr.kind,
            HirExprKind::ListZero { .. }
                | HirExprKind::ArrayZero { .. }
                | HirExprKind::ListLit { .. }
                | HirExprKind::ArrayLit(_)
        );
        if is_fresh_collection {
            let explicit_rule = match &expr.kind {
                HirExprKind::ListZero { elem_rule, .. }
                | HirExprKind::ArrayZero { elem_rule, .. } => elem_rule.as_deref(),
                _ => None,
            };
            let dst_hir_rule = self.resolve_collection_hir_rule(explicit_rule, &expr.ty);
            self.lower_into_collection_dest(
                expr,
                dest.clone(),
                dst_hir_rule.as_ref(),
                expr.span,
                hir_fn,
            );
        } else {
            self.lower_expr_into(expr, dest.clone(), hir_fn);
        }
        dest
    }

    pub(super) fn lower_expr_into(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        self.check_hover_probe(expr.span);
        let prev_span = self.current_span;
        self.current_span = expr.span;
        if !self.skip_unlisted(expr.span) {
            self.lower_expr_into_inner(expr, dest, hir_fn);
        }
        self.current_span = prev_span;
    }

    fn lower_expr_into_inner(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::FloatLit { bits, kind } => {
                self.emit_assign(
                    dest,
                    Rvalue::ConstFloat {
                        bits: *bits,
                        kind: *kind,
                    },
                );
            }
            HirExprKind::Own(_)
            | HirExprKind::IntLit(_)
            | HirExprKind::BoolLit(_)
            | HirExprKind::StringLit(_)
            | HirExprKind::Const(_)
            | HirExprKind::FnRef(_)
            | HirExprKind::Local(_)
            | HirExprKind::SelfRef
            | HirExprKind::Global(_)
            | HirExprKind::RefDeref(_)
            | HirExprKind::Deref(_)
            | HirExprKind::Index { .. }
            | HirExprKind::Field { .. } => self.lower_leaf_or_field_expr(expr, dest, hir_fn),
            HirExprKind::Unary { op, expr: inner } => {
                self.lower_unary_expr(*op, inner, expr, dest, hir_fn);
            }
            HirExprKind::Binary { op, lhs, rhs } => match op {
                BinaryOp::And => self.lower_short_circuit_and(lhs, rhs, dest, hir_fn),
                BinaryOp::Or => self.lower_short_circuit_or(lhs, rhs, dest, hir_fn),
                _ => self.lower_binary_expr(*op, lhs, rhs, expr, dest, hir_fn),
            },
            HirExprKind::Widen { .. }
            | HirExprKind::Convert { .. }
            | HirExprKind::FloatConv { .. }
            | HirExprKind::DistinctCast(_)
            | HirExprKind::ArrayToView(_)
            | HirExprKind::ListToView(_)
            | HirExprKind::ListZero { .. } => self.lower_conversion_expr(expr, dest, hir_fn),
            HirExprKind::Ref(_)
            | HirExprKind::RefTryNew(_)
            | HirExprKind::Weak(_)
            | HirExprKind::RefSame { .. }
            | HirExprKind::AddrOf { .. }
            | HirExprKind::PtrSame { .. }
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
            HirExprKind::Call { .. }
            | HirExprKind::CallIndirect { .. }
            | HirExprKind::GenericCall { .. }
            | HirExprKind::ConceptMethodCall { .. }
            | HirExprKind::MethodCall { .. }
            | HirExprKind::StdIntrinsic { .. } => {
                self.lower_call_like_expr(expr, dest, hir_fn);
            }
            HirExprKind::ArrayLit(_)
            | HirExprKind::ListLit { .. }
            | HirExprKind::ArrayZero { .. }
            | HirExprKind::StructLit { .. }
            | HirExprKind::EnumVariant { .. }
            | HirExprKind::OptionSome(_)
            | HirExprKind::OptionNone
            | HirExprKind::ResultOk(_)
            | HirExprKind::ResultErr(_) => self.lower_aggregate_expr(expr, dest, hir_fn),
            HirExprKind::If(ie) => self.lower_if_expr(ie, dest, hir_fn),
            HirExprKind::Switch(sw) => self.lower_switch_expr(sw, dest, hir_fn),
            HirExprKind::Try { expr: inner, kind } => {
                self.lower_try_expr(inner, kind, dest, hir_fn)
            }
            HirExprKind::Or {
                expr: inner,
                fallback,
            } => self.lower_or_expr(inner, fallback, dest, hir_fn),
            HirExprKind::BindElse {
                expr: inner,
                fallback,
            } => self.lower_bind_else_expr(inner, fallback, dest, hir_fn),
            HirExprKind::Print { .. } | HirExprKind::StringInterp(_) => {
                self.lower_fmt_expr(expr, dest, hir_fn);
            }
            HirExprKind::Panic { parts } => self.lower_panic_expr(parts, expr.span, hir_fn),
            HirExprKind::Unsafe { body, value } => {
                self.lower_unsafe_expr(body, value.as_deref(), dest, hir_fn);
            }
            HirExprKind::SizeOf(ty) => {
                let mir_ty = self.lower_ty(ty);
                self.emit_assign(dest, Rvalue::SizeOf(mir_ty));
            }
            HirExprKind::AlignOf(ty) => {
                let mir_ty = self.lower_ty(ty);
                self.emit_assign(dest, Rvalue::AlignOf(mir_ty));
            }
            HirExprKind::RawRead(ptr) => {
                let ptr_op = self.lower_expr_operand(ptr, hir_fn);
                if !self.terminated {
                    let ty = dest.ty.clone();
                    self.emit_assign(dest, Rvalue::RawRead { ptr: ptr_op, ty });
                }
            }
            HirExprKind::RawWrite { ptr, value } => {
                let ptr_op = self.lower_expr_operand(ptr, hir_fn);
                if self.terminated {
                    return;
                }
                let val_ty = self.lower_ty(&value.ty);
                let val_op = if val_ty.is_copy(self.structs, self.enums) {
                    self.lower_expr_operand(value, hir_fn)
                } else {
                    self.lower_expr_move_explicit(value, hir_fn)
                };
                if !self.terminated {
                    let line = self.line_index.line_of(expr.span.start);
                    self.emit(MirStmt::RawWrite {
                        ptr: ptr_op,
                        value: val_op,
                        ty: val_ty,
                        span: expr.span,
                        line,
                    });
                }
            }
            HirExprKind::RawSlice { ptr, len, mutable } => {
                let ptr_op = self.lower_expr_operand(ptr, hir_fn);
                if self.terminated {
                    return;
                }
                let len_op = self.lower_expr_operand(len, hir_fn);
                if self.terminated {
                    return;
                }
                let elem_ty = match &dest.ty {
                    MirType::View { elem } => (**elem).clone(),
                    _ => MirType::Void,
                };
                self.emit_assign(
                    dest,
                    Rvalue::RawSlice {
                        ptr: ptr_op,
                        len: len_op,
                        elem_ty,
                        mutable: *mutable,
                    },
                );
            }
            HirExprKind::PtrCast { expr: inner, to } => {
                let from = self.lower_ty(&inner.ty);
                let to_ty = self.lower_ty(to);
                let op = self.lower_expr_operand(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::PtrCast {
                            operand: op,
                            from,
                            to: to_ty,
                        },
                    );
                }
            }
            HirExprKind::Error => {}
        }
    }

    fn lower_unsafe_expr(
        &mut self,
        body: &denim_sema::hir::HirBlock,
        value: Option<&HirExpr>,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        self.defer_scopes.push(super::DeferScope {
            cleanups: Vec::new(),
            depth: self.current_scope_depth().saturating_add(1),
        });
        for stmt in &body.stmts {
            if self.terminated {
                break;
            }
            self.lower_stmt(stmt, hir_fn);
        }
        if !self.terminated
            && let Some(val) = value
        {
            self.current_span = val.span;
            self.current_line = self.line_index.line_of(val.span.start);
            if dest.ty != MirType::Void
                && !dest.ty.is_copy(self.structs, self.enums)
                && self.is_owned_return_place(val, hir_fn)
            {
                let op = self.lower_expr_move_explicit(val, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::Use(op));
                }
            } else {
                self.lower_expr_into(val, dest, hir_fn);
            }
        }
        self.pop_and_run_scope(hir_fn);
    }

    fn lower_switch_expr(&mut self, sw: &HirSwitch, dest: Place, hir_fn: &HirFn) {
        let opt_dest = if dest.ty == MirType::Void {
            None
        } else {
            Some(dest)
        };
        self.lower_switch(sw, opt_dest, hir_fn);
    }

    fn lower_call_like_expr(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::Call { callee, args } => {
                let opt_dest = (!expr.ty.is_never()).then_some(dest);
                self.lower_direct_call(opt_dest, *callee, args, expr.span, hir_fn);
                if expr.ty.is_never() && !self.terminated {
                    self.terminate(Terminator::Unreachable);
                }
            }
            HirExprKind::CallIndirect { callee, args } => {
                let opt_dest = (!expr.ty.is_never()).then_some(dest);
                self.lower_indirect_call(opt_dest, callee, args, expr.span, hir_fn);
                if expr.ty.is_never() && !self.terminated {
                    self.terminate(Terminator::Unreachable);
                }
            }
            HirExprKind::GenericCall { callee, args, .. } => {
                let opt_dest = (!expr.ty.is_never()).then_some(dest);
                self.lower_direct_call(opt_dest, *callee, args, expr.span, hir_fn);
                if expr.ty.is_never() && !self.terminated {
                    self.terminate(Terminator::Unreachable);
                }
            }
            HirExprKind::ConceptMethodCall {
                receiver,
                concept,
                method_idx,
                args,
            } => {
                let ret_ty = self.lower_ty(&expr.ty);
                let opt_dest = (!expr.ty.is_never() && ret_ty != MirType::Void).then_some(dest);
                self.lower_concept_method_call(
                    opt_dest,
                    receiver,
                    *concept,
                    *method_idx,
                    args,
                    expr.span,
                    hir_fn,
                );
                if expr.ty.is_never() && !self.terminated {
                    self.terminate(Terminator::Unreachable);
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::User(fid) | HirMethod::UserGeneric { fn_id: fid, .. },
                args,
            } if expr.ty.is_never() => {
                self.lower_user_method_stmt(receiver, *fid, args, expr.span, hir_fn, false);
                if !self.terminated {
                    self.terminate(Terminator::Unreachable);
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ConceptDispatched(fid),
                args,
            } if expr.ty.is_never() => {
                self.lower_user_method_stmt(receiver, *fid, args, expr.span, hir_fn, true);
                if !self.terminated {
                    self.terminate(Terminator::Unreachable);
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                self.lower_method_call_into(dest, receiver, method.clone(), args, expr.span, hir_fn)
            }
            HirExprKind::StdIntrinsic { kind, args } => {
                self.lower_std_intrinsic(*kind, args, dest, hir_fn);
                if expr.ty.is_never() && !self.terminated {
                    self.terminate(Terminator::Unreachable);
                }
            }
            _ => unreachable!(),
        }
    }

    fn lower_fmt_expr(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::Print { parts, to_stderr } => {
                self.lower_print_parts(parts, *to_stderr, hir_fn);
            }
            HirExprKind::StringInterp(parts) => self.lower_string_interp(parts, dest, hir_fn),
            _ => unreachable!(),
        }
    }

    fn is_string_read_place(&self, expr: &HirExpr, hir_fn: &HirFn) -> bool {
        if self.lower_ty(&expr.ty) != MirType::String {
            return false;
        }
        let Some(inst) = &hir_fn.instantiated_from else {
            return true;
        };
        let Some(tmpl) = self.hir_mod.functions.get(inst.template_fn.0) else {
            return true;
        };
        match &expr.kind {
            HirExprKind::Local(lid) => tmpl
                .locals
                .get(lid.0)
                .is_none_or(|l| !matches!(l.ty.peel_alias(), denim_sema::Type::TypeParam { .. })),
            _ => true,
        }
    }

    fn lower_leaf_or_field_expr(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::Own(inner) => {
                let op = self.lower_expr_move_explicit(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::Use(op));
                }
            }
            HirExprKind::IntLit(lit) => {
                let op = lower_int_lit_operand(*lit, &expr.ty);
                self.emit_assign(dest, Rvalue::Use(op));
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
                let op = self.lower_fn_ref_operand(*fid);
                self.emit_assign(dest, Rvalue::Use(op));
            }
            HirExprKind::Local(_)
            | HirExprKind::SelfRef
            | HirExprKind::Global(_)
            | HirExprKind::RefDeref(_)
            | HirExprKind::Deref(_)
            | HirExprKind::Index { .. }
            | HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            } => {
                let src = self.lower_place(expr, hir_fn);
                self.emit_dirty_struct_checks_for_place(&src, expr.span, hir_fn);
                if self.is_string_read_place(expr, hir_fn) {
                    self.emit_assign(dest.clone(), Rvalue::ReadString(src.clone()));
                } else {
                    let op = self.operand_for_move(src.clone());
                    self.emit_assign(dest.clone(), Rvalue::Use(op));
                }
                if let HirExprKind::Index { object, .. } = &expr.kind
                    && !self.place_touches_dirty(&src)
                    && let Some(erule) = self.expr_elem_rule(object, hir_fn)
                {
                    let dty = dest.ty.clone();
                    self.emit_elem_rule_assume(Operand::Copy(dest.clone()), &dty, &erule, hir_fn);
                }
                self.emit_elem_field_rule_assumes(&src, &dest, hir_fn);
                self.note_imm_index_read_and_instantiate(&src, &dest, expr.span);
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
        let ty = self.lower_ty(&expr.ty);
        let eff_int_kind = ty.as_int().or_else(|| {
            matches!(ty, MirType::TypeParam { is_copy: true, .. }).then_some(IntKind::Int)
        });
        if op == UnaryOp::Neg
            && let Some(k) = eff_int_kind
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
        if let Some((dname, rule)) = self.distinct_rule_for_ty(&expr.ty) {
            self.assign_and_check_subset_rule(
                dest,
                Rvalue::Unary {
                    op,
                    operand,
                    ty: ty.clone(),
                },
                &ty,
                &dname,
                &rule,
                expr.span,
                hir_fn,
            );
        } else {
            self.emit_assign(dest, Rvalue::Unary { op, operand, ty });
        }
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
        let pre_rhs_dirty = self.dirty_structs.clone();
        let rhs_op = self.lower_expr_operand(rhs, hir_fn);
        if !self.terminated {
            self.emit_assign(dest.clone(), Rvalue::Use(rhs_op));
            self.terminate(Terminator::Goto(join_bb));
        }

        self.switch_to(false_bb);
        self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(false)));
        self.terminate(Terminator::Goto(join_bb));

        self.switch_to(join_bb);
        Self::merge_dirty_structs(&mut self.dirty_structs, &pre_rhs_dirty);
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
        let pre_rhs_dirty = self.dirty_structs.clone();
        let rhs_op = self.lower_expr_operand(rhs, hir_fn);
        if !self.terminated {
            self.emit_assign(dest, Rvalue::Use(rhs_op));
            self.terminate(Terminator::Goto(join_bb));
        }

        self.switch_to(join_bb);
        Self::merge_dirty_structs(&mut self.dirty_structs, &pre_rhs_dirty);
    }

    fn lower_binary_expr(
        &mut self,
        op: BinaryOp,
        lhs: &HirExpr,
        rhs: &HirExpr,
        expr: &HirExpr,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        if matches!(op, BinaryOp::Eq | BinaryOp::NotEq) {
            if matches!(lhs.ty.peel_alias(), Type::Option(_))
                && lhs.ty == rhs.ty
                && (matches!(lhs.kind, HirExprKind::OptionNone)
                    || matches!(rhs.kind, HirExprKind::OptionNone))
            {
                self.lower_option_none_cmp(op, lhs, rhs, dest, hir_fn);
                return;
            }
            if lhs.ty != rhs.ty
                && (matches!(lhs.ty.peel_alias(), Type::Option(_))
                    || matches!(rhs.ty.peel_alias(), Type::Option(_)))
            {
                self.lower_option_val_cmp(op, lhs, rhs, dest, hir_fn);
                return;
            }
        }
        let span = expr.span;
        let raw_lhs = self.lower_expr_operand(lhs, hir_fn);
        if self.terminated {
            return;
        }
        let mut lhs_loan = None;
        let lhs_op = if expr_may_mutate(rhs) {
            if let Operand::Copy(ref place) = raw_lhs
                && !place.ty.is_copy(self.structs, self.enums)
            {
                let loan_kind = if matches!(
                    op,
                    BinaryOp::Eq
                        | BinaryOp::NotEq
                        | BinaryOp::Lt
                        | BinaryOp::LtEq
                        | BinaryOp::Gt
                        | BinaryOp::GtEq
                ) {
                    crate::LoanKind::Comparison
                } else {
                    crate::LoanKind::Call
                };
                lhs_loan = self.start_temp_call_loan(place.clone(), lhs.span, loan_kind);
                raw_lhs
            } else {
                self.snapshot_operand_if_mutable_place(raw_lhs)
            }
        } else {
            raw_lhs
        };
        let rhs_op = self.lower_expr_operand(rhs, hir_fn);
        if self.terminated {
            return;
        }
        if matches!(op, BinaryOp::Eq | BinaryOp::NotEq) && self.hir_ty_contains_distinct_eq(&lhs.ty)
        {
            self.lower_distinct_eq_op(op, &lhs.ty, lhs_op, rhs_op, dest, span);
            if let Some(loan_id) = lhs_loan {
                self.emit(MirStmt::LoanEnd(loan_id));
            }
            return;
        }
        let operand_ty = self.lower_ty(&lhs.ty);
        if let Some((dname, rule)) = self.distinct_rule_for_ty(&expr.ty) {
            let dest_is_plain_local =
                dest.projections.is_empty() && matches!(dest.base, PlaceBase::Local(_));
            let res_ty = self.lower_ty(&expr.ty);
            let check_place = if dest_is_plain_local {
                self.emit_checked_binary(dest.clone(), op, lhs_op, rhs_op, operand_ty, span);
                dest.clone()
            } else {
                let tmp = self.alloc_temp(res_ty.clone());
                let tp = Place::local(tmp, res_ty.clone());
                self.emit_checked_binary(tp.clone(), op, lhs_op, rhs_op, operand_ty, span);
                tp
            };
            if !self.terminated {
                let val_op = Operand::Copy(check_place.clone());
                let msg = self.build_rule_message(&dname, val_op.clone(), &res_ty, &rule, hir_fn);
                self.emit_rule_check(
                    val_op,
                    &res_ty,
                    &rule,
                    msg,
                    AssertOrigin::Body,
                    false,
                    false,
                    span,
                    hir_fn,
                );
                if !dest_is_plain_local && !self.terminated {
                    self.emit_assign(dest, Rvalue::Use(Operand::Copy(check_place)));
                }
            }
        } else {
            self.emit_checked_binary(dest, op, lhs_op, rhs_op, operand_ty, span);
        }
        if let Some(loan_id) = lhs_loan {
            self.emit(MirStmt::LoanEnd(loan_id));
        }
    }

    fn lower_option_none_cmp(
        &mut self,
        op: BinaryOp,
        lhs: &HirExpr,
        rhs: &HirExpr,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let opt_expr = match (&lhs.kind, &rhs.kind) {
            (HirExprKind::OptionNone, HirExprKind::OptionNone) => {
                self.emit_assign(dest, Rvalue::Use(Operand::ConstBool(op == BinaryOp::Eq)));
                return;
            }
            (HirExprKind::OptionNone, _) => rhs,
            (_, HirExprKind::OptionNone) => lhs,
            _ => unreachable!("lower_option_none_cmp requires at least one OptionNone"),
        };
        let place = self.lower_place(opt_expr, hir_fn);
        if self.terminated {
            return;
        }
        let i32_ty = MirType::Int(IntKind::I32);
        let tag_id = self.alloc_temp(i32_ty.clone());
        let tag_place = Place::local(tag_id, i32_ty.clone());
        self.emit_assign(tag_place.clone(), Rvalue::ReadTag(place));
        let expected = if op == BinaryOp::Eq { 0 } else { 1 };
        self.emit_assign(
            dest,
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(tag_place),
                rhs: Operand::ConstInt(expected, IntKind::I32),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
    }

    fn lower_option_val_cmp(
        &mut self,
        op: BinaryOp,
        lhs: &HirExpr,
        rhs: &HirExpr,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let raw_lhs = self.lower_expr_operand(lhs, hir_fn);
        if self.terminated {
            return;
        }
        let mut lhs_loan = None;
        let lhs_op = if expr_may_mutate(rhs) {
            if let Operand::Copy(ref place) = raw_lhs
                && !place.ty.is_copy(self.structs, self.enums)
            {
                lhs_loan =
                    self.start_temp_call_loan(place.clone(), lhs.span, crate::LoanKind::Comparison);
                raw_lhs
            } else {
                self.snapshot_operand_if_mutable_place(raw_lhs)
            }
        } else {
            raw_lhs
        };
        let rhs_op = self.lower_expr_operand(rhs, hir_fn);
        if self.terminated {
            return;
        }

        let opt_is_lhs = matches!(lhs.ty.peel_alias(), Type::Option(_));
        let (opt_op, val_op, opt_ty, val_ty) = if opt_is_lhs {
            (lhs_op, rhs_op, &lhs.ty, &rhs.ty)
        } else {
            (rhs_op, lhs_op, &rhs.ty, &lhs.ty)
        };
        let Type::Option(inner_hir_ty) = opt_ty.peel_alias() else {
            unreachable!("lower_option_val_cmp expects an Option side");
        };
        let (opt_place, inner_mir_ty, is_some_place) =
            self.emit_option_tag_check(opt_op, opt_ty, inner_hir_ty);

        let some_bb = self.new_block();
        let none_bb = self.new_block();
        let done_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond: Operand::Copy(is_some_place),
            then_bb: some_bb,
            else_bb: none_bb,
            line: self.current_line,
        });

        self.switch_to(none_bb);
        self.emit_assign(
            dest.clone(),
            Rvalue::Use(Operand::ConstBool(op == BinaryOp::NotEq)),
        );
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(some_bb);
        let pay_id = self.alloc_temp_no_drop(inner_mir_ty.clone());
        let pay_place = Place::local(pay_id, inner_mir_ty.clone());
        self.emit_assign(
            pay_place.clone(),
            Rvalue::ReadPayload {
                place: opt_place,
                kind: crate::ir::PayloadKind::OptionSome,
                field_idx: 0,
                move_out: false,
            },
        );
        let (pay_cmp, val_cmp, cmp_ty) = self.widen_option_cmp_operands(
            Operand::Copy(pay_place),
            val_op,
            inner_hir_ty,
            val_ty,
            inner_mir_ty,
        );
        let (cmp_lhs, cmp_rhs) = if opt_is_lhs {
            (pay_cmp, val_cmp)
        } else {
            (val_cmp, pay_cmp)
        };
        if self.hir_ty_contains_distinct_eq(inner_hir_ty) {
            self.lower_distinct_eq_op(op, inner_hir_ty, cmp_lhs, cmp_rhs, dest, lhs.span);
        } else {
            self.emit_assign(
                dest,
                Rvalue::Binary {
                    op,
                    lhs: cmp_lhs,
                    rhs: cmp_rhs,
                    operand_ty: cmp_ty,
                    result_ty: MirType::Bool,
                },
            );
        }
        self.terminate(Terminator::Goto(done_bb));

        self.switch_to(done_bb);
        if let Some(loan_id) = lhs_loan {
            self.emit(MirStmt::LoanEnd(loan_id));
        }
    }

    fn emit_option_tag_check(
        &mut self,
        opt_op: Operand,
        opt_ty: &Type,
        inner_hir_ty: &Type,
    ) -> (Place, MirType, Place) {
        let opt_place = match opt_op {
            Operand::Copy(p) | Operand::Move(p) => p,
            other => {
                let mir_opt_ty = self.lower_ty(opt_ty);
                let tmp = self.alloc_temp_no_drop(mir_opt_ty.clone());
                let p = Place::local(tmp, mir_opt_ty);
                self.emit_assign(p.clone(), Rvalue::Use(other));
                p
            }
        };
        let inner_mir_ty = self.lower_ty(inner_hir_ty);
        let i32_ty = MirType::Int(IntKind::I32);
        let tag_id = self.alloc_temp(i32_ty.clone());
        let tag_place = Place::local(tag_id, i32_ty.clone());
        self.emit_assign(tag_place.clone(), Rvalue::ReadTag(opt_place.clone()));
        let is_some_id = self.alloc_temp(MirType::Bool);
        let is_some_place = Place::local(is_some_id, MirType::Bool);
        self.emit_assign(
            is_some_place.clone(),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(tag_place),
                rhs: Operand::ConstInt(1, IntKind::I32),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
        (opt_place, inner_mir_ty, is_some_place)
    }

    fn widen_option_cmp_operands(
        &mut self,
        pay_op: Operand,
        val_op: Operand,
        inner_ty: &Type,
        val_ty: &Type,
        inner_mir_ty: MirType,
    ) -> (Operand, Operand, MirType) {
        if let (Some(ok), Some(vk)) = (inner_ty.as_int(), val_ty.as_int())
            && ok != vk
            && let Some(common) = IntKind::common_widened(ok, vk)
        {
            let common_ty = MirType::Int(common);
            let p = if ok != common {
                let id = self.alloc_temp(common_ty.clone());
                let pl = Place::local(id, common_ty.clone());
                self.emit_assign(
                    pl.clone(),
                    Rvalue::Widen {
                        operand: pay_op,
                        from: ok,
                        to: common,
                    },
                );
                Operand::Copy(pl)
            } else {
                pay_op
            };
            let v = if vk != common {
                let id = self.alloc_temp(common_ty.clone());
                let pl = Place::local(id, common_ty.clone());
                self.emit_assign(
                    pl.clone(),
                    Rvalue::Widen {
                        operand: val_op,
                        from: vk,
                        to: common,
                    },
                );
                Operand::Copy(pl)
            } else {
                val_op
            };
            return (p, v, common_ty);
        }
        (pay_op, val_op, inner_mir_ty)
    }

    fn lower_float_conv_expr(
        &mut self,
        inner: &HirExpr,
        from: &Type,
        to: &Type,
        span: denim_sema::Span,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let operand = self.lower_expr_operand(inner, hir_fn);
        if self.terminated {
            return;
        }
        match (from.peel_alias(), to.peel_alias()) {
            (Type::Int(_), Type::Float(fk)) => {
                self.emit_assign(
                    dest,
                    Rvalue::StdIntrinsic {
                        kind: denim_sema::StdIntrinsic::IntToFloat,
                        args: vec![operand],
                        ret_ty: MirType::Float(*fk),
                    },
                );
            }
            (Type::Float(_), Type::Float(fk)) => {
                self.emit_assign(
                    dest,
                    Rvalue::StdIntrinsic {
                        kind: denim_sema::StdIntrinsic::FloatToFloat,
                        args: vec![operand],
                        ret_ty: MirType::Float(*fk),
                    },
                );
            }
            (Type::Float(_), Type::Int(ik)) => {
                let ok_local = self.alloc_temp(MirType::Bool);
                let ok_place = Place::local(ok_local, MirType::Bool);
                self.emit_assign(
                    ok_place.clone(),
                    Rvalue::StdIntrinsic {
                        kind: denim_sema::StdIntrinsic::FloatInIntRange,
                        args: vec![
                            operand.clone(),
                            Operand::ConstInt(i128::from(ik.to_tag()), IntKind::U8),
                        ],
                        ret_ty: MirType::Bool,
                    },
                );
                self.emit_check(
                    CheckKind::ConvRange,
                    span,
                    CheckFact::Assert {
                        cond: Operand::Copy(ok_place),
                        is_test: false,
                        message: vec![crate::ir::MirPrintPart::Literal(format!(
                            "float out of range for `{}`",
                            ik.name()
                        ))],
                        walks_list: false,
                        origin: AssertOrigin::Body,
                    },
                );
                self.emit_assign(
                    dest,
                    Rvalue::StdIntrinsic {
                        kind: denim_sema::StdIntrinsic::FloatToInt,
                        args: vec![operand],
                        ret_ty: MirType::Int(*ik),
                    },
                );
            }
            _ => unreachable!("invalid FloatConv types"),
        }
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
                rule,
            } => {
                self.lower_convert_into(
                    inner,
                    *from,
                    *to,
                    rule.as_deref(),
                    dest,
                    expr.span,
                    hir_fn,
                );
            }
            HirExprKind::FloatConv {
                expr: inner,
                from,
                to,
            } => self.lower_float_conv_expr(inner, from, to, expr.span, dest, hir_fn),
            HirExprKind::DistinctCast(inner) => {
                if let Some((dname, rule)) = self.distinct_rule_for_ty(&expr.ty) {
                    let operand = self.lower_expr_operand(inner, hir_fn);
                    if !self.terminated {
                        let to_ty = self.lower_ty(&expr.ty);
                        self.assign_and_check_subset_rule(
                            dest,
                            Rvalue::Use(operand),
                            &to_ty,
                            &dname,
                            &rule,
                            expr.span,
                            hir_fn,
                        );
                    }
                } else {
                    self.lower_expr_into(inner, dest, hir_fn);
                }
            }
            HirExprKind::ArrayToView(inner) => {
                let place = self.lower_as_addressable_place(inner, hir_fn);
                let (len, elem_ty) = match &place.ty {
                    MirType::Array { len, elem } => (*len, (**elem).clone()),
                    _ => (0, MirType::Int(IntKind::Int)),
                };
                self.emit_assign(
                    dest,
                    Rvalue::ArrayToView {
                        place,
                        len,
                        elem_ty,
                    },
                );
            }
            HirExprKind::ListToView(inner) => {
                let place = self.lower_as_addressable_place(inner, hir_fn);
                let elem_ty = match &place.ty {
                    MirType::List { elem } => (**elem).clone(),
                    MirType::String => MirType::Int(IntKind::U8),
                    _ => MirType::Int(IntKind::Int),
                };
                self.emit_assign(dest, Rvalue::ListToView { place, elem_ty });
            }
            HirExprKind::ListZero { elem, .. } => self.emit_assign(
                dest,
                Rvalue::ListZero {
                    elem_ty: self.lower_ty(elem),
                },
            ),
            _ => unreachable!("unexpected expr kind in lower_conversion_expr"),
        }
    }

    fn lower_handle_alloc_expr(&mut self, expr: &HirExpr, dest: Place, hir_fn: &HirFn) {
        match &expr.kind {
            HirExprKind::Ref(inner) => {
                let inner_ty = self.lower_ty(&inner.ty);
                let value = self.lower_expr_move_explicit(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::RefNew { inner_ty, value });
                }
            }
            HirExprKind::RefTryNew(inner) => {
                let inner_ty = self.lower_ty(&inner.ty);
                let err_enum = match &dest.ty {
                    MirType::Result { err, .. } => match err.as_ref() {
                        MirType::Enum(eid) => *eid,
                        _ => denim_sema::EnumId(0),
                    },
                    _ => denim_sema::EnumId(0),
                };
                let value = self.lower_expr_move_explicit(inner, hir_fn);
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
                let inner_ty = match self.lower_ty(&lhs.ty) {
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
            HirExprKind::AddrOf { place, mutable } => {
                let mir_place = self.lower_place(place, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::ViewAddrOf {
                            place: mir_place,
                            mutable: *mutable,
                        },
                    );
                }
            }
            HirExprKind::PtrSame { lhs, rhs } => {
                let l_op = self.lower_expr_operand(lhs, hir_fn);
                let r_op = self.lower_expr_operand(rhs, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::PtrSame {
                            lhs: l_op,
                            rhs: r_op,
                        },
                    );
                }
            }
            HirExprKind::AtomicNew(inner) => {
                let inner_ty = self.lower_ty(&inner.ty);
                let value = self.lower_expr_operand(inner, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::AtomicNew { inner_ty, value });
                }
            }
            HirExprKind::LockNew(inner) => {
                let inner_ty = self.lower_ty(&inner.ty);
                let value = self.lower_expr_move_explicit(inner, hir_fn);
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
            HirExprKind::ListLit { elems } => {
                self.lower_list_lit(elems, dest, hir_fn);
            }
            HirExprKind::ArrayZero {
                len,
                elem,
                elem_rule,
            } => {
                let elem_ty = self.lower_ty(elem);
                let zeroed = match elem_rule {
                    Some(erule) => Some(((**erule).clone(), elem_ty.clone())),
                    None => self
                        .nested_zero_elem_rule(elem)
                        .map(|(rule, leaf)| (rule, self.lower_ty(leaf))),
                };
                if let Some((erule, leaf_ty)) = zeroed
                    && *len > 0
                    && let Some(k) = leaf_ty.as_int()
                {
                    self.emit_elem_rule_check_single(
                        &Operand::ConstInt(0, k),
                        &leaf_ty,
                        &erule,
                        expr.span,
                        hir_fn,
                    );
                }
                if *len > 0 {
                    self.emit_zeroed_struct_checks(&elem_ty, expr.span, hir_fn);
                    if self.terminated {
                        return;
                    }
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
                    Some(e) if e.ty == denim_sema::Type::Void => {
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
            MirType::String => (IndexContainer::String, MirType::Int(IntKind::U8)),
            _ => (IndexContainer::View, MirType::Int(IntKind::Int)),
        };
        let len_op = self.container_len_operand(&place, container);
        let start_op = start.map_or_else(
            || Operand::ConstInt(0, IntKind::Int),
            |s| {
                let op = self.lower_expr_operand(s, hir_fn);
                self.snapshot_operand_if_mutable_place(op)
            },
        );
        if self.terminated {
            return;
        }
        let end_op = end.map_or_else(
            || len_op.clone(),
            |e| {
                let op = self.lower_expr_operand(e, hir_fn);
                self.snapshot_operand_if_mutable_place(op)
            },
        );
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
        let lit_elem_rule = self.active_lit_elem_rule.take();
        let elem_ty = match &dest.ty {
            MirType::Array { elem, .. } => (**elem).clone(),
            _ => MirType::Int(IntKind::Int),
        };
        let mut lowered = Vec::with_capacity(elems.len());
        for (i, e) in elems.iter().enumerate() {
            let raw = self.lower_expr_move(e, hir_fn);
            if self.terminated {
                return;
            }
            let op = if let Some(ref erule) = lit_elem_rule {
                let snap = self.snapshot_operand_if_mutable_place(raw);
                self.emit_elem_rule_check_single(&snap, &elem_ty, erule, e.span, hir_fn);
                if self.terminated {
                    return;
                }
                snap
            } else if elems[i + 1..].iter().any(expr_may_mutate) {
                self.snapshot_operand_if_mutable_place(raw)
            } else {
                raw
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

    fn lower_list_lit(&mut self, elems: &[HirExpr], dest: Place, hir_fn: &HirFn) {
        let lit_elem_rule = self.active_lit_elem_rule.take();
        let elem_ty = match &dest.ty {
            MirType::List { elem } => (**elem).clone(),
            _ => MirType::Int(IntKind::Int),
        };
        let mut lowered = Vec::with_capacity(elems.len());
        for (i, e) in elems.iter().enumerate() {
            let raw = self.lower_expr_move(e, hir_fn);
            if self.terminated {
                return;
            }
            let op = if let Some(ref erule) = lit_elem_rule {
                let snap = self.snapshot_operand_if_mutable_place(raw);
                self.emit_elem_rule_check_single(&snap, &elem_ty, erule, e.span, hir_fn);
                if self.terminated {
                    return;
                }
                snap
            } else if elems[i + 1..].iter().any(expr_may_mutate) {
                self.snapshot_operand_if_mutable_place(raw)
            } else {
                raw
            };
            lowered.push(op);
        }
        self.emit_assign(
            dest,
            Rvalue::ListLit {
                elem_ty,
                elems: lowered,
            },
        );
    }

    pub(super) fn lower_struct_lit(
        &mut self,
        struct_id: StructId,
        fields: &[(usize, HirExpr)],
        dest: Place,
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.lower_struct_lit_value(struct_id, fields, dest.clone(), hir_fn);
        if !self.terminated {
            self.emit_struct_checks_for_place(struct_id, &dest, None, Some(fields), span, hir_fn);
        }
    }

    pub(super) fn lower_struct_lit_value(
        &mut self,
        struct_id: StructId,
        fields: &[(usize, HirExpr)],
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let mut lowered = Vec::with_capacity(fields.len());
        for (i, (idx, e)) in fields.iter().enumerate() {
            let field_mir_rule = self.structs[struct_id.0]
                .fields
                .get(*idx)
                .and_then(|f| f.elem_rule.clone());
            let field_hir_rule = self
                .hir_mod
                .structs
                .get(struct_id.0)
                .and_then(|s| s.fields.get(*idx))
                .and_then(|f| self.resolve_collection_hir_rule(f.elem_rule.as_ref(), &f.ty));
            let op = if let (Some(_), Some(f_hir_rule)) = (field_mir_rule, field_hir_rule) {
                let f_ty = self.structs[struct_id.0].fields[*idx].ty.clone();
                let f_tmp = self.alloc_temp(f_ty.clone());
                let f_place = Place::local(f_tmp, f_ty);
                self.lower_into_collection_dest(
                    e,
                    f_place.clone(),
                    Some(&f_hir_rule),
                    e.span,
                    hir_fn,
                );
                if self.terminated {
                    return;
                }
                self.operand_for_move(f_place)
            } else {
                let op = self.lower_expr_move(e, hir_fn);
                if self.terminated {
                    return;
                }
                if fields[i + 1..].iter().any(|(_, fe)| expr_may_mutate(fe)) {
                    self.snapshot_operand_if_mutable_place(op)
                } else {
                    op
                }
            };
            lowered.push((*idx, op));
        }
        let omitted_fields: Vec<(usize, MirType)> = self.structs[struct_id.0]
            .fields
            .iter()
            .enumerate()
            .filter(|&(fidx, _)| !fields.iter().any(|(i, _)| *i == fidx))
            .map(|(fidx, f)| (fidx, f.ty.clone()))
            .collect();
        for (fidx, field_ty) in omitted_fields {
            let zero_op = match &field_ty {
                MirType::Int(k) => Some(Operand::ConstInt(0, *k)),
                MirType::Bool => Some(Operand::ConstBool(false)),
                MirType::String => Some(Operand::ConstString(String::new())),
                MirType::List { elem } => {
                    let elem_ty = (**elem).clone();
                    let tmp = self.alloc_temp(field_ty.clone());
                    let tmp_place = Place::local(tmp, field_ty);
                    self.emit_assign(tmp_place.clone(), Rvalue::ListZero { elem_ty });
                    Some(self.operand_for_move(tmp_place))
                }
                MirType::Option(_) => {
                    let tmp = self.alloc_temp(field_ty.clone());
                    let tmp_place = Place::local(tmp, field_ty);
                    self.emit_assign(tmp_place.clone(), Rvalue::OptionNone);
                    Some(self.operand_for_move(tmp_place))
                }
                MirType::Array { len, elem }
                    if self.structs[struct_id.0].fields[fidx].elem_rule.is_some() =>
                {
                    let len = *len;
                    let elem_ty = (**elem).clone();
                    let field_hir_rule = self
                        .hir_mod
                        .structs
                        .get(struct_id.0)
                        .and_then(|s| s.fields.get(fidx))
                        .and_then(|f| {
                            self.resolve_collection_hir_rule(f.elem_rule.as_ref(), &f.ty)
                                .or_else(|| {
                                    let elem =
                                        crate::lower::contracts::elems::collection_elem_hir_ty(
                                            &f.ty,
                                        )?;
                                    self.nested_zero_elem_rule(elem).map(|(rule, _)| rule)
                                })
                        });
                    if let (Some(erule), Some(k)) =
                        (field_hir_rule, non_empty_array_leaf_int(&field_ty))
                    {
                        self.emit_elem_rule_check_single(
                            &Operand::ConstInt(0, k),
                            &MirType::Int(k),
                            &erule,
                            self.current_span,
                            hir_fn,
                        );
                        if self.terminated {
                            return;
                        }
                    }
                    let tmp = self.alloc_temp(field_ty.clone());
                    let tmp_place = Place::local(tmp, field_ty);
                    self.emit_assign(tmp_place.clone(), Rvalue::ArrayZero { len, elem_ty });
                    Some(self.operand_for_move(tmp_place))
                }
                MirType::Struct(inner_sid) => {
                    let inner_sid = *inner_sid;
                    let tmp = self.alloc_temp(field_ty.clone());
                    let tmp_place = Place::local(tmp, field_ty);
                    self.lower_struct_lit(
                        inner_sid,
                        &[],
                        tmp_place.clone(),
                        self.current_span,
                        hir_fn,
                    );
                    if self.terminated {
                        return;
                    }
                    Some(self.operand_for_move(tmp_place))
                }
                MirType::Array { .. } => {
                    self.emit_zeroed_struct_checks(&field_ty, self.current_span, hir_fn);
                    if self.terminated {
                        return;
                    }
                    None
                }
                _ => None,
            };
            if let Some(op) = zero_op {
                lowered.push((fidx, op));
            }
        }
        self.emit_assign(
            dest,
            Rvalue::StructLit {
                struct_id,
                fields: lowered,
            },
        );
    }

    fn lower_enum_variant(
        &mut self,
        enum_id: EnumId,
        variant_idx: usize,
        args: &[HirExpr],
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let field_rules: Vec<(String, Option<denim_sema::hir::HirRule>, denim_sema::Type)> =
            self.hir_mod.enums[enum_id.0].variants[variant_idx]
                .fields
                .iter()
                .map(|f| (f.name.clone(), f.rule.clone(), f.ty.clone()))
                .collect();
        let mut lowered = Vec::with_capacity(args.len());
        for (i, e) in args.iter().enumerate() {
            let op = self.lower_expr_move(e, hir_fn);
            if self.terminated {
                return;
            }
            let has_rule = field_rules.get(i).is_some_and(|(_, r, _)| r.is_some());
            let op = if has_rule || args[i + 1..].iter().any(expr_may_mutate) {
                self.snapshot_operand_if_mutable_place(op)
            } else {
                op
            };
            if let Some((fname, Some(rule), ty)) = field_rules.get(i) {
                let mir_ty = self.lower_ty(ty);
                let msg = self.build_rule_message(fname, op.clone(), &mir_ty, rule, hir_fn);
                self.emit_rule_check(
                    op.clone(),
                    &mir_ty,
                    rule,
                    msg,
                    AssertOrigin::EnumFieldRule {
                        enum_id,
                        rule_span: rule.span,
                    },
                    false,
                    false,
                    e.span,
                    hir_fn,
                );
                if self.terminated {
                    return;
                }
            }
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

    #[allow(clippy::too_many_arguments)]
    fn lower_convert_into(
        &mut self,
        inner: &HirExpr,
        from: IntKind,
        to: IntKind,
        rule: Option<&(String, HirRule)>,
        dest: Place,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let operand = self.lower_expr_operand(inner, hir_fn);
        if self.terminated {
            return;
        }
        self.lower_conversion_from_operand(operand, from, to, rule, dest, span, hir_fn);
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_conversion_from_operand(
        &mut self,
        operand: Operand,
        from: IntKind,
        to: IntKind,
        rule: Option<&(String, HirRule)>,
        dest: Place,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let Some((type_name, rule)) = rule else {
            if from.needs_runtime_conv_check(to) {
                self.emit_check(
                    CheckKind::ConvRange,
                    span,
                    CheckFact::InIntRange {
                        value: operand.clone(),
                        from,
                        to,
                    },
                );
            }
            self.emit_assign(dest, Rvalue::Convert { operand, from, to });
            return;
        };

        let to_ty = MirType::Int(to);

        // Same type or lossless widen: convert first (no ConvRange needed), then check the rule.
        if from == to || from.can_widen_to(to) {
            let rv = if from == to {
                Rvalue::Use(operand)
            } else {
                Rvalue::Widen { operand, from, to }
            };
            self.assign_and_check_subset_rule(dest, rv, &to_ty, type_name, rule, span, hir_fn);
            return;
        }

        // Narrowing/cross-sign non-wrapping conversion with a constant range rule whose endpoints
        // fit in `from`: check the rule in `from` first so `ConvRange` is automatically proved
        // away and out-of-range values trap with `rule failed: ...`.
        if !to.is_wrapping()
            && let Some(adapted) = adapt_const_range_rule(rule, from, &self.hir_mod.consts)
        {
            let from_ty = MirType::Int(from);
            let msg =
                self.build_rule_message(type_name, operand.clone(), &from_ty, &adapted, hir_fn);
            self.emit_rule_check(
                operand.clone(),
                &from_ty,
                &adapted,
                msg,
                AssertOrigin::Body,
                false,
                false,
                span,
                hir_fn,
            );
            if self.terminated {
                return;
            }
            if from.needs_runtime_conv_check(to) {
                self.emit_check(
                    CheckKind::ConvRange,
                    span,
                    CheckFact::InIntRange {
                        value: operand.clone(),
                        from,
                        to,
                    },
                );
            }
            self.emit_assign(dest, Rvalue::Convert { operand, from, to });
            return;
        }

        // Fallback (wrapping target, one-sided comparison rule, or range endpoints outside `from`).
        if from.needs_runtime_conv_check(to) {
            self.emit_check(
                CheckKind::ConvRange,
                span,
                CheckFact::InIntRange {
                    value: operand.clone(),
                    from,
                    to,
                },
            );
        }
        self.assign_and_check_subset_rule(
            dest,
            Rvalue::Convert { operand, from, to },
            &to_ty,
            type_name,
            rule,
            span,
            hir_fn,
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn assign_and_check_subset_rule(
        &mut self,
        dest: Place,
        rv: Rvalue,
        to_ty: &MirType,
        type_name: &str,
        rule: &HirRule,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let dest_is_plain_local =
            dest.projections.is_empty() && matches!(dest.base, PlaceBase::Local(_));
        let check_place = if dest_is_plain_local {
            self.emit_assign(dest.clone(), rv);
            dest.clone()
        } else {
            let tmp = self.alloc_temp(to_ty.clone());
            let tp = Place::local(tmp, to_ty.clone());
            self.emit_assign(tp.clone(), rv);
            tp
        };
        let val_op = Operand::Copy(check_place.clone());
        let msg = self.build_rule_message(type_name, val_op.clone(), to_ty, rule, hir_fn);
        self.emit_rule_check(
            val_op,
            to_ty,
            rule,
            msg,
            AssertOrigin::Body,
            false,
            false,
            span,
            hir_fn,
        );
        if !dest_is_plain_local && !self.terminated {
            self.emit_assign(dest, Rvalue::Use(Operand::Copy(check_place)));
        }
    }
}

fn lower_int_lit_operand(lit: denim_sema::hir::HirIntLit, ty: &Type) -> Operand {
    match lit {
        denim_sema::hir::HirIntLit::Val(v) => {
            Operand::ConstInt(v, ty.as_int().unwrap_or(IntKind::Int))
        }
        denim_sema::hir::HirIntLit::Min | denim_sema::hir::HirIntLit::Max => {
            let is_max = matches!(lit, denim_sema::hir::HirIntLit::Max);
            let type_param = match ty.peel_alias() {
                Type::TypeParam { id, .. } => Some(*id),
                _ => None,
            };
            Operand::ConstIntLimit { is_max, type_param }
        }
    }
}

fn eval_hir_const_int_simple(expr: &HirExpr, consts: &[HirConst]) -> Option<i128> {
    match &expr.kind {
        HirExprKind::IntLit(lit) => lit.as_val(),
        HirExprKind::Const(cid) => match consts.get(cid.0).and_then(|c| c.const_val.as_ref()) {
            Some(ConstValue::Int(v)) => Some(*v),
            _ => None,
        },
        HirExprKind::Widen { expr: inner, .. } => eval_hir_const_int_simple(inner, consts),
        _ => None,
    }
}

fn adapt_const_range_rule(rule: &HirRule, from: IntKind, consts: &[HirConst]) -> Option<HirRule> {
    let HirRuleKind::Range { lo, hi, inclusive } = &rule.kind else {
        return None;
    };
    let lo_v = eval_hir_const_int_simple(lo, consts)?;
    let hi_v = eval_hir_const_int_simple(hi, consts)?;
    if !from.fits_i128(lo_v) || !from.fits_i128(hi_v) {
        return None;
    }
    Some(HirRule {
        kind: HirRuleKind::Range {
            lo: Box::new(HirExpr {
                kind: HirExprKind::IntLit(denim_sema::hir::HirIntLit::Val(lo_v)),
                ty: Type::Int(from),
                span: lo.span,
            }),
            hi: Box::new(HirExpr {
                kind: HirExprKind::IntLit(denim_sema::hir::HirIntLit::Val(hi_v)),
                ty: Type::Int(from),
                span: hi.span,
            }),
            inclusive: *inclusive,
        },
        text: rule.text.clone(),
        span: rule.span,
    })
}

fn non_empty_array_leaf_int(mut ty: &MirType) -> Option<IntKind> {
    loop {
        match ty {
            MirType::Array { len: 0, .. } => return None,
            MirType::Array { elem, .. } => ty = elem,
            MirType::Int(k) => return Some(*k),
            _ => return None,
        }
    }
}
