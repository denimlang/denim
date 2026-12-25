//! Statement lowering (`:=`, assignments, `if`, `with`, `defer`, `assert`, `return`, jumps).

use denim_sema::hir::{
    HirBlock, HirExpr, HirExprKind, HirFn, HirIfBranch, HirMethod, HirStmt, HirStmtKind,
};
use denim_sema::{AssignOp, LocalId, ParamMode, Span, Type};

use crate::ir::{
    AssertOrigin, BlockId, CheckKind, LoanKind, MirLocalId, MirStmt, MirType, Operand, PayloadKind,
    Place, Rvalue, Terminator,
};

use super::places::{assign_to_binary, expr_may_mutate};
use super::{DeferScope, FnBuilder, ScopeCleanup};

impl FnBuilder<'_, '_> {
    pub(super) fn lower_stmt(&mut self, stmt: &HirStmt, hir_fn: &HirFn) {
        self.current_line = self.line_index.line_of(stmt.span.start);
        self.current_span = stmt.span;
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                self.lower_local_decl(*local, value, hir_fn);
            }
            HirStmtKind::DeclareLater { local, rule, .. } => {
                self.lower_declare_later(*local, rule.clone(), hir_fn);
            }
            HirStmtKind::Assign { target, op, value } => {
                self.lower_assign_stmt(target, *op, value, stmt.span, hir_fn);
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                self.lower_if_stmt(branches, else_block.as_ref(), hir_fn);
            }
            HirStmtKind::For { kind, body } => {
                self.lower_for_stmt(kind, body, stmt.span, hir_fn);
            }
            HirStmtKind::Switch(sw) => {
                self.lower_switch(sw, None, hir_fn);
            }
            HirStmtKind::Defer(blk) => {
                if let Some(scope) = self.defer_scopes.last_mut() {
                    scope.cleanups.push(ScopeCleanup::Defer(blk.clone()));
                }
                self.bump_scope_depth();
            }
            HirStmtKind::With {
                local,
                mutable,
                value,
                body,
            } => {
                self.lower_with_stmt(*local, *mutable, value, body, hir_fn);
            }
            HirStmtKind::WithContext { kind, value, body } => {
                self.lower_with_context_stmt(*kind, value, body, hir_fn);
            }
            HirStmtKind::Assert { is_test, cond } => {
                self.lower_assert_stmt(*is_test, cond, stmt.span, hir_fn);
            }
            HirStmtKind::Return(opt_expr) => {
                self.lower_return_stmt(opt_expr.as_ref(), hir_fn);
            }
            HirStmtKind::Break => {
                self.lower_loop_jump(true, hir_fn);
            }
            HirStmtKind::Continue => {
                self.lower_loop_jump(false, hir_fn);
            }
            HirStmtKind::Expr(expr) => {
                self.lower_expr_stmt(expr, hir_fn);
            }
        }
    }

    /// Every local starts zeroed, and dropping a zeroed value does nothing, so a path that leaves
    /// before the assignment needs no extra code.
    fn lower_declare_later(
        &mut self,
        local: LocalId,
        rule: Option<denim_sema::hir::HirRule>,
        hir_fn: &HirFn,
    ) {
        let info = &hir_fn.locals[local.0];
        let ty = self.lower_ty(&info.ty);
        let mir_rule = self.resolve_nested_mir_elem_rule(info.elem_rule.as_ref(), &info.ty, hir_fn);
        let mir_id = self.alloc_local_full(
            info.name.clone(),
            ty.clone(),
            false,
            false,
            false,
            info.mode,
            false,
            None,
            info.span,
        );
        self.locals[mir_id.0].elem_rule = mir_rule;
        self.immutable_locals.insert(mir_id);
        self.hir_local_map.insert(local, (mir_id, false));
        self.set_later.insert(local, rule);
        if ty.needs_drop(self.structs, self.enums) {
            self.push_live_end(mir_id);
        }
    }

    /// The assignment to a `name: T` local checks the rule of `T`, as a field store does.
    fn check_set_later_rule(
        &mut self,
        target: &HirExpr,
        place: &Place,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let HirExprKind::Local(local) = target.kind else {
            return;
        };
        let Some(Some(rule)) = self.set_later.get(&local).cloned() else {
            return;
        };
        let value = Operand::Copy(place.clone());
        let name = &hir_fn.locals[local.0].name;
        let message = self.build_rule_message(name, value.clone(), &place.ty, &rule, hir_fn);
        let origin = AssertOrigin::Body;
        self.emit_rule_check(
            value, &place.ty, &rule, message, origin, false, false, span, hir_fn,
        );
    }

    pub(super) fn lower_local_decl(&mut self, local: LocalId, value: &HirExpr, hir_fn: &HirFn) {
        let info = &hir_fn.locals[local.0];
        let ty = self.lower_ty(&info.ty);
        if info.name == "_" {
            self.lower_expr_stmt(value, hir_fn);
            return;
        }
        let dst_hir_rule = self.resolve_collection_hir_rule(info.elem_rule.as_ref(), &info.ty);
        let dst_mir_rule =
            self.resolve_nested_mir_elem_rule(info.elem_rule.as_ref(), &info.ty, hir_fn);
        let mir_id = self.alloc_local_full(
            info.name.clone(),
            ty.clone(),
            false,
            false,
            info.mutable,
            info.mode,
            false,
            None,
            info.span,
        );
        self.locals[mir_id.0].elem_rule = dst_mir_rule;
        if !info.mutable {
            self.immutable_locals.insert(mir_id);
        }
        self.hir_local_map.insert(local, (mir_id, false));
        let dest = Place::local(mir_id, ty.clone());
        let is_place = matches!(
            value.kind,
            HirExprKind::Local(_)
                | HirExprKind::SelfRef
                | HirExprKind::Global(_)
                | HirExprKind::RefDeref(_)
                | HirExprKind::Deref(_)
                | HirExprKind::Index { .. }
                | HirExprKind::Field {
                    field: denim_sema::hir::HirField::StructField(_),
                    ..
                }
        );
        let is_owning_read = !info.mutable
            && is_place
            && !ty.is_copy(self.structs, self.enums)
            && !self.is_view_or_opt_view(&ty)
            && ty != MirType::String;
        if is_owning_read {
            self.locals[mir_id.0].is_borrowed = true;
            let src = self.lower_place(value, hir_fn);
            if !self.terminated {
                self.emit_dirty_struct_checks_for_place(&src, value.span, hir_fn);
                self.emit_assign(dest.clone(), Rvalue::Use(Operand::Copy(src.clone())));
                let loan_id = self.fresh_loan_id();
                self.emit(MirStmt::LoanStart {
                    loan_id,
                    holder: mir_id,
                    target: src.clone(),
                    mutable: false,
                    kind: LoanKind::View,
                    span: value.span,
                    line: self.current_line,
                });
                self.push_loan_end(loan_id);
                if let HirExprKind::Index { object, .. } = &value.kind
                    && !self.place_touches_dirty(&src)
                    && let Some(erule) = self.expr_elem_rule(object, hir_fn)
                {
                    let dty = dest.ty.clone();
                    self.emit_elem_rule_assume(Operand::Copy(dest.clone()), &dty, &erule, hir_fn);
                }
                self.emit_elem_field_rule_assumes(&src, &dest, hir_fn);
                self.note_imm_index_read_and_instantiate(&src, &dest, value.span);
            }
            self.check_hover_probe(info.span);
            return;
        }
        self.lower_into_collection_dest(value, dest, dst_hir_rule.as_ref(), value.span, hir_fn);
        self.check_hover_probe(info.span);
        // What a function's result borrows is in its summary, which `check/` reads. Only a
        // slice or pointer is lent here as well: a type that just holds an `Alloc`, such as a
        // container, would keep every argument borrowed even if the result takes nothing.
        let is_user_call = matches!(
            value.kind,
            HirExprKind::Call { .. }
                | HirExprKind::MethodCall {
                    method: HirMethod::User(_) | HirMethod::ValueClone,
                    ..
                }
        );
        if self.is_view_or_opt_view(&ty) && (!is_user_call || self.holds_slice_or_ptr(&ty)) {
            let borrowed = self.extract_view_borrow_places(value, hir_fn);
            let loan_mutable = info.mutable && !matches!(ty, MirType::Struct(_));
            for bp in borrowed {
                let loan_id = self.fresh_loan_id();
                self.emit(MirStmt::LoanStart {
                    loan_id,
                    holder: mir_id,
                    target: bp,
                    mutable: loan_mutable,
                    kind: LoanKind::View,
                    span: value.span,
                    line: self.current_line,
                });
                self.push_loan_end(loan_id);
            }
        }
        if !self.locals[mir_id.0].is_borrowed && ty.needs_drop(self.structs, self.enums) {
            self.push_live_end(mir_id);
        }
    }

    fn lower_assign_stmt(
        &mut self,
        target: &HirExpr,
        op: AssignOp,
        value: &HirExpr,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_place(target, hir_fn);
        if self.terminated {
            return;
        }
        let elem_rule = if let HirExprKind::Index { object, .. } = &target.kind {
            self.expr_elem_rule(object, hir_fn)
        } else {
            None
        };
        let pre_field_rule = self.indirect_ruled_field_target(&place);
        if op == AssignOp::Assign {
            if elem_rule.is_some() || pre_field_rule.is_some() {
                let ty = place.ty.clone();
                let tmp = self.alloc_temp(ty.clone());
                let tp = Place::local(tmp, ty.clone());
                self.lower_expr_into(value, tp.clone(), hir_fn);
                if !self.terminated
                    && let Some(erule) = elem_rule
                {
                    self.emit_elem_rule_check_single(
                        &Operand::Copy(tp.clone()),
                        &ty,
                        &erule,
                        span,
                        hir_fn,
                    );
                }
                if !self.terminated
                    && let Some((sid, ref splace, f_idx)) = pre_field_rule
                {
                    self.emit_pre_store_struct_field_rule(
                        sid,
                        splace,
                        f_idx,
                        &Operand::Copy(tp.clone()),
                        span,
                        hir_fn,
                    );
                }
                if !self.terminated {
                    let mv = self.operand_for_move(tp);
                    self.emit_assign(place.clone(), Rvalue::Use(mv));
                }
            } else if let Some(dst_erule) = self.expr_elem_rule(target, hir_fn) {
                self.lower_into_collection_dest(
                    value,
                    place.clone(),
                    Some(&dst_erule),
                    span,
                    hir_fn,
                );
            } else {
                self.lower_expr_into(value, place.clone(), hir_fn);
            }
        } else {
            self.lower_compound_assign(
                target,
                &place,
                op,
                value,
                elem_rule.as_ref(),
                pre_field_rule.as_ref(),
                span,
                hir_fn,
            );
        }
        if !self.terminated {
            if place.projections.is_empty()
                && let crate::ir::PlaceBase::Local(lid) = place.base
            {
                self.invalidate_imm_reads_for_local(lid);
            }
            if op == AssignOp::Assign {
                self.clear_dirty_structs_under(&place);
            }
            // Struct rules: container/ref/global writes check immediately;
            // local/parameter field writes mark the enclosing struct dirty until a boundary.
            self.mark_place_write_for_structs_inner(&place, pre_field_rule.is_some(), span, hir_fn);
            self.check_set_later_rule(target, &place, span, hir_fn);
            self.check_hover_probe(target.span);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_compound_assign(
        &mut self,
        target: &HirExpr,
        place: &Place,
        op: AssignOp,
        value: &HirExpr,
        elem_rule: Option<&denim_sema::hir::HirRule>,
        pre_field_rule: Option<&(denim_sema::StructId, Place, usize)>,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let bin_op = assign_to_binary(op);
        let lhs = if expr_may_mutate(value) {
            self.snapshot_place_to_temp(place.clone())
        } else {
            Operand::Copy(place.clone())
        };
        let rhs = self.lower_expr_operand(value, hir_fn);
        if self.terminated {
            return;
        }
        let ty = place.ty.clone();
        let distinct_rule = self.distinct_rule_for_ty(&target.ty);
        if distinct_rule.is_some() || elem_rule.is_some() || pre_field_rule.is_some() {
            let tmp = self.alloc_temp(ty.clone());
            let tp = Place::local(tmp, ty.clone());
            self.emit_checked_binary(tp.clone(), bin_op, lhs, rhs, ty.clone(), span);
            if !self.terminated
                && let Some((dname, rule)) = distinct_rule
            {
                let val_op = Operand::Copy(tp.clone());
                let msg = self.build_rule_message(&dname, val_op.clone(), &ty, &rule, hir_fn);
                self.emit_rule_check(
                    val_op,
                    &ty,
                    &rule,
                    msg,
                    crate::ir::AssertOrigin::Body,
                    false,
                    false,
                    span,
                    hir_fn,
                );
            }
            if !self.terminated
                && let Some(erule) = elem_rule
            {
                self.emit_elem_rule_check_single(
                    &Operand::Copy(tp.clone()),
                    &ty,
                    erule,
                    span,
                    hir_fn,
                );
            }
            if !self.terminated
                && let Some(&(sid, ref splace, f_idx)) = pre_field_rule
            {
                self.emit_pre_store_struct_field_rule(
                    sid,
                    splace,
                    f_idx,
                    &Operand::Copy(tp.clone()),
                    span,
                    hir_fn,
                );
            }
            if !self.terminated {
                let mv = self.operand_for_move(tp);
                self.emit_assign(place.clone(), Rvalue::Use(mv));
            }
        } else {
            self.emit_checked_binary(place.clone(), bin_op, lhs, rhs, ty, span);
        }
    }

    fn lower_if_stmt(
        &mut self,
        branches: &[HirIfBranch],
        else_block: Option<&HirBlock>,
        hir_fn: &HirFn,
    ) {
        let join_bb = self.new_block();
        let mut any_reaches_join = false;
        let mut join_dirty = std::collections::HashMap::new();

        let saved_reads = self.imm_index_reads.len();
        for (idx, br) in branches.iter().enumerate() {
            self.current_line = self.line_index.line_of(br.cond.span.start);
            let then_bb = self.new_block();
            let is_last = idx + 1 == branches.len();
            let next_bb = if is_last && else_block.is_none() && br.binding.is_none() {
                join_bb
            } else {
                self.new_block()
            };

            if let Some(bind_lid) = br.binding {
                let Some((src_place, src_temp)) =
                    self.lower_opt_bind_branch(&br.cond, then_bb, next_bb, hir_fn)
                else {
                    break;
                };
                let pre_branch_dirty = self.dirty_structs.clone();

                self.switch_to(then_bb);
                self.dirty_structs = pre_branch_dirty.clone();
                let branch_reads = self.imm_index_reads.len();
                self.defer_scopes.push(super::DeferScope {
                    cleanups: Vec::new(),
                    depth: self.current_scope_depth() + 1,
                });
                self.bind_opt_payload_in_scope(bind_lid, &src_place, src_temp, &br.cond, hir_fn);
                for stmt in &br.body.stmts {
                    if self.terminated {
                        break;
                    }
                    self.lower_stmt(stmt, hir_fn);
                }
                self.pop_and_run_scope(hir_fn);
                self.imm_index_reads.truncate(branch_reads);
                if !self.terminated {
                    any_reaches_join = true;
                    Self::merge_dirty_structs(&mut join_dirty, &self.dirty_structs);
                    self.terminate(Terminator::Goto(join_bb));
                }

                self.switch_to(next_bb);
                self.dirty_structs = pre_branch_dirty.clone();
                if let Some(tid) = src_temp
                    && !self.locals[tid.0].is_borrowed
                {
                    self.emit(MirStmt::LiveEnd { local: tid });
                }
                if is_last && else_block.is_none() {
                    any_reaches_join = true;
                    Self::merge_dirty_structs(&mut join_dirty, &pre_branch_dirty);
                    self.terminate(Terminator::Goto(join_bb));
                }
                continue;
            }

            let out = self.lower_cond_branch(&br.cond, then_bb, next_bb, hir_fn);

            if out.reaches_true {
                self.switch_to(then_bb);
                self.dirty_structs = out.true_dirty;
                let branch_reads = self.imm_index_reads.len();
                self.lower_block(&br.body, hir_fn);
                self.imm_index_reads.truncate(branch_reads);
                if !self.terminated {
                    any_reaches_join = true;
                    Self::merge_dirty_structs(&mut join_dirty, &self.dirty_structs);
                    self.terminate(Terminator::Goto(join_bb));
                }
            }

            if is_last && else_block.is_none() {
                if out.reaches_false {
                    any_reaches_join = true;
                    Self::merge_dirty_structs(&mut join_dirty, &out.false_dirty);
                }
            } else if out.reaches_false {
                self.switch_to(next_bb);
                self.dirty_structs = out.false_dirty;
            } else {
                self.terminated = true;
                break;
            }
        }

        if let Some(eb) = else_block
            && !self.terminated
        {
            let branch_reads = self.imm_index_reads.len();
            self.lower_block(eb, hir_fn);
            self.imm_index_reads.truncate(branch_reads);
            if !self.terminated {
                any_reaches_join = true;
                Self::merge_dirty_structs(&mut join_dirty, &self.dirty_structs);
                self.terminate(Terminator::Goto(join_bb));
            }
        }

        self.imm_index_reads.truncate(saved_reads);
        self.switch_to(join_bb);
        self.dirty_structs = join_dirty;
        if !any_reaches_join {
            self.terminated = true;
        }
    }

    /// Evaluates an `Option` expression for `if x := opt` or `for x := expr`, reads its tag,
    /// and branches to `some_bb` when `Some` or `none_bb` when `None`. Returns `(src_place, temp_id)`
    /// where `temp_id` is `Some` when a fresh temporary was allocated and needs `LiveEnd` in each arm.
    pub(super) fn lower_opt_bind_branch(
        &mut self,
        opt_expr: &HirExpr,
        some_bb: crate::ir::BlockId,
        none_bb: crate::ir::BlockId,
        hir_fn: &HirFn,
    ) -> Option<(Place, Option<MirLocalId>)> {
        let (src_place, src_temp) = match &opt_expr.kind {
            HirExprKind::Local(_)
            | HirExprKind::Global(_)
            | HirExprKind::SelfRef
            | HirExprKind::RefDeref(_)
            | HirExprKind::Field {
                field: denim_sema::hir::HirField::StructField(_),
                ..
            }
            | HirExprKind::Index { .. } => (self.lower_place(opt_expr, hir_fn), None),
            _ => {
                let ty = self.lower_ty(&opt_expr.ty);
                let temp = self.alloc_temp_no_drop(ty.clone());
                let place = Place::local(temp, ty);
                self.lower_expr_into(opt_expr, place.clone(), hir_fn);
                (place, Some(temp))
            }
        };
        if self.terminated {
            return None;
        }
        let i32_ty = MirType::Int(denim_sema::IntKind::I32);
        let tag_id = self.alloc_temp(i32_ty.clone());
        let tag_place = Place::local(tag_id, i32_ty.clone());
        self.emit_assign(tag_place.clone(), Rvalue::ReadTag(src_place.clone()));
        let is_some_id = self.alloc_temp(MirType::Bool);
        let is_some_place = Place::local(is_some_id, MirType::Bool);
        self.emit_assign(
            is_some_place.clone(),
            Rvalue::Binary {
                op: denim_sema::BinaryOp::Eq,
                lhs: Operand::Copy(tag_place),
                rhs: Operand::ConstInt(1, denim_sema::IntKind::I32),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
        self.terminate(Terminator::Branch {
            cond: Operand::Copy(is_some_place),
            then_bb: some_bb,
            else_bb: none_bb,
            line: self.current_line,
        });
        Some((src_place, src_temp))
    }

    /// Extracts the `Some` payload into `binding` inside the current block/iteration scope,
    /// starting any view loan and pushing drop/liveness cleanup so borrows end with the block.
    pub(super) fn bind_opt_payload_in_scope(
        &mut self,
        binding: LocalId,
        src_place: &Place,
        src_temp: Option<MirLocalId>,
        opt_expr: &HirExpr,
        hir_fn: &HirFn,
    ) {
        let info = &hir_fn.locals[binding.0];
        let ty = self.lower_ty(&info.ty);
        let payload_erule = self.resolve_collection_hir_rule(info.elem_rule.as_ref(), &info.ty);
        let payload_mir_rule =
            self.resolve_nested_mir_elem_rule(info.elem_rule.as_ref(), &info.ty, hir_fn);
        let mir_id = if let Some(&(existing, _)) = self.hir_local_map.get(&binding) {
            existing
        } else {
            let id = self.alloc_local_full(
                info.name.clone(),
                ty.clone(),
                false,
                false,
                info.mutable,
                info.mode,
                false,
                None,
                info.span,
            );
            self.locals[id.0].elem_rule = payload_mir_rule;
            if !info.mutable {
                self.immutable_locals.insert(id);
            }
            self.hir_local_map.insert(binding, (id, false));
            id
        };
        let src_is_borrowed = matches!(
            src_place.base,
            crate::ir::PlaceBase::Local(id) if self.locals[id.0].is_borrowed
        );
        let is_borrowed_read = (src_temp.is_none() || src_is_borrowed)
            && !info.mutable
            && !ty.is_copy(self.structs, self.enums)
            && !self.holds_slice_or_ptr(&ty);
        let move_out = !is_borrowed_read
            && !ty.is_copy(self.structs, self.enums)
            && !matches!(ty, MirType::ViewPtr { mutable: true, .. });
        if is_borrowed_read {
            self.locals[mir_id.0].is_borrowed = true;
        }
        let dest_place = Place::local(mir_id, ty.clone());
        self.emit_assign(
            dest_place.clone(),
            Rvalue::ReadPayload {
                place: src_place.clone(),
                kind: crate::ir::PayloadKind::OptionSome,
                field_idx: 0,
                move_out,
            },
        );
        if is_borrowed_read {
            let loan_id = self.fresh_loan_id();
            self.emit(MirStmt::LoanStart {
                loan_id,
                holder: mir_id,
                target: src_place.clone(),
                mutable: false,
                kind: LoanKind::View,
                span: opt_expr.span,
                line: self.current_line,
            });
            self.push_loan_end(loan_id);
        }
        if let Some(ref erule) = payload_erule {
            self.emit_collection_elem_rule_loop(&dest_place, erule, opt_expr.span, hir_fn);
        }
        self.check_hover_probe(info.span);
        if self.is_view_or_opt_view(&ty) {
            let borrowed = self.extract_view_borrow_places(opt_expr, hir_fn);
            let loan_mutable = (info.mutable && !matches!(ty, MirType::Struct(_)))
                || matches!(ty, MirType::ViewPtr { mutable: true, .. });
            for bp in borrowed {
                let loan_id = self.fresh_loan_id();
                self.emit(MirStmt::LoanStart {
                    loan_id,
                    holder: mir_id,
                    target: bp,
                    mutable: loan_mutable,
                    kind: LoanKind::View,
                    span: opt_expr.span,
                    line: self.current_line,
                });
                self.push_loan_end(loan_id);
            }
            if !is_borrowed_read {
                self.push_live_end(mir_id);
            }
        } else if !is_borrowed_read && ty.needs_drop(self.structs, self.enums) {
            self.push_live_end(mir_id);
        }
        if let Some(tid) = src_temp
            && !self.locals[tid.0].is_borrowed
        {
            self.emit(MirStmt::LiveEnd { local: tid });
        }
    }

    fn lower_with_stmt(
        &mut self,
        local: LocalId,
        mutable: bool,
        value: &HirExpr,
        body: &HirBlock,
        hir_fn: &HirFn,
    ) {
        let info = &hir_fn.locals[local.0];
        let base_ty = self.lower_ty(&info.ty);
        let is_struct_lit = matches!(value.kind, HirExprKind::StructLit { .. });
        let is_make_mut = is_make_mut_value(value);
        let by_ptr = mutable && !is_struct_lit;
        let mir_ty = if by_ptr {
            MirType::Ptr(Box::new(base_ty.clone()))
        } else {
            base_ty.clone()
        };
        let end_span = if body.span.end > body.span.start {
            Span::new(body.span.end.saturating_sub(1), body.span.end)
        } else {
            body.span
        };
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
            depth: self.current_scope_depth().saturating_add(1),
        });
        let coll_mir_rule = self
            .resolve_nested_mir_elem_rule(info.elem_rule.as_ref(), &info.ty, hir_fn)
            .or_else(|| {
                self.expr_elem_rule(value, hir_fn)
                    .and_then(|r| self.lower_fn_elem_rule(&r, hir_fn))
            });
        // A struct literal is this binding's own value; anything else is borrowed for the block.
        let borrows_value = !(is_struct_lit && base_ty.needs_drop(self.structs, self.enums));
        let mir_id = self.alloc_local_full(
            info.name.clone(),
            mir_ty.clone(),
            false,
            false,
            mutable,
            if mutable {
                ParamMode::Mut
            } else {
                ParamMode::Read
            },
            borrows_value,
            None,
            info.span,
        );
        self.locals[mir_id.0].elem_rule = coll_mir_rule;
        if !mutable {
            self.immutable_locals.insert(mir_id);
        }
        self.hir_local_map.insert(local, (mir_id, by_ptr));
        if is_make_mut {
            self.bind_with_make_mut_loan(mir_id, mir_ty, base_ty, value, end_span, hir_fn);
        } else if by_ptr {
            self.bind_with_mut_loan(mir_id, mir_ty, value, end_span, hir_fn);
        } else if is_struct_lit {
            self.bind_with_struct_lit(mir_id, mir_ty, &base_ty, value, hir_fn);
        } else {
            self.bind_with_read_loan(mir_id, mir_ty, value, hir_fn);
        }
        if !self.terminated {
            self.lower_block(body, hir_fn);
        }
        if is_make_mut && !self.terminated {
            self.current_span = end_span;
            self.current_line = self.line_index.line_of(end_span.start);
        }
        self.pop_and_run_scope(hir_fn);
        if is_make_mut {
            self.dirty_structs.retain(|(r, _), _| *r != mir_id);
        }
    }

    fn bind_with_mut_loan(
        &mut self,
        mir_id: MirLocalId,
        mir_ty: MirType,
        value: &HirExpr,
        end_span: Span,
        hir_fn: &HirFn,
    ) {
        let elem_lent_rule = self.lent_elem_hir_rule(value, hir_fn);
        let target_place = self.lower_place(value, hir_fn);
        let loan_id = self.fresh_loan_id();
        self.emit(MirStmt::LoanStart {
            loan_id,
            holder: mir_id,
            target: target_place.clone(),
            mutable: true,
            kind: LoanKind::With,
            span: value.span,
            line: self.current_line,
        });
        self.push_loan_end(loan_id);
        if let Some(erule) = elem_lent_rule {
            let elem_ty = target_place.ty.clone();
            self.mut_elem_ptr_rules
                .insert(mir_id, (elem_ty.clone(), erule.clone()));
            if let Some(scope) = self.defer_scopes.last_mut() {
                scope.cleanups.push(super::ScopeCleanup::ElemRulePtrCheck {
                    ptr_local: mir_id,
                    elem_ty,
                    rule: erule,
                    span: end_span,
                });
            }
        }
        self.with_mut_targets.insert(mir_id, target_place.clone());
        self.emit_assign(
            Place::local(mir_id, mir_ty),
            Rvalue::Use(Operand::AddrOf(target_place)),
        );
    }

    fn start_make_mut_loan(
        &mut self,
        mir_id: MirLocalId,
        ref_place: Place,
        span: Span,
        end_span: Span,
    ) {
        let loan_id = self.fresh_loan_id();
        self.emit(MirStmt::LoanStart {
            loan_id,
            holder: mir_id,
            target: ref_place,
            mutable: true,
            kind: LoanKind::With,
            span,
            line: self.current_line,
        });
        self.push_loan_end(loan_id);
        if let Some(scope) = self.defer_scopes.last_mut() {
            scope.cleanups.push(ScopeCleanup::WithMakeMutExit {
                local: mir_id,
                end_span,
            });
        }
    }

    fn bind_with_make_mut_loan(
        &mut self,
        mir_id: MirLocalId,
        mir_ty: MirType,
        base_ty: MirType,
        value: &HirExpr,
        end_span: Span,
        hir_fn: &HirFn,
    ) {
        let saved_line = self.current_line;
        self.current_line = self.line_index.line_of(value.span.start);
        match &value.kind {
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::RefMakeMut,
                ..
            } => {
                let ref_place = self.lower_place(receiver, hir_fn);
                if self.terminated {
                    self.current_line = saved_line;
                    return;
                }
                self.start_make_mut_loan(mir_id, ref_place.clone(), value.span, end_span);
                self.emit_assign(
                    Place::local(mir_id, mir_ty),
                    Rvalue::RefMakeMut {
                        place: ref_place,
                        inner_ty: base_ty,
                    },
                );
            }
            HirExprKind::Try { expr: inner, kind } => {
                let HirExprKind::MethodCall {
                    receiver,
                    method: HirMethod::RefTryMakeMut,
                    ..
                } = &inner.kind
                else {
                    unreachable!("is_make_mut_value only matches RefTryMakeMut");
                };
                let ref_place = self.lower_place(receiver, hir_fn);
                if self.terminated {
                    self.current_line = saved_line;
                    return;
                }
                let err_enum = match inner.ty.peel_alias() {
                    Type::Result { err, .. } => match err.peel_alias() {
                        Type::Enum(eid) => *eid,
                        other => unreachable!("try_make_mut error must be enum, got {other:?}"),
                    },
                    other => unreachable!("try_make_mut must return Result, got {other:?}"),
                };
                let res_ty = MirType::Result {
                    ok: Box::new(mir_ty.clone()),
                    err: Box::new(MirType::Enum(err_enum)),
                };
                let res_tmp = self.alloc_temp_no_drop(res_ty.clone());
                let res_place = Place::local(res_tmp, res_ty);
                self.emit_assign(
                    res_place.clone(),
                    Rvalue::RefTryMakeMut {
                        place: ref_place.clone(),
                        inner_ty: base_ty,
                        err_enum,
                    },
                );
                let (ok_bb, fail_bb) = self.emit_ok_tag_branch(&res_place, 0);

                self.switch_to(fail_bb);
                self.current_span = inner.span;
                self.current_line = self.line_index.line_of(inner.span.start);
                self.lower_try_fail_path(&res_place, kind, hir_fn);

                self.switch_to(ok_bb);
                self.current_line = self.line_index.line_of(value.span.start);
                self.start_make_mut_loan(mir_id, ref_place, value.span, end_span);
                self.emit_assign(
                    Place::local(mir_id, mir_ty),
                    Rvalue::ReadPayload {
                        place: res_place,
                        kind: PayloadKind::ResultOk,
                        field_idx: 0,
                        move_out: false,
                    },
                );
            }
            _ => unreachable!("is_make_mut_value checked"),
        }
        self.current_line = saved_line;
    }

    fn bind_with_struct_lit(
        &mut self,
        mir_id: MirLocalId,
        mir_ty: MirType,
        base_ty: &MirType,
        value: &HirExpr,
        hir_fn: &HirFn,
    ) {
        // View struct literal inside `with`: lower the literal FIRST, then register
        // loans for any place borrowed into its view fields.
        let dest = Place::local(mir_id, mir_ty);
        self.lower_expr_into(value, dest, hir_fn);
        if let HirExprKind::StructLit { fields, .. } = &value.kind {
            for (_, fexpr) in fields {
                for borrowed_place in self.extract_view_borrow_places(fexpr, hir_fn) {
                    let loan_id = self.fresh_loan_id();
                    self.emit(MirStmt::LoanStart {
                        loan_id,
                        holder: mir_id,
                        target: borrowed_place,
                        mutable: false,
                        kind: LoanKind::With,
                        span: fexpr.span,
                        line: self.current_line,
                    });
                    self.push_loan_end(loan_id);
                }
            }
        }
        if base_ty.needs_drop(self.structs, self.enums) {
            self.push_live_end(mir_id);
        }
    }

    fn bind_with_read_loan(
        &mut self,
        mir_id: MirLocalId,
        mir_ty: MirType,
        value: &HirExpr,
        hir_fn: &HirFn,
    ) {
        // Read-only place loan: `with s := place { ... }`
        self.locals[mir_id.0].is_borrowed = true;
        let target_place = self.lower_as_addressable_place(value, hir_fn);
        self.emit_dirty_struct_checks_for_place(&target_place, value.span, hir_fn);
        let loan_id = self.fresh_loan_id();
        self.emit(MirStmt::LoanStart {
            loan_id,
            holder: mir_id,
            target: target_place.clone(),
            mutable: false,
            kind: LoanKind::With,
            span: value.span,
            line: self.current_line,
        });
        self.push_loan_end(loan_id);
        // Borrow without moving ownership (no LiveEnd for `mir_id`).
        self.emit_assign(
            Place::local(mir_id, mir_ty),
            Rvalue::Use(Operand::Copy(target_place)),
        );
    }

    fn emit_with_context_loans(&mut self, target_place: &Place, value: &HirExpr) {
        // A temporary is lent too: whatever its value borrows stays lent for the block.
        if matches!(
            target_place.base,
            crate::ir::PlaceBase::Local(_) | crate::ir::PlaceBase::Deref(_)
        ) {
            let loan_id = self.fresh_loan_id();
            let holder = self.alloc_temp_no_drop(MirType::Void);
            self.emit(MirStmt::LoanStart {
                loan_id,
                holder,
                target: target_place.clone(),
                mutable: false,
                kind: LoanKind::With,
                span: value.span,
                line: self.current_line,
            });
            self.push_loan_end(loan_id);
        }
    }

    fn lower_with_context_stmt(
        &mut self,
        kind: denim_sema::CapKind,
        value: &HirExpr,
        body: &denim_sema::hir::HirBlock,
        hir_fn: &HirFn,
    ) {
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
            depth: self.current_scope_depth().saturating_add(1),
        });
        let target_place = self.lower_as_addressable_place(value, hir_fn);
        if !self.terminated {
            let slot_id = self.fresh_loan_id();
            self.emit_with_context_loans(&target_place, value);
            let prev_holder = self.alloc_holders.last().copied().flatten();
            let prev_alloc_none = self.in_alloc_none_stack.last().copied().unwrap_or(false);
            let is_alloc_none = kind == denim_sema::CapKind::Alloc
                && matches!(
                    value.kind,
                    HirExprKind::StdIntrinsic {
                        kind: denim_sema::StdIntrinsic::AllocNone,
                        ..
                    }
                );
            let next_alloc_none = if kind == denim_sema::CapKind::Alloc {
                prev_alloc_none || is_alloc_none
            } else {
                prev_alloc_none
            };
            let next_holder = if kind == denim_sema::CapKind::Alloc {
                let is_global = matches!(
                    value.kind,
                    HirExprKind::StdIntrinsic {
                        kind: denim_sema::StdIntrinsic::MemHeap
                            | denim_sema::StdIntrinsic::AllocNone,
                        ..
                    }
                );
                if is_global {
                    None
                } else {
                    Some(self.alloc_local_full(
                        "the arena".to_string(),
                        MirType::Void,
                        false,
                        true,
                        false,
                        denim_sema::ParamMode::Read,
                        true,
                        None,
                        value.span,
                    ))
                }
            } else {
                prev_holder
            };
            self.emit(MirStmt::ContextPush {
                kind,
                value: Operand::Copy(target_place),
                slot_id,
                holder: next_holder,
                is_alloc_none: next_alloc_none,
            });
            if kind == denim_sema::CapKind::Alloc {
                self.alloc_holders.push(next_holder);
                self.in_alloc_none_stack.push(next_alloc_none);
            }
            if let Some(scope) = self.defer_scopes.last_mut() {
                scope.cleanups.push(ScopeCleanup::ContextPop(
                    kind,
                    slot_id,
                    prev_holder,
                    prev_alloc_none,
                ));
            }
            for stmt in &body.stmts {
                if self.terminated {
                    break;
                }
                self.lower_stmt(stmt, hir_fn);
            }
            if kind == denim_sema::CapKind::Alloc {
                self.alloc_holders.pop();
                self.in_alloc_none_stack.pop();
            }
        }
        self.pop_and_run_scope(hir_fn);
    }

    pub(super) fn lower_promise_defer_block(&mut self, block: &HirBlock, hir_fn: &HirFn) {
        for stmt in &block.stmts {
            if self.terminated {
                break;
            }
            if let HirStmtKind::Assert {
                is_test: false,
                cond,
            } = &stmt.kind
            {
                let spec = super::conds::AssertSpec {
                    prefix: "promise failed",
                    kind: CheckKind::Assert,
                    is_test: false,
                    walks_list: self.expr_walks_list(cond),
                    origin: AssertOrigin::CalleePromise {
                        promise_span: stmt.span,
                    },
                    check_span: stmt.span,
                    use_part_span: true,
                    emit_message: true,
                    strip_self: false,
                    fallback_text: "promise",
                };
                self.lower_assert_cond(cond, &spec, hir_fn);
            } else {
                self.lower_stmt(stmt, hir_fn);
            }
        }
    }

    /// Lowers a loop body, tagging leading non-test `assert(...)` statements as `LoopInvariant`.
    pub(super) fn lower_loop_body_with_invariants(
        &mut self,
        body: &HirBlock,
        header_bb: BlockId,
        hir_fn: &HirFn,
    ) {
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
            depth: self.current_scope_depth().saturating_add(1),
        });
        self.premark_loop_struct_writes(None, body);
        let pre_loop_dirty = self.dirty_structs.clone();
        let saved_reads = self.imm_index_reads.len();
        let has_term_plan = self
            .loop_stack
            .last()
            .is_some_and(|t| t.term_plan.is_some());
        let last_idx = body.stmts.len().saturating_sub(1);
        let mut in_leading_asserts = true;
        for (idx, stmt) in body.stmts.iter().enumerate() {
            if self.terminated {
                break;
            }
            if in_leading_asserts
                && let HirStmtKind::Assert {
                    is_test: false,
                    cond,
                } = &stmt.kind
            {
                let spec = super::conds::AssertSpec {
                    prefix: "assertion failed",
                    kind: CheckKind::Assert,
                    is_test: false,
                    walks_list: false,
                    origin: AssertOrigin::LoopInvariant { header_bb },
                    check_span: stmt.span,
                    use_part_span: true,
                    emit_message: true,
                    strip_self: false,
                    fallback_text: "assertion",
                };
                self.lower_assert_cond(cond, &spec, hir_fn);
                continue;
            }
            in_leading_asserts = false;
            if has_term_plan && idx == last_idx && super::loops_term::is_tail_branch_stmt(stmt) {
                self.lower_loop_tail_stmt(stmt, hir_fn);
            } else {
                self.lower_stmt(stmt, hir_fn);
            }
        }
        self.imm_index_reads.truncate(saved_reads);
        self.pop_and_run_scope(hir_fn);
        // Preserve any dirtiness established before/across loop iterations (a loop may run 0 or N times).
        Self::merge_dirty_structs(&mut self.dirty_structs, &pre_loop_dirty);
    }

    fn lower_assert_stmt(&mut self, is_test: bool, cond: &HirExpr, span: Span, hir_fn: &HirFn) {
        let spec = super::conds::AssertSpec {
            prefix: "assertion failed",
            kind: if is_test {
                CheckKind::TestAssert
            } else {
                CheckKind::Assert
            },
            is_test,
            walks_list: !is_test && self.expr_walks_list(cond),
            origin: AssertOrigin::Body,
            check_span: span,
            use_part_span: true,
            emit_message: true,
            strip_self: false,
            fallback_text: "assertion",
        };
        if is_test {
            let test_entry_bb = self.new_block();
            let after_bb = self.new_block();
            self.terminate(Terminator::Goto(test_entry_bb));
            self.switch_to(test_entry_bb);
            self.lower_assert_cond(cond, &spec, hir_fn);
            if !self.terminated {
                self.terminate(Terminator::Goto(after_bb));
            }
            self.test_assert_regions.push((test_entry_bb, after_bb));
            self.switch_to(after_bb);
        } else {
            self.lower_assert_cond(cond, &spec, hir_fn);
        }
    }

    fn lower_return_stmt(&mut self, opt_expr: Option<&HirExpr>, hir_fn: &HirFn) {
        let ret_span = self.current_span;
        let mut op = self.lower_return_value_with_checks(opt_expr, ret_span, hir_fn);
        if !self.terminated && self.has_any_cleanups() {
            // Evaluate and move return value BEFORE running defers/drops so defer
            // mutations or destructors cannot overwrite or free the returned value.
            if let Some(val) = op.take() {
                let ret_ty = self.return_type.clone();
                let ret_tmp = self.alloc_temp_no_drop(ret_ty.clone());
                let place = Place::local(ret_tmp, ret_ty);
                self.emit_assign(place.clone(), Rvalue::Use(val));
                op = Some(self.operand_for_move(place));
            }
            let cleanups = self.collect_cleanups_from(0);
            self.run_scope_cleanups(&cleanups, hir_fn);
        }
        if !self.terminated {
            self.terminate(Terminator::Return(op));
        }
    }

    fn lower_loop_jump(&mut self, is_break: bool, hir_fn: &HirFn) {
        if let Some(targets) = self.loop_stack.last().cloned() {
            let cleanups = self.collect_cleanups_from(targets.defer_scope_depth);
            self.run_scope_cleanups(&cleanups, hir_fn);
            if !self.terminated {
                if !is_break && let Some(ref plan) = targets.term_plan {
                    self.emit_loop_term_check(plan);
                }
                if !self.terminated {
                    let bb = if is_break {
                        targets.break_bb
                    } else {
                        targets.continue_bb
                    };
                    self.terminate(Terminator::Goto(bb));
                }
            }
        }
    }

    pub(super) fn lower_expr_stmt(&mut self, expr: &HirExpr, hir_fn: &HirFn) {
        let prev_span = self.current_span;
        self.current_span = expr.span;
        self.current_line = self.line_index.line_of(expr.span.start);
        match &expr.kind {
            HirExprKind::Print { parts, to_stderr } => {
                self.lower_print_parts(parts, *to_stderr, hir_fn);
            }
            HirExprKind::Call { callee, args } | HirExprKind::GenericCall { callee, args, .. } => {
                self.lower_direct_call(None, *callee, args, expr.span, hir_fn);
            }
            HirExprKind::CallIndirect { callee, args } => {
                self.lower_indirect_call(None, callee, args, expr.span, hir_fn);
            }
            HirExprKind::ConceptMethodCall {
                receiver,
                concept,
                method_idx,
                args,
            } => {
                self.lower_concept_method_call(
                    None,
                    receiver,
                    *concept,
                    *method_idx,
                    args,
                    expr.span,
                    hir_fn,
                );
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::User(fid) | HirMethod::UserGeneric { fn_id: fid, .. },
                args,
            } => {
                self.lower_user_method_stmt(receiver, *fid, args, expr.span, hir_fn, false);
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ConceptDispatched(fid),
                args,
            } => {
                self.lower_user_method_stmt(receiver, *fid, args, expr.span, hir_fn, true);
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } if self.lower_builtin_void_method(
                receiver,
                method.clone(),
                args,
                expr.span,
                hir_fn,
            ) => {}
            _ => {
                let _ = self.lower_expr_operand(expr, hir_fn);
            }
        }
        if expr.ty.is_never() && !self.terminated {
            self.terminate(Terminator::Unreachable);
        }
        self.current_span = prev_span;
    }
}

fn is_make_mut_value(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::MethodCall {
            method: HirMethod::RefMakeMut,
            ..
        } => true,
        HirExprKind::Try { expr: inner, .. } => matches!(
            &inner.kind,
            HirExprKind::MethodCall {
                method: HirMethod::RefTryMakeMut,
                ..
            }
        ),
        _ => false,
    }
}
