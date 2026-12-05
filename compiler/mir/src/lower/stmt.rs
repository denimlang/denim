//! Statement lowering (`:=`, assignments, `if`, `with`, `defer`, `assert`, `return`, jumps).

use proto_sema::hir::{
    HirBlock, HirExpr, HirExprKind, HirField, HirFn, HirIfBranch, HirMethod, HirStmt, HirStmtKind,
};
use proto_sema::{AssignOp, LocalId, ParamMode, Span, Type, TypeOwner, Visibility};

use crate::ir::{
    AssertOrigin, BlockId, CheckFact, CheckKind, LoanKind, MirLocalId, MirPrintPart, MirStmt,
    MirType, Operand, Place, Rvalue, Terminator,
};

use super::places::{assign_to_binary, expr_may_mutate};
use super::{DeferScope, FnBuilder, ScopeCleanup, lower_type};

impl FnBuilder<'_, '_> {
    pub(super) fn lower_stmt(&mut self, stmt: &HirStmt, hir_fn: &HirFn) {
        self.current_line = self.line_index.line_of(stmt.span.start);
        self.current_span = stmt.span;
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                self.lower_local_decl(*local, value, hir_fn);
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

    pub(super) fn lower_local_decl(&mut self, local: LocalId, value: &HirExpr, hir_fn: &HirFn) {
        let info = &hir_fn.locals[local.0];
        let ty = lower_type(&info.ty);
        if info.name == "_" {
            self.lower_expr_stmt(value, hir_fn);
            return;
        }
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
        if !info.mutable {
            self.immutable_locals.insert(mir_id);
        }
        self.hir_local_map.insert(local, (mir_id, false));
        let dest = Place::local(mir_id, ty.clone());
        self.lower_expr_into(value, dest, hir_fn);
        if self.is_view_or_opt_view(&ty) {
            let borrowed = self.extract_view_borrow_places(value, hir_fn);
            for bp in borrowed {
                let loan_id = self.fresh_loan_id();
                self.emit(MirStmt::LoanStart {
                    loan_id,
                    holder: mir_id,
                    target: bp,
                    mutable: info.mutable,
                    kind: LoanKind::View,
                    span: value.span,
                    line: self.current_line,
                });
                self.push_loan_end(loan_id);
            }
        }
        if ty.needs_drop(self.structs, self.enums) {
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
        self.emit_ref_cow_if_needed(&place);
        if op == AssignOp::Assign {
            self.lower_expr_into(value, place.clone(), hir_fn);
        } else {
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
            self.emit_checked_binary(place.clone(), bin_op, lhs, rhs, ty, span);
        }
        if !self.terminated {
            self.emit_post_assign_contract_checks(target, &place, span, hir_fn);
        }
    }

    fn emit_post_assign_contract_checks(
        &mut self,
        target: &HirExpr,
        place: &Place,
        span: Span,
        hir_fn: &HirFn,
    ) {
        // Element rule check on indexed write `xs[i] = val` (O(1); `CNT-02`).
        if let HirExprKind::Index { object, .. } = &target.kind
            && let Some(erule) = self.expr_elem_rule(object, hir_fn)
        {
            self.emit_elem_rule_check_single(
                &Operand::Copy(place.clone()),
                &place.ty,
                &erule,
                span,
                hir_fn,
            );
        }
        // Incremental struct invariant re-check on field write `s.f = val` (`CNT-06`).
        // Private `mut self` methods may temporarily break & restore `self`; `pub mut self` checks on exit.
        if let HirExprKind::Field {
            object,
            field: HirField::StructField(f_idx),
        } = &target.kind
            && let Type::Struct(sid) = object.ty
            && self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
        {
            let is_self_in_method = matches!(object.kind, HirExprKind::SelfRef)
                && hir_fn.owner == Some(TypeOwner::Struct(sid))
                && (hir_fn.vis == Visibility::Private || hir_fn.receiver.is_some_and(|r| r.mutable));
            if !is_self_in_method {
                let mut struct_place = place.clone();
                let _ = struct_place.projections.pop();
                struct_place.ty = MirType::Struct(sid);
                self.emit_struct_checks_for_place(
                    sid,
                    &struct_place,
                    Some(&[*f_idx]),
                    None,
                    span,
                    hir_fn,
                );
            }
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

        for (idx, br) in branches.iter().enumerate() {
            self.current_line = self.line_index.line_of(br.cond.span.start);
            let cond = self.lower_expr_operand(&br.cond, hir_fn);
            if self.terminated {
                break;
            }
            let then_bb = self.new_block();
            let is_last = idx + 1 == branches.len();
            let next_bb = if is_last && else_block.is_none() {
                any_reaches_join = true;
                join_bb
            } else {
                self.new_block()
            };

            self.terminate_branch(cond, then_bb, next_bb);

            self.switch_to(then_bb);
            self.lower_block(&br.body, hir_fn);
            if !self.terminated {
                any_reaches_join = true;
                self.terminate(Terminator::Goto(join_bb));
            }

            if !is_last || else_block.is_some() {
                self.switch_to(next_bb);
            }
        }

        if let Some(eb) = else_block
            && !self.terminated
        {
            self.lower_block(eb, hir_fn);
            if !self.terminated {
                any_reaches_join = true;
                self.terminate(Terminator::Goto(join_bb));
            }
        }

        self.switch_to(join_bb);
        if !any_reaches_join {
            self.terminated = true;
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
        let base_ty = lower_type(&info.ty);
        let is_struct_lit = matches!(value.kind, HirExprKind::StructLit { .. });
        let by_ptr = mutable && !is_struct_lit;
        let mir_ty = if by_ptr {
            MirType::Ptr(Box::new(base_ty.clone()))
        } else {
            base_ty.clone()
        };
        let mir_id = self.alloc_local_full(
            info.name.clone(),
            mir_ty.clone(),
            false,
            false,
            mutable,
            if mutable { ParamMode::Mut } else { ParamMode::Read },
            true,
            None,
            info.span,
        );
        if !mutable {
            self.immutable_locals.insert(mir_id);
        }
        self.hir_local_map.insert(local, (mir_id, by_ptr));

        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
        });
        if by_ptr {
            self.bind_with_mut_loan(mir_id, mir_ty, value, hir_fn);
        } else if is_struct_lit {
            self.bind_with_struct_lit(mir_id, mir_ty, &base_ty, value, hir_fn);
        } else {
            self.bind_with_read_loan(mir_id, mir_ty, value, hir_fn);
        }
        self.lower_block(body, hir_fn);
        self.pop_and_run_scope(hir_fn);
    }

    fn bind_with_mut_loan(
        &mut self,
        mir_id: MirLocalId,
        mir_ty: MirType,
        value: &HirExpr,
        hir_fn: &HirFn,
    ) {
        let target_place = self.lower_place(value, hir_fn);
        self.emit_ref_cow_if_needed(&target_place);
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
        self.emit_assign(
            Place::local(mir_id, mir_ty),
            Rvalue::Use(Operand::AddrOf(target_place)),
        );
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

    fn emit_with_context_loans(&mut self, target_place: &Place, value: &HirExpr, hir_fn: &HirFn) {
        let is_named_place = matches!(
            target_place.base,
            crate::ir::PlaceBase::Local(id) | crate::ir::PlaceBase::Deref(id)
                if !self.locals[id.0].is_temp
        );
        if is_named_place {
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
        for bp in self.extract_view_borrow_places(value, hir_fn) {
            if bp == *target_place {
                continue;
            }
            let loan_id = self.fresh_loan_id();
            let holder = self.alloc_temp_no_drop(MirType::Void);
            self.emit(MirStmt::LoanStart {
                loan_id,
                holder,
                target: bp,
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
        kind: proto_sema::CapKind,
        value: &HirExpr,
        body: &proto_sema::hir::HirBlock,
        hir_fn: &HirFn,
    ) {
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
        });
        let target_place = self.lower_as_addressable_place(value, hir_fn);
        if !self.terminated {
            let slot_id = self.fresh_loan_id();
            self.emit_with_context_loans(&target_place, value, hir_fn);
            let prev_holder = self.alloc_holders.last().copied().flatten();
            let prev_alloc_none = self.in_alloc_none_stack.last().copied().unwrap_or(false);
            let is_alloc_none = kind == proto_sema::CapKind::Alloc
                && matches!(
                    value.kind,
                    HirExprKind::StdIntrinsic {
                        kind: proto_sema::StdIntrinsic::AllocNone,
                        ..
                    }
                );
            let next_alloc_none = if kind == proto_sema::CapKind::Alloc {
                prev_alloc_none || is_alloc_none
            } else {
                prev_alloc_none
            };
            let next_holder = if kind == proto_sema::CapKind::Alloc {
                let is_global = matches!(
                    value.kind,
                    HirExprKind::StdIntrinsic {
                        kind: proto_sema::StdIntrinsic::MemHeap
                            | proto_sema::StdIntrinsic::AllocNone,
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
                        proto_sema::ParamMode::Read,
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
            if kind == proto_sema::CapKind::Alloc {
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
            if kind == proto_sema::CapKind::Alloc {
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
                self.current_line = self.line_index.line_of(stmt.span.start);
                self.current_span = stmt.span;
                let cond_op = self.lower_expr_operand(cond, hir_fn);
                if !self.terminated {
                    let cond_text = self
                        .source
                        .get(cond.span.start..cond.span.end)
                        .unwrap_or("promise")
                        .trim();
                    self.emit_check(
                        CheckKind::Assert,
                        stmt.span,
                        CheckFact::Assert {
                            cond: cond_op,
                            is_test: false,
                            message: vec![MirPrintPart::Literal(format!(
                                "promise failed: {cond_text}"
                            ))],
                            walks_list: false,
                            origin: AssertOrigin::CalleePromise {
                                promise_span: stmt.span,
                            },
                        },
                    );
                }
            } else {
                self.lower_stmt(stmt, hir_fn);
            }
        }
    }

    /// Lowers a loop body, tagging leading non-test `assert(...)` statements as `LoopInvariant` (`CNT-09`).
    pub(super) fn lower_loop_body_with_invariants(
        &mut self,
        body: &HirBlock,
        header_bb: BlockId,
        hir_fn: &HirFn,
    ) {
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
        });
        let mut in_leading_asserts = true;
        for stmt in &body.stmts {
            if self.terminated {
                break;
            }
            if in_leading_asserts
                && let HirStmtKind::Assert {
                    is_test: false,
                    cond,
                } = &stmt.kind
            {
                self.current_line = self.line_index.line_of(stmt.span.start);
                self.current_span = stmt.span;
                let cond_op = self.lower_expr_operand(cond, hir_fn);
                if !self.terminated {
                    self.emit_check(
                        CheckKind::Assert,
                        stmt.span,
                        CheckFact::Assert {
                            cond: cond_op,
                            is_test: false,
                            message: Vec::new(),
                            walks_list: false,
                            origin: AssertOrigin::LoopInvariant { header_bb },
                        },
                    );
                }
                continue;
            }
            in_leading_asserts = false;
            self.lower_stmt(stmt, hir_fn);
        }
        self.pop_and_run_scope(hir_fn);
    }

    fn lower_assert_stmt(&mut self, is_test: bool, cond: &HirExpr, span: Span, hir_fn: &HirFn) {
        if is_test {
            let test_entry_bb = self.new_block();
            let after_bb = self.new_block();
            self.terminate(Terminator::Goto(test_entry_bb));
            self.switch_to(test_entry_bb);
            let cond_op = self.lower_expr_operand(cond, hir_fn);
            if !self.terminated {
                self.emit_check(
                    CheckKind::TestAssert,
                    span,
                    CheckFact::Assert {
                        cond: cond_op,
                        is_test: true,
                        message: Vec::new(),
                        walks_list: false,
                        origin: AssertOrigin::Body,
                    },
                );
                self.terminate(Terminator::Goto(after_bb));
            }
            self.test_assert_regions.push((test_entry_bb, after_bb));
            self.switch_to(after_bb);
        } else {
            let cond_op = self.lower_expr_operand(cond, hir_fn);
            if !self.terminated {
                self.emit_check(
                    CheckKind::Assert,
                    span,
                    CheckFact::Assert {
                        cond: cond_op,
                        is_test: false,
                        message: Vec::new(),
                        walks_list: false,
                        origin: AssertOrigin::Body,
                    },
                );
            }
        }
    }

    fn lower_return_stmt(&mut self, opt_expr: Option<&HirExpr>, hir_fn: &HirFn) {
        let ret_span = self.current_span;
        let mut op = opt_expr.map(|e| self.lower_expr_move(e, hir_fn));
        if !self.terminated
            && let Some(ref ret_op) = op
            && hir_fn.return_rule.is_some()
        {
            self.emit_return_rule_check(ret_op, opt_expr, ret_span, hir_fn);
        }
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
        if let Some(targets) = self.loop_stack.last().copied() {
            let cleanups = self.collect_cleanups_from(targets.defer_scope_depth);
            self.run_scope_cleanups(&cleanups, hir_fn);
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

    pub(super) fn lower_expr_stmt(&mut self, expr: &HirExpr, hir_fn: &HirFn) {
        let prev_span = self.current_span;
        self.current_span = expr.span;
        self.current_line = self.line_index.line_of(expr.span.start);
        match &expr.kind {
            HirExprKind::Print { parts } => {
                self.lower_print_parts(parts, hir_fn);
            }
            HirExprKind::Call { callee, args } => {
                self.lower_direct_call(None, *callee, args, expr.span, hir_fn);
            }
            HirExprKind::CallIndirect { callee, args } => {
                self.lower_indirect_call(None, callee, args, expr.span, hir_fn);
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::User(fid),
                args,
            } => {
                self.lower_user_method_stmt(receiver, *fid, args, expr.span, hir_fn);
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } if self.lower_builtin_void_method(receiver, *method, args, expr.span, hir_fn) => {}
            _ => {
                let _ = self.lower_expr_operand(expr, hir_fn);
            }
        }
        self.current_span = prev_span;
    }
}
