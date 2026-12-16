//! Loop lowering (`for`, `for cond`, `for i in a..b`, `for [mut] x in xs`).

use denim_sema::hir::{HirBlock, HirExpr, HirFn, HirForKind};
use denim_sema::{BinaryOp, IntKind, LocalId, ParamMode, Span};

use crate::ir::{
    BlockId, CheckFact, CheckKind, IndexContainer, LenContainer, LoanKind, MirLocalId, MirStmt,
    MirType, Operand, Place, PlaceBase, Projection, Rvalue, Terminator,
};

use super::{FnBuilder, LoopTargets};

impl FnBuilder<'_, '_> {
    pub(super) fn lower_for_stmt(
        &mut self,
        kind: &HirForKind,
        body: &HirBlock,
        span: Span,
        hir_fn: &HirFn,
    ) {
        match kind {
            HirForKind::Infinite => self.lower_infinite_loop(body, span, hir_fn),
            HirForKind::While(cond_expr) => self.lower_while_loop(cond_expr, body, span, hir_fn),
            HirForKind::ForRange {
                binding,
                start,
                end,
                inclusive,
            } => self.lower_for_range(*binding, start, end, *inclusive, body, span, hir_fn),
            HirForKind::ForEach {
                binding,
                mutable,
                iter,
            } => self.lower_for_each(*binding, *mutable, iter, body, span, hir_fn),
            HirForKind::ForCursor {
                binding,
                iter,
                start_fn,
                next_fn,
                cursor_ty,
                elem_ty,
                ..
            } => self.lower_for_cursor(
                *binding, iter, *start_fn, *next_fn, cursor_ty, elem_ty, body, span, hir_fn,
            ),
            HirForKind::ForOpt { binding, expr } => {
                self.lower_for_opt(*binding, expr, body, span, hir_fn);
            }
        }
    }

    fn lower_for_opt(
        &mut self,
        binding: LocalId,
        expr: &HirExpr,
        body: &HirBlock,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let outer_depth = self.defer_scopes.len();
        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let exit_bb = self.new_block();
        self.terminate(Terminator::Goto(header_bb));

        self.switch_to(header_bb);
        self.current_line = self.line_index.line_of(span.start);
        let Some((src_place, src_temp)) =
            self.lower_opt_bind_branch(expr, body_bb, exit_bb, hir_fn)
        else {
            self.switch_to(exit_bb);
            return;
        };

        self.switch_to(body_bb);
        self.defer_scopes.push(super::DeferScope {
            cleanups: Vec::new(),
            depth: self.current_scope_depth() + 1,
        });
        self.bind_opt_payload_in_scope(binding, &src_place, src_temp, expr, hir_fn);

        self.loop_stack.push(LoopTargets {
            break_bb: exit_bb,
            continue_bb: header_bb,
            defer_scope_depth: outer_depth,
            term_plan: None,
        });
        self.lower_loop_body_with_invariants(body, header_bb, hir_fn);
        self.loop_stack.pop();
        self.pop_and_run_scope(hir_fn);
        if !self.terminated {
            self.terminate(Terminator::Goto(header_bb));
        }

        self.switch_to(exit_bb);
        if let Some(tid) = src_temp
            && !self.locals[tid.0].is_borrowed
        {
            self.emit(MirStmt::LiveEnd { local: tid });
        }
    }

    fn lower_infinite_loop(&mut self, body: &HirBlock, span: Span, hir_fn: &HirFn) {
        let term_plan = self
            .should_check_termination()
            .then(|| self.plan_loop_termination(None, body, span, hir_fn));
        let header_bb = self.new_block();
        let exit_bb = self.new_block();
        self.terminate(Terminator::Goto(header_bb));

        self.switch_to(header_bb);
        if let Some(ref plan) = term_plan {
            self.capture_loop_term_saved(plan);
        }
        self.loop_stack.push(LoopTargets {
            break_bb: exit_bb,
            continue_bb: header_bb,
            defer_scope_depth: self.defer_scopes.len(),
            term_plan: term_plan.clone(),
        });
        self.lower_loop_body_with_invariants(body, header_bb, hir_fn);
        self.loop_stack.pop();
        if !self.terminated {
            if let Some(ref plan) = term_plan {
                self.emit_loop_term_check(plan);
            }
            if !self.terminated {
                self.terminate(Terminator::Goto(header_bb));
            }
        }

        self.switch_to(exit_bb);
    }

    fn lower_while_loop(
        &mut self,
        cond_expr: &HirExpr,
        body: &HirBlock,
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.premark_loop_struct_writes(Some(cond_expr), body);
        let term_plan = self
            .should_check_termination()
            .then(|| self.plan_loop_termination(Some(cond_expr), body, span, hir_fn));
        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let exit_bb = self.new_block();
        self.terminate(Terminator::Goto(header_bb));

        self.switch_to(header_bb);
        if let Some(ref plan) = term_plan
            && plan.capture_before_cond
        {
            self.capture_loop_term_saved(plan);
        }
        self.current_line = self.line_index.line_of(cond_expr.span.start);
        let cond_out = self.lower_cond_branch(cond_expr, body_bb, exit_bb, hir_fn);

        if cond_out.reaches_true {
            self.switch_to(body_bb);
            self.dirty_structs = cond_out.true_dirty;
            if let Some(ref plan) = term_plan
                && !plan.capture_before_cond
            {
                self.capture_loop_term_saved(plan);
            }
            self.loop_stack.push(LoopTargets {
                break_bb: exit_bb,
                continue_bb: header_bb,
                defer_scope_depth: self.defer_scopes.len(),
                term_plan: term_plan.clone(),
            });
            self.lower_loop_body_with_invariants(body, header_bb, hir_fn);
            self.loop_stack.pop();
            if !self.terminated {
                if let Some(ref plan) = term_plan {
                    self.emit_loop_term_check(plan);
                }
                if !self.terminated {
                    self.terminate(Terminator::Goto(header_bb));
                }
            }
        }

        let mut exit_dirty = self.dirty_structs.clone();
        if cond_out.reaches_false {
            Self::merge_dirty_structs(&mut exit_dirty, &cond_out.false_dirty);
        }
        self.switch_to(exit_bb);
        self.dirty_structs = exit_dirty;
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_for_range(
        &mut self,
        binding: LocalId,
        start: &HirExpr,
        end: &HirExpr,
        inclusive: bool,
        body: &HirBlock,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let info = &hir_fn.locals[binding.0];
        let elem_ty = self.lower_ty(&info.ty);
        let elem_k = elem_ty.as_int().unwrap_or(IntKind::Int);
        let bind_id = self.alloc_local(info.name.clone(), elem_ty.clone(), false, false);
        self.hir_local_map.insert(binding, (bind_id, false));
        let end_name = self.source_expr_for_span(end.span);
        let end_id = self.alloc_temp_named(elem_ty.clone(), end_name);

        let start_op = self.lower_expr_operand(start, hir_fn);
        self.emit_assign(
            Place::local(bind_id, elem_ty.clone()),
            Rvalue::Use(start_op),
        );
        let end_op = self.lower_expr_operand(end, hir_fn);
        self.emit_assign(Place::local(end_id, elem_ty.clone()), Rvalue::Use(end_op));

        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let step_bb = self.new_block();
        let exit_bb = self.new_block();
        self.terminate(Terminator::Goto(header_bb));

        self.switch_to(header_bb);
        let cond_id = self.alloc_temp(MirType::Bool);
        let cmp_op = if inclusive {
            BinaryOp::LtEq
        } else {
            BinaryOp::Lt
        };
        self.emit_assign(
            Place::local(cond_id, MirType::Bool),
            Rvalue::Binary {
                op: cmp_op,
                lhs: Operand::Copy(Place::local(bind_id, elem_ty.clone())),
                rhs: Operand::Copy(Place::local(end_id, elem_ty.clone())),
                operand_ty: elem_ty.clone(),
                result_ty: MirType::Bool,
            },
        );
        self.terminate_branch(
            Operand::Copy(Place::local(cond_id, MirType::Bool)),
            body_bb,
            exit_bb,
        );

        self.switch_to(body_bb);
        self.check_hover_probe(info.span);
        self.loop_stack.push(LoopTargets {
            break_bb: exit_bb,
            continue_bb: step_bb,
            defer_scope_depth: self.defer_scopes.len(),
            term_plan: None,
        });
        self.lower_loop_body_with_invariants(body, header_bb, hir_fn);
        self.loop_stack.pop();
        if !self.terminated {
            self.terminate(Terminator::Goto(step_bb));
        }

        self.emit_for_range_step(
            step_bb, header_bb, exit_bb, bind_id, end_id, &elem_ty, elem_k, inclusive, span,
        );
        self.switch_to(exit_bb);
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_for_range_step(
        &mut self,
        step_bb: BlockId,
        header_bb: BlockId,
        exit_bb: BlockId,
        bind_id: MirLocalId,
        end_id: MirLocalId,
        elem_ty: &MirType,
        elem_k: IntKind,
        inclusive: bool,
        span: Span,
    ) {
        self.switch_to(step_bb);
        self.current_line = self.line_index.line_of(span.start);
        if inclusive {
            // Guard against overflowing `MAX` on the final inclusive iteration.
            let done_id = self.alloc_temp(MirType::Bool);
            self.emit_assign(
                Place::local(done_id, MirType::Bool),
                Rvalue::Binary {
                    op: BinaryOp::Eq,
                    lhs: Operand::Copy(Place::local(bind_id, elem_ty.clone())),
                    rhs: Operand::Copy(Place::local(end_id, elem_ty.clone())),
                    operand_ty: elem_ty.clone(),
                    result_ty: MirType::Bool,
                },
            );
            let inc_bb = self.new_block();
            self.terminate_branch(
                Operand::Copy(Place::local(done_id, MirType::Bool)),
                exit_bb,
                inc_bb,
            );
            self.switch_to(inc_bb);
        }
        self.emit_checked_binary(
            Place::local(bind_id, elem_ty.clone()),
            BinaryOp::Add,
            Operand::Copy(Place::local(bind_id, elem_ty.clone())),
            Operand::ConstInt(1, elem_k),
            elem_ty.clone(),
            span,
        );
        self.terminate(Terminator::Goto(header_bb));
    }

    fn lower_cursor_start_arg(
        &mut self,
        iter: &HirExpr,
        start_fn: denim_sema::FnId,
        hir_fn: &HirFn,
    ) -> (Operand, Option<Place>) {
        let start_takes_own =
            self.fn_sigs.receiver_mode.get(&start_fn).copied() == Some(ParamMode::Own);
        if start_takes_own {
            (self.lower_expr_move(iter, hir_fn), None)
        } else {
            let iter_place = self.lower_as_addressable_place(iter, hir_fn);
            (Operand::Copy(iter_place.clone()), Some(iter_place))
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_for_cursor(
        &mut self,
        binding: LocalId,
        iter: &HirExpr,
        start_fn: denim_sema::FnId,
        next_fn: denim_sema::FnId,
        cursor_ty: &denim_sema::Type,
        elem_ty: &denim_sema::Type,
        body: &HirBlock,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let (iter_arg, borrowed_iter_place) = self.lower_cursor_start_arg(iter, start_fn, hir_fn);
        if self.terminated {
            return;
        }
        let mir_cursor_ty = self.lower_ty(cursor_ty);
        let mir_elem_ty = self.lower_ty(elem_ty);
        let opt_ty = MirType::Option(Box::new(mir_elem_ty.clone()));
        let int_ty = MirType::Int(IntKind::Int);
        let line = self.line_index.line_of(span.start);
        self.current_line = line;

        let cur_id = self.alloc_temp(mir_cursor_ty.clone());
        let mut cursor_cleanups = Vec::new();
        let cursor_borrows = self.is_view_or_opt_view(&mir_cursor_ty)
            || !mir_cursor_ty.is_copy(self.structs, self.enums);
        if let Some(ref iter_place) = borrowed_iter_place
            && cursor_borrows
            && !matches!(iter.kind, denim_sema::hir::HirExprKind::Const(_))
        {
            let extra_view_targets = if matches!(iter_place.base, PlaceBase::Local(id) if self.locals[id.0].is_temp)
                || self.is_view_or_opt_view(&iter_place.ty)
            {
                self.extract_view_borrow_places(iter, hir_fn)
            } else {
                Vec::new()
            };
            let (for_loan_id, extra_for_loans) =
                self.start_for_each_loans(cur_id, iter_place, extra_view_targets, false, span);
            cursor_cleanups.push(super::ScopeCleanup::LoanEnd(for_loan_id));
            for lid in extra_for_loans {
                cursor_cleanups.push(super::ScopeCleanup::LoanEnd(lid));
            }
        }
        cursor_cleanups.push(super::ScopeCleanup::LiveEnd(cur_id));
        self.defer_scopes.push(super::DeferScope {
            cleanups: cursor_cleanups,
            depth: self.current_scope_depth().saturating_add(1),
        });
        let cursor_scope_depth = self.defer_scopes.len();
        self.emit(MirStmt::Call {
            dest: Some(Place::local(cur_id, mir_cursor_ty.clone())),
            callee: start_fn,
            args: vec![iter_arg],
            arg_spans: vec![iter.span],
            span,
            line,
        });

        let opt_id = self.alloc_temp(opt_ty.clone());
        let bind_id = self.alloc_for_each_binding(binding, false, &mir_elem_ty, hir_fn);

        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let exit_bb = self.new_block();
        self.terminate(Terminator::Goto(header_bb));

        self.switch_to(header_bb);
        self.emit(MirStmt::Call {
            dest: Some(Place::local(opt_id, opt_ty.clone())),
            callee: next_fn,
            args: vec![Operand::AddrOf(Place::local(cur_id, mir_cursor_ty))],
            arg_spans: vec![span],
            span,
            line,
        });
        let tag_id = self.alloc_temp(int_ty.clone());
        self.emit_assign(
            Place::local(tag_id, int_ty.clone()),
            Rvalue::ReadTag(Place::local(opt_id, opt_ty.clone())),
        );
        let is_some_id = self.alloc_temp(MirType::Bool);
        self.emit_assign(
            Place::local(is_some_id, MirType::Bool),
            Rvalue::Binary {
                op: BinaryOp::NotEq,
                lhs: Operand::Copy(Place::local(tag_id, int_ty.clone())),
                rhs: Operand::ConstInt(0, IntKind::Int),
                operand_ty: int_ty,
                result_ty: MirType::Bool,
            },
        );
        self.terminate(Terminator::Branch {
            cond: Operand::Copy(Place::local(is_some_id, MirType::Bool)),
            then_bb: body_bb,
            else_bb: exit_bb,
            line,
        });

        self.switch_to(body_bb);
        self.defer_scopes.push(super::DeferScope {
            cleanups: vec![super::ScopeCleanup::LiveEnd(opt_id)],
            depth: self.current_scope_depth().saturating_add(1),
        });
        if let Some(bid) = bind_id {
            self.emit_assign(
                Place::local(bid, mir_elem_ty),
                Rvalue::ReadPayload {
                    place: Place::local(opt_id, opt_ty),
                    kind: crate::ir::PayloadKind::OptionSome,
                    field_idx: 0,
                    move_out: false,
                },
            );
        }

        self.loop_stack.push(LoopTargets {
            break_bb: exit_bb,
            continue_bb: header_bb,
            defer_scope_depth: cursor_scope_depth,
            term_plan: None,
        });
        self.lower_loop_body_with_invariants(body, header_bb, hir_fn);
        self.loop_stack.pop();
        self.pop_and_run_scope(hir_fn);
        if !self.terminated {
            self.terminate(Terminator::Goto(header_bb));
        }

        self.switch_to(exit_bb);
        self.emit(MirStmt::LiveEnd { local: opt_id });
        self.pop_and_run_scope(hir_fn);
    }

    fn lower_for_each(
        &mut self,
        binding: LocalId,
        mutable: bool,
        iter: &HirExpr,
        body: &HirBlock,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let iter_place = self.lower_as_addressable_place(iter, hir_fn);
        let extra_view_targets = if matches!(iter_place.base, PlaceBase::Local(id) if self.locals[id.0].is_temp)
            || matches!(iter_place.ty, MirType::View { .. })
        {
            self.extract_view_borrow_places(iter, hir_fn)
        } else {
            Vec::new()
        };
        let iter_is_dirty = self.place_touches_dirty(&iter_place);
        let (container, len_container, elem_ty) = for_each_container_info(&iter_place.ty);

        let int_ty = MirType::Int(IntKind::Int);
        let len_name = self
            .place_source_name(&iter_place)
            .map(|p| format!("{p}.len"));
        let len_id = self.alloc_temp_named(int_ty.clone(), len_name);
        self.emit_assign(
            Place::local(len_id, int_ty.clone()),
            Rvalue::Len {
                place: iter_place.clone(),
                container: len_container,
            },
        );
        let idx_id = self.alloc_temp(int_ty.clone());
        self.emit_assign(
            Place::local(idx_id, int_ty.clone()),
            Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
        );

        let bind_ty = if mutable {
            MirType::Ptr(Box::new(elem_ty.clone()))
        } else {
            elem_ty.clone()
        };
        let bind_id = self.alloc_for_each_binding(binding, mutable, &bind_ty, hir_fn);
        let has_for_loan_scope = if matches!(iter.kind, denim_sema::hir::HirExprKind::Const(_)) {
            false
        } else {
            let (for_loan_id, extra_for_loans) = self.start_for_each_loans(
                bind_id.unwrap_or(len_id),
                &iter_place,
                extra_view_targets,
                mutable,
                span,
            );
            let mut cleanups = Vec::with_capacity(1 + extra_for_loans.len());
            cleanups.push(super::ScopeCleanup::LoanEnd(for_loan_id));
            for lid in extra_for_loans {
                cleanups.push(super::ScopeCleanup::LoanEnd(lid));
            }
            self.defer_scopes.push(super::DeferScope {
                cleanups,
                depth: self.current_scope_depth(),
            });
            true
        };

        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let step_bb = self.new_block();
        let exit_bb = self.new_block();
        self.terminate(Terminator::Goto(header_bb));

        self.switch_to(header_bb);
        self.emit_idx_lt_branch(idx_id, len_id, body_bb, exit_bb);

        self.switch_to(body_bb);
        let iter_erule = self.expr_elem_rule(iter, hir_fn);
        let elem_lend_scope = self.setup_for_each_body_binding(
            bind_id,
            bind_ty,
            iter_place,
            idx_id,
            len_id,
            elem_ty,
            container,
            mutable,
            iter_is_dirty,
            iter_erule,
            exit_bb,
            step_bb,
            span,
            hir_fn,
        );
        self.lower_loop_body_with_invariants(body, header_bb, hir_fn);
        if elem_lend_scope {
            self.pop_and_run_scope(hir_fn);
        }
        self.loop_stack.pop();
        if !self.terminated {
            self.terminate(Terminator::Goto(step_bb));
        }

        self.emit_for_each_step_and_exit(
            step_bb,
            header_bb,
            exit_bb,
            idx_id,
            has_for_loan_scope,
            span,
            hir_fn,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn setup_for_each_body_binding(
        &mut self,
        bind_id: Option<MirLocalId>,
        bind_ty: MirType,
        iter_place: Place,
        idx_id: MirLocalId,
        len_id: MirLocalId,
        elem_ty: MirType,
        container: IndexContainer,
        mutable: bool,
        iter_is_dirty: bool,
        iter_erule: Option<denim_sema::hir::HirRule>,
        exit_bb: BlockId,
        step_bb: BlockId,
        span: Span,
        hir_fn: &HirFn,
    ) -> bool {
        let Some(bid) = bind_id else {
            self.loop_stack.push(LoopTargets {
                break_bb: exit_bb,
                continue_bb: step_bb,
                defer_scope_depth: self.defer_scopes.len(),
                term_plan: None,
            });
            return false;
        };
        let elem_loan_id = self.emit_for_each_elem_bind(
            bid,
            bind_ty,
            iter_place,
            idx_id,
            len_id,
            elem_ty.clone(),
            container,
            mutable,
            iter_erule.is_some(),
            span,
        );
        if !iter_is_dirty && let Some(ref erule) = iter_erule {
            let ep = if mutable {
                Place::deref(bid, elem_ty.clone())
            } else {
                Place::local(bid, elem_ty.clone())
            };
            self.emit_elem_rule_assume(Operand::Copy(ep), &elem_ty, erule, hir_fn);
        }
        self.loop_stack.push(LoopTargets {
            break_bb: exit_bb,
            continue_bb: step_bb,
            defer_scope_depth: self.defer_scopes.len(),
            term_plan: None,
        });
        if let (Some(elid), Some(erule)) = (elem_loan_id, iter_erule) {
            self.mut_elem_ptr_rules
                .insert(bid, (elem_ty.clone(), erule.clone()));
            self.defer_scopes.push(super::DeferScope {
                cleanups: vec![
                    super::ScopeCleanup::LoanEnd(elid),
                    super::ScopeCleanup::ElemRulePtrCheck {
                        ptr_local: bid,
                        elem_ty,
                        rule: erule,
                        span,
                    },
                ],
                depth: self.current_scope_depth().saturating_add(1),
            });
            return true;
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_for_each_step_and_exit(
        &mut self,
        step_bb: BlockId,
        header_bb: BlockId,
        exit_bb: BlockId,
        idx_id: MirLocalId,
        has_for_loan_scope: bool,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let int_ty = MirType::Int(IntKind::Int);
        self.switch_to(step_bb);
        self.emit_checked_binary(
            Place::local(idx_id, int_ty.clone()),
            BinaryOp::Add,
            Operand::Copy(Place::local(idx_id, int_ty.clone())),
            Operand::ConstInt(1, IntKind::Int),
            int_ty,
            span,
        );
        self.terminate(Terminator::Goto(header_bb));

        self.switch_to(exit_bb);
        if has_for_loan_scope {
            self.pop_and_run_scope(hir_fn);
        }
    }

    fn emit_idx_lt_branch(
        &mut self,
        idx_id: MirLocalId,
        len_id: MirLocalId,
        body_bb: BlockId,
        exit_bb: BlockId,
    ) {
        let int_ty = MirType::Int(IntKind::Int);
        let cond_id = self.alloc_temp(MirType::Bool);
        self.emit_assign(
            Place::local(cond_id, MirType::Bool),
            Rvalue::Binary {
                op: BinaryOp::Lt,
                lhs: Operand::Copy(Place::local(idx_id, int_ty.clone())),
                rhs: Operand::Copy(Place::local(len_id, int_ty.clone())),
                operand_ty: int_ty,
                result_ty: MirType::Bool,
            },
        );
        self.terminate_branch(
            Operand::Copy(Place::local(cond_id, MirType::Bool)),
            body_bb,
            exit_bb,
        );
    }

    fn alloc_for_each_binding(
        &mut self,
        binding: LocalId,
        mutable: bool,
        bind_ty: &MirType,
        hir_fn: &HirFn,
    ) -> Option<MirLocalId> {
        let info = &hir_fn.locals[binding.0];
        if info.name == "_" {
            return None;
        }
        let id = self.alloc_local_full(
            info.name.clone(),
            bind_ty.clone(),
            false,
            false,
            mutable,
            if mutable {
                ParamMode::Mut
            } else {
                ParamMode::Read
            },
            false,
            None,
            info.span,
        );
        let nested_erule =
            self.resolve_nested_mir_elem_rule(info.elem_rule.as_ref(), &info.ty, hir_fn);
        self.locals[id.0].elem_rule = nested_erule;
        if mutable {
            self.container_ptr_locals.insert(id);
        } else {
            self.locals[id.0].is_borrowed = true;
        }
        self.locals[id.0].decl_depth = self.current_scope_depth().saturating_add(1);
        self.hir_local_map.insert(binding, (id, mutable));
        Some(id)
    }

    fn start_for_each_loans(
        &mut self,
        holder_id: MirLocalId,
        iter_place: &Place,
        extra_view_targets: Vec<Place>,
        mutable: bool,
        span: Span,
    ) -> (u32, Vec<u32>) {
        let for_loan_id = self.fresh_loan_id();
        self.emit(MirStmt::LoanStart {
            loan_id: for_loan_id,
            holder: holder_id,
            target: iter_place.clone(),
            mutable,
            kind: LoanKind::For,
            span,
            line: self.current_line,
        });
        let mut extra_for_loans = Vec::new();
        for target in extra_view_targets {
            if target != *iter_place {
                let lid = self.fresh_loan_id();
                self.emit(MirStmt::LoanStart {
                    loan_id: lid,
                    holder: holder_id,
                    target,
                    mutable,
                    kind: LoanKind::For,
                    span,
                    line: self.current_line,
                });
                extra_for_loans.push(lid);
            }
        }
        (for_loan_id, extra_for_loans)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_for_each_elem_bind(
        &mut self,
        bid: MirLocalId,
        bind_ty: MirType,
        mut elem_place: Place,
        idx_id: MirLocalId,
        len_id: MirLocalId,
        elem_ty: MirType,
        container: IndexContainer,
        mutable: bool,
        has_elem_rule: bool,
        span: Span,
    ) -> Option<u32> {
        let int_ty = MirType::Int(IntKind::Int);
        let idx_op = Operand::Copy(Place::local(idx_id, int_ty.clone()));
        let len_op = Operand::Copy(Place::local(len_id, int_ty));
        self.emit_check(
            CheckKind::Bounds,
            span,
            CheckFact::InBounds {
                index: idx_op.clone(),
                len: len_op,
            },
        );
        elem_place.projections.push(Projection::Index {
            index: idx_op,
            elem_ty: elem_ty.clone(),
            container,
        });
        elem_place.ty = elem_ty;
        let elem_loan_id = if mutable && has_elem_rule {
            let lid = self.fresh_loan_id();
            self.emit(MirStmt::LoanStart {
                loan_id: lid,
                holder: bid,
                target: elem_place.clone(),
                mutable: true,
                kind: LoanKind::For,
                span,
                line: self.current_line,
            });
            Some(lid)
        } else {
            None
        };
        let elem_op = if mutable {
            Operand::AddrOf(elem_place)
        } else {
            Operand::Copy(elem_place)
        };
        let saved_span = self.current_span;
        let saved_line = self.current_line;
        self.current_span = span;
        self.current_line = self.line_index.line_of(span.start);
        self.emit_assign(Place::local(bid, bind_ty), Rvalue::Use(elem_op));
        self.current_span = saved_span;
        self.current_line = saved_line;
        elem_loan_id
    }
}

fn for_each_container_info(ty: &MirType) -> (IndexContainer, LenContainer, MirType) {
    match ty {
        MirType::Array { len, elem } => (
            IndexContainer::FixedArray(*len),
            LenContainer::FixedArray(*len),
            (**elem).clone(),
        ),
        MirType::View { elem } => (IndexContainer::View, LenContainer::View, (**elem).clone()),
        MirType::List { elem } => (IndexContainer::List, LenContainer::List, (**elem).clone()),
        _ => (
            IndexContainer::View,
            LenContainer::View,
            MirType::Int(IntKind::Int),
        ),
    }
}
