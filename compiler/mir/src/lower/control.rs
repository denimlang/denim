//! Control-flow and error-handling expressions (`if`, `?`, `or`, `panic`).

use proto_sema::hir::{
    HirBlock, HirExpr, HirFn, HirIfExpr, HirOrFallback, HirStringPart, HirTryKind,
};
use proto_sema::{BinaryOp, IntKind, LocalId, ParamMode, Span};

use crate::ir::{
    BlockId, CheckFact, CheckKind, MirPrintPart, MirType, Operand, PayloadKind, Place, Rvalue,
    Terminator,
};

use super::{DeferScope, FnBuilder, lower_type};

impl FnBuilder<'_, '_> {
    pub(super) fn lower_if_expr(&mut self, ie: &HirIfExpr, dest: Place, hir_fn: &HirFn) {
        let join_bb = self.new_block();
        let mut any_reaches_join = false;

        for br in &ie.branches {
            self.current_line = self.line_index.line_of(br.cond.span.start);
            let cond = self.lower_expr_operand(&br.cond, hir_fn);
            if self.terminated {
                break;
            }
            let then_bb = self.new_block();
            let next_bb = self.new_block();
            self.terminate_branch(cond, then_bb, next_bb);

            self.switch_to(then_bb);
            self.current_line = self.line_index.line_of(br.value.span.start);
            self.lower_expr_into(&br.value, dest.clone(), hir_fn);
            if !self.terminated {
                any_reaches_join = true;
                self.terminate(Terminator::Goto(join_bb));
            }

            self.switch_to(next_bb);
        }

        if !self.terminated {
            self.current_line = self.line_index.line_of(ie.else_expr.span.start);
            self.lower_expr_into(&ie.else_expr, dest, hir_fn);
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

    pub(super) fn lower_try_expr(
        &mut self,
        inner: &HirExpr,
        kind: &HirTryKind,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let src_place = self.lower_as_addressable_place(inner, hir_fn);
        let ok_tag = match kind {
            HirTryKind::Option => 1,
            HirTryKind::Result { .. } => 0,
        };
        let (ok_bb, fail_bb) = self.emit_ok_tag_branch(&src_place, ok_tag);

        self.switch_to(fail_bb);
        self.lower_try_fail_path(&src_place, kind, hir_fn);

        // Success path: unwrap payload into `dest` (if non-void).
        self.switch_to(ok_bb);
        if dest.ty != MirType::Void {
            let payload_kind = match kind {
                HirTryKind::Option => PayloadKind::OptionSome,
                HirTryKind::Result { .. } => PayloadKind::ResultOk,
            };
            let move_ok = !dest.ty.is_copy(self.structs, self.enums);
            self.emit_assign(
                dest,
                Rvalue::ReadPayload {
                    place: src_place,
                    kind: payload_kind,
                    field_idx: 0,
                    move_out: move_ok,
                },
            );
        }
    }

    fn lower_try_fail_path(&mut self, src_place: &Place, kind: &HirTryKind, hir_fn: &HirFn) {
        // Failure path: propagate None or Err(e) directly out of the enclosing function.
        let ret_ty = self.return_type.clone();
        let ret_tmp = self.alloc_temp_no_drop(ret_ty.clone());
        match kind {
            HirTryKind::Option => {
                self.emit_assign(Place::local(ret_tmp, ret_ty.clone()), Rvalue::OptionNone);
            }
            HirTryKind::Result { err_ty } => {
                let mir_err_ty = lower_type(err_ty);
                let move_err = !mir_err_ty.is_copy(self.structs, self.enums);
                let err_tmp = self.alloc_temp_no_drop(mir_err_ty.clone());
                self.emit_assign(
                    Place::local(err_tmp, mir_err_ty.clone()),
                    Rvalue::ReadPayload {
                        place: src_place.clone(),
                        kind: PayloadKind::ResultErr,
                        field_idx: 0,
                        move_out: move_err,
                    },
                );
                let err_op = self.operand_for_move(Place::local(err_tmp, mir_err_ty));
                self.emit_assign(
                    Place::local(ret_tmp, ret_ty.clone()),
                    Rvalue::ResultErr(err_op),
                );
            }
        }
        if self.has_any_cleanups() {
            let cleanups = self.collect_cleanups_from(0);
            self.run_scope_cleanups(&cleanups, hir_fn);
        }
        if !self.terminated {
            let ret_op = self.operand_for_move(Place::local(ret_tmp, ret_ty));
            self.terminate(Terminator::Return(Some(ret_op)));
        }
    }

    pub(super) fn lower_or_expr(
        &mut self,
        inner: &HirExpr,
        fallback: &HirOrFallback,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let src_place = self.lower_as_addressable_place(inner, hir_fn);
        let is_option = matches!(src_place.ty, MirType::Option(_));
        let ok_tag = if is_option { 1 } else { 0 };
        let (ok_bb, fail_bb) = self.emit_ok_tag_branch(&src_place, ok_tag);
        let join_bb = self.new_block();

        self.switch_to(ok_bb);
        if dest.ty != MirType::Void {
            let payload_kind = if is_option {
                PayloadKind::OptionSome
            } else {
                PayloadKind::ResultOk
            };
            let move_ok = !dest.ty.is_copy(self.structs, self.enums);
            self.emit_assign(
                dest.clone(),
                Rvalue::ReadPayload {
                    place: src_place.clone(),
                    kind: payload_kind,
                    field_idx: 0,
                    move_out: move_ok,
                },
            );
        }
        self.terminate(Terminator::Goto(join_bb));

        self.switch_to(fail_bb);
        match fallback {
            HirOrFallback::Default(def_expr) => {
                self.lower_expr_into(def_expr, dest, hir_fn);
                if !self.terminated {
                    self.terminate(Terminator::Goto(join_bb));
                }
            }
            HirOrFallback::Block { err_local, body } => {
                self.lower_or_fallback_block(src_place, *err_local, body, join_bb, hir_fn);
            }
        }

        self.switch_to(join_bb);
    }

    fn lower_or_fallback_block(
        &mut self,
        src_place: Place,
        err_local: Option<LocalId>,
        body: &HirBlock,
        join_bb: BlockId,
        hir_fn: &HirFn,
    ) {
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
        });
        if let Some(lid) = err_local {
            let info = &hir_fn.locals[lid.0];
            let err_ty = lower_type(&info.ty);
            let mir_id = self.alloc_local_full(
                info.name.clone(),
                err_ty.clone(),
                false,
                false,
                false,
                ParamMode::Read,
                false,
                None,
                info.span,
            );
            self.hir_local_map.insert(lid, (mir_id, false));
            let move_err = !err_ty.is_copy(self.structs, self.enums);
            self.emit_assign(
                Place::local(mir_id, err_ty.clone()),
                Rvalue::ReadPayload {
                    place: src_place,
                    kind: PayloadKind::ResultErr,
                    field_idx: 0,
                    move_out: move_err,
                },
            );
            if err_ty.needs_drop(self.structs, self.enums) {
                self.push_live_end(mir_id);
            }
        }
        self.lower_block(body, hir_fn);
        self.pop_and_run_scope(hir_fn);
        if !self.terminated {
            self.terminate(Terminator::Goto(join_bb));
        }
    }

    fn emit_ok_tag_branch(&mut self, src_place: &Place, ok_tag: i128) -> (BlockId, BlockId) {
        let int_ty = MirType::Int(IntKind::Int);
        let tag_id = self.alloc_temp(int_ty.clone());
        self.emit_assign(
            Place::local(tag_id, int_ty.clone()),
            Rvalue::ReadTag(src_place.clone()),
        );
        let is_ok_id = self.alloc_temp(MirType::Bool);
        self.emit_assign(
            Place::local(is_ok_id, MirType::Bool),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(Place::local(tag_id, int_ty.clone())),
                rhs: Operand::ConstInt(ok_tag, IntKind::Int),
                operand_ty: int_ty,
                result_ty: MirType::Bool,
            },
        );
        let ok_bb = self.new_block();
        let fail_bb = self.new_block();
        self.terminate_branch(
            Operand::Copy(Place::local(is_ok_id, MirType::Bool)),
            ok_bb,
            fail_bb,
        );
        (ok_bb, fail_bb)
    }

    pub(super) fn lower_panic_expr(&mut self, parts: &[HirStringPart], span: Span, hir_fn: &HirFn) {
        let mut mir_parts = Vec::with_capacity(parts.len());
        for part in parts {
            match part {
                HirStringPart::Literal(s) => {
                    mir_parts.push(MirPrintPart::Literal(s.clone()));
                }
                HirStringPart::Expr(e) => {
                    let op = self.lower_expr_operand(e, hir_fn);
                    mir_parts.push(MirPrintPart::Value {
                        operand: op,
                        ty: lower_type(&e.ty),
                    });
                }
            }
        }
        self.emit_check(CheckKind::Panic, span, CheckFact::Panic { parts: mir_parts });
        self.terminate(Terminator::Unreachable);
    }
}
