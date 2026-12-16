//! Control-flow and error-handling expressions (`if`, `?`, `or`, `panic`).

use denim_sema::hir::{
    HirBlock, HirExpr, HirExprKind, HirFn, HirIfExpr, HirOrFallback, HirStringPart, HirTryKind,
};
use denim_sema::{BinaryOp, EnumId, IntKind, LocalId, ParamMode, Span};

use crate::ir::{
    BlockId, CheckFact, CheckKind, MirLocalId, MirStmt, MirType, Operand, PayloadKind, Place,
    Rvalue, Terminator,
};

use super::{DeferScope, FnBuilder};

impl FnBuilder<'_, '_> {
    pub(super) fn lower_if_expr(&mut self, ie: &HirIfExpr, dest: Place, hir_fn: &HirFn) {
        let join_bb = self.new_block();
        let mut any_reaches_join = false;
        let mut joined_dirty = std::collections::HashMap::new();

        for br in &ie.branches {
            self.current_line = self.line_index.line_of(br.cond.span.start);
            let then_bb = self.new_block();
            let next_bb = self.new_block();
            if let Some(bind_lid) = br.binding {
                let Some((src_place, src_temp)) =
                    self.lower_opt_bind_branch(&br.cond, then_bb, next_bb, hir_fn)
                else {
                    break;
                };
                let pre_branch_dirty = self.dirty_structs.clone();
                self.switch_to(then_bb);
                self.dirty_structs = pre_branch_dirty.clone();
                self.defer_scopes.push(DeferScope {
                    cleanups: Vec::new(),
                    depth: self.current_scope_depth() + 1,
                });
                self.bind_opt_payload_in_scope(bind_lid, &src_place, src_temp, &br.cond, hir_fn);
                self.current_line = self.line_index.line_of(br.value.span.start);
                self.lower_expr_into(&br.value, dest.clone(), hir_fn);
                self.pop_and_run_scope(hir_fn);
                if !self.terminated {
                    any_reaches_join = true;
                    Self::merge_dirty_structs(&mut joined_dirty, &self.dirty_structs);
                    self.terminate(Terminator::Goto(join_bb));
                }
                self.switch_to(next_bb);
                self.dirty_structs = pre_branch_dirty;
                if let Some(tid) = src_temp
                    && !self.locals[tid.0].is_borrowed
                {
                    self.emit(crate::ir::MirStmt::LiveEnd { local: tid });
                }
                continue;
            }
            let out = self.lower_cond_branch(&br.cond, then_bb, next_bb, hir_fn);

            if out.reaches_true {
                self.switch_to(then_bb);
                self.dirty_structs = out.true_dirty;
                self.current_line = self.line_index.line_of(br.value.span.start);
                self.lower_expr_into(&br.value, dest.clone(), hir_fn);
                if !self.terminated {
                    any_reaches_join = true;
                    Self::merge_dirty_structs(&mut joined_dirty, &self.dirty_structs);
                    self.terminate(Terminator::Goto(join_bb));
                }
            }

            if out.reaches_false {
                self.switch_to(next_bb);
                self.dirty_structs = out.false_dirty;
            } else {
                self.terminated = true;
                break;
            }
        }

        if !self.terminated {
            self.current_line = self.line_index.line_of(ie.else_expr.span.start);
            self.lower_expr_into(&ie.else_expr, dest, hir_fn);
            if !self.terminated {
                any_reaches_join = true;
                Self::merge_dirty_structs(&mut joined_dirty, &self.dirty_structs);
                self.terminate(Terminator::Goto(join_bb));
            }
        }

        self.switch_to(join_bb);
        self.dirty_structs = joined_dirty;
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
            HirTryKind::Result { .. }
            | HirTryKind::ResultWrap { .. }
            | HirTryKind::ResultWrapSet { .. } => 0,
        };
        let (ok_bb, fail_bb) = self.emit_ok_tag_branch(&src_place, ok_tag);

        self.switch_to(fail_bb);
        self.current_span = inner.span;
        self.current_line = self.line_index.line_of(inner.span.start);
        self.lower_try_fail_path(&src_place, kind, hir_fn);

        // Success path: unwrap payload into `dest` (if non-void).
        self.switch_to(ok_bb);
        if dest.ty != MirType::Void {
            let payload_kind = match kind {
                HirTryKind::Option => PayloadKind::OptionSome,
                HirTryKind::Result { .. }
                | HirTryKind::ResultWrap { .. }
                | HirTryKind::ResultWrapSet { .. } => PayloadKind::ResultOk,
            };
            let move_ok = !dest.ty.is_copy(self.structs, self.enums)
                && !matches!(dest.ty, MirType::ViewPtr { mutable: true, .. });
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

    pub(super) fn lower_try_fail_path(
        &mut self,
        src_place: &Place,
        kind: &HirTryKind,
        hir_fn: &HirFn,
    ) {
        // Failure path: propagate None or Err(e) (wrapping if needed) out of the enclosing function.
        let ret_ty = self.return_type.clone();
        let ret_tmp = self.alloc_temp_no_drop(ret_ty.clone());
        match kind {
            HirTryKind::Option => {
                self.emit_assign(Place::local(ret_tmp, ret_ty.clone()), Rvalue::OptionNone);
            }
            HirTryKind::Result { err_ty } => {
                let mir_err_ty = self.lower_ty(err_ty);
                let err_op = self.read_try_err_payload(src_place, &mir_err_ty);
                self.emit_assign(
                    Place::local(ret_tmp, ret_ty.clone()),
                    Rvalue::ResultErr(err_op),
                );
            }
            HirTryKind::ResultWrap {
                err_ty,
                target_enum,
                variant_idx,
            } => {
                let mir_err_ty = self.lower_ty(err_ty);
                let err_op = self.read_try_err_payload(src_place, &mir_err_ty);
                let target_ty = MirType::Enum(*target_enum);
                let wrapped = self.alloc_temp_no_drop(target_ty.clone());
                self.emit_assign(
                    Place::local(wrapped, target_ty.clone()),
                    Rvalue::EnumLit {
                        enum_id: *target_enum,
                        variant_idx: *variant_idx,
                        args: vec![err_op],
                    },
                );
                let wrapped_op = self.operand_for_move(Place::local(wrapped, target_ty));
                self.emit_assign(
                    Place::local(ret_tmp, ret_ty.clone()),
                    Rvalue::ResultErr(wrapped_op),
                );
            }
            HirTryKind::ResultWrapSet {
                source_enum,
                target_enum,
                variant_map,
            } => {
                self.lower_try_wrap_set(
                    src_place,
                    *source_enum,
                    *target_enum,
                    variant_map,
                    ret_tmp,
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

    fn read_try_err_payload(&mut self, src_place: &Place, mir_err_ty: &MirType) -> Operand {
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
        self.operand_for_move(Place::local(err_tmp, mir_err_ty.clone()))
    }

    fn lower_try_wrap_set(
        &mut self,
        src_place: &Place,
        source_enum: EnumId,
        target_enum: EnumId,
        variant_map: &[usize],
        ret_tmp: MirLocalId,
    ) {
        if variant_map.is_empty() {
            self.terminate(Terminator::Unreachable);
            return;
        }
        let src_err_ty = MirType::Enum(source_enum);
        let move_src = !src_err_ty.is_copy(self.structs, self.enums);
        let src_err_tmp = self.alloc_temp_no_drop(src_err_ty.clone());
        let src_err_place = Place::local(src_err_tmp, src_err_ty);
        self.emit_assign(
            src_err_place.clone(),
            Rvalue::ReadPayload {
                place: src_place.clone(),
                kind: PayloadKind::ResultErr,
                field_idx: 0,
                move_out: move_src,
            },
        );

        let int_ty = MirType::Int(IntKind::Int);
        let tag_tmp = self.alloc_temp(int_ty.clone());
        self.emit_assign(
            Place::local(tag_tmp, int_ty.clone()),
            Rvalue::ReadTag(src_err_place.clone()),
        );

        let join_bb = self.new_block();
        let ret_ty = self.return_type.clone();
        let target_ty = MirType::Enum(target_enum);

        for (src_idx, &dst_idx) in variant_map.iter().enumerate() {
            let next_bb = if src_idx + 1 == variant_map.len() {
                None
            } else {
                let arm = self.new_block();
                let next = self.new_block();
                let cmp = self.alloc_temp(MirType::Bool);
                self.emit_assign(
                    Place::local(cmp, MirType::Bool),
                    Rvalue::Binary {
                        op: BinaryOp::Eq,
                        lhs: Operand::Copy(Place::local(tag_tmp, int_ty.clone())),
                        rhs: Operand::ConstInt(i128::try_from(src_idx).unwrap_or(0), IntKind::Int),
                        operand_ty: int_ty.clone(),
                        result_ty: MirType::Bool,
                    },
                );
                self.terminate_branch(Operand::Copy(Place::local(cmp, MirType::Bool)), arm, next);
                self.switch_to(arm);
                Some(next)
            };

            let member_ty = self.enums[source_enum.0].variants[src_idx].fields[0]
                .ty
                .clone();
            let move_member = !member_ty.is_copy(self.structs, self.enums);
            let member_tmp = self.alloc_temp_no_drop(member_ty.clone());
            self.emit_assign(
                Place::local(member_tmp, member_ty.clone()),
                Rvalue::ReadPayload {
                    place: src_err_place.clone(),
                    kind: PayloadKind::Enum {
                        enum_id: source_enum,
                        variant_idx: src_idx,
                    },
                    field_idx: 0,
                    move_out: move_member,
                },
            );
            let member_op = self.operand_for_move(Place::local(member_tmp, member_ty));
            let wrapped = self.alloc_temp_no_drop(target_ty.clone());
            self.emit_assign(
                Place::local(wrapped, target_ty.clone()),
                Rvalue::EnumLit {
                    enum_id: target_enum,
                    variant_idx: dst_idx,
                    args: vec![member_op],
                },
            );
            let wrapped_op = self.operand_for_move(Place::local(wrapped, target_ty.clone()));
            self.emit_assign(
                Place::local(ret_tmp, ret_ty.clone()),
                Rvalue::ResultErr(wrapped_op),
            );
            self.terminate(Terminator::Goto(join_bb));

            if let Some(nb) = next_bb {
                self.switch_to(nb);
            }
        }
        self.switch_to(join_bb);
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
            let move_ok = !dest.ty.is_copy(self.structs, self.enums)
                && !matches!(dest.ty, MirType::ViewPtr { mutable: true, .. });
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
        let pre_fail_dirty = self.dirty_structs.clone();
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
        Self::merge_dirty_structs(&mut self.dirty_structs, &pre_fail_dirty);
    }

    /// Binding `else`: the value's own rule checks jump to the fallback instead of trapping.
    /// On success the value reaches `dest`; on failure an owned struct literal is dropped
    /// before the fallback runs.
    pub(super) fn lower_bind_else_expr(
        &mut self,
        inner: &HirExpr,
        fallback: &HirOrFallback,
        dest: Place,
        hir_fn: &HirFn,
    ) {
        let join_bb = self.new_block();
        let fail_bb = self.new_block();
        let pre_fail_dirty = self.dirty_structs.clone();

        let Some(dropped_temp) =
            self.lower_bind_else_target(inner, dest.clone(), fail_bb, join_bb, hir_fn)
        else {
            return;
        };

        self.switch_to(fail_bb);
        if let Some(tmp) = dropped_temp {
            self.emit(MirStmt::LiveEnd { local: tmp });
        }
        match fallback {
            HirOrFallback::Default(value) => {
                self.lower_expr_into(value, dest, hir_fn);
                if !self.terminated {
                    self.terminate(Terminator::Goto(join_bb));
                }
            }
            HirOrFallback::Block { body, .. } => {
                self.defer_scopes.push(DeferScope {
                    cleanups: Vec::new(),
                    depth: self.current_scope_depth().saturating_add(1),
                });
                self.lower_block(body, hir_fn);
                self.pop_and_run_scope(hir_fn);
                if !self.terminated {
                    self.terminate(Terminator::Goto(join_bb));
                }
            }
        }

        self.switch_to(join_bb);
        Self::merge_dirty_structs(&mut self.dirty_structs, &pre_fail_dirty);
    }

    fn lower_bind_else_target(
        &mut self,
        inner: &HirExpr,
        dest: Place,
        fail_bb: BlockId,
        join_bb: BlockId,
        hir_fn: &HirFn,
    ) -> Option<Option<MirLocalId>> {
        match &inner.kind {
            HirExprKind::StructLit { struct_id, fields } => {
                let ty = self.lower_ty(&inner.ty);
                let tmp = self.alloc_temp_no_drop(ty.clone());
                let place = Place::local(tmp, ty);
                self.lower_struct_lit_value(*struct_id, fields, place.clone(), hir_fn);
                if self.terminated {
                    return None;
                }
                let saved = self.bind_else_fail.replace(fail_bb);
                self.emit_struct_checks_for_place(
                    *struct_id,
                    &place,
                    None,
                    Some(fields),
                    inner.span,
                    hir_fn,
                );
                self.bind_else_fail = saved;
                if !self.terminated {
                    let value = self.operand_for_move(place);
                    self.emit_assign(dest, Rvalue::Use(value));
                    self.terminate(Terminator::Goto(join_bb));
                }
                Some(Some(tmp))
            }
            HirExprKind::Convert {
                expr,
                from,
                to,
                rule,
            } => {
                let operand = self.lower_expr_operand(expr, hir_fn);
                if self.terminated {
                    return None;
                }
                let saved = self.bind_else_fail.replace(fail_bb);
                self.lower_conversion_from_operand(
                    operand,
                    *from,
                    *to,
                    rule.as_deref(),
                    dest,
                    inner.span,
                    hir_fn,
                );
                self.bind_else_fail = saved;
                if !self.terminated {
                    self.terminate(Terminator::Goto(join_bb));
                }
                Some(None)
            }
            _ => {
                let arg = match &inner.kind {
                    HirExprKind::DistinctCast(arg) => arg.as_ref(),
                    _ => inner,
                };
                if let Some((dname, rule)) = self.distinct_rule_for_ty(&inner.ty) {
                    let operand = self.lower_expr_operand(arg, hir_fn);
                    if self.terminated {
                        return None;
                    }
                    let to_ty = self.lower_ty(&inner.ty);
                    let saved = self.bind_else_fail.replace(fail_bb);
                    self.assign_and_check_subset_rule(
                        dest,
                        Rvalue::Use(operand),
                        &to_ty,
                        &dname,
                        &rule,
                        inner.span,
                        hir_fn,
                    );
                    self.bind_else_fail = saved;
                } else {
                    self.lower_expr_into(arg, dest, hir_fn);
                }
                if !self.terminated {
                    self.terminate(Terminator::Goto(join_bb));
                }
                Some(None)
            }
        }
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
            depth: self.current_scope_depth().saturating_add(1),
        });
        if let Some(lid) = err_local {
            let info = &hir_fn.locals[lid.0];
            let err_ty = self.lower_ty(&info.ty);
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

    pub(super) fn emit_ok_tag_branch(
        &mut self,
        src_place: &Place,
        ok_tag: i128,
    ) -> (BlockId, BlockId) {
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
        let mir_parts = self.lower_fmt_parts(parts, hir_fn);
        self.emit_check(
            CheckKind::Panic,
            span,
            CheckFact::Panic { parts: mir_parts },
        );
        self.terminate(Terminator::Unreachable);
    }
}
