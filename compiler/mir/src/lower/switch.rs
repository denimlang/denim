//! Lowering `switch` statements/expressions and nested pattern tests and bindings.

use denim_sema::hir::{HirFn, HirPattern, HirSwitch, HirSwitchCase};
use denim_sema::{BinaryOp, IntKind, LocalId};

use crate::ir::{
    AssertOrigin, BlockId, LoanKind, MirLocalId, MirStmt, MirType, Operand, PayloadKind, Place,
    PlaceBase, Rvalue, Terminator,
};

use super::{DeferScope, FnBuilder};

struct PatternBindCtx<'a> {
    scrut_root: &'a Place,
    hir_fn: &'a HirFn,
    use_preallocated: bool,
    scrut_is_mut: bool,
}

impl FnBuilder<'_, '_> {
    pub(super) fn lower_switch(&mut self, sw: &HirSwitch, dest: Option<Place>, hir_fn: &HirFn) {
        self.lower_switch_inner(sw, dest, false, hir_fn);
    }

    pub(super) fn lower_switch_tail(&mut self, sw: &HirSwitch, hir_fn: &HirFn) {
        self.lower_switch_inner(sw, None, true, hir_fn);
    }

    fn lower_switch_inner(
        &mut self,
        sw: &HirSwitch,
        dest: Option<Place>,
        tail_continue: bool,
        hir_fn: &HirFn,
    ) {
        let scrut_place = self.lower_as_addressable_place(&sw.scrutinee, hir_fn);
        let scrut_is_temp = matches!(
            scrut_place.base,
            PlaceBase::Local(id) if self.locals[id.0].is_temp && !self.locals[id.0].is_borrowed
        );
        let scrut_is_mut = sw.scrutinee_is_mut && !scrut_is_temp;
        let join_bb = if tail_continue {
            BlockId(0)
        } else {
            self.new_block()
        };
        let mut any_reaches_join = false;
        let entry_dirty = self.dirty_structs.clone();
        let saved_reads = self.imm_index_reads.len();
        let mut join_dirty = std::collections::HashMap::new();

        for (idx, case) in sw.cases.iter().enumerate() {
            self.dirty_structs = entry_dirty.clone();
            self.imm_index_reads.truncate(saved_reads);
            let is_last = idx + 1 == sw.cases.len();
            let (reached, next_bb) = if case.patterns.len() == 1 {
                self.lower_single_pattern_case(
                    case,
                    is_last,
                    &scrut_place,
                    scrut_is_temp,
                    scrut_is_mut,
                    dest.as_ref(),
                    join_bb,
                    tail_continue,
                    hir_fn,
                )
            } else {
                self.lower_multi_pattern_case(
                    case,
                    is_last,
                    &scrut_place,
                    scrut_is_temp,
                    scrut_is_mut,
                    dest.as_ref(),
                    join_bb,
                    tail_continue,
                    hir_fn,
                )
            };
            if reached {
                any_reaches_join = true;
                Self::merge_dirty_structs(&mut join_dirty, &self.dirty_structs);
            }
            if let Some(nbb) = next_bb {
                self.switch_to(nbb);
            } else {
                break;
            }
        }

        self.imm_index_reads.truncate(saved_reads);
        if tail_continue {
            Self::merge_dirty_structs(&mut self.dirty_structs, &join_dirty);
            self.terminated = true;
            return;
        }
        self.switch_to(join_bb);
        self.dirty_structs = join_dirty;
        if !any_reaches_join {
            self.terminated = true;
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_single_pattern_case(
        &mut self,
        case: &HirSwitchCase,
        is_last: bool,
        scrut_place: &Place,
        scrut_is_temp: bool,
        scrut_is_mut: bool,
        dest: Option<&Place>,
        join_bb: BlockId,
        tail_continue: bool,
        hir_fn: &HirFn,
    ) -> (bool, Option<BlockId>) {
        let pat = &case.patterns[0];
        let need_last_range_fact = is_last && pat_has_int_range(pat);
        let unconditional = (is_last && !need_last_range_fact) || !pat_needs_test(pat);
        let next_bb = if unconditional {
            None
        } else {
            let nbb = self.new_block();
            self.lower_pattern_test(scrut_place, pat, nbb);
            if need_last_range_fact {
                self.blocks[nbb.0].terminator = Terminator::Unreachable;
                None
            } else {
                Some(nbb)
            }
        };

        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
            depth: self.current_scope_depth().saturating_add(1),
        });
        let mut bound_ids = Vec::new();
        let ctx = PatternBindCtx {
            scrut_root: scrut_place,
            hir_fn,
            use_preallocated: false,
            scrut_is_mut,
        };
        self.lower_pattern_bind(&ctx, scrut_place, pat, &mut bound_ids);
        self.start_switch_loan_if_needed(
            case,
            scrut_place,
            scrut_is_temp,
            scrut_is_mut,
            &bound_ids,
        );
        let reached = self.finish_switch_arm_body(case, dest, join_bb, tail_continue, hir_fn);
        (reached, next_bb)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_multi_pattern_case(
        &mut self,
        case: &HirSwitchCase,
        is_last: bool,
        scrut_place: &Place,
        scrut_is_temp: bool,
        scrut_is_mut: bool,
        dest: Option<&Place>,
        join_bb: BlockId,
        tail_continue: bool,
        hir_fn: &HirFn,
    ) -> (bool, Option<BlockId>) {
        let body_bb = self.new_block();
        let next_case_bb = if is_last {
            None
        } else {
            Some(self.new_block())
        };
        let prealloc_ids =
            self.prealloc_pattern_bindings(&case.patterns[0], hir_fn, scrut_is_temp, scrut_is_mut);

        let mut fell_through_unconditional = false;
        let ctx = PatternBindCtx {
            scrut_root: scrut_place,
            hir_fn,
            use_preallocated: true,
            scrut_is_mut,
        };
        for (p_idx, pat) in case.patterns.iter().enumerate() {
            let is_last_pat = p_idx + 1 == case.patterns.len();
            let need_last_range_fact = is_last && is_last_pat && pat_has_int_range(pat);
            let unconditional =
                (is_last && is_last_pat && !need_last_range_fact) || !pat_needs_test(pat);
            let fail_bb = if unconditional {
                None
            } else if !is_last_pat || need_last_range_fact {
                Some(self.new_block())
            } else {
                next_case_bb
            };

            if let Some(fbb) = fail_bb {
                self.lower_pattern_test(scrut_place, pat, fbb);
                if need_last_range_fact {
                    self.blocks[fbb.0].terminator = Terminator::Unreachable;
                }
            }
            let mut ignored_ids = Vec::new();
            self.lower_pattern_bind(&ctx, scrut_place, pat, &mut ignored_ids);
            self.terminate(Terminator::Goto(body_bb));

            if let Some(fbb) = fail_bb {
                if !is_last_pat {
                    self.switch_to(fbb);
                }
            } else {
                fell_through_unconditional = true;
                break;
            }
        }

        self.switch_to(body_bb);
        self.defer_scopes.push(DeferScope {
            cleanups: Vec::new(),
            depth: self.current_scope_depth().saturating_add(1),
        });
        self.start_switch_loan_if_needed(
            case,
            scrut_place,
            scrut_is_temp,
            scrut_is_mut,
            &prealloc_ids,
        );
        let reached = self.finish_switch_arm_body(case, dest, join_bb, tail_continue, hir_fn);
        let next_bb = if fell_through_unconditional {
            None
        } else {
            next_case_bb
        };
        (reached, next_bb)
    }

    fn start_switch_loan_if_needed(
        &mut self,
        case: &HirSwitchCase,
        scrut_place: &Place,
        scrut_is_temp: bool,
        scrut_is_mut: bool,
        bound_ids: &[MirLocalId],
    ) {
        if !scrut_is_temp && let Some(&holder) = bound_ids.first() {
            let loan_id = self.fresh_loan_id();
            self.emit(MirStmt::LoanStart {
                loan_id,
                holder,
                target: scrut_place.clone(),
                mutable: scrut_is_mut,
                kind: LoanKind::Switch,
                span: case.span,
                line: self.line_index.line_of(case.span.start),
            });
            self.push_loan_end(loan_id);
        }
    }

    fn finish_switch_arm_body(
        &mut self,
        case: &HirSwitchCase,
        dest: Option<&Place>,
        join_bb: BlockId,
        tail_continue: bool,
        hir_fn: &HirFn,
    ) -> bool {
        if tail_continue {
            self.lower_loop_tail_block(&case.body, hir_fn);
        } else {
            self.lower_block(&case.body, hir_fn);
        }
        let mut val_tmp_place: Option<Place> = None;
        if !self.terminated
            && let (Some(d), Some(val)) = (dest, &case.value)
        {
            self.current_line = self.line_index.line_of(val.span.start);
            let tmp_id = self.alloc_temp_no_drop(d.ty.clone());
            let tmp_place = Place::local(tmp_id, d.ty.clone());
            self.lower_expr_into(val, tmp_place.clone(), hir_fn);
            val_tmp_place = Some(tmp_place);
        }
        self.pop_and_run_scope(hir_fn);
        if !self.terminated {
            if tail_continue {
                self.emit_loop_back_edge(hir_fn);
                return true;
            }
            if let (Some(d), Some(tmp_place)) = (dest, val_tmp_place) {
                let op = self.operand_for_move(tmp_place);
                self.emit_assign(d.clone(), Rvalue::Use(op));
            }
            self.terminate(Terminator::Goto(join_bb));
            return true;
        }
        false
    }

    fn prealloc_pattern_bindings(
        &mut self,
        pat: &HirPattern,
        hir_fn: &HirFn,
        scrut_is_temp: bool,
        scrut_is_mut: bool,
    ) -> Vec<MirLocalId> {
        let mut out = Vec::new();
        self.prealloc_pattern_bindings_inner(pat, hir_fn, scrut_is_temp, scrut_is_mut, &mut out);
        out
    }

    fn prealloc_pattern_bindings_inner(
        &mut self,
        pat: &HirPattern,
        hir_fn: &HirFn,
        scrut_is_temp: bool,
        scrut_is_mut: bool,
        out: &mut Vec<MirLocalId>,
    ) {
        match pat {
            HirPattern::Wildcard
            | HirPattern::BoolLit(_)
            | HirPattern::IntRange { .. }
            | HirPattern::StringLit(_)
            | HirPattern::OptionNone
            | HirPattern::ResultOk(None) => {}
            HirPattern::Binding(lid) => {
                if !self.hir_local_map.contains_key(lid) {
                    let info = &hir_fn.locals[lid.0];
                    let base_ty = self.lower_ty(&info.ty);
                    let by_ptr = !scrut_is_temp && scrut_is_mut && info.mutable;
                    let mir_ty = if by_ptr {
                        MirType::Ptr(Box::new(base_ty))
                    } else {
                        base_ty
                    };
                    let mir_id = self.alloc_local_full(
                        info.name.clone(),
                        mir_ty,
                        false,
                        false,
                        info.mutable,
                        info.mode,
                        false,
                        None,
                        info.span,
                    );
                    if !scrut_is_temp && !by_ptr {
                        self.locals[mir_id.0].is_borrowed = true;
                    }
                    self.locals[mir_id.0].decl_depth = self.current_scope_depth().saturating_add(1);
                    self.hir_local_map.insert(*lid, (mir_id, by_ptr));
                    out.push(mir_id);
                }
            }
            HirPattern::OptionSome(sub)
            | HirPattern::ResultErr(sub)
            | HirPattern::ResultOk(Some(sub)) => {
                self.prealloc_pattern_bindings_inner(sub, hir_fn, scrut_is_temp, scrut_is_mut, out);
            }
            HirPattern::EnumVariant { args, .. } => {
                for a in args {
                    self.prealloc_pattern_bindings_inner(
                        a,
                        hir_fn,
                        scrut_is_temp,
                        scrut_is_mut,
                        out,
                    );
                }
            }
        }
    }

    fn payload_type(&self, place_ty: &MirType, kind: PayloadKind, field_idx: usize) -> MirType {
        match (kind, place_ty) {
            (
                PayloadKind::Enum {
                    enum_id,
                    variant_idx,
                },
                _,
            ) => self.enums[enum_id.0].variants[variant_idx].fields[field_idx]
                .ty
                .clone(),
            (PayloadKind::OptionSome, MirType::Option(inner)) => (**inner).clone(),
            (PayloadKind::ResultOk, MirType::Result { ok, .. }) => (**ok).clone(),
            (PayloadKind::ResultErr, MirType::Result { err, .. }) => (**err).clone(),
            _ => MirType::Void,
        }
    }

    /// Tests whether `place` matches `pat`; branches to `fail_bb` on mismatch and
    /// leaves `self.current_bb` at the continuation block on match.
    fn lower_pattern_test(&mut self, place: &Place, pat: &HirPattern, fail_bb: BlockId) {
        match pat {
            HirPattern::Wildcard | HirPattern::Binding(_) => {}
            HirPattern::BoolLit(b) => {
                self.emit_cmp_branch(
                    BinaryOp::Eq,
                    Operand::Copy(place.clone()),
                    Operand::ConstBool(*b),
                    MirType::Bool,
                    fail_bb,
                );
            }
            HirPattern::IntRange { lo, hi } => {
                self.lower_int_range_test(place, *lo, *hi, fail_bb);
            }
            HirPattern::StringLit(s) => {
                self.emit_cmp_branch(
                    BinaryOp::Eq,
                    Operand::Copy(place.clone()),
                    Operand::ConstString(s.clone()),
                    MirType::String,
                    fail_bb,
                );
            }
            HirPattern::OptionNone => self.emit_tag_test(place, 0, fail_bb),
            HirPattern::OptionSome(sub) => {
                self.emit_tag_test(place, 1, fail_bb);
                self.lower_payload_sub_test(place, PayloadKind::OptionSome, 0, sub, fail_bb);
            }
            HirPattern::ResultOk(opt_sub) => {
                self.emit_tag_test(place, 0, fail_bb);
                if let Some(sub) = opt_sub {
                    self.lower_payload_sub_test(place, PayloadKind::ResultOk, 0, sub, fail_bb);
                }
            }
            HirPattern::ResultErr(sub) => {
                self.emit_tag_test(place, 1, fail_bb);
                self.lower_payload_sub_test(place, PayloadKind::ResultErr, 0, sub, fail_bb);
            }
            HirPattern::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => {
                let tag = i128::try_from(*variant_idx).unwrap_or(0);
                self.emit_tag_test(place, tag, fail_bb);
                let kind = PayloadKind::Enum {
                    enum_id: *enum_id,
                    variant_idx: *variant_idx,
                };
                for (field_idx, sub) in args.iter().enumerate() {
                    self.lower_payload_sub_test(place, kind, field_idx, sub, fail_bb);
                }
            }
        }
    }

    fn lower_int_range_test(&mut self, place: &Place, lo: i128, hi: i128, fail_bb: BlockId) {
        let int_k = place.ty.as_int().unwrap_or(IntKind::Int);
        let int_ty = MirType::Int(int_k);
        if lo == hi {
            self.emit_cmp_branch(
                BinaryOp::Eq,
                Operand::Copy(place.clone()),
                Operand::ConstInt(lo, int_k),
                int_ty,
                fail_bb,
            );
        } else {
            self.emit_cmp_branch(
                BinaryOp::GtEq,
                Operand::Copy(place.clone()),
                Operand::ConstInt(lo, int_k),
                int_ty.clone(),
                fail_bb,
            );
            self.emit_cmp_branch(
                BinaryOp::LtEq,
                Operand::Copy(place.clone()),
                Operand::ConstInt(hi, int_k),
                int_ty,
                fail_bb,
            );
        }
    }

    fn lower_payload_sub_test(
        &mut self,
        place: &Place,
        kind: PayloadKind,
        field_idx: usize,
        sub: &HirPattern,
        fail_bb: BlockId,
    ) {
        if !pat_needs_test(sub) {
            return;
        }
        let sub_ty = self.payload_type(&place.ty, kind, field_idx);
        let sub_tmp = self.alloc_temp_no_drop(sub_ty.clone());
        let sub_place = Place::local(sub_tmp, sub_ty);
        self.emit_assign(
            sub_place.clone(),
            Rvalue::ReadPayload {
                place: place.clone(),
                kind,
                field_idx,
                move_out: false,
            },
        );
        self.lower_pattern_test(&sub_place, sub, fail_bb);
    }

    fn emit_cmp_branch(
        &mut self,
        op: BinaryOp,
        lhs: Operand,
        rhs: Operand,
        operand_ty: MirType,
        fail_bb: BlockId,
    ) {
        let cond_id = self.alloc_temp(MirType::Bool);
        self.emit_assign(
            Place::local(cond_id, MirType::Bool),
            Rvalue::Binary {
                op,
                lhs,
                rhs,
                operand_ty,
                result_ty: MirType::Bool,
            },
        );
        let ok_bb = self.new_block();
        self.terminate_branch(
            Operand::Copy(Place::local(cond_id, MirType::Bool)),
            ok_bb,
            fail_bb,
        );
        self.switch_to(ok_bb);
    }

    fn emit_tag_test(&mut self, place: &Place, expected_tag: i128, fail_bb: BlockId) {
        let int_ty = MirType::Int(IntKind::Int);
        let tag_id = self.alloc_temp(int_ty.clone());
        self.emit_assign(
            Place::local(tag_id, int_ty.clone()),
            Rvalue::ReadTag(place.clone()),
        );
        self.emit_cmp_branch(
            BinaryOp::Eq,
            Operand::Copy(Place::local(tag_id, int_ty.clone())),
            Operand::ConstInt(expected_tag, IntKind::Int),
            int_ty,
            fail_bb,
        );
    }

    /// Binds all `HirPattern::Binding` leaves in `pat` from `place`.
    fn lower_pattern_bind(
        &mut self,
        ctx: &PatternBindCtx<'_>,
        place: &Place,
        pat: &HirPattern,
        bound_ids: &mut Vec<MirLocalId>,
    ) {
        match pat {
            HirPattern::Wildcard
            | HirPattern::BoolLit(_)
            | HirPattern::IntRange { .. }
            | HirPattern::StringLit(_)
            | HirPattern::OptionNone
            | HirPattern::ResultOk(None) => {}
            HirPattern::Binding(lid) => {
                self.bind_direct_pattern_leaf(ctx, place, *lid, bound_ids);
            }
            HirPattern::OptionSome(sub) => {
                self.lower_payload_sub_bind(ctx, place, PayloadKind::OptionSome, 0, sub, bound_ids);
            }
            HirPattern::ResultOk(Some(sub)) => {
                self.lower_payload_sub_bind(ctx, place, PayloadKind::ResultOk, 0, sub, bound_ids);
            }
            HirPattern::ResultErr(sub) => {
                self.lower_payload_sub_bind(ctx, place, PayloadKind::ResultErr, 0, sub, bound_ids);
            }
            HirPattern::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => {
                let kind = PayloadKind::Enum {
                    enum_id: *enum_id,
                    variant_idx: *variant_idx,
                };
                for (field_idx, sub) in args.iter().enumerate() {
                    self.lower_payload_sub_bind(ctx, place, kind, field_idx, sub, bound_ids);
                }
            }
        }
    }

    fn bind_direct_pattern_leaf(
        &mut self,
        ctx: &PatternBindCtx<'_>,
        place: &Place,
        lid: LocalId,
        bound_ids: &mut Vec<MirLocalId>,
    ) {
        let root_is_temp =
            matches!(ctx.scrut_root.base, PlaceBase::Local(id) if self.locals[id.0].is_temp);
        let (mir_id, mir_ty, by_ptr, _) =
            self.resolve_pattern_binding_local(ctx, lid, root_is_temp);
        bound_ids.push(mir_id);
        if by_ptr {
            self.emit_assign(
                Place::local(mir_id, mir_ty),
                Rvalue::Use(Operand::AddrOf(place.clone())),
            );
        } else {
            self.emit_assign(
                Place::local(mir_id, mir_ty),
                Rvalue::Use(Operand::Copy(place.clone())),
            );
        }
    }

    fn lower_payload_sub_bind(
        &mut self,
        ctx: &PatternBindCtx<'_>,
        place: &Place,
        kind: PayloadKind,
        field_idx: usize,
        sub: &HirPattern,
        bound_ids: &mut Vec<MirLocalId>,
    ) {
        if !pat_has_bindings(sub) {
            return;
        }
        let root_is_temp =
            matches!(ctx.scrut_root.base, PlaceBase::Local(id) if self.locals[id.0].is_temp);
        if let HirPattern::Binding(lid) = sub {
            self.bind_payload_leaf(ctx, place, kind, field_idx, *lid, root_is_temp, bound_ids);
            return;
        }
        let sub_ty = self.payload_type(&place.ty, kind, field_idx);
        if !root_is_temp && ctx.scrut_is_mut {
            let ptr_ty = MirType::Ptr(Box::new(sub_ty.clone()));
            let sub_tmp = self.alloc_temp_no_drop(ptr_ty.clone());
            self.emit_assign(
                Place::local(sub_tmp, ptr_ty),
                Rvalue::AddrOfPayload {
                    place: place.clone(),
                    kind,
                    field_idx,
                },
            );
            let deref_place = Place::deref(sub_tmp, sub_ty);
            self.lower_pattern_bind(ctx, &deref_place, sub, bound_ids);
            return;
        }
        let sub_tmp = self.alloc_temp_no_drop(sub_ty.clone());
        let sub_place = Place::local(sub_tmp, sub_ty.clone());
        let place_is_temp = matches!(place.base, PlaceBase::Local(id) if self.locals[id.0].is_temp);
        let move_out = root_is_temp && place_is_temp && !sub_ty.is_copy(self.structs, self.enums);
        self.emit_assign(
            sub_place.clone(),
            Rvalue::ReadPayload {
                place: place.clone(),
                kind,
                field_idx,
                move_out,
            },
        );
        if move_out && sub_ty.needs_drop(self.structs, self.enums) {
            self.push_live_end(sub_tmp);
        }
        self.lower_pattern_bind(ctx, &sub_place, sub, bound_ids);
    }

    #[allow(clippy::too_many_arguments)]
    fn bind_payload_leaf(
        &mut self,
        ctx: &PatternBindCtx<'_>,
        place: &Place,
        kind: PayloadKind,
        field_idx: usize,
        lid: LocalId,
        root_is_temp: bool,
        bound_ids: &mut Vec<MirLocalId>,
    ) {
        let (mir_id, mir_ty, by_ptr, ty) =
            self.resolve_pattern_binding_local(ctx, lid, root_is_temp);
        bound_ids.push(mir_id);
        if by_ptr {
            self.emit_assign(
                Place::local(mir_id, mir_ty),
                Rvalue::AddrOfPayload {
                    place: place.clone(),
                    kind,
                    field_idx,
                },
            );
            self.emit_enum_payload_rule_assume(
                kind,
                field_idx,
                Place::deref(mir_id, ty),
                ctx.hir_fn.locals[lid.0].span,
                ctx.hir_fn,
            );
            return;
        }
        let place_is_temp = matches!(place.base, PlaceBase::Local(id) if self.locals[id.0].is_temp);
        let move_out = root_is_temp && place_is_temp && !ty.is_copy(self.structs, self.enums);
        self.emit_assign(
            Place::local(mir_id, ty.clone()),
            Rvalue::ReadPayload {
                place: place.clone(),
                kind,
                field_idx,
                move_out,
            },
        );
        if move_out && ty.needs_drop(self.structs, self.enums) {
            self.push_live_end(mir_id);
        }
        self.emit_enum_payload_rule_assume(
            kind,
            field_idx,
            Place::local(mir_id, ty),
            ctx.hir_fn.locals[lid.0].span,
            ctx.hir_fn,
        );
    }

    fn emit_enum_payload_rule_assume(
        &mut self,
        kind: PayloadKind,
        field_idx: usize,
        bound_place: Place,
        span: denim_sema::Span,
        hir_fn: &HirFn,
    ) {
        let PayloadKind::Enum {
            enum_id,
            variant_idx,
        } = kind
        else {
            return;
        };
        let Some(rule) = self.hir_mod.enums[enum_id.0].variants[variant_idx]
            .fields
            .get(field_idx)
            .and_then(|f| f.rule.clone())
        else {
            return;
        };
        let val_ty = bound_place.ty.clone();
        self.emit_rule_check(
            Operand::Copy(bound_place),
            &val_ty,
            &rule,
            Vec::new(),
            AssertOrigin::EntryAssume,
            false,
            false,
            span,
            hir_fn,
        );
    }

    fn resolve_pattern_binding_local(
        &mut self,
        ctx: &PatternBindCtx<'_>,
        lid: LocalId,
        root_is_temp: bool,
    ) -> (MirLocalId, MirType, bool, MirType) {
        let info = &ctx.hir_fn.locals[lid.0];
        let ty = self.lower_ty(&info.ty);
        let by_ptr = !root_is_temp && ctx.scrut_is_mut && info.mutable;
        let mir_ty = if by_ptr {
            MirType::Ptr(Box::new(ty.clone()))
        } else {
            ty.clone()
        };
        let mir_id = if ctx.use_preallocated {
            self.hir_local_map[&lid].0
        } else {
            let id = self.alloc_local_full(
                info.name.clone(),
                mir_ty.clone(),
                false,
                false,
                info.mutable,
                info.mode,
                false,
                None,
                info.span,
            );
            if !root_is_temp && !by_ptr {
                self.locals[id.0].is_borrowed = true;
            }
            self.hir_local_map.insert(lid, (id, by_ptr));
            id
        };
        (mir_id, mir_ty, by_ptr, ty)
    }
}

fn pat_needs_test(pat: &HirPattern) -> bool {
    !matches!(pat, HirPattern::Wildcard | HirPattern::Binding(_))
}

fn pat_has_int_range(pat: &HirPattern) -> bool {
    match pat {
        HirPattern::IntRange { .. } => true,
        HirPattern::OptionSome(sub) | HirPattern::ResultErr(sub) => pat_has_int_range(sub),
        HirPattern::ResultOk(opt) => opt.as_deref().is_some_and(pat_has_int_range),
        HirPattern::EnumVariant { args, .. } => args.iter().any(pat_has_int_range),
        HirPattern::Wildcard
        | HirPattern::Binding(_)
        | HirPattern::BoolLit(_)
        | HirPattern::StringLit(_)
        | HirPattern::OptionNone => false,
    }
}

fn pat_has_bindings(pat: &HirPattern) -> bool {
    match pat {
        HirPattern::Wildcard
        | HirPattern::BoolLit(_)
        | HirPattern::IntRange { .. }
        | HirPattern::StringLit(_)
        | HirPattern::OptionNone => false,
        HirPattern::Binding(_) => true,
        HirPattern::OptionSome(sub) | HirPattern::ResultErr(sub) => pat_has_bindings(sub),
        HirPattern::ResultOk(opt) => opt.as_deref().is_some_and(pat_has_bindings),
        HirPattern::EnumVariant { args, .. } => args.iter().any(pat_has_bindings),
    }
}
