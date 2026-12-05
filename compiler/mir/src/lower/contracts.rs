//! Lowering contracts (`CNT-02`..`CNT-09`) into MIR `Check` statements and entry assumptions.

use proto_sema::hir::{
    HirBlock, HirCallArg, HirExpr, HirExprKind, HirField, HirFn, HirMethod, HirReturnRule, HirRule,
    HirRuleKind, HirStmt, HirStmtKind,
};
use proto_sema::{BinaryOp, FnId, IntKind, Span, StructId, Type, TypeOwner};

use crate::ir::{
    AssertOrigin, CheckFact, CheckKind, IndexContainer, LenContainer, MirLocalId, MirPrintPart,
    MirType, Operand, PayloadKind, Place, PlaceBase, Projection, Rvalue, Terminator,
};

use super::{FnBuilder, lower_type};

impl FnBuilder<'_, '_> {
    /// Evaluates a `HirRule` against `val_op` (of type `val_ty`) into a `bool` operand.
    /// Uses short-circuit `Branch` for `Range` so both `proto-prove` and `proto-cgen` handle it cleanly.
    pub(super) fn eval_rule_cond(
        &mut self,
        val_op: Operand,
        val_ty: &MirType,
        rule: &HirRule,
        hir_fn: &HirFn,
    ) -> Operand {
        match &rule.kind {
            HirRuleKind::Cmp { op, rhs } => {
                let rhs_op = self.lower_expr_operand(rhs, hir_fn);
                if self.terminated {
                    return Operand::ConstBool(true);
                }
                let cond_id = self.alloc_temp(MirType::Bool);
                self.emit_assign(
                    Place::local(cond_id, MirType::Bool),
                    Rvalue::Binary {
                        op: *op,
                        lhs: val_op,
                        rhs: rhs_op,
                        operand_ty: val_ty.clone(),
                        result_ty: MirType::Bool,
                    },
                );
                Operand::Copy(Place::local(cond_id, MirType::Bool))
            }
            HirRuleKind::Range { lo, hi, inclusive } => {
                let lo_op = self.lower_expr_operand(lo, hir_fn);
                if self.terminated {
                    return Operand::ConstBool(true);
                }
                let hi_op = self.lower_expr_operand(hi, hir_fn);
                if self.terminated {
                    return Operand::ConstBool(true);
                }
                let c1_id = self.alloc_temp(MirType::Bool);
                self.emit_assign(
                    Place::local(c1_id, MirType::Bool),
                    Rvalue::Binary {
                        op: BinaryOp::GtEq,
                        lhs: val_op.clone(),
                        rhs: lo_op,
                        operand_ty: val_ty.clone(),
                        result_ty: MirType::Bool,
                    },
                );
                let res_id = self.alloc_temp(MirType::Bool);
                let rhs_bb = self.new_block();
                let false_bb = self.new_block();
                let join_bb = self.new_block();
                self.terminate_branch(
                    Operand::Copy(Place::local(c1_id, MirType::Bool)),
                    rhs_bb,
                    false_bb,
                );

                self.switch_to(rhs_bb);
                let hi_op_kind = if *inclusive { BinaryOp::LtEq } else { BinaryOp::Lt };
                self.emit_assign(
                    Place::local(res_id, MirType::Bool),
                    Rvalue::Binary {
                        op: hi_op_kind,
                        lhs: val_op,
                        rhs: hi_op,
                        operand_ty: val_ty.clone(),
                        result_ty: MirType::Bool,
                    },
                );
                self.terminate(Terminator::Goto(join_bb));

                self.switch_to(false_bb);
                self.emit_assign(
                    Place::local(res_id, MirType::Bool),
                    Rvalue::Use(Operand::ConstBool(false)),
                );
                self.terminate(Terminator::Goto(join_bb));

                self.switch_to(join_bb);
                Operand::Copy(Place::local(res_id, MirType::Bool))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_rule_check(
        &mut self,
        val_op: Operand,
        val_ty: &MirType,
        rule: &HirRule,
        message: Vec<MirPrintPart>,
        origin: AssertOrigin,
        walks_list: bool,
        is_test: bool,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let saved_span = self.current_span;
        let saved_line = self.current_line;
        self.current_span = span;
        self.current_line = self.line_index.line_of(span.start);

        let cond = self.eval_rule_cond(val_op, val_ty, rule, hir_fn);
        if !self.terminated {
            let kind = if is_test {
                CheckKind::TestAssert
            } else {
                CheckKind::Assert
            };
            self.emit_check(
                kind,
                span,
                CheckFact::Assert {
                    cond,
                    is_test,
                    message,
                    walks_list,
                    origin,
                },
            );
        }
        self.current_span = saved_span;
        self.current_line = saved_line;
    }

    /// Emits prover-only `EntryAssume` checks at function entry for parameter rules,
    /// `self` struct field rules, and leading top `assert(...)` caller requirements (`CNT-02`, `CNT-04`).
    pub(super) fn emit_fn_entry_assumes(&mut self, hir_fn: &HirFn) {
        // 1. Parameter rules (`hi: int >= lo`, `p: Percent`).
        for p in &hir_fn.params {
            if let Some(ref rule) = p.rule
                && let Some(&(mir_id, by_ptr)) = self.hir_local_map.get(&p.local_id)
            {
                let ty = lower_type(&p.ty);
                let place = if by_ptr {
                    Place::deref(mir_id, ty.clone())
                } else {
                    Place::local(mir_id, ty.clone())
                };
                self.emit_rule_check(
                    Operand::Copy(place),
                    &ty,
                    rule,
                    Vec::new(),
                    AssertOrigin::EntryAssume,
                    false,
                    false,
                    p.span,
                    hir_fn,
                );
            }
        }

        // 2. Method receiver struct field rules (`self: Range` -> assume `self.hi >= self.lo`).
        if let (Some(TypeOwner::Struct(sid)), Some((self_id, is_mut, self_ty))) =
            (hir_fn.owner, self.self_local.clone())
        {
            let self_place = if is_mut {
                Place::deref(self_id, self_ty)
            } else {
                Place::local(self_id, self_ty)
            };
            self.emit_struct_field_assumes(sid, &self_place, hir_fn);
        }

        // 3. Top `assert(...)` caller requirements (plus top ghosts they use).
        let top_stmts = &hir_fn.body.stmts[..hir_fn.top_stmt_count.min(hir_fn.body.stmts.len())];
        let has_top_req = top_stmts
            .iter()
            .any(|s| matches!(s.kind, HirStmtKind::Assert { is_test: false, .. }));
        if !has_top_req {
            return;
        }
        for stmt in top_stmts {
            if self.terminated {
                break;
            }
            match &stmt.kind {
                HirStmtKind::LocalDecl { local, value, .. } => {
                    // Top ghost local may be read by both top `assert` and top `defer assert`.
                    // Lower it once here; the main body loop skips `0..top_stmt_count` ghosts/asserts.
                    self.lower_local_decl(*local, value, hir_fn);
                }
                HirStmtKind::Assert {
                    is_test: false,
                    cond,
                } => {
                    self.current_span = stmt.span;
                    self.current_line = self.line_index.line_of(stmt.span.start);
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
                                origin: AssertOrigin::EntryAssume,
                            },
                        );
                    }
                }
                _ => {}
            }
        }
    }

    /// Emits caller-side requirement checks (`CNT-02` param rules & element rules, `CNT-04` top `assert`s)
    /// right before a direct function or method call, blaming `call_span`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_call_site_requirements(
        &mut self,
        callee_id: FnId,
        recv_op: Option<&Operand>,
        arg_ops: &[Operand],
        hir_args: &[HirCallArg],
        call_span: Span,
        caller_hir_fn: &HirFn,
    ) {
        let Some(callee_hir) = self.hir_mod.functions.get(callee_id.0) else {
            return;
        };
        let top_stmts = &callee_hir.body.stmts[..callee_hir.top_stmt_count.min(callee_hir.body.stmts.len())];
        let has_param_rule = callee_hir
            .params
            .iter()
            .any(|p| p.rule.is_some() || p.elem_rule.is_some());
        let has_top_assert = top_stmts
            .iter()
            .any(|s| matches!(s.kind, HirStmtKind::Assert { is_test: false, .. }));
        if !has_param_rule && !has_top_assert {
            return;
        }

        // Bind caller argument operands to temp/existing locals for callee parameter substitution.
        let binding = self.build_callee_arg_binding(callee_hir, recv_op, arg_ops);

        let prev_in = self.in_contract_emit;
        self.in_contract_emit = true;
        let saved_map = std::mem::replace(&mut self.hir_local_map, binding.local_map);
        let saved_self = std::mem::replace(&mut self.self_local, binding.self_local);
        let saved_span = self.current_span;
        let saved_line = self.current_line;
        self.current_span = call_span;
        self.current_line = self.line_index.line_of(call_span.start);

        // 1. Parameter value rules (`hi: int >= lo`, `p: Percent`).
        for (idx, p) in callee_hir.params.iter().enumerate() {
            if self.terminated {
                break;
            }
            if let Some(ref rule) = p.rule
                && let Some(&(mir_id, by_ptr)) = self.hir_local_map.get(&p.local_id)
            {
                let ty = lower_type(&p.ty);
                let place = if by_ptr {
                    Place::deref(mir_id, ty.clone())
                } else {
                    Place::local(mir_id, ty.clone())
                };
                let msg = self.build_param_rule_message(p, &place, &ty, rule, callee_hir);
                self.emit_rule_check(
                    Operand::Copy(place),
                    &ty,
                    rule,
                    msg,
                    AssertOrigin::CallerReq {
                        callee: callee_id,
                        req_span: rule.span,
                    },
                    false,
                    false,
                    call_span,
                    callee_hir,
                );
            }
            // 2. Parameter element rules (`xs: []CodeLen`): skip if caller arg already has same rule!
            if let Some(ref erule) = p.elem_rule
                && let Some(arg_hir) = hir_args.get(idx)
                && self.expr_elem_rule(&arg_hir.value, caller_hir_fn).as_ref() != Some(erule)
                && let Some(&(mir_id, by_ptr)) = self.hir_local_map.get(&p.local_id)
            {
                let ty = lower_type(&p.ty);
                let place = if by_ptr {
                    Place::deref(mir_id, ty.clone())
                } else {
                    Place::local(mir_id, ty.clone())
                };
                self.emit_collection_elem_rule_loop(&place, erule, call_span, callee_hir);
            }
        }

        // 3. Top `assert(...)` caller requirements (plus top ghosts needed by them).
        if has_top_assert {
            self.emit_call_site_top_asserts(callee_id, callee_hir, top_stmts, call_span);
        }

        self.hir_local_map = saved_map;
        self.self_local = saved_self;
        self.in_contract_emit = prev_in;
        self.current_span = saved_span;
        self.current_line = saved_line;
    }

    fn emit_call_site_top_asserts(
        &mut self,
        callee_id: FnId,
        callee_hir: &HirFn,
        top_stmts: &[HirStmt],
        call_span: Span,
    ) {
        for stmt in top_stmts {
            if self.terminated {
                break;
            }
            match &stmt.kind {
                HirStmtKind::LocalDecl { local, value, .. } => {
                    let info = &callee_hir.locals[local.0];
                    let ty = lower_type(&info.ty);
                    let tmp = self.alloc_temp(ty.clone());
                    self.hir_local_map.insert(*local, (tmp, false));
                    self.lower_expr_into(value, Place::local(tmp, ty), callee_hir);
                }
                HirStmtKind::Assert {
                    is_test: false,
                    cond,
                } => {
                    let cond_op = self.lower_expr_operand(cond, callee_hir);
                    if !self.terminated {
                        let cond_text = self
                            .source
                            .get(cond.span.start..cond.span.end)
                            .unwrap_or("requirement")
                            .trim();
                        let msg = vec![MirPrintPart::Literal(format!(
                            "requirement failed: {cond_text}"
                        ))];
                        self.emit_check(
                            CheckKind::Assert,
                            call_span,
                            CheckFact::Assert {
                                cond: cond_op,
                                is_test: false,
                                message: msg,
                                walks_list: false,
                                origin: AssertOrigin::CallerReq {
                                    callee: callee_id,
                                    req_span: stmt.span,
                                },
                            },
                        );
                    }
                }
                _ => {}
            }
        }
    }

    fn build_callee_arg_binding(
        &mut self,
        callee_hir: &HirFn,
        recv_op: Option<&Operand>,
        arg_ops: &[Operand],
    ) -> CalleeArgBinding {
        let mut local_map = std::collections::HashMap::new();
        for (idx, p) in callee_hir.params.iter().enumerate() {
            let Some(op) = arg_ops.get(idx) else {
                continue;
            };
            let base_ty = lower_type(&p.ty);
            let ty = if p.mutable {
                MirType::Ptr(Box::new(base_ty))
            } else {
                base_ty
            };
            let tmp = self.materialize_op_local(op, ty);
            local_map.insert(p.local_id, (tmp, p.mutable));
        }
        let self_local = if let (Some(owner), Some(recv), Some(rop)) =
            (callee_hir.owner, callee_hir.receiver, recv_op)
        {
            let owner_ty = match owner {
                TypeOwner::Struct(sid) => MirType::Struct(sid),
                TypeOwner::Enum(eid) => MirType::Enum(eid),
            };
            let self_ty = if recv.mutable {
                MirType::Ptr(Box::new(owner_ty.clone()))
            } else {
                owner_ty.clone()
            };
            let tmp = self.materialize_op_local(rop, self_ty);
            Some((tmp, recv.mutable, owner_ty))
        } else {
            None
        };
        CalleeArgBinding {
            local_map,
            self_local,
        }
    }

    fn materialize_op_local(&mut self, op: &Operand, ty: MirType) -> MirLocalId {
        if let Operand::Copy(p) | Operand::Move(p) = op
            && p.projections.is_empty()
            && let PlaceBase::Local(id) = p.base
        {
            return id;
        }
        let tmp = self.alloc_temp_no_drop(ty.clone());
        self.emit_assign(Place::local(tmp, ty), Rvalue::Use(op.clone()));
        tmp
    }

    /// Emits return-rule checks right before `return` (`CNT-02` direct/element, `CNT-03` Result/Option).
    pub(super) fn emit_return_rule_check(
        &mut self,
        ret_op: &Operand,
        ret_expr: Option<&HirExpr>,
        ret_span: Span,
        hir_fn: &HirFn,
    ) {
        let Some(ref ret_rule) = hir_fn.return_rule else {
            return;
        };
        let saved_span = self.current_span;
        let saved_line = self.current_line;
        self.current_span = ret_span;
        self.current_line = self.line_index.line_of(ret_span.start);

        match ret_rule {
            HirReturnRule::Value(rule) => {
                let ty = self.return_type.clone();
                let msg = vec![
                    MirPrintPart::Literal(format!("rule failed: {} (result = ", rule.text)),
                    MirPrintPart::Value {
                        operand: ret_op.clone(),
                        ty: ty.clone(),
                        debug_label: None,
                    },
                    MirPrintPart::Literal(")".to_string()),
                ];
                self.emit_rule_check(
                    ret_op.clone(),
                    &ty,
                    rule,
                    msg,
                    AssertOrigin::CalleePromise {
                        promise_span: rule.span,
                    },
                    false,
                    false,
                    ret_span,
                    hir_fn,
                );
            }
            HirReturnRule::ResultOk(rule) => {
                if let MirType::Result { ok, .. } = self.return_type.clone() {
                    self.emit_tagged_return_rule(
                        ret_op,
                        &ok,
                        0,
                        PayloadKind::ResultOk,
                        rule,
                        ret_span,
                        hir_fn,
                    );
                }
            }
            HirReturnRule::OptionSome(rule) => {
                if let MirType::Option(inner) = self.return_type.clone() {
                    self.emit_tagged_return_rule(
                        ret_op,
                        &inner,
                        1,
                        PayloadKind::OptionSome,
                        rule,
                        ret_span,
                        hir_fn,
                    );
                }
            }
            HirReturnRule::Elem(rule) => {
                let already_checked = ret_expr
                    .and_then(|e| self.expr_elem_rule(e, hir_fn))
                    .as_ref()
                    == Some(rule);
                if !already_checked {
                    let ret_ty = self.return_type.clone();
                    let tmp = self.materialize_op_local(ret_op, ret_ty.clone());
                    let place = Place::local(tmp, ret_ty);
                    self.emit_collection_elem_rule_loop(&place, rule, ret_span, hir_fn);
                }
            }
        }

        self.current_span = saved_span;
        self.current_line = saved_line;
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_tagged_return_rule(
        &mut self,
        ret_op: &Operand,
        payload_ty: &MirType,
        match_tag: i128,
        payload_kind: PayloadKind,
        rule: &HirRule,
        ret_span: Span,
        hir_fn: &HirFn,
    ) {
        let ret_ty = self.return_type.clone();
        let ret_local = self.materialize_op_local(ret_op, ret_ty.clone());
        let ret_place = Place::local(ret_local, ret_ty);
        let tag_id = self.alloc_temp(MirType::Int(IntKind::I32));
        self.emit_assign(
            Place::local(tag_id, MirType::Int(IntKind::I32)),
            Rvalue::ReadTag(ret_place.clone()),
        );
        let is_match = self.alloc_temp(MirType::Bool);
        self.emit_assign(
            Place::local(is_match, MirType::Bool),
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(Place::local(tag_id, MirType::Int(IntKind::I32))),
                rhs: Operand::ConstInt(match_tag, IntKind::I32),
                operand_ty: MirType::Int(IntKind::I32),
                result_ty: MirType::Bool,
            },
        );
        let check_bb = self.new_block();
        let join_bb = self.new_block();
        self.terminate_branch(
            Operand::Copy(Place::local(is_match, MirType::Bool)),
            check_bb,
            join_bb,
        );

        self.switch_to(check_bb);
        let val_id = self.alloc_temp_no_drop(payload_ty.clone());
        self.emit_assign(
            Place::local(val_id, payload_ty.clone()),
            Rvalue::ReadPayload {
                place: ret_place,
                kind: payload_kind,
                field_idx: 0,
                move_out: false,
            },
        );
        let val_op = Operand::Copy(Place::local(val_id, payload_ty.clone()));
        let msg = vec![
            MirPrintPart::Literal(format!("rule failed: {} (result = ", rule.text)),
            MirPrintPart::Value {
                operand: val_op.clone(),
                ty: payload_ty.clone(),
                debug_label: None,
            },
            MirPrintPart::Literal(")".to_string()),
        ];
        self.emit_rule_check(
            val_op,
            payload_ty,
            rule,
            msg,
            AssertOrigin::CalleePromise {
                promise_span: rule.span,
            },
            false,
            false,
            ret_span,
            hir_fn,
        );
        if !self.terminated {
            self.terminate(Terminator::Goto(join_bb));
        }
        self.switch_to(join_bb);
    }

    /// Emits struct field rules and struct `assert(...)` / `test assert(...)` invariant checks (`CNT-06`).
    /// When `changed_fields` is `Some(indices)`, only checks rules/invariants touching those fields (incremental).
    pub(super) fn emit_struct_checks_for_place(
        &mut self,
        sid: StructId,
        struct_place: &Place,
        changed_fields: Option<&[usize]>,
        init_exprs: Option<&[(usize, HirExpr)]>,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let sdef = &self.hir_mod.structs[sid.0];
        if !sdef.has_rules {
            return;
        }
        let struct_ty = MirType::Struct(sid);
        let prev_in = self.in_contract_emit;
        self.in_contract_emit = true;
        let saved_self = self.self_local.clone();
        // Bind `self_local` to `struct_place` so `SelfRef.field` reads `struct_place.field`.
        let temp_self = self.bind_place_as_self(struct_place, struct_ty.clone());
        self.self_local = Some(temp_self);

        let saved_span = self.current_span;
        let saved_line = self.current_line;
        self.current_span = span;
        self.current_line = self.line_index.line_of(span.start);

        // 1. Field value rules and field element rules.
        for (f_idx, fdef) in sdef.fields.iter().enumerate() {
            if self.terminated {
                break;
            }
            let touched = match changed_fields {
                None => true,
                Some(chs) => {
                    chs.contains(&f_idx) || fdef.rule_deps.iter().any(|d| chs.contains(d))
                }
            };
            if !touched {
                continue;
            }
            let f_ty = lower_type(&fdef.ty);
            let f_place = Self::field_place(struct_place, sid, f_idx, f_ty.clone());
            if let Some(ref rule) = fdef.rule {
                let msg = self.build_struct_field_rule_message(
                    sid,
                    struct_place,
                    f_idx,
                    rule,
                    &fdef.rule_deps,
                );
                self.emit_rule_check(
                    Operand::Copy(f_place.clone()),
                    &f_ty,
                    rule,
                    msg,
                    AssertOrigin::StructInvariant {
                        struct_id: sid,
                        rule_span: rule.span,
                    },
                    false,
                    false,
                    span,
                    hir_fn,
                );
            }
            if let Some(ref erule) = fdef.elem_rule {
                let already_ruled = init_exprs
                    .and_then(|inits| inits.iter().find(|(i, _)| *i == f_idx))
                    .and_then(|(_, e)| self.expr_elem_rule(e, hir_fn))
                    .as_ref()
                    == Some(erule);
                if !already_ruled {
                    self.emit_collection_elem_rule_loop(&f_place, erule, span, hir_fn);
                }
            }
        }

        // 2. Whole-struct `assert(...)` and `test assert(...)` invariants.
        self.emit_struct_inv_checks(sid, struct_place, changed_fields, span, hir_fn);

        self.self_local = saved_self;
        self.in_contract_emit = prev_in;
        self.current_span = saved_span;
        self.current_line = saved_line;
    }

    fn emit_struct_inv_checks(
        &mut self,
        sid: StructId,
        struct_place: &Place,
        changed_fields: Option<&[usize]>,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let sdef = &self.hir_mod.structs[sid.0];
        for inv in &sdef.invariants {
            if self.terminated {
                break;
            }
            let touched = match changed_fields {
                None => true,
                Some(chs) => {
                    inv.referenced_fields.is_empty()
                        || inv.referenced_fields.iter().any(|r| chs.contains(r))
                }
            };
            if !touched {
                continue;
            }
            if inv.is_test {
                let test_entry_bb = self.new_block();
                let after_bb = self.new_block();
                self.terminate(Terminator::Goto(test_entry_bb));
                self.switch_to(test_entry_bb);
                let cond_op = self.lower_expr_operand(&inv.cond, hir_fn);
                if !self.terminated {
                    let msg = self.build_struct_inv_message(
                        sid,
                        struct_place,
                        &inv.text,
                        &inv.referenced_fields,
                    );
                    self.emit_check(
                        CheckKind::TestAssert,
                        span,
                        CheckFact::Assert {
                            cond: cond_op,
                            is_test: true,
                            message: msg,
                            walks_list: inv.walks_list,
                            origin: AssertOrigin::StructInvariant {
                                struct_id: sid,
                                rule_span: inv.span,
                            },
                        },
                    );
                    self.terminate(Terminator::Goto(after_bb));
                }
                self.test_assert_regions.push((test_entry_bb, after_bb));
                self.switch_to(after_bb);
            } else {
                let cond_op = self.lower_expr_operand(&inv.cond, hir_fn);
                if !self.terminated {
                    let msg = self.build_struct_inv_message(
                        sid,
                        struct_place,
                        &inv.text,
                        &inv.referenced_fields,
                    );
                    self.emit_check(
                        CheckKind::Assert,
                        span,
                        CheckFact::Assert {
                            cond: cond_op,
                            is_test: false,
                            message: msg,
                            walks_list: inv.walks_list,
                            origin: AssertOrigin::StructInvariant {
                                struct_id: sid,
                                rule_span: inv.span,
                            },
                        },
                    );
                }
            }
        }
    }

    fn bind_place_as_self(&mut self, place: &Place, struct_ty: MirType) -> (MirLocalId, bool, MirType) {
        if place.projections.is_empty() {
            match place.base {
                PlaceBase::Local(id) => return (id, false, struct_ty),
                PlaceBase::Deref(id) => return (id, true, struct_ty),
                PlaceBase::Global(_) => {}
            }
        }
        let ptr_ty = MirType::Ptr(Box::new(struct_ty.clone()));
        let ptr_tmp = self.alloc_temp_no_drop(ptr_ty.clone());
        self.emit_assign(Place::local(ptr_tmp, ptr_ty), Rvalue::Use(Operand::AddrOf(place.clone())));
        (ptr_tmp, true, struct_ty)
    }

    fn field_place(base: &Place, sid: StructId, field_idx: usize, field_ty: MirType) -> Place {
        let mut p = base.clone();
        p.projections.push(Projection::Field {
            struct_id: sid,
            field_idx,
            field_ty: field_ty.clone(),
        });
        p.ty = field_ty;
        p
    }

    fn build_struct_field_rule_message(
        &self,
        sid: StructId,
        struct_place: &Place,
        field_idx: usize,
        rule: &HirRule,
        deps: &[usize],
    ) -> Vec<MirPrintPart> {
        let sdef = &self.hir_mod.structs[sid.0];
        let mut shown_indices: Vec<usize> = deps.to_vec();
        if !shown_indices.contains(&field_idx) {
            shown_indices.push(field_idx);
        }
        shown_indices.sort_unstable();
        self.build_struct_inv_message(sid, struct_place, &rule.text, &shown_indices)
            .into_iter()
            .collect::<Vec<_>>()
            .tap_if_empty(|| {
                let fdef = &sdef.fields[field_idx];
                vec![MirPrintPart::Literal(format!("rule failed: {} ({})", rule.text, fdef.name))]
            })
    }

    fn build_struct_inv_message(
        &self,
        sid: StructId,
        struct_place: &Place,
        rule_text: &str,
        field_indices: &[usize],
    ) -> Vec<MirPrintPart> {
        let sdef = &self.hir_mod.structs[sid.0];
        let scalar_fields: Vec<usize> = field_indices
            .iter()
            .copied()
            .filter(|&i| {
                sdef.fields
                    .get(i)
                    .is_some_and(|f| matches!(f.ty, Type::Int(_) | Type::Bool))
            })
            .collect();
        if scalar_fields.is_empty() {
            return vec![MirPrintPart::Literal(format!("rule failed: {rule_text}"))];
        }
        let mut parts = vec![MirPrintPart::Literal(format!("rule failed: {rule_text} ("))];
        for (pos, idx) in scalar_fields.into_iter().enumerate() {
            let fdef = &sdef.fields[idx];
            let f_ty = lower_type(&fdef.ty);
            let f_place = Self::field_place(struct_place, sid, idx, f_ty.clone());
            let prefix = if pos == 0 {
                format!("{} = ", fdef.name)
            } else {
                format!(", {} = ", fdef.name)
            };
            parts.push(MirPrintPart::Literal(prefix));
            parts.push(MirPrintPart::Value {
                operand: Operand::Copy(f_place),
                ty: f_ty,
                debug_label: None,
            });
        }
        parts.push(MirPrintPart::Literal(")".to_string()));
        parts
    }

    fn build_param_rule_message(
        &self,
        p: &proto_sema::hir::HirParam,
        place: &Place,
        ty: &MirType,
        rule: &HirRule,
        _callee: &HirFn,
    ) -> Vec<MirPrintPart> {
        if matches!(ty, MirType::Int(_) | MirType::Bool) {
            vec![
                MirPrintPart::Literal(format!("rule failed: {} ({} = ", rule.text, p.name)),
                MirPrintPart::Value {
                    operand: Operand::Copy(place.clone()),
                    ty: ty.clone(),
                    debug_label: None,
                },
                MirPrintPart::Literal(")".to_string()),
            ]
        } else {
            vec![MirPrintPart::Literal(format!("rule failed: {}", rule.text))]
        }
    }

    /// Emits prover-only `EntryAssume` checks for all field rules of `struct_place`.
    pub(super) fn emit_struct_field_assumes(&mut self, sid: StructId, struct_place: &Place, hir_fn: &HirFn) {
        if self.in_contract_emit {
            return;
        }
        let sdef = &self.hir_mod.structs[sid.0];
        if !sdef.fields.iter().any(|f| f.rule.is_some()) {
            return;
        }
        let prev = self.in_contract_emit;
        self.in_contract_emit = true;
        let struct_ty = MirType::Struct(sid);
        let saved_self = self.self_local.clone();
        self.self_local = Some(self.bind_place_as_self(struct_place, struct_ty));
        for (f_idx, fdef) in sdef.fields.iter().enumerate() {
            if let Some(ref rule) = fdef.rule {
                let f_ty = lower_type(&fdef.ty);
                let f_place = Self::field_place(struct_place, sid, f_idx, f_ty.clone());
                self.emit_rule_check(
                    Operand::Copy(f_place),
                    &f_ty,
                    rule,
                    Vec::new(),
                    AssertOrigin::EntryAssume,
                    false,
                    false,
                    self.current_span,
                    hir_fn,
                );
            }
        }
        self.self_local = saved_self;
        self.in_contract_emit = prev;
    }

    /// Emits a loop checking every element of `coll_place` against `rule` (`walks_list = true`).
    pub(super) fn emit_collection_elem_rule_loop(
        &mut self,
        coll_place: &Place,
        rule: &HirRule,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let (container, len_container, elem_ty) = match &coll_place.ty {
            MirType::Array { len, elem } => (
                IndexContainer::FixedArray(*len),
                LenContainer::FixedArray(*len),
                (**elem).clone(),
            ),
            MirType::View { elem } => (IndexContainer::View, LenContainer::View, (**elem).clone()),
            MirType::List { elem } => (IndexContainer::List, LenContainer::List, (**elem).clone()),
            _ => return,
        };
        let int_ty = MirType::Int(IntKind::Int);
        let len_id = self.alloc_temp(int_ty.clone());
        self.emit_assign(
            Place::local(len_id, int_ty.clone()),
            Rvalue::Len {
                place: coll_place.clone(),
                container: len_container,
            },
        );
        let idx_id = self.alloc_temp(int_ty.clone());
        self.emit_assign(
            Place::local(idx_id, int_ty.clone()),
            Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
        );

        let header_bb = self.new_block();
        let body_bb = self.new_block();
        let exit_bb = self.new_block();
        self.terminate(Terminator::Goto(header_bb));

        self.switch_to(header_bb);
        let cond_id = self.alloc_temp(MirType::Bool);
        self.emit_assign(
            Place::local(cond_id, MirType::Bool),
            Rvalue::Binary {
                op: BinaryOp::Lt,
                lhs: Operand::Copy(Place::local(idx_id, int_ty.clone())),
                rhs: Operand::Copy(Place::local(len_id, int_ty.clone())),
                operand_ty: int_ty.clone(),
                result_ty: MirType::Bool,
            },
        );
        self.terminate_branch(
            Operand::Copy(Place::local(cond_id, MirType::Bool)),
            body_bb,
            exit_bb,
        );

        self.switch_to(body_bb);
        let mut elem_place = coll_place.clone();
        elem_place.projections.push(Projection::Index {
            index: Operand::Copy(Place::local(idx_id, int_ty.clone())),
            elem_ty: elem_ty.clone(),
            container,
        });
        elem_place.ty = elem_ty.clone();
        let elem_val = self.alloc_temp_no_drop(elem_ty.clone());
        self.emit_assign(
            Place::local(elem_val, elem_ty.clone()),
            Rvalue::Use(Operand::Copy(elem_place)),
        );
        let val_op = Operand::Copy(Place::local(elem_val, elem_ty.clone()));
        let msg = vec![
            MirPrintPart::Literal(format!("rule failed: {} (elem = ", rule.text)),
            MirPrintPart::Value {
                operand: val_op.clone(),
                ty: elem_ty.clone(),
                debug_label: None,
            },
            MirPrintPart::Literal(")".to_string()),
        ];
        self.emit_rule_check(
            val_op,
            &elem_ty,
            rule,
            msg,
            AssertOrigin::ElemRule {
                rule_span: rule.span,
            },
            true,
            false,
            span,
            hir_fn,
        );
        if !self.terminated {
            self.emit_assign(
                Place::local(idx_id, int_ty.clone()),
                Rvalue::Binary {
                    op: BinaryOp::Add,
                    lhs: Operand::Copy(Place::local(idx_id, int_ty.clone())),
                    rhs: Operand::ConstInt(1, IntKind::Int),
                    operand_ty: int_ty,
                    result_ty: MirType::Int(IntKind::Int),
                },
            );
            self.terminate(Terminator::Goto(header_bb));
        }
        self.switch_to(exit_bb);
    }

    /// Emits a single O(1) element-rule check (for `xs.push(v)`, `xs.try_push(v)`, `xs[i] = v`).
    pub(super) fn emit_elem_rule_check_single(
        &mut self,
        val_op: &Operand,
        elem_ty: &MirType,
        rule: &HirRule,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let msg = vec![
            MirPrintPart::Literal(format!("rule failed: {} (elem = ", rule.text)),
            MirPrintPart::Value {
                operand: val_op.clone(),
                ty: elem_ty.clone(),
                debug_label: None,
            },
            MirPrintPart::Literal(")".to_string()),
        ];
        self.emit_rule_check(
            val_op.clone(),
            elem_ty,
            rule,
            msg,
            AssertOrigin::ElemRule {
                rule_span: rule.span,
            },
            false,
            false,
            span,
            hir_fn,
        );
    }

    /// Emits a prover-only `EntryAssume` when reading an element from a ruled collection (`xs[i]`).
    pub(super) fn emit_elem_rule_assume(
        &mut self,
        val_op: Operand,
        elem_ty: &MirType,
        rule: &HirRule,
        hir_fn: &HirFn,
    ) {
        self.emit_rule_check(
            val_op,
            elem_ty,
            rule,
            Vec::new(),
            AssertOrigin::EntryAssume,
            false,
            false,
            self.current_span,
            hir_fn,
        );
    }

    /// Returns the element rule attached to a collection expression (if any).
    pub(super) fn expr_elem_rule(&self, expr: &HirExpr, hir_fn: &HirFn) -> Option<HirRule> {
        match &expr.kind {
            HirExprKind::ListZero { elem_rule, .. } | HirExprKind::ArrayZero { elem_rule, .. } => {
                elem_rule.as_deref().cloned()
            }
            HirExprKind::Local(lid) => hir_fn.locals.get(lid.0).and_then(|l| l.elem_rule.clone()),
            HirExprKind::Field {
                object,
                field: HirField::StructField(f_idx),
            } => {
                if let Type::Struct(sid) = object.ty {
                    self.hir_mod
                        .structs
                        .get(sid.0)
                        .and_then(|s| s.fields.get(*f_idx))
                        .and_then(|f| f.elem_rule.clone())
                } else {
                    None
                }
            }
            HirExprKind::Call { callee, .. } => {
                match self
                    .hir_mod
                    .functions
                    .get(callee.0)
                    .and_then(|f| f.return_rule.as_ref())
                {
                    Some(HirReturnRule::Elem(r)) => Some(r.clone()),
                    _ => None,
                }
            }
            HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::Slice { object: inner, .. } => self.expr_elem_rule(inner, hir_fn),
            _ => None,
        }
    }

    /// Scans a `pub mut self` method body to find which struct fields of `self` are mutated
    /// (for incremental `CNT-06` exit invariant checks). Returns `None` if whole `self` is mutated.
    pub(super) fn collect_mutated_self_fields(body: &HirBlock, sid: StructId) -> Option<Vec<usize>> {
        let mut fields = Vec::new();
        if !scan_block_self_writes(body, sid, &mut fields) {
            return None;
        }
        Some(fields)
    }
}

fn scan_block_self_writes(block: &HirBlock, sid: StructId, out: &mut Vec<usize>) -> bool {
    for stmt in &block.stmts {
        if !scan_stmt_self_writes(stmt, sid, out) {
            return false;
        }
    }
    true
}

fn scan_stmt_self_writes(stmt: &HirStmt, sid: StructId, out: &mut Vec<usize>) -> bool {
    match &stmt.kind {
        HirStmtKind::Assign { target, .. } => record_self_target_write(target, sid, out),
        HirStmtKind::Expr(e) | HirStmtKind::LocalDecl { value: e, .. } => {
            scan_expr_self_writes(e, sid, out)
        }
        HirStmtKind::If {
            branches,
            else_block,
        } => {
            for b in branches {
                if !scan_block_self_writes(&b.body, sid, out) {
                    return false;
                }
            }
            else_block
                .as_ref()
                .is_none_or(|eb| scan_block_self_writes(eb, sid, out))
        }
        HirStmtKind::For { body, .. }
        | HirStmtKind::Defer(body)
        | HirStmtKind::With { body, .. }
        | HirStmtKind::WithContext { body, .. } => scan_block_self_writes(body, sid, out),
        HirStmtKind::Switch(sw) => sw
            .cases
            .iter()
            .all(|c| scan_block_self_writes(&c.body, sid, out)),
        _ => true,
    }
}

fn scan_expr_self_writes(expr: &HirExpr, sid: StructId, out: &mut Vec<usize>) -> bool {
    match &expr.kind {
        HirExprKind::MethodCall {
            receiver,
            method,
            args,
        } => {
            let mutates_recv = matches!(
                method,
                HirMethod::ListPush
                    | HirMethod::ListTryPush
                    | HirMethod::ListPop
                    | HirMethod::ListClear
                    | HirMethod::ListTruncate
                    | HirMethod::ListReserve
                    | HirMethod::ListTryReserve
                    | HirMethod::User(_)
            );
            if mutates_recv && !record_self_target_write(receiver, sid, out) {
                return false;
            }
            args.iter()
                .all(|a| !a.mutable || record_self_target_write(&a.value, sid, out))
        }
        HirExprKind::Call { args, .. } | HirExprKind::CallIndirect { args, .. } => args
            .iter()
            .all(|a| !a.mutable || record_self_target_write(&a.value, sid, out)),
        _ => true,
    }
}

fn record_self_target_write(target: &HirExpr, sid: StructId, out: &mut Vec<usize>) -> bool {
    match &target.kind {
        HirExprKind::SelfRef => false, // whole `self` mutated -> re-check all invariants
        HirExprKind::Field {
            object,
            field: HirField::StructField(f_idx),
        } if matches!(object.kind, HirExprKind::SelfRef) && object.ty == Type::Struct(sid) => {
            if !out.contains(f_idx) {
                out.push(*f_idx);
            }
            true
        }
        HirExprKind::Field { object, .. } | HirExprKind::Index { object, .. } => {
            record_self_target_write(object, sid, out)
        }
        _ => true,
    }
}

struct CalleeArgBinding {
    local_map: std::collections::HashMap<proto_sema::LocalId, (MirLocalId, bool)>,
    self_local: Option<(MirLocalId, bool, MirType)>,
}

trait VecTapExt<T> {
    fn tap_if_empty(self, f: impl FnOnce() -> Self) -> Self;
}

impl<T> VecTapExt<T> for Vec<T> {
    fn tap_if_empty(self, f: impl FnOnce() -> Self) -> Self {
        if self.is_empty() { f() } else { self }
    }
}
