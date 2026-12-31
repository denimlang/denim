//! Lowering contracts into MIR `Check` statements,
//! entry assumptions, and function-value requirement wrappers.

mod dirty;
pub(in crate::lower) mod elems;
pub(super) mod forall;
pub(super) mod structs;
mod wrappers;

use denim_sema::hir::{
    HirCallArg, HirExpr, HirExprKind, HirField, HirFn, HirReturnRule, HirRule, HirRuleKind,
    HirStmt, HirStmtKind,
};
use denim_sema::{BinaryOp, FnId, IntKind, Span, Type, TypeOwner};

use crate::ir::{
    AssertOrigin, CheckFact, CheckKind, LenContainer, MirLocalId, MirPrintPart, MirType, Operand,
    PayloadKind, Place, PlaceBase, Projection, Rvalue, Terminator,
};

use super::FnBuilder;

/// A named scalar runtime value `(name, operand, ty)` printed in `rule failed: ... (...)`.
pub(super) type RuleMsgValue = (String, Operand, MirType);

impl FnBuilder<'_, '_> {
    /// Evaluates a `HirRule` against `val_op` (of type `val_ty`) into a `bool` operand.
    /// Uses short-circuit `Branch` for `Range` so both `denim-prove` and `denim-cgen` handle it cleanly.
    pub(super) fn eval_rule_cond(
        &mut self,
        val_op: Operand,
        val_ty: &MirType,
        rule: &HirRule,
        hir_fn: &HirFn,
    ) -> Operand {
        let cond_name = Some(format_rule_cond_name(
            self.operand_source_name(&val_op),
            &rule.text,
        ));
        match &rule.kind {
            HirRuleKind::Cmp { op, rhs } => {
                let rhs_op = self.lower_expr_operand(rhs, hir_fn);
                if self.terminated {
                    return Operand::ConstBool(true);
                }
                let cond_id = self.alloc_temp_named(MirType::Bool, cond_name);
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
                let c2_id = self.alloc_temp(MirType::Bool);
                let hi_op_kind = if *inclusive {
                    BinaryOp::LtEq
                } else {
                    BinaryOp::Lt
                };
                self.emit_assign(
                    Place::local(c2_id, MirType::Bool),
                    Rvalue::Binary {
                        op: hi_op_kind,
                        lhs: val_op,
                        rhs: hi_op,
                        operand_ty: val_ty.clone(),
                        result_ty: MirType::Bool,
                    },
                );
                let res_id = self.alloc_temp_named(MirType::Bool, cond_name);
                self.emit_assign(
                    Place::local(res_id, MirType::Bool),
                    Rvalue::Binary {
                        op: BinaryOp::And,
                        lhs: Operand::Copy(Place::local(c1_id, MirType::Bool)),
                        rhs: Operand::Copy(Place::local(c2_id, MirType::Bool)),
                        operand_ty: MirType::Bool,
                        result_ty: MirType::Bool,
                    },
                );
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

    fn emit_receiver_entry_assumes(&mut self, hir_fn: &HirFn) {
        let Some((owner, (self_id, is_mut, self_ty))) = hir_fn.owner.zip(self.self_local.clone())
        else {
            return;
        };
        let self_place = if is_mut {
            Place::deref(self_id, self_ty.clone())
        } else {
            Place::local(self_id, self_ty.clone())
        };
        match owner {
            TypeOwner::Struct(sid) => self.emit_struct_entry_assumes(sid, &self_place, hir_fn),
            TypeOwner::Distinct(did) => {
                let d = &self.hir_mod.distincts[did.0];
                if let Some(rule) = d.rule.clone() {
                    self.emit_elem_rule_assume(
                        Operand::Copy(self_place.clone()),
                        &self_ty,
                        &rule,
                        hir_fn,
                    );
                }
                if let denim_sema::Type::Struct(sid) = d.repr_ty.peel_alias() {
                    self.emit_struct_entry_assumes(*sid, &self_place, hir_fn);
                }
            }
            TypeOwner::Enum(_)
            | TypeOwner::BuiltinString
            | TypeOwner::BuiltinAlloc
            | TypeOwner::BuiltinBytes
            | TypeOwner::BuiltinInt(_) => {}
        }
    }

    /// Emits prover-only `EntryAssume` checks at function entry for parameter rules and
    /// `self` struct field rules.
    pub(super) fn emit_param_and_receiver_entry_assumes(&mut self, hir_fn: &HirFn) {
        // 1. Parameter rules (`hi: int >= lo`, `p: Percent`) and struct parameter rules.
        for p in &hir_fn.params {
            let Some(&(mir_id, by_ptr)) = self.hir_local_map.get(&p.local_id) else {
                continue;
            };
            let ty = self.lower_ty(&p.ty);
            let place = if by_ptr {
                Place::deref(mir_id, ty.clone())
            } else {
                Place::local(mir_id, ty.clone())
            };
            self.written_reqs.push(p.span);
            let saved_span = std::mem::replace(&mut self.current_span, p.span);
            if let Some(ref rule) = p.rule {
                self.emit_rule_check(
                    Operand::Copy(place.clone()),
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
            match p.ty.peel_alias() {
                denim_sema::Type::Struct(sid) => {
                    self.emit_struct_entry_assumes(*sid, &place, hir_fn);
                }
                denim_sema::Type::Distinct(did) => {
                    if let denim_sema::Type::Struct(sid) =
                        self.hir_mod.distincts[did.0].repr_ty.peel_alias()
                    {
                        self.emit_struct_entry_assumes(*sid, &place, hir_fn);
                    }
                }
                _ => {}
            }
            self.current_span = saved_span;
        }

        // 2. Method receiver rules (`self: Range` or ruled `distinct` receiver).
        self.emit_receiver_entry_assumes(hir_fn);
    }

    /// Emits prover-only `EntryAssume` checks inside the function body scope for leading top
    /// `assert(...)` caller requirements (plus top ghosts they use).
    pub(super) fn emit_top_req_entry_assumes(&mut self, hir_fn: &HirFn) {
        let top_stmts = &hir_fn.body.stmts[..hir_fn.top_stmt_count.min(hir_fn.body.stmts.len())];
        let has_top_req = top_stmts
            .iter()
            .any(|s| matches!(s.kind, HirStmtKind::Assert { is_test: false, .. }));
        if !has_top_req || hir_fn.checks_its_own_requirements() {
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
                    if self.try_register_forall_assert(cond, hir_fn) {
                        continue;
                    }
                    self.written_reqs.push(stmt.span);
                    let spec = super::conds::AssertSpec {
                        prefix: "requirement failed",
                        kind: CheckKind::Assert,
                        is_test: false,
                        walks_list: false,
                        origin: AssertOrigin::EntryAssume,
                        check_span: stmt.span,
                        use_part_span: false,
                        emit_message: false,
                        strip_self: false,
                        fallback_text: "requirement",
                    };
                    self.lower_assert_cond(cond, &spec, hir_fn);
                }
                _ => {}
            }
        }
    }

    /// Emits caller-side requirement checks (param rules, element rules, and top `assert`s)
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
        self.emit_call_site_requirements_inner(
            callee_id,
            recv_op,
            arg_ops,
            Some(hir_args),
            call_span,
            false,
            caller_hir_fn,
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub(self) fn emit_call_site_requirements_inner(
        &mut self,
        callee_id: FnId,
        recv_op: Option<&Operand>,
        arg_ops: &[Operand],
        hir_args: Option<&[HirCallArg]>,
        call_span: Span,
        blame_req_span: bool,
        _caller_hir_fn: &HirFn,
    ) {
        if !self.fn_has_requirements(callee_id) {
            return;
        }
        let callee_hir = &self.hir_mod.functions[callee_id.0];
        let top_stmts =
            &callee_hir.body.stmts[..callee_hir.top_stmt_count.min(callee_hir.body.stmts.len())];
        let has_top_assert = !callee_hir.checks_its_own_requirements()
            && top_stmts
                .iter()
                .any(|s| matches!(s.kind, HirStmtKind::Assert { is_test: false, .. }));

        // Bind caller argument operands to temp/existing locals for callee parameter substitution.
        let binding = self.build_callee_arg_binding(callee_hir, recv_op, arg_ops);

        let prev_in = self.in_contract_emit;
        self.in_contract_emit = true;
        let saved_map = std::mem::replace(&mut self.hir_local_map, binding.local_map);
        let saved_place_map = std::mem::replace(&mut self.contract_place_map, binding.place_map);
        let saved_self = std::mem::replace(&mut self.self_local, binding.self_local);
        let saved_self_override =
            std::mem::replace(&mut self.self_place_override, binding.self_place_override);
        let saved_span = self.current_span;
        let saved_line = self.current_line;
        self.current_span = call_span;
        self.current_line = self.line_index.line_of(call_span.start);

        // 1. Parameter value rules (`hi: int >= lo`, `p: Percent`).
        for (idx, p) in callee_hir.params.iter().enumerate() {
            if self.terminated {
                break;
            }
            let ty = self.lower_ty(&p.ty);
            if let Some(ref rule) = p.rule
                && let Some(place) = self.resolve_hir_local_place(p.local_id, ty.clone())
            {
                let check_span = if blame_req_span { rule.span } else { call_span };
                let msg = self.build_rule_message(
                    &p.name,
                    Operand::Copy(place.clone()),
                    &ty,
                    rule,
                    callee_hir,
                );
                self.emit_rule_check(
                    Operand::Copy(place),
                    &ty,
                    rule,
                    msg,
                    AssertOrigin::CallerReq {
                        callee: callee_id,
                        req_span: rule.span,
                        inferred: false,
                    },
                    false,
                    false,
                    check_span,
                    callee_hir,
                );
            }
            // 2. Parameter element rules (`xs: []CodeLen`): skip only if caller arg is guaranteed to carry same rule.
            if let Some(ref erule) = p.elem_rule {
                let wanted_mir = self.lower_fn_elem_rule(erule, callee_hir);
                let arg_hir = hir_args.and_then(|args| args.get(idx));
                let already_ruled = wanted_mir.as_ref().zip(arg_hir).is_some_and(|(w, a)| {
                    self.expr_has_same_mir_elem_rule_with_map(&a.value, w, &saved_map)
                });
                if !already_ruled && let Some(place) = self.resolve_hir_local_place(p.local_id, ty)
                {
                    let check_span = if blame_req_span {
                        erule.span
                    } else {
                        call_span
                    };
                    self.emit_collection_elem_rule_loop(&place, erule, check_span, callee_hir);
                }
            }
        }

        // 3. Top `assert(...)` caller requirements (plus top ghosts needed by them).
        if has_top_assert {
            self.emit_call_site_top_asserts(
                callee_id,
                callee_hir,
                top_stmts,
                call_span,
                blame_req_span,
            );
        }

        self.hir_local_map = saved_map;
        self.contract_place_map = saved_place_map;
        self.self_local = saved_self;
        self.self_place_override = saved_self_override;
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
        blame_req_span: bool,
    ) {
        for stmt in top_stmts {
            if self.terminated {
                break;
            }
            match &stmt.kind {
                HirStmtKind::LocalDecl { local, value, .. } => {
                    let info = &callee_hir.locals[local.0];
                    let ty = self.lower_ty(&info.ty);
                    let tmp = self.alloc_temp(ty.clone());
                    self.hir_local_map.insert(*local, (tmp, false));
                    self.lower_expr_into(value, Place::local(tmp, ty), callee_hir);
                }
                HirStmtKind::Assert {
                    is_test: false,
                    cond,
                } => {
                    let check_span = if blame_req_span { stmt.span } else { call_span };
                    let spec = super::conds::AssertSpec {
                        prefix: "requirement failed",
                        kind: CheckKind::Assert,
                        is_test: false,
                        walks_list: self.expr_walks_list(cond),
                        origin: AssertOrigin::CallerReq {
                            callee: callee_id,
                            req_span: stmt.span,
                            inferred: false,
                        },
                        check_span,
                        use_part_span: false,
                        emit_message: true,
                        strip_self: false,
                        fallback_text: "requirement",
                    };
                    self.lower_assert_cond(cond, &spec, callee_hir);
                }
                _ => {}
            }
        }
    }

    pub(super) fn expr_walks_list(&self, expr: &HirExpr) -> bool {
        let mut walks = false;
        denim_sema::hir_walk::walk_expr(expr, &mut |e| match &e.kind {
            HirExprKind::Call { callee, .. }
                if self
                    .hir_mod
                    .functions
                    .get(callee.0)
                    .is_some_and(|f| f.has_loop) =>
            {
                walks = true;
            }
            HirExprKind::MethodCall {
                method: denim_sema::hir::HirMethod::User(fid),
                ..
            } if self
                .hir_mod
                .functions
                .get(fid.0)
                .is_some_and(|f| f.has_loop) =>
            {
                walks = true;
            }
            _ => {}
        });
        walks
    }

    fn build_callee_arg_binding(
        &mut self,
        callee_hir: &HirFn,
        recv_op: Option<&Operand>,
        arg_ops: &[Operand],
    ) -> CalleeArgBinding {
        let mut local_map = std::collections::HashMap::new();
        let mut place_map = std::collections::HashMap::new();
        for (idx, p) in callee_hir.params.iter().enumerate() {
            let Some(op) = arg_ops.get(idx) else {
                continue;
            };
            let base_ty = self.lower_ty(&p.ty);
            let direct_place = if p.mutable {
                match op {
                    Operand::AddrOf(place) => Some(place),
                    _ => None,
                }
            } else {
                match op {
                    Operand::Copy(place) | Operand::Move(place) => Some(place),
                    _ => None,
                }
            };
            if let Some(place) = direct_place {
                if place.projections.is_empty() {
                    match place.base {
                        PlaceBase::Local(id) => {
                            local_map.insert(p.local_id, (id, false));
                            continue;
                        }
                        PlaceBase::Deref(id) => {
                            local_map.insert(p.local_id, (id, true));
                            continue;
                        }
                        PlaceBase::Global(_) => {}
                    }
                }
                place_map.insert(p.local_id, place.clone());
                continue;
            }
            let ty = if p.mutable {
                MirType::Ptr(Box::new(base_ty))
            } else {
                base_ty
            };
            let tmp = self.materialize_op_local(op, ty);
            if p.mutable
                && let Operand::AddrOf(place) = op
                && self.locals[tmp.0].elem_rule.is_none()
            {
                self.locals[tmp.0].elem_rule = self.place_mir_elem_rule(place);
            }
            local_map.insert(p.local_id, (tmp, p.mutable));
        }
        let mut self_local = None;
        let mut self_place_override = None;
        if let (Some(owner), Some(recv), Some(rop)) =
            (callee_hir.owner, callee_hir.receiver, recv_op)
        {
            let owner_ty = match owner {
                TypeOwner::Struct(sid) => MirType::Struct(sid),
                TypeOwner::Enum(eid) => MirType::Enum(eid),
                TypeOwner::Distinct(did) => self.lower_ty(&self.hir_mod.distincts[did.0].repr_ty),
                TypeOwner::BuiltinString => MirType::String,
                TypeOwner::BuiltinAlloc => MirType::Cap(denim_sema::CapKind::Alloc),
                TypeOwner::BuiltinBytes => MirType::View {
                    elem: Box::new(MirType::Int(IntKind::U8)),
                },
                TypeOwner::BuiltinInt(k) => MirType::Int(k),
            };
            let direct_place = if recv.mutable {
                match rop {
                    Operand::AddrOf(place) => Some(place),
                    _ => None,
                }
            } else {
                match rop {
                    Operand::Copy(place) | Operand::Move(place) => Some(place),
                    _ => None,
                }
            };
            if let Some(place) = direct_place {
                if place.projections.is_empty() {
                    match place.base {
                        PlaceBase::Local(id) => {
                            self_local = Some((id, false, owner_ty));
                        }
                        PlaceBase::Deref(id) => {
                            self_local = Some((id, true, owner_ty));
                        }
                        PlaceBase::Global(_) => {
                            self_place_override = Some(place.clone());
                        }
                    }
                } else {
                    self_place_override = Some(place.clone());
                }
            } else {
                let self_ty = if recv.mutable {
                    MirType::Ptr(Box::new(owner_ty.clone()))
                } else {
                    owner_ty.clone()
                };
                let tmp = self.materialize_op_local(rop, self_ty);
                self_local = Some((tmp, recv.mutable, owner_ty));
            }
        }
        CalleeArgBinding {
            local_map,
            place_map,
            self_local,
            self_place_override,
        }
    }

    fn materialize_op_local(&mut self, op: &Operand, ty: MirType) -> MirLocalId {
        if let Operand::Copy(p) | Operand::Move(p) = op
            && p.projections.is_empty()
            && let PlaceBase::Local(id) = p.base
        {
            return id;
        }
        if let Operand::AddrOf(p) = op
            && p.projections.is_empty()
            && let PlaceBase::Deref(id) = p.base
            && self.locals[id.0].ty == ty
        {
            return id;
        }
        let tmp = self.alloc_temp_no_drop(ty.clone());
        self.emit_assign(Place::local(tmp, ty), Rvalue::Use(op.clone()));
        tmp
    }

    pub(super) fn build_rule_message(
        &mut self,
        subject_name: &str,
        subject_op: Operand,
        subject_ty: &MirType,
        rule: &HirRule,
        hir_fn: &HirFn,
    ) -> Vec<MirPrintPart> {
        let mut values: Vec<RuleMsgValue> = Vec::new();
        if matches!(subject_ty, MirType::Int(_) | MirType::Bool) {
            values.push((subject_name.to_string(), subject_op, subject_ty.clone()));
        }
        self.collect_rule_ref_values(rule, hir_fn, &mut values);
        format_rule_failure_message(&rule.text, values)
    }

    pub(super) fn collect_rule_ref_values(
        &mut self,
        rule: &HirRule,
        hir_fn: &HirFn,
        out: &mut Vec<RuleMsgValue>,
    ) {
        let strip_self = !rule.text.contains("self.");
        match &rule.kind {
            HirRuleKind::Cmp { rhs, .. } => {
                self.collect_expr_ref_values(rhs, hir_fn, strip_self, out);
            }
            HirRuleKind::Range { lo, hi, .. } => {
                self.collect_expr_ref_values(lo, hir_fn, strip_self, out);
                self.collect_expr_ref_values(hi, hir_fn, strip_self, out);
            }
        }
    }

    pub(super) fn collect_expr_ref_values(
        &mut self,
        expr: &HirExpr,
        hir_fn: &HirFn,
        strip_self: bool,
        out: &mut Vec<RuleMsgValue>,
    ) {
        match &expr.kind {
            HirExprKind::Local(_) => {
                if matches!(expr.ty, Type::Int(_) | Type::Bool)
                    && let Some((name, place)) = self.resolve_pure_place(expr, hir_fn, strip_self)
                    && !name.is_empty()
                    && !out.iter().any(|(n, _, _)| n == &name)
                {
                    out.push((name, Operand::Copy(place), self.lower_ty(&expr.ty)));
                }
            }
            HirExprKind::Field {
                field: HirField::StructField(_),
                ..
            } => {
                if matches!(expr.ty, Type::Int(_) | Type::Bool)
                    && let Some((name, place)) = self.resolve_pure_place(expr, hir_fn, strip_self)
                    && !name.is_empty()
                    && !out.iter().any(|(n, _, _)| n == &name)
                {
                    out.push((name, Operand::Copy(place), self.lower_ty(&expr.ty)));
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::Len,
            } => {
                if let Some((obj_name, obj_place)) =
                    self.resolve_pure_place(object, hir_fn, strip_self)
                    && !obj_name.is_empty()
                {
                    let name = format!("{obj_name}.len");
                    if !out.iter().any(|(n, _, _)| n == &name)
                        && let Some(len_op) = self.eval_place_len_operand(&obj_place)
                    {
                        out.push((name, len_op, MirType::Int(IntKind::Int)));
                    }
                }
            }
            HirExprKind::Unary { expr: inner, .. }
            | HirExprKind::Widen { expr: inner, .. }
            | HirExprKind::Convert { expr: inner, .. } => {
                self.collect_expr_ref_values(inner, hir_fn, strip_self, out);
            }
            HirExprKind::Binary { lhs, rhs, .. } => {
                self.collect_expr_ref_values(lhs, hir_fn, strip_self, out);
                self.collect_expr_ref_values(rhs, hir_fn, strip_self, out);
            }
            HirExprKind::Call { args, .. } => {
                for a in args {
                    self.collect_expr_ref_values(&a.value, hir_fn, strip_self, out);
                }
            }
            HirExprKind::MethodCall { receiver, args, .. } => {
                self.collect_expr_ref_values(receiver, hir_fn, strip_self, out);
                for a in args {
                    self.collect_expr_ref_values(&a.value, hir_fn, strip_self, out);
                }
            }
            _ => {}
        }
    }

    pub(super) fn resolve_pure_place(
        &self,
        expr: &HirExpr,
        hir_fn: &HirFn,
        strip_self: bool,
    ) -> Option<(String, Place)> {
        match &expr.kind {
            HirExprKind::Local(lid) => {
                let name = hir_fn.locals.get(lid.0)?.name.clone();
                let ty = self.lower_ty(&expr.ty);
                let place = self.resolve_hir_local_place(*lid, ty)?;
                Some((name, place))
            }
            HirExprKind::SelfRef => {
                let place = self.resolve_self_place()?;
                let name = if strip_self {
                    String::new()
                } else {
                    "self".to_string()
                };
                Some((name, place))
            }
            HirExprKind::Field {
                object,
                field: HirField::StructField(f_idx),
            } => {
                let (mut base_name, mut place) =
                    self.resolve_pure_place(object, hir_fn, strip_self)?;
                let Type::Struct(sid) = object.ty else {
                    return None;
                };
                let fname = &self.hir_mod.structs.get(sid.0)?.fields.get(*f_idx)?.name;
                if !base_name.is_empty() {
                    base_name.push('.');
                }
                base_name.push_str(fname);
                let f_ty = self.lower_ty(&expr.ty);
                place.projections.push(Projection::Field {
                    struct_id: sid,
                    field_idx: *f_idx,
                    field_ty: f_ty.clone(),
                });
                place.ty = f_ty;
                Some((base_name, place))
            }
            HirExprKind::ArrayToView(inner) | HirExprKind::ListToView(inner) => {
                self.resolve_pure_place(inner, hir_fn, strip_self)
            }
            _ => None,
        }
    }

    fn eval_place_len_operand(&mut self, place: &Place) -> Option<Operand> {
        let container = match &place.ty {
            MirType::Array { len, .. } => {
                return Some(Operand::ConstInt(*len as i128, IntKind::Int));
            }
            MirType::View { .. } => LenContainer::View,
            MirType::List { .. } => LenContainer::List,
            MirType::String => LenContainer::String,
            _ => return None,
        };
        let int_ty = MirType::Int(IntKind::Int);
        let len_id = self.alloc_temp(int_ty.clone());
        self.emit_assign(
            Place::local(len_id, int_ty.clone()),
            Rvalue::Len {
                place: place.clone(),
                container,
            },
        );
        Some(Operand::Copy(Place::local(len_id, int_ty)))
    }

    /// Lowers a `return` expression together with its return-rule check.
    ///
    /// For direct `return Ok(inner)` / `return Some(inner)` under a `ResultOk`/`OptionSome` rule,
    /// checks the rule on `inner` *before* constructing `ResultOk`/`OptionSome` so the post-check
    /// bound propagates into the tagged variant's payload facts even when the check stays runtime.
    pub(super) fn lower_return_value_with_checks(
        &mut self,
        opt_expr: Option<&HirExpr>,
        ret_span: Span,
        hir_fn: &HirFn,
    ) -> Option<Operand> {
        if let (Some(expr), Some(ret_rule)) = (opt_expr, &hir_fn.return_rule) {
            match (ret_rule, &expr.kind, self.return_type.clone()) {
                (
                    HirReturnRule::ResultOk(rule),
                    HirExprKind::ResultOk(Some(inner)),
                    MirType::Result { ok, .. },
                ) if inner.ty != denim_sema::Type::Void => {
                    return self
                        .lower_checked_tagged_ctor(inner, &ok, rule, false, ret_span, hir_fn);
                }
                (
                    HirReturnRule::OptionSome(rule),
                    HirExprKind::OptionSome(inner),
                    MirType::Option(inner_ty),
                ) => {
                    return self
                        .lower_checked_tagged_ctor(inner, &inner_ty, rule, true, ret_span, hir_fn);
                }
                _ => {}
            }
        }
        let op = opt_expr.map(|e| self.lower_return_expr_move(e, hir_fn));
        if !self.terminated
            && let Some(ref ret_op) = op
            && hir_fn.return_rule.is_some()
        {
            self.emit_return_rule_check(ret_op, opt_expr, ret_span, hir_fn);
        }
        op
    }

    fn lower_checked_tagged_ctor(
        &mut self,
        inner: &HirExpr,
        payload_ty: &MirType,
        rule: &HirRule,
        is_option_some: bool,
        ret_span: Span,
        hir_fn: &HirFn,
    ) -> Option<Operand> {
        let val_op = if self.is_owned_return_place(inner, hir_fn) {
            self.lower_expr_move_explicit(inner, hir_fn)
        } else {
            self.lower_expr_move(inner, hir_fn)
        };
        if self.terminated {
            return None;
        }
        let val_id = self.materialize_op_local(&val_op, payload_ty.clone());
        let val_copy = Operand::Copy(Place::local(val_id, payload_ty.clone()));

        let saved_span = self.current_span;
        let saved_line = self.current_line;
        self.current_span = ret_span;
        self.current_line = self.line_index.line_of(ret_span.start);
        let subj = return_rule_subject_name(&rule.text);
        let msg = self.build_rule_message(subj, val_copy.clone(), payload_ty, rule, hir_fn);
        self.emit_rule_check(
            val_copy,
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
        self.current_span = saved_span;
        self.current_line = saved_line;

        if self.terminated {
            return None;
        }
        let ret_ty = self.return_type.clone();
        let ret_tmp = self.alloc_temp_no_drop(ret_ty.clone());
        let wrapped_val = self.operand_for_move(Place::local(val_id, payload_ty.clone()));
        let rvalue = if is_option_some {
            Rvalue::OptionSome(wrapped_val)
        } else {
            Rvalue::ResultOk(Some(wrapped_val))
        };
        let ret_place = Place::local(ret_tmp, ret_ty);
        self.emit_assign(ret_place.clone(), rvalue);
        Some(self.operand_for_move(ret_place))
    }

    /// Emits return-rule checks right before `return` (direct/element or Result/Option).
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
                let subj = return_rule_subject_name(&rule.text);
                let msg = self.build_rule_message(subj, ret_op.clone(), &ty, rule, hir_fn);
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
                let wanted_mir = self.lower_fn_elem_rule(rule, hir_fn);
                let already_checked = wanted_mir.as_ref().is_some_and(|wanted| {
                    ret_expr.is_some_and(|e| self.expr_has_same_mir_elem_rule(e, wanted))
                });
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
        let subj = return_rule_subject_name(&rule.text);
        let msg = self.build_rule_message(subj, val_op.clone(), payload_ty, rule, hir_fn);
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
}

struct CalleeArgBinding {
    local_map: std::collections::HashMap<denim_sema::LocalId, (MirLocalId, bool)>,
    place_map: std::collections::HashMap<denim_sema::LocalId, Place>,
    self_local: Option<(MirLocalId, bool, MirType)>,
    self_place_override: Option<Place>,
}

/// Returns the leading subject name baked into a return rule (e.g. `"Percent"` for
/// `"Percent in 0..=100"`, or `"result"` for inline rules like `"result in lo..=hi"`).
fn return_rule_subject_name(rule_text: &str) -> &str {
    match rule_text.trim().split_once(' ') {
        Some((head, _)) if !head.is_empty() && head != "in" => head,
        _ => "result",
    }
}

/// Formats the source name of a rule condition without duplicating the leading subject identifier
/// already baked into `rule_text` (e.g. `self.toksuper` + `toksuper >= -1` -> `self.toksuper >= -1`).
fn format_rule_cond_name(val_name: Option<String>, rule_text: &str) -> String {
    let Some(v) = val_name else {
        return rule_text.to_string();
    };
    let trimmed = rule_text.trim();
    if let Some((head, rest)) = trimmed.split_once(' ')
        && head != "in"
        && head
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && head.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        format!("{v} {}", rest.trim_start())
    } else {
        format!("{v} {trimmed}")
    }
}

pub(super) fn format_rule_failure_message(
    rule_text: &str,
    values: Vec<RuleMsgValue>,
) -> Vec<MirPrintPart> {
    if values.is_empty() {
        return vec![MirPrintPart::Literal(format!("rule failed: {rule_text}"))];
    }
    let mut parts = Vec::with_capacity(values.len() * 2 + 2);
    parts.push(MirPrintPart::Literal(format!("rule failed: {rule_text} (")));
    for (pos, (name, operand, ty)) in values.into_iter().enumerate() {
        let prefix = if pos == 0 {
            format!("{name} = ")
        } else {
            format!(", {name} = ")
        };
        parts.push(MirPrintPart::Literal(prefix));
        parts.push(MirPrintPart::Value {
            operand,
            ty,
            debug_label: None,
            spec: None,
            format_fn: None,
        });
    }
    parts.push(MirPrintPart::Literal(")".to_string()));
    parts
}
