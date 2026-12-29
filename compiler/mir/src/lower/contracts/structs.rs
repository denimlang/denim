//! Struct invariant lowering: construction/boundary checks and entry assumptions.

use std::collections::{HashMap, HashSet};

use denim_sema::hir::{
    HirBlock, HirConst, HirExpr, HirExprKind, HirField, HirFn, HirModule, HirParam, HirRule,
    HirRuleKind, HirStruct, HirStructInvariant,
};
use denim_sema::{FnId, IntKind, LocalId, ParamMode, Span, StructId, Type, Visibility};

use crate::ir::{
    AssertOrigin, CheckKind, MirElemBoundSpec, MirElemRuleSpec, MirEnum, MirFn, MirLocalId,
    MirPrintPart, MirStmt, MirStruct, MirStructBound, MirStructRule, MirType, Operand, Place,
    PlaceBase, Projection, Rvalue, Terminator,
};

use super::super::consts::eval_const_int_mir;
use super::super::{DeferScope, FnBuilder, FnSigs, LineIndex};
use super::elems::map_rule_cmp_op;
use super::{RuleMsgValue, format_rule_failure_message};

impl FnBuilder<'_, '_> {
    /// Emits a call to the struct's synthetic `__check_rule_S` function (if present) and
    /// registers any `forall` invariants of `sid` on `struct_place`.
    pub(in crate::lower) fn emit_struct_rule_check_call(
        &mut self,
        sid: StructId,
        struct_place: &Place,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let Some(check_fn) = self.structs.get(sid.0).and_then(|s| s.rule_check_fn) else {
            self.emit_struct_checks_for_place(sid, struct_place, None, None, span, hir_fn);
            return;
        };
        let line = self.line_index.line_of(span.start);
        self.emit(crate::ir::MirStmt::Call {
            dest: None,
            callee: check_fn,
            args: vec![Operand::Copy(struct_place.clone())],
            arg_spans: vec![span],
            span,
            line,
        });
        self.try_register_struct_rule_call_forall(sid, struct_place, hir_fn);
    }

    /// Emits struct field rules and struct `assert(...)` / `test assert(...)` invariant checks.
    /// When `changed_fields` is `Some(indices)`, only checks rules/invariants touching those fields (incremental).
    pub(in crate::lower) fn emit_struct_checks_for_place(
        &mut self,
        sid: StructId,
        struct_place: &Place,
        changed_fields: Option<&[usize]>,
        init_exprs: Option<&[(usize, HirExpr)]>,
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.emit_struct_checks_for_place_inner(
            sid,
            struct_place,
            changed_fields,
            None,
            init_exprs,
            span,
            hir_fn,
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::lower) fn emit_struct_checks_for_place_inner(
        &mut self,
        sid: StructId,
        struct_place: &Place,
        changed_fields: Option<&[usize]>,
        skip_field_rule: Option<usize>,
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
        let saved_self_override = self.self_place_override.take();
        let mut bound_self = false;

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
                Some(chs) => chs.contains(&f_idx) || fdef.rule_deps.iter().any(|d| chs.contains(d)),
            };
            if !touched {
                continue;
            }
            let f_ty = self.lower_ty(&fdef.ty);
            let f_place = Self::field_place(struct_place, sid, f_idx, f_ty.clone());
            if skip_field_rule != Some(f_idx)
                && let Some(ref rule) = fdef.rule
            {
                if !bound_self && !fdef.rule_deps.is_empty() {
                    self.bind_place_as_self(struct_place, struct_ty.clone());
                    bound_self = true;
                }
                let msg = self.build_struct_field_rule_message(
                    sid,
                    struct_place,
                    f_idx,
                    None,
                    rule,
                    &fdef.rule_deps,
                    hir_fn,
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
                let init_expr = init_exprs
                    .and_then(|inits| inits.iter().find(|(i, _)| *i == f_idx))
                    .map(|(_, e)| e);
                let already_ruled = (init_exprs.is_some() && init_expr.is_none())
                    || init_expr
                        .and_then(|e| self.expr_elem_rule(e, hir_fn))
                        .as_ref()
                        == Some(erule);
                if !already_ruled {
                    self.emit_collection_elem_rule_loop(&f_place, erule, span, hir_fn);
                }
            }
        }

        // 2. Whole-struct `assert(...)` and `test assert(...)` invariants.
        if !sdef.invariants.is_empty() {
            if !bound_self {
                self.bind_place_as_self(struct_place, struct_ty);
            }
            self.emit_struct_inv_checks(sid, changed_fields, span, hir_fn);
        }

        self.self_local = saved_self;
        self.self_place_override = saved_self_override;
        self.in_contract_emit = prev_in;
        self.current_span = saved_span;
        self.current_line = saved_line;
    }

    /// Checks a single struct field's own `fdef.rule` on `val_op` before storing into an
    /// indirect struct field (`tokens[i].size = sz + 1`), so the prover sees the value and
    /// a trap leaves the old element untouched.
    pub(in crate::lower) fn emit_pre_store_struct_field_rule(
        &mut self,
        sid: StructId,
        struct_place: &Place,
        field_idx: usize,
        val_op: &Operand,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let sdef = &self.hir_mod.structs[sid.0];
        let Some(fdef) = sdef.fields.get(field_idx) else {
            return;
        };
        let Some(ref rule) = fdef.rule else {
            return;
        };
        let f_ty = self.lower_ty(&fdef.ty);
        let prev_in = self.in_contract_emit;
        self.in_contract_emit = true;
        let saved_self = self.self_local.clone();
        let saved_self_override = self.self_place_override.take();
        let saved_span = self.current_span;
        let saved_line = self.current_line;
        self.current_span = span;
        self.current_line = self.line_index.line_of(span.start);
        if !fdef.rule_deps.is_empty() {
            self.bind_place_as_self(struct_place, MirType::Struct(sid));
        }
        let msg = self.build_struct_field_rule_message(
            sid,
            struct_place,
            field_idx,
            Some(val_op),
            rule,
            &fdef.rule_deps,
            hir_fn,
        );
        self.emit_rule_check(
            val_op.clone(),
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
        self.self_local = saved_self;
        self.self_place_override = saved_self_override;
        self.in_contract_emit = prev_in;
        self.current_span = saved_span;
        self.current_line = saved_line;
    }

    /// Checks the rules of the zeroed structs that fill an array of `elem_ty`, by building one
    /// of them: they are all the same.
    pub(in crate::lower) fn emit_zeroed_struct_checks(
        &mut self,
        elem_ty: &MirType,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let mut leaf = elem_ty;
        while let MirType::Array { len, elem } = leaf {
            if *len == 0 {
                return;
            }
            leaf = elem;
        }
        if let MirType::Struct(sid) = leaf
            && type_has_rules(self.hir_mod, &Type::Struct(*sid), &mut HashSet::new())
        {
            let zeroed = Place::local(self.alloc_temp(leaf.clone()), leaf.clone());
            self.lower_struct_lit(*sid, &[], zeroed, span, hir_fn);
        }
    }

    fn emit_struct_inv_checks(
        &mut self,
        sid: StructId,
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
            self.emit_one_struct_inv_check(sid, inv, span, hir_fn);
        }
    }

    fn emit_one_struct_inv_check(
        &mut self,
        sid: StructId,
        inv: &HirStructInvariant,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let spec = crate::lower::conds::AssertSpec {
            prefix: "rule failed",
            kind: if inv.is_test {
                CheckKind::TestAssert
            } else {
                CheckKind::Assert
            },
            is_test: inv.is_test,
            walks_list: inv.walks_list,
            origin: AssertOrigin::StructInvariant {
                struct_id: sid,
                rule_span: inv.span,
            },
            check_span: span,
            use_part_span: false,
            emit_message: true,
            strip_self: !inv.text.contains("self."),
            fallback_text: &inv.text,
        };
        if inv.is_test {
            let test_entry_bb = self.new_block();
            let after_bb = self.new_block();
            self.terminate(Terminator::Goto(test_entry_bb));
            self.switch_to(test_entry_bb);
            self.lower_assert_cond(&inv.cond, &spec, hir_fn);
            if !self.terminated {
                self.terminate(Terminator::Goto(after_bb));
            }
            self.test_assert_regions.push((test_entry_bb, after_bb));
            self.switch_to(after_bb);
        } else if let Some(fail_bb) = self.bind_else_fail {
            let continue_bb = self.new_block();
            let outcome = self.lower_cond_branch(&inv.cond, continue_bb, fail_bb, hir_fn);
            if outcome.reaches_true {
                self.switch_to(continue_bb);
                self.dirty_structs = outcome.true_dirty;
            } else {
                self.terminated = true;
            }
        } else {
            self.lower_assert_cond(&inv.cond, &spec, hir_fn);
        }
    }

    /// Makes `self` in the rules of a struct mean `place`. The caller restores `self_local` and
    /// `self_place_override`.
    fn bind_place_as_self(&mut self, place: &Place, struct_ty: MirType) {
        self.self_place_override = None;
        // A field of a local is named directly. A pointer to it would count as a way to write
        // the whole local, and every fact about its other fields would be lost.
        let only_fields = place
            .projections
            .iter()
            .all(|p| matches!(p, Projection::Field { .. }));
        self.self_local = match place.base {
            PlaceBase::Local(id) if place.projections.is_empty() => Some((id, false, struct_ty)),
            PlaceBase::Deref(id) if place.projections.is_empty() => Some((id, true, struct_ty)),
            PlaceBase::Local(_) | PlaceBase::Deref(_) if only_fields => {
                self.self_place_override = Some(place.clone());
                None
            }
            _ => {
                let ptr_ty = MirType::Ptr(Box::new(struct_ty.clone()));
                let ptr_tmp = self.alloc_temp_no_drop(ptr_ty.clone());
                self.emit_assign(
                    Place::local(ptr_tmp, ptr_ty),
                    Rvalue::Use(Operand::AddrOf(place.clone())),
                );
                Some((ptr_tmp, true, struct_ty))
            }
        };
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

    #[allow(clippy::too_many_arguments)]
    fn build_struct_field_rule_message(
        &mut self,
        sid: StructId,
        struct_place: &Place,
        field_idx: usize,
        override_val: Option<&Operand>,
        rule: &HirRule,
        deps: &[usize],
        hir_fn: &HirFn,
    ) -> Vec<MirPrintPart> {
        let mut shown_indices: Vec<usize> = deps.to_vec();
        if !shown_indices.contains(&field_idx) {
            shown_indices.push(field_idx);
        }
        shown_indices.sort_unstable();
        let override_pair = override_val.map(|op| (field_idx, op));
        let mut values =
            self.collect_struct_scalar_fields(sid, struct_place, &shown_indices, override_pair);
        self.collect_rule_ref_values(rule, hir_fn, &mut values);
        format_rule_failure_message(&rule.text, values)
    }

    fn collect_struct_scalar_fields(
        &self,
        sid: StructId,
        struct_place: &Place,
        field_indices: &[usize],
        override_field: Option<(usize, &Operand)>,
    ) -> Vec<RuleMsgValue> {
        let sdef = &self.hir_mod.structs[sid.0];
        let mut values = Vec::new();
        for &idx in field_indices {
            let Some(fdef) = sdef.fields.get(idx) else {
                continue;
            };
            if !matches!(fdef.ty, Type::Int(_) | Type::Bool) {
                continue;
            }
            let f_ty = self.lower_ty(&fdef.ty);
            let op = if let Some((ov_idx, ov_op)) = override_field
                && ov_idx == idx
            {
                ov_op.clone()
            } else {
                let f_place = Self::field_place(struct_place, sid, idx, f_ty.clone());
                Operand::Copy(f_place)
            };
            values.push((fdef.name.clone(), op, f_ty));
        }
        values
    }

    /// Emits prover-only `EntryAssume` checks at function entry for all field rules and
    /// call-free non-`test` struct invariants of `struct_place`.
    pub(in crate::lower) fn emit_struct_entry_assumes(
        &mut self,
        sid: StructId,
        struct_place: &Place,
        hir_fn: &HirFn,
    ) {
        if self.in_contract_emit {
            return;
        }
        let sdef = &self.hir_mod.structs[sid.0];
        let prev = self.in_contract_emit;
        self.in_contract_emit = true;
        let struct_ty = MirType::Struct(sid);
        let saved_self = self.self_local.clone();
        let saved_self_override = self.self_place_override.take();
        self.bind_place_as_self(struct_place, struct_ty);
        for (f_idx, fdef) in sdef.fields.iter().enumerate() {
            let f_ty = self.lower_ty(&fdef.ty);
            let f_place = Self::field_place(struct_place, sid, f_idx, f_ty.clone());
            if let Some(ref rule) = fdef.rule {
                self.emit_rule_check(
                    Operand::Copy(f_place.clone()),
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
            if let Type::Struct(nested_sid) = fdef.ty
                && type_has_rules(self.hir_mod, &fdef.ty, &mut HashSet::new())
            {
                self.in_contract_emit = false;
                self.emit_struct_entry_assumes(nested_sid, &f_place, hir_fn);
                self.in_contract_emit = true;
            }
        }
        for inv in &sdef.invariants {
            if inv.is_test {
                continue;
            }
            if struct_place.projections.is_empty()
                && self.try_register_forall_assert(&inv.cond, hir_fn)
            {
                continue;
            }
            if !inv.walks_list && !expr_has_call(&inv.cond) {
                let spec = crate::lower::conds::AssertSpec {
                    prefix: "rule failed",
                    kind: CheckKind::Assert,
                    is_test: false,
                    walks_list: false,
                    origin: AssertOrigin::EntryAssume,
                    check_span: self.current_span,
                    use_part_span: false,
                    emit_message: false,
                    strip_self: !inv.text.contains("self."),
                    fallback_text: &inv.text,
                };
                self.lower_assert_cond(&inv.cond, &spec, hir_fn);
            }
        }
        self.self_local = saved_self;
        self.self_place_override = saved_self_override;
        self.in_contract_emit = prev;
    }

    /// States for the prover the field rules of a value just read out of an array, list or view
    /// into `dest`. They hold there: a write to an element is checked at once, and only a
    /// checked value is stored whole.
    pub(in crate::lower) fn emit_elem_field_rule_assumes(
        &mut self,
        src: &Place,
        dest: &Place,
        hir_fn: &HirFn,
    ) {
        let Some(last_index) = src
            .projections
            .iter()
            .rposition(|p| matches!(p, Projection::Index { .. }))
        else {
            return;
        };
        let after_index = &src.projections[last_index + 1..];
        if self.in_contract_emit
            || self.place_touches_dirty(src)
            || !after_index
                .iter()
                .all(|p| matches!(p, Projection::Field { .. }))
        {
            return;
        }
        if let MirType::Struct(sid) = dest.ty {
            self.emit_read_struct_assumes(sid, dest, hir_fn);
        } else if let Some(Projection::Field {
            struct_id,
            field_idx,
            ..
        }) = after_index.last()
            && let Some(field) = self.hir_mod.structs[struct_id.0].fields.get(*field_idx)
            && let Some(rule) = &field.rule
            && self.rule_bounds_are_plain(rule, false)
        {
            self.emit_elem_rule_assume(Operand::Copy(dest.clone()), &dest.ty, rule, hir_fn);
        }
    }

    /// As `emit_elem_field_rule_assumes`, for a whole struct already in `dest`.
    pub(in crate::lower) fn emit_read_struct_assumes(
        &mut self,
        sid: StructId,
        dest: &Place,
        hir_fn: &HirFn,
    ) {
        if self.in_contract_emit
            || !type_has_rules(self.hir_mod, &Type::Struct(sid), &mut HashSet::new())
        {
            return;
        }
        // A rule may name a sibling field, read through `self`. Only a whole local can be
        // `self` without taking an address, so deeper structs keep rules with constant bounds.
        let is_whole = dest.projections.is_empty();
        let saved_self = self.self_local.clone();
        let saved_override = self.self_place_override.take();
        if is_whole {
            self.bind_place_as_self(dest, MirType::Struct(sid));
        }
        for (f_idx, fdef) in self.hir_mod.structs[sid.0].fields.iter().enumerate() {
            let f_place = Self::field_place(dest, sid, f_idx, self.lower_ty(&fdef.ty));
            if let Some(rule) = &fdef.rule
                && self.rule_bounds_are_plain(rule, is_whole)
            {
                let f_ty = f_place.ty.clone();
                self.emit_elem_rule_assume(Operand::Copy(f_place.clone()), &f_ty, rule, hir_fn);
            }
            if let MirType::Struct(inner) = f_place.ty {
                self.emit_read_struct_assumes(inner, &f_place, hir_fn);
            }
        }
        self.self_local = saved_self;
        self.self_place_override = saved_override;
    }

    /// Whether every bound of `rule` is a constant or, with `siblings`, another field of the
    /// same struct. Working out any other bound could need a check of its own.
    fn rule_bounds_are_plain(&self, rule: &HirRule, siblings: bool) -> bool {
        let is_plain = |bound: &HirExpr| {
            let mut bound = bound;
            while let HirExprKind::Widen { expr, .. } = &bound.kind {
                bound = expr;
            }
            eval_const_int_mir(bound, &self.hir_mod.consts).is_some()
                || siblings
                    && matches!(&bound.kind, HirExprKind::Field { object, .. }
                        if matches!(object.kind, HirExprKind::SelfRef))
        };
        match &rule.kind {
            HirRuleKind::Cmp { rhs, .. } => is_plain(rhs),
            HirRuleKind::Range { lo, hi, .. } => is_plain(lo) && is_plain(hi),
        }
    }
}

/// Whether a value of type `ty` carries any rule, its own or one of a struct inside it.
/// `seen` visits each struct type once, however often the types repeat it.
fn type_has_rules(module: &HirModule, ty: &Type, seen: &mut HashSet<StructId>) -> bool {
    match ty.peel_alias() {
        Type::Array { elem, .. } => type_has_rules(module, elem, seen),
        Type::Distinct(did) => type_has_rules(module, &module.distincts[did.0].repr_ty, seen),
        Type::Struct(sid) => {
            let sdef = &module.structs[sid.0];
            seen.insert(*sid)
                && (!sdef.invariants.is_empty()
                    || sdef.fields.iter().any(|field| {
                        field.rule.is_some()
                            || field.elem_rule.is_some()
                            || type_has_rules(module, &field.ty, seen)
                    }))
        }
        _ => false,
    }
}

pub(super) fn expr_has_call(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::Call { .. }
        | HirExprKind::CallIndirect { .. }
        | HirExprKind::MethodCall { .. } => true,
        HirExprKind::Unary { expr: operand, .. }
        | HirExprKind::Widen { expr: operand, .. }
        | HirExprKind::Convert { expr: operand, .. }
        | HirExprKind::Field {
            object: operand, ..
        }
        | HirExprKind::RefDeref(operand) => expr_has_call(operand),
        HirExprKind::Binary { lhs, rhs, .. } => expr_has_call(lhs) || expr_has_call(rhs),
        HirExprKind::Index { object, index } => expr_has_call(object) || expr_has_call(index),
        HirExprKind::If(if_expr) => {
            if_expr
                .branches
                .iter()
                .any(|b| expr_has_call(&b.cond) || expr_has_call(&b.value))
                || expr_has_call(&if_expr.else_expr)
        }
        HirExprKind::Try { .. } | HirExprKind::Switch(_) | HirExprKind::Closure(_) => true,
        _ => false,
    }
}

fn field_is_in_struct_rule(s: &HirStruct, f_idx: usize) -> bool {
    if !s.has_rules {
        return false;
    }
    let f = &s.fields[f_idx];
    if f.rule.is_some() || f.elem_rule.is_some() {
        return true;
    }
    if s.fields
        .iter()
        .any(|other| other.rule_deps.contains(&f_idx))
    {
        return true;
    }
    s.invariants
        .iter()
        .any(|inv| inv.referenced_fields.is_empty() || inv.referenced_fields.contains(&f_idx))
}

fn field_is_in_cross_struct_rule(s: &HirStruct, f_idx: usize) -> bool {
    if s.fields
        .iter()
        .enumerate()
        .any(|(i, f)| i != f_idx && f.rule_deps.contains(&f_idx))
    {
        return true;
    }
    s.invariants
        .iter()
        .any(|inv| inv.referenced_fields.is_empty() || inv.referenced_fields.contains(&f_idx))
}

#[allow(clippy::too_many_arguments)]
pub(in crate::lower) fn build_struct_rule_check_fns(
    hir: &HirModule,
    source: &str,
    structs: &mut [MirStruct],
    enums: &[MirEnum],
    line_index: &LineIndex,
    fn_sigs: &FnSigs,
    base_fn_count: usize,
    extra_fns: &mut Vec<MirFn>,
    wrapper_map: &mut HashMap<FnId, FnId>,
    elem_rule_fns: &mut HashMap<super::elems::ElemRuleFnKey, FnId>,
    next_loan_id: &mut u32,
) {
    for (st, s) in structs.iter_mut().zip(hir.structs.iter()) {
        if s.has_rules {
            st.ruled_fields = (0..s.fields.len())
                .filter(|&f_idx| field_is_in_struct_rule(s, f_idx))
                .collect();
            st.cross_ruled_fields = (0..s.fields.len())
                .filter(|&f_idx| field_is_in_cross_struct_rule(s, f_idx))
                .collect();
        }
    }
    let mut built: Vec<(StructId, FnId, Vec<MirStructRule>)> = Vec::new();
    let mut template_rule_fns: HashMap<StructId, FnId> = HashMap::new();
    for s in &hir.structs {
        if !s.has_rules || !s.is_generic_template || s.template.is_some() {
            continue;
        }
        let (mut mf, rules) = build_struct_rule_check_fn(
            s,
            true,
            None,
            hir,
            source,
            structs,
            enums,
            line_index,
            fn_sigs,
            base_fn_count,
            extra_fns,
            wrapper_map,
            elem_rule_fns,
            next_loan_id,
        );
        let fn_id = FnId(base_fn_count + extra_fns.len());
        mf.id = fn_id;
        extra_fns.push(mf);
        template_rule_fns.insert(s.id, fn_id);
        built.push((s.id, fn_id, rules));
    }
    for s in &hir.structs {
        if !s.has_rules || s.is_generic_template {
            continue;
        }
        let template_fn = s
            .template
            .as_ref()
            .and_then(|(tid, _)| template_rule_fns.get(tid).copied());
        let (mut mf, rules) = build_struct_rule_check_fn(
            s,
            false,
            template_fn,
            hir,
            source,
            structs,
            enums,
            line_index,
            fn_sigs,
            base_fn_count,
            extra_fns,
            wrapper_map,
            elem_rule_fns,
            next_loan_id,
        );
        let fn_id = FnId(base_fn_count + extra_fns.len());
        mf.id = fn_id;
        extra_fns.push(mf);
        built.push((s.id, fn_id, rules));
    }
    for (sid, fn_id, rules) in built {
        if let Some(st) = structs.get_mut(sid.0) {
            st.rule_check_fn = Some(fn_id);
            st.rules = rules;
        }
    }
}

fn make_struct_rule_hir_fn(
    s: &HirStruct,
    is_template: bool,
    template_fn: Option<FnId>,
    int_width: denim_sema::IntWidth,
) -> HirFn {
    HirFn {
        id: FnId(0),
        vis: Visibility::Private,
        pkg: s.pkg.clone(),
        owner: None,
        name: format!("__check_rule_{}", s.name),
        is_unsafe: false,
        type_params: if is_template {
            s.type_params.clone()
        } else {
            Vec::new()
        },
        is_generic_template: is_template,
        c_name: s.c_name.as_ref().map(|c| format!("__check_rule_{c}")),
        instantiated_from: template_fn.map(|tf| denim_sema::hir::HirInstantiation {
            template_fn: tf,
            type_args: Vec::new(),
            call_span: s.span,
        }),
        receiver: None,
        params: vec![HirParam {
            local_id: LocalId(0),
            mutable: false,
            mode: ParamMode::Read,
            name: "self".to_string(),
            ty: Type::Struct(s.id),
            rule: None,
            elem_rule: None,
            enters_type_param: false,
            span: s.span,
        }],
        return_type: Type::Void,
        return_rule: None,
        top_stmt_count: 0,
        has_loop: false,
        locals: Vec::new(),
        body: HirBlock {
            stmts: Vec::new(),
            span: s.span,
        },
        int_width,
        span: s.span,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_struct_rule_check_fn(
    s: &HirStruct,
    is_template: bool,
    template_fn: Option<FnId>,
    hir: &HirModule,
    source: &str,
    structs: &[MirStruct],
    enums: &[MirEnum],
    line_index: &LineIndex,
    fn_sigs: &FnSigs,
    base_fn_count: usize,
    extra_fns: &mut Vec<MirFn>,
    wrapper_map: &mut HashMap<FnId, FnId>,
    elem_rule_fns: &mut HashMap<super::elems::ElemRuleFnKey, FnId>,
    next_loan_id: &mut u32,
) -> (MirFn, Vec<MirStructRule>) {
    let int_width = super::super::pkg_int_width(hir, s.pkg.as_deref());
    let synthetic_hir = make_struct_rule_hir_fn(s, is_template, template_fn, int_width);
    let mut builder = FnBuilder::new(
        &synthetic_hir,
        hir,
        source,
        structs,
        enums,
        line_index,
        fn_sigs,
        base_fn_count,
        extra_fns,
        wrapper_map,
        elem_rule_fns,
        next_loan_id,
    );
    builder.defer_scopes.push(DeferScope {
        cleanups: Vec::new(),
        depth: 1,
    });
    let mut rules = emit_and_collect_struct_rules(&mut builder, s, &synthetic_hir, hir);
    let cleanup_snap = RuleSnap::capture(&builder);
    builder.pop_and_run_scope(&synthetic_hir);
    if cleanup_snap.has_changes(&builder) {
        rules.push(cleanup_snap.finish_invariant(&builder));
    }
    if !builder.terminated {
        builder.terminate(Terminator::Return(None));
    }
    let type_params = if is_template {
        s.type_params
            .iter()
            .filter_map(|id| hir.type_params.get(id.0).cloned())
            .collect()
    } else {
        Vec::new()
    };
    let instantiated_from = template_fn.map(|tf| crate::ir::MirInstantiation {
        template_fn: tf,
        call_span: s.span,
        call_line: line_index.line_of(s.span.start),
    });
    let mf = MirFn {
        id: FnId(0),
        vis_pub: false,
        pkg: s.pkg.clone(),
        name: synthetic_hir.name,
        owner: None,
        is_generic_template: is_template,
        type_params,
        c_name: s.c_name.as_ref().map(|c| format!("__check_rule_{c}")),
        instantiated_from,
        params: builder.params,
        param_modes: builder.param_modes,
        param_enters_type_param: builder.param_enters_type_param,
        return_type: builder.return_type,
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: None,
        is_std: false,
        int_width,
        is_test: false,
        locals: builder.locals,
        blocks: builder.blocks,
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        rule_check_struct: Some(s.id),
        rule_check_elem: None,
        rule_check_coll: None,
        test_assert_regions: builder.test_assert_regions,
        entry_assume_regions: builder.entry_assume_regions,
        entry_facts: Vec::new(),
        written_reqs: Vec::new(),
        span: s.span,
        decl_line: line_index.line_of(s.span.start),
    };
    (mf, rules)
}

struct RuleSnap {
    bb: usize,
    stmts_len: usize,
    blocks_len: usize,
    locals_len: usize,
}

impl RuleSnap {
    fn capture(builder: &FnBuilder<'_, '_>) -> Self {
        let bb = builder.current_bb.0;
        Self {
            bb,
            stmts_len: builder.blocks[bb].stmts.len(),
            blocks_len: builder.blocks.len(),
            locals_len: builder.locals.len(),
        }
    }

    fn has_changes(&self, builder: &FnBuilder<'_, '_>) -> bool {
        builder.blocks[self.bb].stmts.len() > self.stmts_len
            || builder.blocks.len() > self.blocks_len
            || builder.locals.len() > self.locals_len
            || builder.terminated
    }

    fn finish_invariant(self, builder: &FnBuilder<'_, '_>) -> MirStructRule {
        let head_stmts = builder.blocks[self.bb].stmts[self.stmts_len..].to_vec();
        let local_count = builder.locals.len() - self.locals_len;
        let has_new_blocks = builder.blocks.len() > self.blocks_len;
        let head_terminator = if has_new_blocks || builder.terminated {
            Some(builder.blocks[self.bb].terminator.clone())
        } else {
            None
        };
        let tail_blocks = if has_new_blocks {
            builder.blocks[self.blocks_len..].to_vec()
        } else {
            Vec::new()
        };
        let continue_block = if has_new_blocks && !builder.terminated {
            Some(builder.current_bb)
        } else {
            None
        };
        MirStructRule::Invariant {
            head_stmts,
            head_terminator,
            tail_blocks,
            continue_block,
            local_count,
        }
    }
}

fn emit_and_collect_struct_rules(
    builder: &mut FnBuilder<'_, '_>,
    s: &HirStruct,
    synthetic_hir: &HirFn,
    hir: &HirModule,
) -> Vec<MirStructRule> {
    let struct_ty = MirType::Struct(s.id);
    let self_place = Place::local(MirLocalId(0), struct_ty.clone());
    let prev_in = builder.in_contract_emit;
    let saved_self = builder.self_local.clone();
    let saved_self_override = builder.self_place_override.take();
    let saved_span = builder.current_span;
    let saved_line = builder.current_line;
    builder.in_contract_emit = true;
    builder.self_local = Some((MirLocalId(0), false, struct_ty));
    builder.current_span = s.span;
    builder.current_line = builder.line_index.line_of(s.span.start);

    let mut rules = Vec::new();
    for (f_idx, fdef) in s.fields.iter().enumerate() {
        if builder.terminated {
            break;
        }
        let f_ty = builder.lower_ty(&fdef.ty);
        let f_place = FnBuilder::field_place(&self_place, s.id, f_idx, f_ty.clone());
        if let Some(ref rule) = fdef.rule {
            let snap = RuleSnap::capture(builder);
            let msg = builder.build_struct_field_rule_message(
                s.id,
                &self_place,
                f_idx,
                None,
                rule,
                &fdef.rule_deps,
                synthetic_hir,
            );
            builder.emit_rule_check(
                Operand::Copy(f_place.clone()),
                &f_ty,
                rule,
                msg,
                AssertOrigin::StructInvariant {
                    struct_id: s.id,
                    rule_span: rule.span,
                },
                false,
                false,
                s.span,
                synthetic_hir,
            );
            if !builder.terminated
                && builder.blocks.len() == snap.blocks_len
                && let Some(r) = struct_field_rule_from_hir(f_idx, rule)
            {
                rules.push(r);
            } else {
                rules.push(snap.finish_invariant(builder));
            }
        }
        if let Some(ref erule) = fdef.elem_rule {
            let snap = RuleSnap::capture(builder);
            builder.emit_collection_elem_rule_loop(&f_place, erule, s.span, synthetic_hir);
            if let Some(r) = struct_elem_rule_from_hir(f_idx, erule, &hir.consts, &snap, builder) {
                rules.push(r);
            } else if snap.has_changes(builder) {
                rules.push(snap.finish_invariant(builder));
            }
        }
    }
    for inv in &s.invariants {
        if builder.terminated {
            break;
        }
        let snap = RuleSnap::capture(builder);
        builder.emit_one_struct_inv_check(s.id, inv, s.span, synthetic_hir);
        if let Some(r) = struct_inv_cmp_from_hir(inv, &snap, builder) {
            rules.push(r);
        } else {
            rules.push(snap.finish_invariant(builder));
        }
    }

    builder.self_local = saved_self;
    builder.self_place_override = saved_self_override;
    builder.in_contract_emit = prev_in;
    builder.current_span = saved_span;
    builder.current_line = saved_line;
    rules
}

fn struct_bound_from_hir(expr: &HirExpr) -> Option<MirStructBound> {
    match &expr.kind {
        HirExprKind::IntLit(denim_sema::hir::HirIntLit::Val(v)) => Some(MirStructBound::Int(
            *v,
            expr.ty.as_int().unwrap_or(IntKind::Int),
        )),
        HirExprKind::Const(cid) => Some(MirStructBound::Const(*cid)),
        HirExprKind::Field {
            object,
            field: HirField::StructField(f_idx),
        } if matches!(object.kind, HirExprKind::SelfRef) => Some(MirStructBound::Field(*f_idx)),
        _ => None,
    }
}

fn struct_field_rule_from_hir(field_idx: usize, rule: &HirRule) -> Option<MirStructRule> {
    match &rule.kind {
        HirRuleKind::Cmp { op, rhs } => Some(MirStructRule::FieldCmp {
            field_idx,
            op: map_rule_cmp_op(*op)?,
            rhs: struct_bound_from_hir(rhs)?,
        }),
        HirRuleKind::Range { lo, hi, inclusive } => Some(MirStructRule::FieldRange {
            field_idx,
            lo: struct_bound_from_hir(lo)?,
            hi: struct_bound_from_hir(hi)?,
            inclusive: *inclusive,
        }),
    }
}

fn struct_elem_bound_from_hir(
    expr: &HirExpr,
    consts: &[HirConst],
    extra_args: &mut Vec<MirStructBound>,
) -> Option<MirElemBoundSpec> {
    if let Some(v) = eval_const_int_mir(expr, consts) {
        return Some(MirElemBoundSpec::Int(v));
    }
    let bound = struct_bound_from_hir(expr)?;
    let param_idx = 1 + extra_args.len();
    extra_args.push(bound);
    Some(MirElemBoundSpec::Param(param_idx))
}

fn struct_elem_rule_from_hir(
    field_idx: usize,
    erule: &HirRule,
    consts: &[HirConst],
    snap: &RuleSnap,
    builder: &FnBuilder<'_, '_>,
) -> Option<MirStructRule> {
    if builder.terminated
        || builder.blocks.len() != snap.blocks_len
        || builder.locals.len() != snap.locals_len
    {
        return None;
    }
    let [
        MirStmt::Call {
            dest: None, callee, ..
        },
    ] = &builder.blocks[snap.bb].stmts[snap.stmts_len..]
    else {
        return None;
    };
    let mut extra_args = Vec::new();
    let spec = match &erule.kind {
        HirRuleKind::Cmp { op, rhs } => MirElemRuleSpec::Cmp {
            op: map_rule_cmp_op(*op)?,
            rhs: struct_elem_bound_from_hir(rhs, consts, &mut extra_args)?,
        },
        HirRuleKind::Range { lo, hi, inclusive } => MirElemRuleSpec::Range {
            lo: struct_elem_bound_from_hir(lo, consts, &mut extra_args)?,
            hi: struct_elem_bound_from_hir(hi, consts, &mut extra_args)?,
            inclusive: *inclusive,
        },
    };
    Some(MirStructRule::FieldElem {
        field_idx,
        callee: *callee,
        spec,
        extra_args,
    })
}

fn struct_inv_cmp_from_hir(
    inv: &HirStructInvariant,
    snap: &RuleSnap,
    builder: &FnBuilder<'_, '_>,
) -> Option<MirStructRule> {
    if inv.is_test
        || inv.walks_list
        || builder.terminated
        || builder.blocks.len() != snap.blocks_len
        || builder.locals.len() != snap.locals_len + 1
    {
        return None;
    }
    let HirExprKind::Binary { op, lhs, rhs } = &inv.cond.kind else {
        return None;
    };
    let HirExprKind::Field {
        object,
        field: HirField::StructField(field_idx),
    } = &lhs.kind
    else {
        return None;
    };
    if !matches!(object.kind, HirExprKind::SelfRef)
        || builder.lower_ty(&lhs.ty) != builder.lower_ty(&rhs.ty)
    {
        return None;
    }
    Some(MirStructRule::FieldCmp {
        field_idx: *field_idx,
        op: map_rule_cmp_op(*op)?,
        rhs: struct_bound_from_hir(rhs)?,
    })
}
