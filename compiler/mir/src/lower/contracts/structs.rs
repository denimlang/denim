//! Struct invariant lowering (`CNT-06`): construction/boundary checks and entry assumptions.

use proto_sema::hir::{HirExpr, HirExprKind, HirFn, HirRule};
use proto_sema::{Span, StructId, Type};

use crate::ir::{
    AssertOrigin, CheckKind, MirLocalId, MirPrintPart, MirType, Operand, Place, PlaceBase,
    Projection, Rvalue, Terminator,
};

use super::super::FnBuilder;
use super::{RuleMsgValue, format_rule_failure_message};

impl FnBuilder<'_, '_> {
    /// Emits struct field rules and struct `assert(...)` / `test assert(...)` invariant checks (`CNT-06`).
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
                    self.self_local =
                        Some(self.bind_place_as_self(struct_place, struct_ty.clone()));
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
        if !sdef.invariants.is_empty() {
            if !bound_self {
                self.self_local = Some(self.bind_place_as_self(struct_place, struct_ty));
            }
            self.emit_struct_inv_checks(sid, changed_fields, span, hir_fn);
        }

        self.self_local = saved_self;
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
        let saved_span = self.current_span;
        let saved_line = self.current_line;
        self.current_span = span;
        self.current_line = self.line_index.line_of(span.start);
        if !fdef.rule_deps.is_empty() {
            self.self_local = Some(self.bind_place_as_self(struct_place, MirType::Struct(sid)));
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
        self.in_contract_emit = prev_in;
        self.current_span = saved_span;
        self.current_line = saved_line;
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
            } else {
                self.lower_assert_cond(&inv.cond, &spec, hir_fn);
            }
        }
    }

    fn bind_place_as_self(
        &mut self,
        place: &Place,
        struct_ty: MirType,
    ) -> (MirLocalId, bool, MirType) {
        if place.projections.is_empty() {
            match place.base {
                PlaceBase::Local(id) => return (id, false, struct_ty),
                PlaceBase::Deref(id) => return (id, true, struct_ty),
                PlaceBase::Global(_) => {}
            }
        }
        let ptr_ty = MirType::Ptr(Box::new(struct_ty.clone()));
        let ptr_tmp = self.alloc_temp_no_drop(ptr_ty.clone());
        self.emit_assign(
            Place::local(ptr_tmp, ptr_ty),
            Rvalue::Use(Operand::AddrOf(place.clone())),
        );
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
    /// call-free non-`test` struct invariants of `struct_place` (`CNT-06`).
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
        self.self_local = Some(self.bind_place_as_self(struct_place, struct_ty));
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
            if let Type::Struct(nested_sid) = fdef.ty {
                self.in_contract_emit = false;
                self.emit_struct_entry_assumes(nested_sid, &f_place, hir_fn);
                self.in_contract_emit = true;
            }
        }
        for inv in &sdef.invariants {
            if inv.is_test {
                continue;
            }
            if self.try_register_forall_assert(&inv.cond, hir_fn) {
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
        self.in_contract_emit = prev;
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
