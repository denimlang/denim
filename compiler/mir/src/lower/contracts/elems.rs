//! Element-rule collection checks and assumptions for `[]T` / `[..]T` / `[N]T`.

use std::collections::HashMap;

use denim_sema::hir::{
    HirConst, HirDistinct, HirExpr, HirExprKind, HirField, HirFieldDef, HirFn, HirMethod,
    HirReturnRule, HirRule, HirRuleKind,
};
use denim_sema::{BinaryOp, FnId, IntKind, ParamMode, Span, Type};

use crate::ir::{
    AssertOrigin, BasicBlock, BlockId, CheckFact, CheckKind, IndexContainer, LenContainer,
    MirElemBoundSpec, MirElemRule, MirElemRuleSpec, MirFn, MirLocal, MirLocalId, MirRuleBound,
    MirRuleCmpOp, MirStmt, MirType, Operand, Place, PlaceBase, Projection, Rvalue, Terminator,
};

use super::super::FnBuilder;
use super::super::consts::eval_const_int_mir;
use super::{RuleMsgValue, format_rule_cond_name, format_rule_failure_message};

struct LoweredElemCheckArgs {
    args: Vec<Operand>,
    extra_param_tys: Vec<MirType>,
    extra_param_names: Vec<String>,
    spec: MirElemRuleSpec,
}

/// Deduplication key for synthetic `__check_elem_rule_*` and `__check_coll_rule_*` functions.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(in crate::lower) struct ElemRuleFnKey {
    pub coll_ty: Option<MirType>,
    pub elem_ty: MirType,
    pub extra_param_tys: Vec<MirType>,
    pub spec: MirElemRuleSpec,
    pub rule_text: String,
    pub rule_span: Span,
}

fn mir_cmp_to_binop(op: MirRuleCmpOp) -> BinaryOp {
    match op {
        MirRuleCmpOp::Eq => BinaryOp::Eq,
        MirRuleCmpOp::NotEq => BinaryOp::NotEq,
        MirRuleCmpOp::Lt => BinaryOp::Lt,
        MirRuleCmpOp::LtEq => BinaryOp::LtEq,
        MirRuleCmpOp::Gt => BinaryOp::Gt,
        MirRuleCmpOp::GtEq => BinaryOp::GtEq,
    }
}

pub(in crate::lower) fn map_rule_cmp_op(op: BinaryOp) -> Option<MirRuleCmpOp> {
    match op {
        BinaryOp::Eq => Some(MirRuleCmpOp::Eq),
        BinaryOp::NotEq => Some(MirRuleCmpOp::NotEq),
        BinaryOp::Lt => Some(MirRuleCmpOp::Lt),
        BinaryOp::LtEq => Some(MirRuleCmpOp::LtEq),
        BinaryOp::Gt => Some(MirRuleCmpOp::Gt),
        BinaryOp::GtEq => Some(MirRuleCmpOp::GtEq),
        _ => None,
    }
}

pub(in crate::lower) fn collection_elem_hir_ty(ty: &Type) -> Option<&Type> {
    match ty.peel_alias() {
        Type::Array { elem, .. } | Type::View(elem) | Type::List(elem) => Some(elem.as_ref()),
        _ => None,
    }
}

fn peel_collection_layers(mut ty: &Type) -> (u8, &Type) {
    let mut depth = 0u8;
    while let Some(elem) = collection_elem_hir_ty(ty) {
        depth = depth.saturating_add(1);
        ty = elem;
    }
    (depth, ty)
}

fn scalar_rule_for_hir_ty(
    ty: &Type,
    distincts: &[HirDistinct],
    alias_rules: &HashMap<String, HirRule>,
) -> Option<HirRule> {
    match ty {
        Type::Alias { name, target } => alias_rules
            .get(name)
            .cloned()
            .or_else(|| scalar_rule_for_hir_ty(target, distincts, alias_rules)),
        Type::Distinct(did) => distincts.get(did.0)?.rule.clone(),
        _ => None,
    }
}

fn wrap_nested_elem_rule(depth: u8, inner: MirElemRule) -> MirElemRule {
    if depth <= 1 {
        inner
    } else {
        MirElemRule::Nested {
            depth,
            inner: Box::new(inner),
        }
    }
}

fn lower_static_bound(
    expr: &HirExpr,
    all_consts: &[HirConst],
    struct_fields: Option<&[HirFieldDef]>,
) -> Option<MirRuleBound> {
    if let Some(v) = eval_const_int_mir(expr, all_consts) {
        return Some(MirRuleBound::Int(v));
    }
    if struct_fields.is_some()
        && let HirExprKind::Field {
            object,
            field: HirField::StructField(f_idx),
        } = &expr.kind
        && matches!(object.kind, HirExprKind::SelfRef)
    {
        return Some(MirRuleBound::SelfField(*f_idx));
    }
    None
}

pub(in crate::lower) fn lower_static_hir_elem_rule(
    explicit: Option<&HirRule>,
    ty: &Type,
    all_consts: &[HirConst],
    distincts: &[HirDistinct],
    alias_rules: &HashMap<String, HirRule>,
    struct_fields: Option<&[HirFieldDef]>,
) -> Option<MirElemRule> {
    let (depth, rule) = if let Some(exp) = explicit {
        collection_elem_hir_ty(ty)?;
        (1, exp.clone())
    } else {
        let (depth, leaf) = peel_collection_layers(ty);
        if depth == 0 {
            return None;
        }
        (depth, scalar_rule_for_hir_ty(leaf, distincts, alias_rules)?)
    };
    let inner = match &rule.kind {
        HirRuleKind::Range { lo, hi, inclusive } => MirElemRule::Range {
            lo: lower_static_bound(lo, all_consts, struct_fields)?,
            hi: lower_static_bound(hi, all_consts, struct_fields)?,
            inclusive: *inclusive,
        },
        HirRuleKind::Cmp { op, rhs } => MirElemRule::Cmp {
            op: map_rule_cmp_op(*op)?,
            rhs: lower_static_bound(rhs, all_consts, struct_fields)?,
        },
    };
    Some(wrap_nested_elem_rule(depth, inner))
}

impl FnBuilder<'_, '_> {
    pub(in crate::lower) fn place_mir_elem_rule(&self, place: &Place) -> Option<MirElemRule> {
        let mut current = match place.base {
            PlaceBase::Local(id) | PlaceBase::Deref(id) => {
                self.locals.get(id.0).and_then(|l| l.elem_rule.clone())
            }
            PlaceBase::Global(_) => None,
        };
        for (proj_idx, proj) in place.projections.iter().enumerate() {
            match proj {
                Projection::RefDeref { .. } | Projection::PtrDeref { .. } => {}
                Projection::Field {
                    struct_id,
                    field_idx,
                    ..
                } => {
                    let raw = self
                        .structs
                        .get(struct_id.0)
                        .and_then(|s| s.fields.get(*field_idx))
                        .and_then(|f| f.elem_rule.as_ref());
                    current = raw.map(|rule| {
                        self.instantiate_field_mir_elem_rule(
                            rule,
                            place.base,
                            &place.projections[..proj_idx],
                            *struct_id,
                        )
                    });
                }
                Projection::Index { .. } => {
                    current = match current {
                        Some(MirElemRule::Nested { depth, inner }) if depth > 2 => {
                            Some(MirElemRule::Nested {
                                depth: depth - 1,
                                inner,
                            })
                        }
                        Some(MirElemRule::Nested { inner, .. }) => Some(*inner),
                        _ => None,
                    };
                }
            }
        }
        current
    }

    fn instantiate_field_mir_elem_rule(
        &self,
        rule: &MirElemRule,
        base: PlaceBase,
        prefix: &[Projection],
        struct_id: denim_sema::StructId,
    ) -> MirElemRule {
        let map_bound = |bound: &MirRuleBound| -> MirRuleBound {
            let MirRuleBound::SelfField(other_idx) = bound else {
                return bound.clone();
            };
            if let Some(field) = self
                .structs
                .get(struct_id.0)
                .and_then(|s| s.fields.get(*other_idx))
            {
                let mut projections = prefix.to_vec();
                projections.push(Projection::Field {
                    struct_id,
                    field_idx: *other_idx,
                    field_ty: field.ty.clone(),
                });
                return MirRuleBound::Place(Place {
                    base,
                    projections,
                    ty: field.ty.clone(),
                });
            }
            bound.clone()
        };
        match rule {
            MirElemRule::Cmp { op, rhs } => MirElemRule::Cmp {
                op: *op,
                rhs: map_bound(rhs),
            },
            MirElemRule::Range { lo, hi, inclusive } => MirElemRule::Range {
                lo: map_bound(lo),
                hi: map_bound(hi),
                inclusive: *inclusive,
            },
            MirElemRule::Nested { depth, inner } => MirElemRule::Nested {
                depth: *depth,
                inner: Box::new(
                    self.instantiate_field_mir_elem_rule(inner, base, prefix, struct_id),
                ),
            },
        }
    }

    pub(in crate::lower) fn resolve_collection_hir_rule(
        &self,
        explicit: Option<&HirRule>,
        ty: &Type,
    ) -> Option<HirRule> {
        let elem_ty = collection_elem_hir_ty(ty)?;
        explicit.cloned().or_else(|| {
            scalar_rule_for_hir_ty(
                elem_ty,
                &self.hir_mod.distincts,
                &self.hir_mod.type_alias_rules,
            )
        })
    }

    pub(in crate::lower) fn resolve_nested_mir_elem_rule(
        &self,
        explicit: Option<&HirRule>,
        ty: &Type,
        hir_fn: &HirFn,
    ) -> Option<MirElemRule> {
        if let Some(exp) = explicit {
            collection_elem_hir_ty(ty)?;
            return self.lower_fn_elem_rule(exp, hir_fn);
        }
        let (depth, leaf) = peel_collection_layers(ty);
        if depth == 0 {
            return None;
        }
        let rule = scalar_rule_for_hir_ty(
            leaf,
            &self.hir_mod.distincts,
            &self.hir_mod.type_alias_rules,
        )?;
        let inner = self.lower_fn_elem_rule(&rule, hir_fn)?;
        Some(wrap_nested_elem_rule(depth, inner))
    }

    fn lower_fn_bound(&self, expr: &HirExpr, hir_fn: &HirFn) -> Option<MirRuleBound> {
        if let Some(v) = eval_const_int_mir(expr, &self.hir_mod.consts) {
            return Some(MirRuleBound::Int(v));
        }
        if let HirExprKind::Local(lid) = &expr.kind
            && let Some(place) = self.resolve_hir_local_place(*lid, self.lower_ty(&expr.ty))
        {
            if place.projections.is_empty()
                && let PlaceBase::Local(mir_id) = place.base
            {
                return Some(MirRuleBound::Local(mir_id));
            }
            return Some(MirRuleBound::Place(place));
        }
        if let Some((_, place)) = self.resolve_pure_place(expr, hir_fn, false) {
            return Some(MirRuleBound::Place(place));
        }
        None
    }

    pub(in crate::lower) fn lower_fn_elem_rule(
        &self,
        rule: &HirRule,
        hir_fn: &HirFn,
    ) -> Option<MirElemRule> {
        match &rule.kind {
            HirRuleKind::Range { lo, hi, inclusive } => Some(MirElemRule::Range {
                lo: self.lower_fn_bound(lo, hir_fn)?,
                hi: self.lower_fn_bound(hi, hir_fn)?,
                inclusive: *inclusive,
            }),
            HirRuleKind::Cmp { op, rhs } => Some(MirElemRule::Cmp {
                op: map_rule_cmp_op(*op)?,
                rhs: self.lower_fn_bound(rhs, hir_fn)?,
            }),
        }
    }

    /// The rule and leaf type that the zeroed numbers of a nested array must satisfy, as in
    /// `[4][4]Cell{}`. Sema records `elem_rule` for one layer only.
    pub(in crate::lower) fn nested_zero_elem_rule<'t>(
        &self,
        elem: &'t Type,
    ) -> Option<(HirRule, &'t Type)> {
        let mut leaf = elem;
        let mut depth = 0;
        while let Type::Array { elem, len } = leaf.peel_alias() {
            if *len == 0 {
                return None;
            }
            leaf = elem;
            depth += 1;
        }
        if depth == 0 {
            return None;
        }
        let rule = scalar_rule_for_hir_ty(
            leaf,
            &self.hir_mod.distincts,
            &self.hir_mod.type_alias_rules,
        )?;
        Some((rule, leaf))
    }

    pub(in crate::lower) fn lent_elem_hir_rule(
        &self,
        expr: &HirExpr,
        hir_fn: &HirFn,
    ) -> Option<HirRule> {
        match &expr.kind {
            HirExprKind::Index { object, .. } => self.expr_elem_rule(object, hir_fn),
            HirExprKind::Local(lid) => {
                let &(mir_id, by_ptr) = self.hir_local_map.get(lid)?;
                if by_ptr {
                    self.mut_elem_ptr_rules.get(&mir_id).map(|(_, r)| r.clone())
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub(in crate::lower) fn emit_elem_rule_check_place(
        &mut self,
        elem_place: &Place,
        elem_ty: &MirType,
        rule: &HirRule,
        span: Span,
        hir_fn: &HirFn,
    ) {
        self.emit_elem_rule_check_single(
            &Operand::Copy(elem_place.clone()),
            elem_ty,
            rule,
            span,
            hir_fn,
        );
    }

    pub(in crate::lower) fn lower_into_collection_dest(
        &mut self,
        value: &HirExpr,
        dest: Place,
        dst_hir_rule: Option<&HirRule>,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let Some(erule) = dst_hir_rule else {
            self.lower_expr_into(value, dest, hir_fn);
            return;
        };
        if is_guaranteed_empty_collection_expr(value) {
            self.lower_expr_into(value, dest, hir_fn);
            return;
        }
        let wanted_mir = self.lower_fn_elem_rule(erule, hir_fn);
        if let Some(ref wanted) = wanted_mir
            && self.expr_has_same_mir_elem_rule(value, wanted)
        {
            self.lower_expr_into(value, dest, hir_fn);
            return;
        }
        if is_element_checkable_collection_lit(value) {
            let prev = self.active_lit_elem_rule.replace(erule.clone());
            self.lower_expr_into(value, dest, hir_fn);
            self.active_lit_elem_rule = prev;
            return;
        }
        if matches!(
            value.kind,
            HirExprKind::If { .. } | HirExprKind::Switch { .. }
        ) {
            let tmp = self.alloc_temp(dest.ty.clone());
            let tp = Place::local(tmp, dest.ty.clone());
            self.lower_expr_into(value, tp.clone(), hir_fn);
            if !self.terminated {
                let mv = self.operand_for_move(tp);
                self.emit_assign(dest.clone(), Rvalue::Use(mv));
                self.emit_collection_elem_rule_loop(&dest, erule, span, hir_fn);
            }
            return;
        }
        self.lower_expr_into(value, dest.clone(), hir_fn);
        if !self.terminated
            && !matches!(
                value.kind,
                HirExprKind::ArrayZero {
                    elem_rule: Some(_),
                    ..
                }
            )
        {
            self.emit_collection_elem_rule_loop(&dest, erule, span, hir_fn);
        }
    }

    pub(in crate::lower) fn expr_has_same_mir_elem_rule(
        &self,
        expr: &HirExpr,
        wanted: &MirElemRule,
    ) -> bool {
        self.expr_guaranteed_mir_elem_rule(expr, &self.hir_local_map)
            .as_ref()
            == Some(wanted)
    }

    pub(in crate::lower) fn expr_has_same_mir_elem_rule_with_map(
        &self,
        expr: &HirExpr,
        wanted: &MirElemRule,
        local_map: &HashMap<denim_sema::LocalId, (MirLocalId, bool)>,
    ) -> bool {
        self.expr_guaranteed_mir_elem_rule(expr, local_map).as_ref() == Some(wanted)
    }

    fn expr_guaranteed_mir_elem_rule(
        &self,
        expr: &HirExpr,
        local_map: &HashMap<denim_sema::LocalId, (MirLocalId, bool)>,
    ) -> Option<MirElemRule> {
        match &expr.kind {
            HirExprKind::Local(lid) => {
                let &(mir_id, _) = local_map.get(lid)?;
                self.locals.get(mir_id.0)?.elem_rule.clone()
            }
            HirExprKind::Const(cid) => {
                let c = self.hir_mod.consts.get(cid.0)?;
                lower_static_hir_elem_rule(
                    c.elem_rule.as_ref(),
                    &c.ty,
                    &self.hir_mod.consts,
                    &self.hir_mod.distincts,
                    &self.hir_mod.type_alias_rules,
                    None,
                )
            }
            HirExprKind::Field {
                object,
                field: HirField::StructField(f_idx),
            } => {
                let Type::Struct(sid) = object.ty.peel_alias() else {
                    return None;
                };
                let raw = self
                    .structs
                    .get(sid.0)?
                    .fields
                    .get(*f_idx)?
                    .elem_rule
                    .as_ref()?;
                if rule_mentions_self_field(raw) {
                    return None;
                }
                Some(raw.clone())
            }
            HirExprKind::Call { callee, .. } => {
                let callee_fn = self.hir_mod.functions.get(callee.0)?;
                let ret_rule = match callee_fn.return_rule.as_ref() {
                    Some(HirReturnRule::Elem(r)) => Some(r),
                    _ => None,
                };
                lower_static_hir_elem_rule(
                    ret_rule,
                    &callee_fn.return_type,
                    &self.hir_mod.consts,
                    &self.hir_mod.distincts,
                    &self.hir_mod.type_alias_rules,
                    None,
                )
            }
            HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::Slice { object: inner, .. } => {
                self.expr_guaranteed_mir_elem_rule(inner, local_map)
            }
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListClone | HirMethod::ListTryClone | HirMethod::ValueClone,
                ..
            } => self.expr_guaranteed_mir_elem_rule(receiver, local_map),
            HirExprKind::Index { object, .. } => {
                let outer = self.expr_guaranteed_mir_elem_rule(object, local_map)?;
                match outer {
                    MirElemRule::Nested { depth, inner } if depth > 2 => {
                        Some(MirElemRule::Nested {
                            depth: depth - 1,
                            inner,
                        })
                    }
                    MirElemRule::Nested { inner, .. } => Some(*inner),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// Checks every element of `coll_place` against `rule` by calling the deduplicated
    /// synthetic `__check_coll_rule_*` function (or an inline branch loop under `bind else`).
    pub(in crate::lower) fn emit_collection_elem_rule_loop(
        &mut self,
        coll_place: &Place,
        rule: &HirRule,
        span: Span,
        hir_fn: &HirFn,
    ) {
        if self.bind_else_fail.is_some() {
            self.emit_collection_bind_else_loop(coll_place, rule, span, hir_fn);
            return;
        }
        let Some((_, _, elem_ty)) = collection_container_info(&coll_place.ty) else {
            return;
        };
        let first_arg = Operand::Copy(coll_place.clone());
        let Some(lowered) = self.lower_elem_rule_check_args(first_arg, rule, hir_fn) else {
            return;
        };
        let key = ElemRuleFnKey {
            coll_ty: Some(coll_place.ty.clone()),
            elem_ty,
            extra_param_tys: lowered.extra_param_tys,
            spec: lowered.spec,
            rule_text: rule.text.clone(),
            rule_span: rule.span,
        };
        let callee = self.get_or_build_elem_rule_check_fn(key, &lowered.extra_param_names);
        let line = self.line_index.line_of(span.start);
        let arg_spans = vec![span; lowered.args.len()];
        self.emit(MirStmt::Call {
            dest: None,
            callee,
            args: lowered.args,
            arg_spans,
            span,
            line,
        });
    }

    fn emit_collection_bind_else_loop(
        &mut self,
        coll_place: &Place,
        rule: &HirRule,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let Some((container, len_container, elem_ty)) = collection_container_info(&coll_place.ty)
        else {
            return;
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
        let msg = self.build_rule_message("elem", val_op.clone(), &elem_ty, rule, hir_fn);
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
                    operand_ty: int_ty.clone(),
                    result_ty: int_ty,
                },
            );
            self.terminate(Terminator::Goto(header_bb));
        }

        self.switch_to(exit_bb);
    }

    /// Checks a single value `val_op` against a collection's element rule (`xs[i] = v` / `xs.push(v)`)
    /// by calling the deduplicated synthetic `__check_elem_rule_*` function for that rule.
    pub(in crate::lower) fn emit_elem_rule_check_single(
        &mut self,
        val_op: &Operand,
        elem_ty: &MirType,
        rule: &HirRule,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let Some(lowered) = self.lower_elem_rule_check_args(val_op.clone(), rule, hir_fn) else {
            return;
        };
        let key = ElemRuleFnKey {
            coll_ty: None,
            elem_ty: elem_ty.clone(),
            extra_param_tys: lowered.extra_param_tys,
            spec: lowered.spec,
            rule_text: rule.text.clone(),
            rule_span: rule.span,
        };
        let callee = self.get_or_build_elem_rule_check_fn(key, &lowered.extra_param_names);
        let line = self.line_index.line_of(span.start);
        let arg_spans = vec![span; lowered.args.len()];
        self.emit(MirStmt::Call {
            dest: None,
            callee,
            args: lowered.args,
            arg_spans,
            span,
            line,
        });
    }

    fn lower_elem_rule_check_args(
        &mut self,
        first_arg: Operand,
        rule: &HirRule,
        hir_fn: &HirFn,
    ) -> Option<LoweredElemCheckArgs> {
        let mut args = vec![first_arg];
        let mut extra_param_tys = Vec::new();
        let mut extra_param_names = Vec::new();
        let spec = match &rule.kind {
            HirRuleKind::Cmp { op, rhs } => {
                let mir_op = map_rule_cmp_op(*op)?;
                let rhs_spec = self.lower_elem_check_bound(
                    rhs,
                    &mut args,
                    &mut extra_param_tys,
                    &mut extra_param_names,
                    hir_fn,
                )?;
                MirElemRuleSpec::Cmp {
                    op: mir_op,
                    rhs: rhs_spec,
                }
            }
            HirRuleKind::Range { lo, hi, inclusive } => {
                let lo_spec = self.lower_elem_check_bound(
                    lo,
                    &mut args,
                    &mut extra_param_tys,
                    &mut extra_param_names,
                    hir_fn,
                )?;
                let hi_spec = self.lower_elem_check_bound(
                    hi,
                    &mut args,
                    &mut extra_param_tys,
                    &mut extra_param_names,
                    hir_fn,
                )?;
                MirElemRuleSpec::Range {
                    lo: lo_spec,
                    hi: hi_spec,
                    inclusive: *inclusive,
                }
            }
        };
        Some(LoweredElemCheckArgs {
            args,
            extra_param_tys,
            extra_param_names,
            spec,
        })
    }

    fn lower_elem_check_bound(
        &mut self,
        expr: &HirExpr,
        args: &mut Vec<Operand>,
        extra_param_tys: &mut Vec<MirType>,
        extra_param_names: &mut Vec<String>,
        hir_fn: &HirFn,
    ) -> Option<MirElemBoundSpec> {
        if let Some(v) = eval_const_int_mir(expr, &self.hir_mod.consts) {
            return Some(MirElemBoundSpec::Int(v));
        }
        let op = self.lower_expr_operand(expr, hir_fn);
        if self.terminated {
            return None;
        }
        let param_idx = args.len();
        let ty = self.lower_ty(&expr.ty);
        let name = self
            .source_expr_for_span(expr.span)
            .unwrap_or_else(|| format!("bound_{}", extra_param_names.len()));
        args.push(op);
        extra_param_tys.push(ty);
        extra_param_names.push(name);
        Some(MirElemBoundSpec::Param(param_idx))
    }

    fn get_or_build_elem_rule_check_fn(
        &mut self,
        key: ElemRuleFnKey,
        extra_param_names: &[String],
    ) -> FnId {
        if let Some(&existing) = self.elem_rule_fns.get(&key) {
            return existing;
        }
        let fn_idx = self.elem_rule_fns.len();
        let fn_id = FnId(self.base_fn_count + self.extra_fns.len());
        let decl_line = self.line_index.line_of(key.rule_span.start);
        let mf = if key.coll_ty.is_some() {
            build_coll_rule_check_fn(fn_id, fn_idx, &key, extra_param_names, decl_line)
        } else {
            build_elem_rule_check_fn(fn_id, fn_idx, &key, extra_param_names, decl_line)
        };
        self.extra_fns.push(mf);
        self.elem_rule_fns.insert(key, fn_id);
        fn_id
    }

    /// Emits a prover-only `EntryAssume` when reading an element from a ruled collection (`xs[i]`).
    pub(in crate::lower) fn emit_elem_rule_assume(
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

    /// Returns the element rule attached to a collection expression (if any), including
    /// ruled `distinct` element types on `const` tables and other arrays/views/lists.
    pub(in crate::lower) fn expr_elem_rule(
        &self,
        expr: &HirExpr,
        hir_fn: &HirFn,
    ) -> Option<HirRule> {
        let direct = match &expr.kind {
            HirExprKind::ListZero { elem_rule, .. } | HirExprKind::ArrayZero { elem_rule, .. } => {
                elem_rule.as_deref().cloned()
            }
            HirExprKind::Local(lid) => hir_fn.locals.get(lid.0).and_then(|l| l.elem_rule.clone()),
            HirExprKind::Const(cid) => self
                .hir_mod
                .consts
                .get(cid.0)
                .and_then(|c| c.elem_rule.clone()),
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
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::ListClone | HirMethod::ListTryClone | HirMethod::ValueClone,
                ..
            } => return self.expr_elem_rule(receiver, hir_fn),
            HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::Slice { object: inner, .. } => {
                return self.expr_elem_rule(inner, hir_fn);
            }
            _ => None,
        };
        if direct.is_some() {
            return direct;
        }
        let elem_ty = collection_elem_hir_ty(&expr.ty)?;
        scalar_rule_for_hir_ty(
            elem_ty,
            &self.hir_mod.distincts,
            &self.hir_mod.type_alias_rules,
        )
    }
}

fn collection_container_info(ty: &MirType) -> Option<(IndexContainer, LenContainer, MirType)> {
    match ty {
        MirType::Array { len, elem } => Some((
            IndexContainer::FixedArray(*len),
            LenContainer::FixedArray(*len),
            (**elem).clone(),
        )),
        MirType::View { elem } => {
            Some((IndexContainer::View, LenContainer::View, (**elem).clone()))
        }
        MirType::List { elem } => {
            Some((IndexContainer::List, LenContainer::List, (**elem).clone()))
        }
        _ => None,
    }
}

fn push_elem_check_local(
    locals: &mut Vec<MirLocal>,
    name: String,
    ty: MirType,
    is_param: bool,
    source_expr: Option<String>,
    rule_span: Span,
    decl_line: u32,
) -> MirLocalId {
    let id = MirLocalId(locals.len());
    locals.push(MirLocal {
        id,
        name,
        ty,
        is_param,
        is_temp: !is_param,
        is_mut: false,
        mode: ParamMode::Read,
        is_ghost: false,
        is_with_loan: false,
        is_borrowed: false,
        decl_depth: 0,
        source_expr,
        elem_rule: None,
        decl_span: rule_span,
        decl_line,
    });
    id
}

fn build_elem_rule_cond(
    key: &ElemRuleFnKey,
    elem_op: &Operand,
    decl_line: u32,
    locals: &mut Vec<MirLocal>,
    stmts: &mut Vec<MirStmt>,
) -> Operand {
    let elem_int_kind = key.elem_ty.as_int().unwrap_or(IntKind::Int);
    let resolve_bound = |spec: MirElemBoundSpec| -> Operand {
        match spec {
            MirElemBoundSpec::Int(v) => Operand::ConstInt(v, elem_int_kind),
            MirElemBoundSpec::Param(idx) => Operand::Copy(Place::local(
                MirLocalId(idx),
                key.extra_param_tys[idx - 1].clone(),
            )),
        }
    };
    let mut emit_cmp =
        |op: BinaryOp, lhs: Operand, rhs: Operand, op_ty: MirType, name: Option<String>| {
            let id = push_elem_check_local(
                locals,
                format!("_t{}", locals.len()),
                MirType::Bool,
                false,
                name,
                key.rule_span,
                decl_line,
            );
            stmts.push(MirStmt::Assign {
                place: Place::local(id, MirType::Bool),
                rvalue: Box::new(Rvalue::Binary {
                    op,
                    lhs,
                    rhs,
                    operand_ty: op_ty,
                    result_ty: MirType::Bool,
                }),
                span: key.rule_span,
                line: decl_line,
            });
            Operand::Copy(Place::local(id, MirType::Bool))
        };

    let cond_name = Some(format_rule_cond_name(
        Some("elem".to_string()),
        &key.rule_text,
    ));
    match &key.spec {
        MirElemRuleSpec::Cmp { op, rhs } => emit_cmp(
            mir_cmp_to_binop(*op),
            elem_op.clone(),
            resolve_bound(*rhs),
            key.elem_ty.clone(),
            cond_name,
        ),
        MirElemRuleSpec::Range { lo, hi, inclusive } => {
            let c1 = emit_cmp(
                BinaryOp::GtEq,
                elem_op.clone(),
                resolve_bound(*lo),
                key.elem_ty.clone(),
                None,
            );
            let hi_op = if *inclusive {
                BinaryOp::LtEq
            } else {
                BinaryOp::Lt
            };
            let c2 = emit_cmp(
                hi_op,
                elem_op.clone(),
                resolve_bound(*hi),
                key.elem_ty.clone(),
                None,
            );
            emit_cmp(BinaryOp::And, c1, c2, MirType::Bool, cond_name)
        }
    }
}

fn build_elem_rule_message(
    key: &ElemRuleFnKey,
    elem_op: Operand,
    extra_param_names: &[String],
) -> Vec<crate::ir::MirPrintPart> {
    let mut msg_values: Vec<RuleMsgValue> =
        vec![("elem".to_string(), elem_op, key.elem_ty.clone())];
    for (i, bty) in key.extra_param_tys.iter().enumerate() {
        let label = extra_param_names
            .get(i)
            .cloned()
            .unwrap_or_else(|| format!("bound_{i}"));
        msg_values.push((
            label,
            Operand::Copy(Place::local(MirLocalId(i + 1), bty.clone())),
            bty.clone(),
        ));
    }
    format_rule_failure_message(&key.rule_text, msg_values)
}

fn build_elem_rule_check_fn(
    fn_id: FnId,
    fn_idx: usize,
    key: &ElemRuleFnKey,
    extra_param_names: &[String],
    decl_line: u32,
) -> MirFn {
    let mut locals = Vec::new();
    let mut params = Vec::new();

    let elem_id = push_elem_check_local(
        &mut locals,
        "elem".to_string(),
        key.elem_ty.clone(),
        true,
        None,
        key.rule_span,
        decl_line,
    );
    params.push(elem_id);

    for (i, bty) in key.extra_param_tys.iter().enumerate() {
        let bid = push_elem_check_local(
            &mut locals,
            format!("bound_{i}"),
            bty.clone(),
            true,
            None,
            key.rule_span,
            decl_line,
        );
        params.push(bid);
    }

    let param_modes = vec![ParamMode::Read; params.len()];
    let param_enters_type_param = vec![false; params.len()];
    let mut stmts = Vec::new();
    let elem_op = Operand::Copy(Place::local(elem_id, key.elem_ty.clone()));
    let cond = build_elem_rule_cond(key, &elem_op, decl_line, &mut locals, &mut stmts);
    let message = build_elem_rule_message(key, elem_op, extra_param_names);
    stmts.push(MirStmt::Check {
        kind: CheckKind::Assert,
        span: key.rule_span,
        line: decl_line,
        fact: Box::new(CheckFact::Assert {
            cond,
            is_test: false,
            message,
            walks_list: false,
            origin: AssertOrigin::ElemRule {
                rule_span: key.rule_span,
            },
        }),
        proved: false,
        certified: false,
        check_id: 0,
        template_check_idx: None,
    });

    MirFn {
        id: fn_id,
        vis_pub: false,
        pkg: None,
        name: format!("__check_elem_rule_{fn_idx}"),
        owner: None,
        is_generic_template: false,
        type_params: Vec::new(),
        c_name: None,
        instantiated_from: None,
        params,
        param_modes,
        param_enters_type_param,
        return_type: MirType::Void,
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: None,
        is_std: false,
        int_width: denim_sema::IntWidth::Portable32Or64,
        is_test: false,
        locals,
        blocks: vec![BasicBlock {
            id: BlockId(0),
            stmts,
            terminator: Terminator::Return(None),
            term_line: decl_line,
            term_span: key.rule_span,
            alloc_holder: None,
            in_alloc_none: false,
        }],
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        rule_check_struct: None,
        rule_check_elem: Some(key.spec.clone()),
        rule_check_coll: None,
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        entry_facts: Vec::new(),
        written_reqs: Vec::new(),
        span: key.rule_span,
        decl_line,
    }
}

fn build_coll_rule_check_fn(
    fn_id: FnId,
    fn_idx: usize,
    key: &ElemRuleFnKey,
    extra_param_names: &[String],
    decl_line: u32,
) -> MirFn {
    let coll_ty = key.coll_ty.clone().unwrap_or_else(|| key.elem_ty.clone());
    let Some((container, len_container, _)) = collection_container_info(&coll_ty) else {
        return build_elem_rule_check_fn(fn_id, fn_idx, key, extra_param_names, decl_line);
    };
    let mut locals = Vec::new();
    let mut params = Vec::new();

    let coll_id = push_elem_check_local(
        &mut locals,
        "coll".to_string(),
        coll_ty.clone(),
        true,
        None,
        key.rule_span,
        decl_line,
    );
    params.push(coll_id);
    for (i, bty) in key.extra_param_tys.iter().enumerate() {
        let bid = push_elem_check_local(
            &mut locals,
            format!("bound_{i}"),
            bty.clone(),
            true,
            None,
            key.rule_span,
            decl_line,
        );
        params.push(bid);
    }

    let blocks = build_coll_rule_loop_blocks(
        key,
        coll_id,
        &coll_ty,
        container,
        len_container,
        extra_param_names,
        decl_line,
        &mut locals,
    );
    let param_modes = vec![ParamMode::Read; params.len()];
    let param_enters_type_param = vec![false; params.len()];

    MirFn {
        id: fn_id,
        vis_pub: false,
        pkg: None,
        name: format!("__check_coll_rule_{fn_idx}"),
        owner: None,
        is_generic_template: false,
        type_params: Vec::new(),
        c_name: None,
        instantiated_from: None,
        params,
        param_modes,
        param_enters_type_param,
        return_type: MirType::Void,
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: None,
        is_std: false,
        int_width: denim_sema::IntWidth::Portable32Or64,
        is_test: false,
        locals,
        blocks,
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        rule_check_struct: None,
        rule_check_elem: None,
        rule_check_coll: Some(key.spec.clone()),
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        entry_facts: Vec::new(),
        written_reqs: Vec::new(),
        span: key.rule_span,
        decl_line,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_coll_rule_loop_blocks(
    key: &ElemRuleFnKey,
    coll_id: MirLocalId,
    coll_ty: &MirType,
    container: IndexContainer,
    len_container: LenContainer,
    extra_param_names: &[String],
    decl_line: u32,
    locals: &mut Vec<MirLocal>,
) -> Vec<BasicBlock> {
    let int_ty = MirType::Int(IntKind::Int);
    let mut new_tmp = |ty: MirType| {
        push_elem_check_local(
            locals,
            format!("_t{}", locals.len()),
            ty,
            false,
            None,
            key.rule_span,
            decl_line,
        )
    };
    let len_id = new_tmp(int_ty.clone());
    let idx_id = new_tmp(int_ty.clone());
    let cond_id = new_tmp(MirType::Bool);
    let elem_id = new_tmp(key.elem_ty.clone());
    let coll_place = Place::local(coll_id, coll_ty.clone());

    let entry_stmts = vec![
        MirStmt::Assign {
            place: Place::local(len_id, int_ty.clone()),
            rvalue: Box::new(Rvalue::Len {
                place: coll_place.clone(),
                container: len_container,
            }),
            span: key.rule_span,
            line: decl_line,
        },
        MirStmt::Assign {
            place: Place::local(idx_id, int_ty.clone()),
            rvalue: Box::new(Rvalue::Use(Operand::ConstInt(0, IntKind::Int))),
            span: key.rule_span,
            line: decl_line,
        },
    ];
    let header_stmts = vec![MirStmt::Assign {
        place: Place::local(cond_id, MirType::Bool),
        rvalue: Box::new(Rvalue::Binary {
            op: BinaryOp::Lt,
            lhs: Operand::Copy(Place::local(idx_id, int_ty.clone())),
            rhs: Operand::Copy(Place::local(len_id, int_ty.clone())),
            operand_ty: int_ty.clone(),
            result_ty: MirType::Bool,
        }),
        span: key.rule_span,
        line: decl_line,
    }];
    let body_stmts = build_coll_rule_body_stmts(
        key,
        coll_place,
        idx_id,
        elem_id,
        container,
        extra_param_names,
        decl_line,
        locals,
    );
    let make_bb = |id: usize, stmts: Vec<MirStmt>, terminator: Terminator| BasicBlock {
        id: BlockId(id),
        stmts,
        terminator,
        term_line: decl_line,
        term_span: key.rule_span,
        alloc_holder: None,
        in_alloc_none: false,
    };
    vec![
        make_bb(0, entry_stmts, Terminator::Goto(BlockId(1))),
        make_bb(
            1,
            header_stmts,
            Terminator::Branch {
                cond: Operand::Copy(Place::local(cond_id, MirType::Bool)),
                then_bb: BlockId(2),
                else_bb: BlockId(3),
                line: decl_line,
            },
        ),
        make_bb(2, body_stmts, Terminator::Goto(BlockId(1))),
        make_bb(3, Vec::new(), Terminator::Return(None)),
    ]
}

#[allow(clippy::too_many_arguments)]
fn build_coll_rule_body_stmts(
    key: &ElemRuleFnKey,
    mut elem_place: Place,
    idx_id: MirLocalId,
    elem_id: MirLocalId,
    container: IndexContainer,
    extra_param_names: &[String],
    decl_line: u32,
    locals: &mut Vec<MirLocal>,
) -> Vec<MirStmt> {
    let int_ty = MirType::Int(IntKind::Int);
    elem_place.projections.push(Projection::Index {
        index: Operand::Copy(Place::local(idx_id, int_ty.clone())),
        elem_ty: key.elem_ty.clone(),
        container,
    });
    elem_place.ty = key.elem_ty.clone();
    let elem_op = Operand::Copy(Place::local(elem_id, key.elem_ty.clone()));
    let mut body_stmts = vec![MirStmt::Assign {
        place: Place::local(elem_id, key.elem_ty.clone()),
        rvalue: Box::new(Rvalue::Use(Operand::Copy(elem_place))),
        span: key.rule_span,
        line: decl_line,
    }];
    let rule_cond = build_elem_rule_cond(key, &elem_op, decl_line, locals, &mut body_stmts);
    let message = build_elem_rule_message(key, elem_op, extra_param_names);
    body_stmts.push(MirStmt::Check {
        kind: CheckKind::Assert,
        span: key.rule_span,
        line: decl_line,
        fact: Box::new(CheckFact::Assert {
            cond: rule_cond,
            is_test: false,
            message,
            walks_list: true,
            origin: AssertOrigin::ElemRule {
                rule_span: key.rule_span,
            },
        }),
        proved: false,
        certified: false,
        check_id: 0,
        template_check_idx: None,
    });
    body_stmts.push(MirStmt::Assign {
        place: Place::local(idx_id, int_ty.clone()),
        rvalue: Box::new(Rvalue::Binary {
            op: BinaryOp::Add,
            lhs: Operand::Copy(Place::local(idx_id, int_ty.clone())),
            rhs: Operand::ConstInt(1, IntKind::Int),
            operand_ty: int_ty.clone(),
            result_ty: int_ty,
        }),
        span: key.rule_span,
        line: decl_line,
    });
    body_stmts
}

fn is_guaranteed_empty_collection_expr(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::ArrayLit(elems) => elems.is_empty(),
        HirExprKind::ListLit { elems, .. } => elems.is_empty(),
        HirExprKind::ListZero { .. } => true,
        HirExprKind::ArrayZero { len: 0, .. } => true,
        _ => false,
    }
}

fn is_element_checkable_collection_lit(expr: &HirExpr) -> bool {
    match &expr.kind {
        HirExprKind::ArrayLit(elems) => !elems.is_empty(),
        HirExprKind::ListLit { elems } => !elems.is_empty(),
        _ => false,
    }
}

fn rule_mentions_self_field(rule: &MirElemRule) -> bool {
    match rule {
        MirElemRule::Cmp { rhs, .. } => matches!(rhs, MirRuleBound::SelfField(_)),
        MirElemRule::Range { lo, hi, .. } => {
            matches!(lo, MirRuleBound::SelfField(_)) || matches!(hi, MirRuleBound::SelfField(_))
        }
        MirElemRule::Nested { inner, .. } => rule_mentions_self_field(inner),
    }
}
