//! Element-rule collection checks and assumptions (`CNT-02` for `[]T` / `[..]T` / `[N]T`).

use proto_sema::hir::{HirExpr, HirExprKind, HirField, HirFn, HirReturnRule, HirRule};
use proto_sema::{BinaryOp, IntKind, Span, Type};

use crate::ir::{
    AssertOrigin, IndexContainer, LenContainer, MirType, Operand, Place, Projection, Rvalue,
    Terminator,
};

use super::super::FnBuilder;

impl FnBuilder<'_, '_> {
    /// Emits a loop checking every element of `coll_place` against `rule` (`walks_list = true`).
    pub(in crate::lower) fn emit_collection_elem_rule_loop(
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
                    operand_ty: int_ty,
                    result_ty: MirType::Int(IntKind::Int),
                },
            );
            self.terminate(Terminator::Goto(header_bb));
        }
        self.switch_to(exit_bb);
    }

    /// Emits a single O(1) element-rule check (for `xs.push(v)`, `xs.try_push(v)`, `xs[i] = v`).
    pub(in crate::lower) fn emit_elem_rule_check_single(
        &mut self,
        val_op: &Operand,
        elem_ty: &MirType,
        rule: &HirRule,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let msg = self.build_rule_message("elem", val_op.clone(), elem_ty, rule, hir_fn);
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
            HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::Slice { object: inner, .. } => self.expr_elem_rule(inner, hir_fn),
            _ => None,
        };
        if direct.is_some() {
            return direct;
        }
        let elem_ty = match expr.ty.peel_alias() {
            Type::Array { elem, .. } | Type::View(elem) | Type::List(elem) => Some(elem.as_ref()),
            _ => None,
        };
        elem_ty.and_then(|et| self.distinct_rule_for_ty(et).map(|(_, rule)| rule))
    }
}
