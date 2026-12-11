//! Short-circuit jump lowering for boolean conditions (`if`, `for`, `assert`).
//!
//! `&&`, `||`, and `!` in control-flow and `assert` positions branch directly on
//! each comparison without materializing a merged boolean temporary, and
//! `assert(a && b)` lowers to one `MirStmt::Check` per conjunct naming the
//! failing part with its runtime values (M5c item 15b). Value-position `&&`
//! and `||` keep the merged-bool lowering in `expr.rs`.

use std::collections::HashMap;

use proto_sema::hir::{HirExpr, HirExprKind, HirFn};
use proto_sema::{BinaryOp, Span, UnaryOp};

use crate::ir::{
    AssertOrigin, BlockId, CheckFact, CheckKind, MirLocalId, MirPrintPart, Terminator,
};

use super::builder::{DirtyFields, FnBuilder};
use super::contracts::RuleMsgValue;

pub(super) type DirtyMap = HashMap<(MirLocalId, Vec<usize>), DirtyFields>;

pub(super) struct BranchOutcomes {
    pub(super) reaches_true: bool,
    pub(super) true_dirty: DirtyMap,
    pub(super) reaches_false: bool,
    pub(super) false_dirty: DirtyMap,
}

impl BranchOutcomes {
    fn empty() -> Self {
        Self {
            reaches_true: false,
            true_dirty: HashMap::new(),
            reaches_false: false,
            false_dirty: HashMap::new(),
        }
    }
}

pub(super) struct AssertSpec<'a> {
    pub(super) prefix: &'a str,
    pub(super) kind: CheckKind,
    pub(super) is_test: bool,
    pub(super) walks_list: bool,
    pub(super) origin: AssertOrigin,
    pub(super) check_span: Span,
    pub(super) use_part_span: bool,
    pub(super) emit_message: bool,
    pub(super) strip_self: bool,
    pub(super) fallback_text: &'a str,
}

impl FnBuilder<'_, '_> {
    /// Lowers a boolean condition into direct CFG jumps to `true_bb` and `false_bb`,
    /// decomposing `&&`, `||`, and `!` without creating a merged boolean temporary.
    pub(super) fn lower_cond_branch(
        &mut self,
        cond: &HirExpr,
        true_bb: BlockId,
        false_bb: BlockId,
        hir_fn: &HirFn,
    ) -> BranchOutcomes {
        match &cond.kind {
            HirExprKind::Unary {
                op: UnaryOp::Not,
                expr: inner,
            } => {
                let inner_out = self.lower_cond_branch(inner, false_bb, true_bb, hir_fn);
                BranchOutcomes {
                    reaches_true: inner_out.reaches_false,
                    true_dirty: inner_out.false_dirty,
                    reaches_false: inner_out.reaches_true,
                    false_dirty: inner_out.true_dirty,
                }
            }
            HirExprKind::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => {
                let rhs_bb = self.new_block();
                let lhs_out = self.lower_cond_branch(lhs, rhs_bb, false_bb, hir_fn);
                let mut out = BranchOutcomes {
                    reaches_true: false,
                    true_dirty: HashMap::new(),
                    reaches_false: lhs_out.reaches_false,
                    false_dirty: lhs_out.false_dirty,
                };
                if lhs_out.reaches_true {
                    self.switch_to(rhs_bb);
                    self.dirty_structs = lhs_out.true_dirty;
                    let rhs_out = self.lower_cond_branch(rhs, true_bb, false_bb, hir_fn);
                    if rhs_out.reaches_true {
                        out.reaches_true = true;
                        Self::merge_dirty_structs(&mut out.true_dirty, &rhs_out.true_dirty);
                    }
                    if rhs_out.reaches_false {
                        out.reaches_false = true;
                        Self::merge_dirty_structs(&mut out.false_dirty, &rhs_out.false_dirty);
                    }
                }
                out
            }
            HirExprKind::Binary {
                op: BinaryOp::Or,
                lhs,
                rhs,
            } => {
                let rhs_bb = self.new_block();
                let lhs_out = self.lower_cond_branch(lhs, true_bb, rhs_bb, hir_fn);
                let mut out = BranchOutcomes {
                    reaches_true: lhs_out.reaches_true,
                    true_dirty: lhs_out.true_dirty,
                    reaches_false: false,
                    false_dirty: HashMap::new(),
                };
                if lhs_out.reaches_false {
                    self.switch_to(rhs_bb);
                    self.dirty_structs = lhs_out.false_dirty;
                    let rhs_out = self.lower_cond_branch(rhs, true_bb, false_bb, hir_fn);
                    if rhs_out.reaches_true {
                        out.reaches_true = true;
                        Self::merge_dirty_structs(&mut out.true_dirty, &rhs_out.true_dirty);
                    }
                    if rhs_out.reaches_false {
                        out.reaches_false = true;
                        Self::merge_dirty_structs(&mut out.false_dirty, &rhs_out.false_dirty);
                    }
                }
                out
            }
            _ => {
                self.current_line = self.line_index.line_of(cond.span.start);
                let op = self.lower_expr_operand(cond, hir_fn);
                if self.terminated {
                    return BranchOutcomes::empty();
                }
                self.terminate_branch(op, true_bb, false_bb);
                BranchOutcomes {
                    reaches_true: true,
                    true_dirty: self.dirty_structs.clone(),
                    reaches_false: true,
                    false_dirty: self.dirty_structs.clone(),
                }
            }
        }
    }

    /// Lowers an `assert` / contract condition:
    /// - `a && b` splits left-to-right into separate checks naming each failing part.
    /// - `a || b` branches on `a` to skip `b` when `a` holds, checking `b` on the false edge.
    pub(super) fn lower_assert_cond(
        &mut self,
        cond: &HirExpr,
        spec: &AssertSpec<'_>,
        hir_fn: &HirFn,
    ) {
        let split_and = matches!(
            cond.kind,
            HirExprKind::Binary {
                op: BinaryOp::And,
                ..
            }
        );
        self.lower_assert_cond_inner(cond, spec, hir_fn, None, split_and);
    }

    fn lower_assert_cond_inner(
        &mut self,
        cond: &HirExpr,
        spec: &AssertSpec<'_>,
        hir_fn: &HirFn,
        msg_expr: Option<&HirExpr>,
        split_and: bool,
    ) {
        if self.terminated {
            return;
        }
        match &cond.kind {
            HirExprKind::Binary {
                op: BinaryOp::And,
                lhs,
                rhs,
            } => {
                self.lower_assert_cond_inner(lhs, spec, hir_fn, None, true);
                if !self.terminated {
                    self.lower_assert_cond_inner(rhs, spec, hir_fn, None, true);
                }
            }
            HirExprKind::Binary {
                op: BinaryOp::Or,
                lhs,
                rhs,
            } => {
                let outer_msg = msg_expr.unwrap_or(cond);
                let ok_bb = self.new_block();
                let rhs_bb = self.new_block();
                let lhs_out = self.lower_cond_branch(lhs, ok_bb, rhs_bb, hir_fn);
                let mut ok_dirty = HashMap::new();
                let mut reaches_ok = false;
                if lhs_out.reaches_true {
                    reaches_ok = true;
                    Self::merge_dirty_structs(&mut ok_dirty, &lhs_out.true_dirty);
                }
                if lhs_out.reaches_false {
                    self.switch_to(rhs_bb);
                    self.dirty_structs = lhs_out.false_dirty;
                    // Inside the false branch of `lhs || rhs`, `rhs` only holds conditionally,
                    // so downgrade `LoopInvariant` to `Body` to avoid hoisting `rhs` to the header.
                    let rhs_origin = match spec.origin {
                        AssertOrigin::LoopInvariant { .. } => AssertOrigin::Body,
                        other => other,
                    };
                    let rhs_spec = AssertSpec {
                        origin: rhs_origin,
                        ..*spec
                    };
                    self.lower_assert_cond_inner(rhs, &rhs_spec, hir_fn, Some(outer_msg), false);
                    if !self.terminated {
                        reaches_ok = true;
                        Self::merge_dirty_structs(&mut ok_dirty, &self.dirty_structs);
                        self.terminate(Terminator::Goto(ok_bb));
                    }
                }
                self.switch_to(ok_bb);
                self.dirty_structs = ok_dirty;
                if !reaches_ok {
                    self.terminated = true;
                }
            }
            _ => {
                let check_span = if spec.use_part_span && split_and {
                    cond.span
                } else {
                    spec.check_span
                };
                self.current_span = check_span;
                self.current_line = self.line_index.line_of(check_span.start);
                let cond_op = self.lower_expr_operand(cond, hir_fn);
                if self.terminated {
                    return;
                }
                let message = if spec.emit_message {
                    let display_expr = msg_expr.unwrap_or(cond);
                    self.build_assert_message(spec, display_expr, hir_fn)
                } else {
                    Vec::new()
                };
                self.emit_check(
                    spec.kind,
                    check_span,
                    CheckFact::Assert {
                        cond: cond_op,
                        is_test: spec.is_test,
                        message,
                        walks_list: spec.walks_list,
                        origin: spec.origin,
                    },
                );
            }
        }
    }

    fn build_assert_message(
        &mut self,
        spec: &AssertSpec<'_>,
        display_expr: &HirExpr,
        hir_fn: &HirFn,
    ) -> Vec<MirPrintPart> {
        let expr_text = self
            .source
            .get(display_expr.span.start..display_expr.span.end)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .unwrap_or(spec.fallback_text);
        let mut values: Vec<RuleMsgValue> = Vec::new();
        self.collect_expr_ref_values(display_expr, hir_fn, spec.strip_self, &mut values);
        format_assert_failure_message(spec.prefix, expr_text, values)
    }
}

pub(super) fn format_assert_failure_message(
    prefix: &str,
    expr_text: &str,
    values: Vec<RuleMsgValue>,
) -> Vec<MirPrintPart> {
    if values.is_empty() {
        return vec![MirPrintPart::Literal(format!("{prefix}: {expr_text}"))];
    }
    let mut parts = Vec::with_capacity(values.len() * 2 + 2);
    parts.push(MirPrintPart::Literal(format!("{prefix}: {expr_text} (")));
    for (pos, (name, operand, ty)) in values.into_iter().enumerate() {
        let sep = if pos == 0 {
            format!("{name} = ")
        } else {
            format!(", {name} = ")
        };
        parts.push(MirPrintPart::Literal(sep));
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
