//! Checks the rules of structs and enum payloads inside constants. No code runs to build a
//! constant, so nothing else would check them.

use crate::SemaError;
use crate::hir::{
    ConstValue, HirConst, HirExpr, HirExprKind, HirField, HirIntLit, HirRule, HirRuleKind,
};
use crate::types::{StructId, Type};
use denim_syntax::Span;
use denim_syntax::ast::BinaryOp;

use super::Checker;

impl Checker<'_> {
    /// Checks every rule that the value of a constant has to keep. `consts` are the constants
    /// it may name.
    pub(super) fn check_const_type_rules(&mut self, value: &HirExpr, consts: &[HirConst]) {
        match &value.kind {
            HirExprKind::StructLit { struct_id, fields } => {
                self.check_const_struct_rules(*struct_id, fields, value.span, consts);
            }
            HirExprKind::ArrayLit(elems) => {
                for elem in elems {
                    self.check_const_type_rules(elem, consts);
                }
            }
            HirExprKind::ArrayZero { len, elem, .. } if *len > 0 => {
                let zero = self.const_zero(elem, value.span);
                self.check_const_type_rules(&zero, consts);
            }
            HirExprKind::OptionSome(inner)
            | HirExprKind::ResultErr(inner)
            | HirExprKind::ResultOk(Some(inner))
            | HirExprKind::DistinctCast(inner) => self.check_const_type_rules(inner, consts),
            HirExprKind::EnumVariant {
                enum_id,
                variant_idx,
                args,
            } => {
                for (idx, arg) in args.iter().enumerate() {
                    self.check_const_type_rules(arg, consts);
                    let rule = self.enum_defs[enum_id.0].variants[*variant_idx].fields[idx]
                        .rule
                        .clone();
                    if let Some(rule) = rule {
                        let kept = self.const_rule_holds(arg, &rule, args, consts);
                        self.report_const_rule(kept, &rule.text, arg.span);
                    }
                }
            }
            _ => {}
        }
    }

    fn check_const_struct_rules(
        &mut self,
        sid: StructId,
        given: &[(usize, HirExpr)],
        span: Span,
        consts: &[HirConst],
    ) {
        let values = self.const_struct_values(sid, given, span);
        let sdef = self.struct_defs[sid.0].clone();
        for (field, value) in sdef.fields.iter().zip(&values) {
            self.check_const_type_rules(value, consts);
            if let Some(rule) = &field.rule {
                let kept = self.const_rule_holds(value, rule, &values, consts);
                self.report_const_rule(kept, &rule.text, value.span);
            }
            if let Some(rule) = &field.elem_rule {
                self.check_const_elem_values(value, rule, &values, consts);
            }
        }
        for inv in sdef.invariants.iter().filter(|inv| !inv.is_test) {
            let cond = self.fill_const_fields(&inv.cond, &values, consts);
            let kept = match self.eval_hir_const_value(&cond) {
                Some(ConstValue::Bool(kept)) => Some(kept),
                // Such as a rule that calls a function: none runs at compile time yet.
                _ => None,
            };
            self.report_const_rule(kept, &inv.text, span);
        }
    }

    /// Checks an element rule on every element of an array, however deeply it is nested.
    fn check_const_elem_values(
        &mut self,
        value: &HirExpr,
        rule: &HirRule,
        fields: &[HirExpr],
        consts: &[HirConst],
    ) {
        match &const_value(value, consts).kind {
            HirExprKind::ArrayLit(elems) => {
                for elem in elems {
                    self.check_const_elem_values(elem, rule, fields, consts);
                }
            }
            HirExprKind::ArrayZero { len, elem, .. } => {
                if *len > 0 {
                    let zero = self.const_zero(elem, value.span);
                    self.check_const_elem_values(&zero, rule, fields, consts);
                }
            }
            _ => {
                let kept = self.const_rule_holds(value, rule, fields, consts);
                self.report_const_rule(kept, &rule.text, value.span);
            }
        }
    }

    /// Whether `value` keeps `rule`, or `None` when that is not known at compile time.
    fn const_rule_holds(
        &self,
        value: &HirExpr,
        rule: &HirRule,
        fields: &[HirExpr],
        consts: &[HirConst],
    ) -> Option<bool> {
        let compare = |op: BinaryOp, bound: &HirExpr| {
            let bound = self.fill_const_fields(bound, fields, consts);
            let v = self.eval_hir_const_int(value)?;
            let b = self.eval_hir_const_int(&bound)?;
            match op {
                BinaryOp::Lt => Some(v < b),
                BinaryOp::LtEq => Some(v <= b),
                BinaryOp::Gt => Some(v > b),
                BinaryOp::GtEq => Some(v >= b),
                BinaryOp::Eq => Some(v == b),
                BinaryOp::NotEq => Some(v != b),
                _ => None,
            }
        };
        match &rule.kind {
            HirRuleKind::Cmp { op, rhs } => compare(*op, rhs),
            HirRuleKind::Range { lo, hi, inclusive } => {
                let below = if *inclusive {
                    BinaryOp::LtEq
                } else {
                    BinaryOp::Lt
                };
                Some(compare(BinaryOp::GtEq, lo)? && compare(below, hi)?)
            }
        }
    }

    /// `expr` with every field it reads of the struct being checked replaced by its value.
    fn fill_const_fields(
        &self,
        expr: &HirExpr,
        fields: &[HirExpr],
        consts: &[HirConst],
    ) -> HirExpr {
        let fill = |inner: &HirExpr| Box::new(self.fill_const_fields(inner, fields, consts));
        let mut out = expr.clone();
        match &mut out.kind {
            HirExprKind::Field {
                object,
                field: HirField::StructField(idx),
            } => {
                if matches!(object.kind, HirExprKind::SelfRef) {
                    return fields[*idx].clone();
                }
                let object = fill(object);
                if let HirExprKind::StructLit {
                    struct_id,
                    fields: given,
                } = &const_value(&object, consts).kind
                {
                    return self.const_struct_values(*struct_id, given, expr.span)[*idx].clone();
                }
            }
            HirExprKind::Field {
                object,
                field: HirField::Len,
            } => {
                let object = fill(object);
                let len = match &const_value(&object, consts).kind {
                    HirExprKind::StringLit(text) => i128::try_from(text.len()).ok(),
                    HirExprKind::ArrayLit(elems) => i128::try_from(elems.len()).ok(),
                    HirExprKind::ArrayZero { len, .. } => i128::try_from(*len).ok(),
                    _ => None,
                };
                if let Some(len) = len {
                    out.kind = HirExprKind::IntLit(HirIntLit::Val(len));
                }
            }
            HirExprKind::Unary { expr: inner, .. }
            | HirExprKind::Widen { expr: inner, .. }
            | HirExprKind::Convert { expr: inner, .. }
            | HirExprKind::DistinctCast(inner) => *inner = fill(inner),
            HirExprKind::Binary { lhs, rhs, .. } => {
                *lhs = fill(lhs);
                *rhs = fill(rhs);
            }
            _ => {}
        }
        out
    }

    /// The value of every field of a struct literal, zero for one that is left out.
    fn const_struct_values(
        &self,
        sid: StructId,
        given: &[(usize, HirExpr)],
        span: Span,
    ) -> Vec<HirExpr> {
        self.struct_defs[sid.0]
            .fields
            .iter()
            .enumerate()
            .map(|(idx, field)| {
                given
                    .iter()
                    .find(|(given_idx, _)| *given_idx == idx)
                    .map_or_else(|| self.const_zero(&field.ty, span), |(_, e)| e.clone())
            })
            .collect()
    }

    fn const_zero(&self, ty: &Type, span: Span) -> HirExpr {
        let kind = match self.peel_distinct(ty) {
            Type::Int(_) => HirExprKind::IntLit(HirIntLit::Val(0)),
            Type::Float(kind) => HirExprKind::FloatLit {
                bits: 0,
                kind: *kind,
            },
            Type::Bool => HirExprKind::BoolLit(false),
            Type::String => HirExprKind::StringLit(String::new()),
            Type::Struct(sid) => HirExprKind::StructLit {
                struct_id: *sid,
                fields: Vec::new(),
            },
            Type::Array { len, elem } => HirExprKind::ArrayZero {
                len: *len,
                elem: (**elem).clone(),
                elem_rule: None,
            },
            _ => HirExprKind::OptionNone,
        };
        HirExpr {
            kind,
            ty: ty.clone(),
            span,
        }
    }

    fn report_const_rule(&mut self, kept: Option<bool>, rule: &str, span: Span) {
        let error = match kept {
            Some(true) => return,
            Some(false) => SemaError::new(format!("constant breaks the rule `{rule}`"), span)
                .with_fix(format!("use a value that satisfies `{rule}`")),
            None => SemaError::new(
                format!("the rule `{rule}` cannot be checked for a constant"),
                span,
            )
            .with_fix("return the value from a function instead"),
        };
        self.errors.push(error);
    }
}

/// The value written for a constant that is only named, through any `distinct` around it.
fn const_value<'a>(expr: &'a HirExpr, consts: &'a [HirConst]) -> &'a HirExpr {
    match &expr.kind {
        HirExprKind::DistinctCast(inner) => const_value(inner, consts),
        HirExprKind::Const(cid) => consts
            .iter()
            .find(|c| c.id == *cid)
            .map_or(expr, |c| const_value(&c.value, consts)),
        _ => expr,
    }
}
