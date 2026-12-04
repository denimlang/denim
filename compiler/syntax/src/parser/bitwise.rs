//! Bitwise parenthesization validation for parsed expressions.

use crate::ast::{BinaryOp, ClosureBody, Expr, ExprKind, OrFallback, StringPart, SwitchCaseBody};
use crate::span::{Span, SyntaxError};

use super::Parser;

impl Parser<'_> {
    pub(super) fn check_bitwise_parens(&mut self, root: &Expr) {
        let mut stack = vec![root];
        while let Some(expr) = stack.pop() {
            match &expr.kind {
                ExprKind::Binary { op, lhs, rhs } => {
                    if self.report_binary_bit_mix(expr.span, *op, lhs, rhs) {
                        continue;
                    }
                    stack.push(rhs);
                    stack.push(lhs);
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::Group(inner)
                | ExprKind::Try(inner)
                | ExprKind::Ref(inner)
                | ExprKind::Weak(inner) => {
                    stack.push(inner);
                }
                ExprKind::Closure(c) => {
                    if let ClosureBody::Expr(e) = &c.body {
                        stack.push(e);
                    }
                }
                ExprKind::Or {
                    expr: inner,
                    fallback,
                } => {
                    if let OrFallback::Default(def) = fallback.as_ref() {
                        stack.push(def);
                    }
                    stack.push(inner);
                }
                ExprKind::If(ie) => {
                    stack.push(&ie.else_expr);
                    for br in ie.branches.iter().rev() {
                        stack.push(&br.value);
                        stack.push(&br.cond);
                    }
                }
                ExprKind::Switch(sw) => {
                    for case in sw.cases.iter().rev() {
                        if let SwitchCaseBody::Expr(e) = &case.body {
                            stack.push(e);
                        }
                    }
                    stack.push(&sw.scrutinee);
                }
                ExprKind::Range { start, end, .. } => {
                    if let Some(e) = end {
                        stack.push(e);
                    }
                    if let Some(s) = start {
                        stack.push(s);
                    }
                }
                ExprKind::Call { callee, args } => {
                    for arg in args.iter().rev() {
                        stack.push(&arg.value);
                    }
                    stack.push(callee);
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    for arg in args.iter().rev() {
                        stack.push(&arg.value);
                    }
                    stack.push(receiver);
                }
                ExprKind::Field { object, .. } => stack.push(object),
                ExprKind::Index { object, index } => {
                    stack.push(index);
                    stack.push(object);
                }
                ExprKind::ArrayLit(elems) => {
                    for elem in elems.iter().rev() {
                        stack.push(elem);
                    }
                }
                ExprKind::StructLit { fields, .. } => {
                    for f in fields.iter().rev() {
                        stack.push(&f.value);
                    }
                }
                ExprKind::StringInterp(parts) => {
                    for part in parts.iter().rev() {
                        if let StringPart::Expr(e) | StringPart::DebugExpr { expr: e, .. } = part {
                            stack.push(e);
                        }
                    }
                }
                ExprKind::IntLit(_)
                | ExprKind::BoolLit(_)
                | ExprKind::StringLit(_)
                | ExprKind::Ident(_)
                | ExprKind::SelfExpr => {}
            }
        }
    }

    #[inline(never)]
    fn report_binary_bit_mix(
        &mut self,
        full_span: Span,
        parent_op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> bool {
        if let ExprKind::Binary {
            op: child_op,
            lhs: b,
            rhs: c,
        } = &rhs.kind
            && *child_op != parent_op
            && (parent_op.is_bitwise() || child_op.is_bitwise())
        {
            let a_s = self.slice(lhs.span);
            let b_s = self.slice(b.span);
            let c_s = self.slice(c.span);
            let p = parent_op.as_str();
            let ch = child_op.as_str();
            let c_reads = format!("{a_s} {p} ({b_s} {ch} {c_s})");
            let alt = format!("({a_s} {p} {b_s}) {ch} {c_s}");
            let fix = if parent_op.is_bitwise() && !child_op.is_bitwise() {
                format!("write `{alt}`")
            } else {
                format!("write `{c_reads}` or `{alt}`")
            };
            self.push_error(
                SyntaxError::new(
                    format!("parentheses required when combining `{p}` and `{ch}`"),
                    full_span,
                )
                .with_note(format!("C reads this as `{c_reads}`"))
                .with_fix(fix),
            );
            return true;
        }

        if let ExprKind::Binary {
            op: child_op,
            lhs: a,
            rhs: b,
        } = &lhs.kind
            && *child_op != parent_op
            && (parent_op.is_bitwise() || child_op.is_bitwise())
        {
            let a_s = self.slice(a.span);
            let b_s = self.slice(b.span);
            let c_s = self.slice(rhs.span);
            let ch = child_op.as_str();
            let p = parent_op.as_str();
            let c_reads = format!("({a_s} {ch} {b_s}) {p} {c_s}");
            let alt = format!("{a_s} {ch} ({b_s} {p} {c_s})");
            let fix = if parent_op.is_bitwise() && !child_op.is_bitwise() {
                format!("write `{alt}`")
            } else if !parent_op.is_bitwise() && child_op.is_bitwise() {
                format!("write `{c_reads}`")
            } else {
                format!("write `{c_reads}` or `{alt}`")
            };
            self.push_error(
                SyntaxError::new(
                    format!("parentheses required when combining `{ch}` and `{p}`"),
                    full_span,
                )
                .with_note(format!("C reads this as `{c_reads}`"))
                .with_fix(fix),
            );
            return true;
        }

        false
    }
}
