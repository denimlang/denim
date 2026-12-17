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
                | ExprKind::Weak(inner)
                | ExprKind::Own(inner) => stack.push(inner),
                ExprKind::Closure(c) => {
                    if let ClosureBody::Expr(e) = &c.body {
                        stack.push(e);
                    }
                }
                ExprKind::Or {
                    expr: inner,
                    fallback,
                }
                | ExprKind::BindElse {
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
                    stack.extend(args.iter().rev().map(|a| &a.value));
                    stack.push(callee);
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    stack.extend(args.iter().rev().map(|a| &a.value));
                    stack.push(receiver);
                }
                ExprKind::Field { object, .. } => stack.push(object),
                ExprKind::Index { object, index } => {
                    stack.push(index);
                    stack.push(object);
                }
                ExprKind::ArrayLit(elems) => stack.extend(elems.iter().rev()),
                ExprKind::ListLit(lit) => stack.extend(lit.elems.iter().rev()),
                ExprKind::StructLit { fields, .. } => {
                    stack.extend(fields.iter().rev().map(|f| &f.value));
                }
                ExprKind::TypeConv(tc) => stack.extend(tc.args.iter().rev().map(|a| &a.value)),
                ExprKind::GenericCall(gc) => stack.extend(gc.args.iter().rev().map(|a| &a.value)),
                ExprKind::PrefixBracket(pb) => {
                    if let crate::ast::PrefixBracketKind::Array(len) = &pb.kind {
                        stack.push(len);
                    }
                }
                ExprKind::StringInterp(parts) => {
                    for part in parts.iter().rev() {
                        if let StringPart::Expr { expr: e, .. }
                        | StringPart::DebugExpr { expr: e, .. } = part
                        {
                            stack.push(e);
                        }
                    }
                }
                ExprKind::ContextVariant { args, .. } => {
                    if let Some(args) = args {
                        stack.extend(args.iter().rev().map(|a| &a.value));
                    }
                }
                ExprKind::IntLit(_)
                | ExprKind::FloatLit(_)
                | ExprKind::BoolLit(_)
                | ExprKind::StringLit(_)
                | ExprKind::GenericTypeRef(_)
                | ExprKind::Ident(_)
                | ExprKind::SelfExpr
                | ExprKind::Unsafe(_) => {}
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
                .with_fix(format!("C reads this as `{c_reads}`; {fix}")),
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
                .with_fix(format!("C reads this as `{c_reads}`; {fix}")),
            );
            return true;
        }

        false
    }
}
