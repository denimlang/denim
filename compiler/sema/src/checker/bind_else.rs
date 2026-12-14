//! Binding `else`: `x := T(v) else { ... }` or `x := T(v) else value` binds when the rules
//! of `T` (or of a struct literal) hold and takes the `else` part otherwise.

use denim_syntax::Span;
use denim_syntax::ast::{Expr, OrFallback};

use crate::diagnostic::SemaError;
use crate::hir::{HirExpr, HirExprKind, HirOrFallback};
use crate::types::Type;

use super::Checker;
use super::context::FnContext;
use super::control_flow::block_always_leaves;
use super::expr::hir_error;

impl Checker<'_> {
    pub(super) fn check_bind_else_expr(
        &mut self,
        inner: &Expr,
        fallback: &OrFallback,
        span: Span,
        ctx: &mut FnContext,
    ) -> HirExpr {
        let hir_inner = self.check_expr(inner, None, ctx);
        let target_ok = hir_inner.ty.is_error() || self.check_bind_else_target(&hir_inner);
        let ty = hir_inner.ty.clone();
        let hir_fallback = match fallback {
            OrFallback::Default(def) => {
                let raw = self.check_expr(def, Some(&ty), ctx);
                HirOrFallback::Default(self.coerce_or_error(raw, &ty))
            }
            OrFallback::Block { body, .. } => {
                ctx.push_scope();
                let errs_before = self.errors.len();
                let hir_body = self.check_block(body, ctx, false);
                ctx.pop_scope();
                if self.errors.len() == errs_before && !block_always_leaves(&hir_body) {
                    self.errors.push(
                        SemaError::new(
                            "binding `else` block must leave with `return`, `break`, `continue`, or `panic`",
                            body.span,
                        )
                        .with_fix(
                            "end the block with `return`, `break`, `continue`, or `panic(...)`, or write `else value`",
                        ),
                    );
                }
                HirOrFallback::Block {
                    err_local: None,
                    body: hir_body,
                }
            }
        };
        if !target_ok || ty.is_error() {
            return hir_error(span);
        }
        HirExpr {
            kind: HirExprKind::BindElse {
                expr: Box::new(hir_inner),
                fallback: Box::new(hir_fallback),
            },
            ty,
            span,
        }
    }

    /// Binding `else` takes only a value that can break a rule of its own: an integer
    /// conversion that may leave the target range, a conversion to a ruled type, or a
    /// literal of a struct with rules. Reports why anything else does not fit.
    fn check_bind_else_target(&mut self, value: &HirExpr) -> bool {
        let reason = match &value.kind {
            HirExprKind::Convert { from, to, rule, .. } => {
                if rule.is_some() || from.needs_runtime_conv_check(*to) {
                    return true;
                }
                "this conversion never fails, so it needs no `else`"
            }
            HirExprKind::DistinctCast(_) => {
                if let Type::Distinct(did) = value.ty.peel_alias()
                    && self.distinct_defs[did.0].rule.is_some()
                {
                    return true;
                }
                "this conversion never fails, so it needs no `else`"
            }
            HirExprKind::StructLit { struct_id, .. } => {
                if self.struct_defs[struct_id.0].has_rules {
                    return true;
                }
                "this struct has no rules, so its literal needs no `else`"
            }
            HirExprKind::FloatConv { .. } => {
                let text = self.slice(value.span).to_string();
                self.errors.push(
                    SemaError::new(
                        "binding `else` does not take a conversion from a float",
                        value.span,
                    )
                    .with_fix(format!(
                        "use `checked_int()` with `or`: `x := {}.checked_int() or ...`",
                        float_conv_arg(&text)
                    )),
                );
                return false;
            }
            _ => {
                self.errors.push(
                    SemaError::new(
                        "binding `else` needs a conversion `T(v)` or a struct literal",
                        value.span,
                    )
                    .with_fix(
                        "use `or` for an `Option` or `Result`; binding `else` is for a value that may break a rule",
                    ),
                );
                return false;
            }
        };
        self.errors
            .push(SemaError::new(reason, value.span).with_fix("remove the `else` part"));
        false
    }
}

/// The argument text of a conversion call such as `int(f)`, for the fix line.
fn float_conv_arg(conv_text: &str) -> &str {
    conv_text
        .split_once('(')
        .and_then(|(_, rest)| rest.strip_suffix(')'))
        .unwrap_or(conv_text)
}
