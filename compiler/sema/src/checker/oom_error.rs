//! Static `[checks] oom = "error"` pass (`CAP-05`, `CNT-12`, outside the trusted core).
//!
//! Rejects plain stopping allocations (`push`, `reserve`, `clone`, `clone_in`, `ref x`,
//! capturing `own` closures, and allocating string interpolation) and suggests the
//! fallible `try_` twin for each.

use crate::diagnostic::SemaError;
use crate::hir::{HirExprKind, HirFn, HirMethod};
use crate::hir_walk::walk_block_exprs;

use super::Checker;

impl<'a> Checker<'a> {
    pub(super) fn check_oom_error_mode(&mut self, hir_fns: &[HirFn]) {
        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
                continue;
            }
            let mut found = Vec::new();
            walk_block_exprs(&f.body, &mut |expr| {
                match &expr.kind {
                HirExprKind::MethodCall { method, .. } => match method {
                    HirMethod::ListPush => found.push((
                        expr.span,
                        "`.push(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                        "use `.try_push(...)?` instead",
                    )),
                    HirMethod::ListReserve => found.push((
                        expr.span,
                        "`.reserve(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                        "use `.try_reserve(...)?` instead",
                    )),
                    HirMethod::ListClone | HirMethod::ValueClone => found.push((
                        expr.span,
                        "`.clone()` stops on out-of-memory (`[checks] oom = \"error\"`)",
                        "use `.try_clone()?` instead",
                    )),
                    HirMethod::CloneIn => found.push((
                        expr.span,
                        "`.clone_in(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                        "use `.try_clone_in(...)?` instead",
                    )),
                    _ => {}
                },
                HirExprKind::ListLit {
                    fallible: false, ..
                } => found.push((
                    expr.span,
                    "`list(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                    "use `try_list(...)?` instead",
                )),
                HirExprKind::Ref(_) => found.push((
                    expr.span,
                    "`ref` allocation stops on out-of-memory (`[checks] oom = \"error\"`)",
                    "use `ref.try_new(...)?` instead",
                )),
                HirExprKind::StringInterp(_) => found.push((
                    expr.span,
                    "string interpolation allocates and stops on out-of-memory (`[checks] oom = \"error\"`)",
                    "format directly with `print(\"...\")` or `stream.write(\"...\")?`",
                )),
                HirExprKind::Closure(c) if c.is_own && !c.captures.is_empty() => found.push((
                    expr.span,
                    "`own` closure with captures allocates and stops on out-of-memory (`[checks] oom = \"error\"`)",
                    "use a borrowing closure or pass captured values explicitly",
                )),
                _ => {}
            }
            });
            for (span, msg, fix) in found {
                self.errors.push(SemaError::new(msg, span).with_fix(fix));
            }
        }
    }
}
