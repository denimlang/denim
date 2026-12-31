//! A `drop` may not replace the whole of `self` through something it calls.
//!
//! Replacing the whole of a value drops the old one. In a `drop` the old one is the value
//! being dropped, so its `drop` would run again, inside itself, without end. `self = x` written
//! in a struct's `drop` is lowered to drop only the old fields. A function that `drop` calls
//! cannot be, since other callers need the old value dropped whole. A closure cannot use `self`.

use std::collections::HashMap;

use denim_syntax::Span;
use denim_syntax::ast::{AssignOp, ParamMode};

use crate::diagnostic::SemaError;
use crate::hir::{HirCallArg, HirExpr, HirExprKind, HirFn, HirMethod, HirStmtKind};
use crate::hir_walk::{HirNode, walk_own_nodes};
use crate::types::{FnId, TypeOwner};

use super::Checker;

/// A value a function got from its caller.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Given {
    Receiver,
    Param(usize),
}

/// Where a function replaces the whole of a `mut` value it was given.
type Replaced = HashMap<(FnId, Given), Span>;

fn callee_of(method: &HirMethod) -> Option<FnId> {
    match method {
        HirMethod::User(f) | HirMethod::ConceptDispatched(f) => Some(*f),
        HirMethod::UserGeneric { fn_id, .. } => Some(*fn_id),
        _ => None,
    }
}

/// The function a call runs and what it is given, the receiver first.
pub(super) fn call_parts(expr: &HirExpr) -> Option<(FnId, Option<&HirExpr>, &[HirCallArg])> {
    match &expr.kind {
        HirExprKind::Call { callee, args } | HirExprKind::GenericCall { callee, args, .. } => {
            Some((*callee, None, args))
        }
        HirExprKind::MethodCall {
            receiver,
            method,
            args,
        } => Some((callee_of(method)?, Some(receiver), args)),
        _ => None,
    }
}

/// The value given to `f` that `place` is the whole of.
fn whole_given(f: &HirFn, place: &HirExpr) -> Option<Given> {
    match &place.kind {
        HirExprKind::SelfRef => Some(Given::Receiver),
        HirExprKind::Local(id) => f
            .params
            .iter()
            .position(|p| p.local_id == *id)
            .map(Given::Param),
        _ => None,
    }
}

impl Checker<'_> {
    pub(super) fn check_drops_keep_self(&mut self, hir_fns: &[HirFn]) {
        let replaced = self.find_replaced(hir_fns);
        for f in hir_fns {
            if !self.is_drop_fn_sig(&self.fn_sigs[f.id.0]) || f.instantiated_from.is_some() {
                continue;
            }
            let of_enum = matches!(f.owner, Some(TypeOwner::Enum(_)));
            let mut errors = Vec::new();
            walk_own_nodes(&f.body, &mut |node| {
                if let Some((span, by)) = self.replaces(f, &node, &replaced)
                    && by.given == Given::Receiver
                {
                    errors.extend(by.error(self, span, of_enum));
                }
            });
            self.errors.extend(errors);
        }
    }

    /// Repeats until nothing changes, since a function also replaces what it passes on to
    /// one that does.
    fn find_replaced(&self, hir_fns: &[HirFn]) -> Replaced {
        let mut replaced = Replaced::new();
        loop {
            let before = replaced.len();
            for f in hir_fns {
                let mut found = Vec::new();
                walk_own_nodes(&f.body, &mut |node| {
                    if let Some((span, by)) = self.replaces(f, &node, &replaced) {
                        found.push((by.given, span));
                    }
                });
                for (given, span) in found {
                    replaced.entry((f.id, given)).or_insert(span);
                }
            }
            if replaced.len() == before {
                return replaced;
            }
        }
    }

    /// Whether `node` replaces the whole of a value given to `f`, and how.
    fn replaces(&self, f: &HirFn, node: &HirNode<'_>, replaced: &Replaced) -> Option<(Span, By)> {
        let expr = match node {
            HirNode::Stmt(stmt) => {
                let HirStmtKind::Assign {
                    target,
                    op: AssignOp::Assign,
                    ..
                } = &stmt.kind
                else {
                    return None;
                };
                let given = whole_given(f, target)?;
                return Some((stmt.span, By::new(given, How::Assigned)));
            }
            HirNode::Expr(expr) => expr,
        };
        match &expr.kind {
            HirExprKind::MethodCall {
                receiver,
                method: HirMethod::MemReplace,
                ..
            } => {
                let given = whole_given(f, receiver)?;
                Some((expr.span, By::new(given, How::MemReplace)))
            }
            HirExprKind::CallIndirect { args, .. } => {
                let mut lent = args.iter().filter(|a| a.mode == ParamMode::Mut);
                let given = lent.find_map(|a| whole_given(f, &a.value))?;
                Some((expr.span, By::new(given, How::FnValue)))
            }
            _ => {
                let (callee, receiver, args) = call_parts(expr)?;
                let receiver = receiver.map(|r| (Given::Receiver, r));
                let args = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| (Given::Param(i), &a.value));
                receiver.into_iter().chain(args).find_map(|(to, value)| {
                    let given = whole_given(f, value)?;
                    let at = *replaced.get(&(callee, to))?;
                    Some((expr.span, By::new(given, How::Function(callee, at))))
                })
            }
        }
    }
}

enum How {
    Assigned,
    MemReplace,
    FnValue,
    /// A call of a function that does it, and where in it.
    Function(FnId, Span),
}

struct By {
    given: Given,
    how: How,
}

impl By {
    fn new(given: Given, how: How) -> Self {
        Self { given, how }
    }

    /// What to say when a `drop` does this to `self`.
    fn error(self, checker: &Checker<'_>, span: Span, of_enum: bool) -> Option<SemaError> {
        let again = "which would run this `drop` again";
        let fix = "change the fields one by one, such as `self.n = 0`";
        Some(match self.how {
            How::Assigned if !of_enum => return None,
            How::Assigned => SemaError::new(
                format!("an enum's `drop` cannot replace `self`, {again}"),
                span,
            )
            .with_fix("leave `self` as it is: its values are dropped after `drop` ends"),
            How::MemReplace => SemaError::new(
                format!("`mem.replace` in `drop` replaces all of `self`, {again}"),
                span,
            )
            .with_fix(fix),
            How::FnValue => SemaError::new(
                format!("`drop` cannot lend `self` to a function value: it may replace all of `self`, {again}"),
                span,
            )
            .with_fix("call a function by its name here"),
            How::Function(callee, at) => {
                let sig = &checker.fn_sigs[callee.0];
                let error = SemaError::new(
                    format!("`{}` replaces all of `self`, {again}", sig.name),
                    span,
                )
                .with_fix(fix);
                if sig.pkg.is_none() {
                    error.with_secondary(at, "replaced here")
                } else {
                    error
                }
            }
        })
    }
}
