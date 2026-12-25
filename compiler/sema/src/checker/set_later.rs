//! Locals declared without a value (`quota: Quota`): each is assigned exactly once on every path
//! before it is read, and never inside a loop or a `defer` it was declared outside of.

use std::collections::{HashMap, HashSet};

use denim_syntax::ast::{AssignOp, BinaryOp, Ident, TypeExpr};
use denim_syntax::span::Span;

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirForKind, HirOrFallback, HirStmt, HirStmtKind, HirSwitch,
    contains_mut_ptr,
};
use crate::hir_walk::for_each_operand;
use crate::types::{LocalId, Type};

use super::Checker;
use super::context::{FnContext, LocalOrigin};
use super::control_flow::block_has_break;

impl Checker<'_> {
    /// Checks `name: T`, a local whose value comes later.
    pub(super) fn check_declare_later_stmt(
        &mut self,
        name: &Ident,
        ty_expr: &TypeExpr,
        stmt_span: Span,
        ctx: &mut FnContext,
    ) -> HirStmtKind {
        let dup_decl = if name.name == "_" {
            self.errors.push(
                SemaError::new("`_` declares no name, so it cannot be set later", name.span)
                    .with_fix("give the local a name, or remove this line"),
            );
            false
        } else {
            self.check_local_decl_name(name, "a local", false, ctx)
        };
        let mut ty = self.resolve_type(ty_expr);
        if contains_mut_ptr(&ty, &self.struct_defs, &self.enum_defs, &self.distinct_defs) {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` cannot be declared without a value: `{}` is a writable pointer",
                        name.name,
                        self.type_name(&ty)
                    ),
                    ty_expr.span,
                )
                .with_fix(format!(
                    "write `{} := ...` where the value is known",
                    name.name
                )),
            );
            ty = Type::Error;
        }
        let rule = self.extract_value_rule(ty_expr, &ty, ctx, &name.name);
        let elem_rule = self
            .extract_elem_rule(ty_expr, &ty, ctx)
            .or_else(|| self.collection_type_elem_rule(&ty));
        let local = ctx.declare_with_origin(
            name.name.clone(),
            false,
            ty,
            name.span,
            LocalOrigin::SetLater,
        );
        ctx.locals[local.0].elem_rule = elem_rule;
        ctx.local_rules[local.0].clone_from(&rule);
        ctx.set_decl_span(local, stmt_span);
        self.record_def(name.span, name.span);
        if dup_decl {
            ctx.mark_used(local);
        }
        self.set_later_decls += 1;
        HirStmtKind::DeclareLater {
            local,
            name_span: name.span,
            rule,
        }
    }

    /// Reports each local of `body` that breaks the set-once rule. An error already reported at
    /// the same place, such as `n += 1` on an unset `n`, is not repeated.
    pub(super) fn check_set_once(&mut self, body: &HirBlock, first_error: usize) {
        let mut paths = Paths::new(self.source);
        paths.block(body);
        for err in paths.errors {
            let repeated = self.errors[first_error..]
                .iter()
                .any(|e| e.span.start <= err.span.start && err.span.end <= e.span.end);
            if !repeated {
                self.errors.push(err);
            }
        }
    }
}

/// What is known about one local at one point: whether some path here has not set it, and
/// where a path that has set it did so.
#[derive(Clone, Copy)]
struct Known {
    maybe_unset: bool,
    set_at: Option<Span>,
}

type Locals = HashMap<LocalId, Known>;

struct Declared {
    name_span: Span,
    /// How many loops and `defer` blocks surround the declaration.
    repeats: usize,
}

struct Paths<'a> {
    source: &'a str,
    declared: HashMap<LocalId, Declared>,
    /// `None` where no path arrives, as after a `return`.
    now: Option<Locals>,
    /// The loops and `defer` blocks around the current statement; true for a loop.
    repeats: Vec<bool>,
    /// One error per local is enough.
    reported: HashSet<LocalId>,
    errors: Vec<SemaError>,
}

impl<'a> Paths<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            declared: HashMap::new(),
            now: Some(Locals::new()),
            repeats: Vec::new(),
            reported: HashSet::new(),
            errors: Vec::new(),
        }
    }

    fn block(&mut self, block: &HirBlock) {
        for stmt in &block.stmts {
            self.stmt(stmt);
        }
    }

    fn stmt(&mut self, stmt: &HirStmt) {
        match &stmt.kind {
            HirStmtKind::DeclareLater {
                local, name_span, ..
            } => {
                self.declared.insert(
                    *local,
                    Declared {
                        name_span: *name_span,
                        repeats: self.repeats.len(),
                    },
                );
                if let Some(now) = &mut self.now {
                    now.insert(
                        *local,
                        Known {
                            maybe_unset: true,
                            set_at: None,
                        },
                    );
                }
            }
            HirStmtKind::Assign { target, op, value } => {
                if let HirExprKind::Local(local) = target.kind
                    && self.declared.contains_key(&local)
                {
                    self.expr(value);
                    if *op == AssignOp::Assign {
                        self.set(local, target.span);
                    } else {
                        self.read(local, target.span);
                    }
                } else {
                    self.expr(target);
                    self.expr(value);
                }
            }
            HirStmtKind::LocalDecl { value, .. }
            | HirStmtKind::Expr(value)
            | HirStmtKind::Assert { cond: value, .. } => self.expr(value),
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                let mut after = None;
                for branch in branches {
                    self.expr(&branch.cond);
                    let otherwise = self.now.clone();
                    self.block(&branch.body);
                    after = join(after, self.now.take());
                    self.now = otherwise;
                }
                if let Some(block) = else_block {
                    self.block(block);
                }
                self.now = join(after, self.now.take());
            }
            HirStmtKind::Switch(switch) => self.switch(switch),
            HirStmtKind::For { kind, body } => self.for_loop(kind, body),
            HirStmtKind::Defer(body) => {
                // It runs when the block ends, but must be right for every way of ending it.
                let before = self.now.clone();
                self.repeated(body, false);
                self.now = before;
            }
            HirStmtKind::With { value, body, .. }
            | HirStmtKind::WithContext { value, body, .. } => {
                self.expr(value);
                self.block(body);
            }
            HirStmtKind::Return(value) => {
                if let Some(value) = value {
                    self.expr(value);
                }
                self.now = None;
            }
            HirStmtKind::Break | HirStmtKind::Continue => self.now = None,
        }
    }

    fn for_loop(&mut self, kind: &HirForKind, body: &HirBlock) {
        match kind {
            HirForKind::Infinite => {}
            HirForKind::While(value)
            | HirForKind::ForEach { iter: value, .. }
            | HirForKind::ForCursor { iter: value, .. }
            | HirForKind::ForOpt { expr: value, .. } => self.expr(value),
            HirForKind::ForRange { start, end, .. } => {
                self.expr(start);
                self.expr(end);
            }
        }
        // A loop sets nothing declared outside it, so the paths after it know what was known before.
        let before = self.now.clone();
        self.repeated(body, true);
        let runs_forever = matches!(kind, HirForKind::Infinite) && !block_has_break(body);
        self.now = if runs_forever { None } else { before };
    }

    fn repeated(&mut self, body: &HirBlock, is_loop: bool) {
        self.repeats.push(is_loop);
        self.block(body);
        self.repeats.pop();
    }

    fn switch(&mut self, switch: &HirSwitch) {
        self.expr(&switch.scrutinee);
        let before = self.now.clone();
        let mut after = None;
        for case in &switch.cases {
            self.now.clone_from(&before);
            self.block(&case.body);
            if let Some(value) = &case.value {
                self.expr(value);
            }
            after = join(after, self.now.take());
        }
        self.now = after;
    }

    /// Follows `expr` in the order it is evaluated.
    fn expr(&mut self, expr: &HirExpr) {
        match &expr.kind {
            HirExprKind::Local(local) => self.read(*local, expr.span),
            HirExprKind::Closure(closure) => {
                for capture in &closure.captures {
                    self.read(capture.outer_local, capture.span);
                }
                let mut inside = Paths::new(self.source);
                inside.block(&closure.body);
                self.errors.append(&mut inside.errors);
            }
            HirExprKind::Binary {
                op: BinaryOp::And | BinaryOp::Or,
                lhs,
                rhs,
            } => {
                self.expr(lhs);
                let skipped = self.now.clone();
                self.expr(rhs);
                self.now = join(skipped, self.now.take());
            }
            HirExprKind::If(if_expr) => {
                let mut after = None;
                for branch in &if_expr.branches {
                    self.expr(&branch.cond);
                    let otherwise = self.now.clone();
                    self.expr(&branch.value);
                    after = join(after, self.now.take());
                    self.now = otherwise;
                }
                self.expr(&if_expr.else_expr);
                self.now = join(after, self.now.take());
            }
            HirExprKind::Switch(switch) => self.switch(switch),
            HirExprKind::Or { expr, fallback } | HirExprKind::BindElse { expr, fallback } => {
                self.expr(expr);
                let skipped = self.now.clone();
                match fallback.as_ref() {
                    HirOrFallback::Default(value) => self.expr(value),
                    HirOrFallback::Block { body, .. } => self.block(body),
                }
                self.now = join(skipped, self.now.take());
            }
            HirExprKind::Unsafe { body, value } => {
                self.block(body);
                if let Some(value) = value {
                    self.expr(value);
                }
            }
            _ => for_each_operand(expr, &mut |operand| self.expr(operand)),
        }
        if expr.ty.is_never() {
            self.now = None;
        }
    }

    fn read(&mut self, local: LocalId, span: Span) {
        let Some(known) = self.now.as_ref().and_then(|now| now.get(&local).copied()) else {
            return;
        };
        if !known.maybe_unset {
            return;
        }
        let name = self.name(local);
        let err = match known.set_at {
            None => SemaError::new(format!("`{name}` is read before it is set"), span),
            Some(set_at) => SemaError::new(
                format!("`{name}` is not set on every path before this read"),
                span,
            )
            .with_secondary(set_at, "set on this path only"),
        };
        self.report(
            local,
            err.with_fix(format!(
                "write `{name} = ...` on every path before this line"
            )),
        );
    }

    fn set(&mut self, local: LocalId, span: Span) {
        let Some(known) = self.now.as_ref().and_then(|now| now.get(&local).copied()) else {
            return;
        };
        let name = self.name(local);
        let outside = self.declared[&local].repeats;
        if let Some(is_loop) = self.repeats.get(outside).copied() {
            let err = if is_loop {
                SemaError::new(
                    format!("`{name}` is set once, so it cannot be set inside a loop"),
                    span,
                )
                .with_fix(format!(
                    "declare `{name}` inside the loop, or start with `mut {name} := ...`"
                ))
            } else {
                SemaError::new(
                    format!("`{name}` cannot be set inside a `defer`, which runs last"),
                    span,
                )
                .with_fix(format!("write `{name} = ...` before the `defer`"))
            };
            self.report(local, err);
        } else if let Some(set_at) = known.set_at {
            self.report(
                local,
                SemaError::new(format!("`{name}` is set once and may already be set"), span)
                    .with_secondary(set_at, "set here")
                    .with_fix(format!(
                        "to change it later, declare it with `mut {name} := ...`"
                    )),
            );
        }
        if let Some(now) = &mut self.now {
            now.insert(
                local,
                Known {
                    maybe_unset: false,
                    set_at: Some(span),
                },
            );
        }
    }

    fn report(&mut self, local: LocalId, err: SemaError) {
        if self.reported.insert(local) {
            let declared = self.declared[&local].name_span;
            self.errors
                .push(err.with_secondary(declared, "declared without a value here"));
        }
    }

    fn name(&self, local: LocalId) -> &'a str {
        let span = self.declared[&local].name_span;
        &self.source[span.start..span.end]
    }
}

/// What is known where two paths meet.
fn join(a: Option<Locals>, b: Option<Locals>) -> Option<Locals> {
    let (mut a, b) = match (a, b) {
        (Some(a), Some(b)) => (a, b),
        (a, b) => return a.or(b),
    };
    for (local, other) in b {
        a.entry(local)
            .and_modify(|known| {
                known.maybe_unset |= other.maybe_unset;
                known.set_at = known.set_at.or(other.set_at);
            })
            .or_insert(other);
    }
    Some(a)
}
