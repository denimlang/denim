//! A `drop` may not allocate, so it may not call a function value that might.
//!
//! What a call through a function value does cannot be seen, except where the function holding
//! it shows which one it is: a closure or a named function written there, or one its own caller
//! passed, which the caller then answers for.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;

use crate::diagnostic::SemaError;
use crate::hir::{HirBlock, HirExpr, HirExprKind, HirFn, HirForKind, HirStmtKind, HirStringPart};
use crate::hir_walk::{HirNode, walk_own_nodes};
use crate::types::{FnId, LocalId};

use super::Checker;
use super::drop_self::call_parts;

/// What a function value is, as far as the function using it shows.
#[derive(Clone, Copy)]
enum Held {
    /// A closure written there. Its body counts as part of the function around it.
    Closure,
    Function(FnId),
    /// The parameter with this number.
    Param(usize),
    Unseen,
}

type HeldBy = HashMap<LocalId, Held>;

/// The calls in one function that decide whether it may run something unseen.
#[derive(Default)]
struct Calls {
    named: Vec<(FnId, Span)>,
    values: Vec<(Held, Span)>,
    /// A function value given to a function, as the parameter with that number.
    passed: Vec<(Held, FnId, usize, Span)>,
}

/// What a call may do that a `drop` may not.
struct Site {
    span: Span,
    what: String,
}

fn held(expr: &HirExpr, locals: &HeldBy) -> Held {
    match &expr.kind {
        HirExprKind::Closure(_) => Held::Closure,
        HirExprKind::FnRef(f) => Held::Function(*f),
        HirExprKind::Own(inner) => held(inner, locals),
        HirExprKind::Local(id) => locals.get(id).copied().unwrap_or(Held::Unseen),
        _ => Held::Unseen,
    }
}

impl Calls {
    fn of(f: &HirFn) -> Self {
        let params = f.params.iter().enumerate();
        let locals = params
            .filter(|(_, p)| !p.mutable)
            .map(|(i, p)| (p.local_id, Held::Param(i)))
            .collect();
        let mut calls = Self::default();
        calls.add_block(&f.body, locals);
        calls
    }

    fn add_block(&mut self, block: &HirBlock, mut locals: HeldBy) {
        walk_own_nodes(block, &mut |node| match node {
            HirNode::Stmt(stmt) => match &stmt.kind {
                HirStmtKind::LocalDecl {
                    local,
                    mutable: false,
                    value,
                } => {
                    locals.insert(*local, held(value, &locals));
                }
                HirStmtKind::For {
                    kind:
                        HirForKind::ForCursor {
                            start_fn, next_fn, ..
                        },
                    ..
                } => self
                    .named
                    .extend([(*start_fn, stmt.span), (*next_fn, stmt.span)]),
                _ => {}
            },
            HirNode::Expr(expr) => self.add_expr(expr, &locals),
        });
    }

    fn add_expr(&mut self, expr: &HirExpr, locals: &HeldBy) {
        if let Some((callee, _, args)) = call_parts(expr) {
            self.named.push((callee, expr.span));
            for (i, arg) in args.iter().enumerate() {
                self.passed
                    .push((held(&arg.value, locals), callee, i, arg.span));
            }
            return;
        }
        match &expr.kind {
            HirExprKind::CallIndirect { callee, .. } => {
                self.values.push((held(callee, locals), expr.span));
            }
            HirExprKind::Closure(c) => {
                let captured = c.captures.iter().map(|c| {
                    let outer = locals.get(&c.outer_local).copied();
                    (c.inner_local, outer.unwrap_or(Held::Unseen))
                });
                self.add_block(&c.body, captured.collect());
            }
            HirExprKind::StringInterp(parts) | HirExprKind::Print { parts, .. } => {
                for part in parts {
                    if let HirStringPart::Expr {
                        format_fn: Some(f), ..
                    } = part
                    {
                        self.named.push((*f, expr.span));
                    }
                }
            }
            _ => {}
        }
    }
}

/// What is known so far, over all functions.
struct Known<'a> {
    allocating: &'a HashMap<FnId, (Span, String)>,
    /// The functions that may run something unseen, with where.
    unseen: HashMap<FnId, Site>,
    /// The parameters that a function calls, itself or through another one.
    called: HashSet<(FnId, usize)>,
}

impl Known<'_> {
    /// What running `held` may do, or the parameter that the caller answers for.
    fn run(&mut self, by: FnId, held: Held) -> Option<String> {
        match held {
            Held::Closure => None,
            Held::Param(i) => {
                self.called.insert((by, i));
                None
            }
            Held::Function(f) => (self.allocating.contains_key(&f) || self.unseen.contains_key(&f))
                .then(|| "this function value allocates".to_string()),
            Held::Unseen => Some("what this function value does is not known here".to_string()),
        }
    }

    fn find(&mut self, checker: &Checker<'_>, by: FnId, calls: &Calls) -> Option<Site> {
        let mut found = None;
        for &(held, span) in &calls.values {
            let what = self.run(by, held);
            found = found.or(what.map(|what| Site { span, what }));
        }
        for &(held, callee, param, span) in &calls.passed {
            if self.called.contains(&(callee, param)) {
                let what = self.run(by, held);
                found = found.or(what.map(|what| Site { span, what }));
            }
        }
        found.or_else(|| {
            let &(callee, span) = calls
                .named
                .iter()
                .find(|(callee, _)| self.unseen.contains_key(callee))?;
            let name = &checker.fn_sigs[callee.0].name;
            let what = format!("`{name}` calls a function value that might");
            Some(Site { span, what })
        })
    }
}

impl Checker<'_> {
    pub(super) fn check_drop_fn_values(
        &mut self,
        hir_fns: &[HirFn],
        allocating: &HashMap<FnId, (Span, String)>,
    ) {
        let calls: Vec<Calls> = hir_fns.iter().map(Calls::of).collect();
        let mut known = Known {
            allocating,
            unseen: HashMap::new(),
            called: HashSet::new(),
        };
        loop {
            let before = known.unseen.len() + known.called.len();
            for (f, calls) in hir_fns.iter().zip(&calls) {
                if let Some(site) = known.find(self, f.id, calls) {
                    known.unseen.entry(f.id).or_insert(site);
                }
            }
            if known.unseen.len() + known.called.len() == before {
                break;
            }
        }
        for f in hir_fns {
            let of_std = f.pkg.as_deref().is_some_and(|p| p.starts_with("std_"));
            if of_std
                || f.instantiated_from.is_some()
                || allocating.contains_key(&f.id)
                || !self.is_drop_fn_sig(&self.fn_sigs[f.id.0])
            {
                continue;
            }
            if let Some(site) = known.unseen.get(&f.id) {
                self.errors.push(
                    SemaError::new(
                        format!("`drop` may not allocate: {}", site.what),
                        site.span,
                    )
                    .with_fix("call a function by its name here, or run this before the value is dropped"),
                );
            }
        }
    }
}
