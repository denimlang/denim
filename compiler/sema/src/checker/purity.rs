//! Purity checks for `assert` / `test assert` conditions (`CNT-05`, `STM-13`).

use std::collections::{HashMap, HashSet};

use proto_syntax::Span;

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirCallArg, HirExpr, HirExprKind, HirFn, HirForKind, HirMethod, HirOrFallback,
    HirStmt, HirStmtKind,
};
use crate::types::FnId;

use super::Checker;
use super::types::contains_capability;

impl<'a> Checker<'a> {
    pub(super) fn check_assert_purity(&mut self, expr: &HirExpr) {
        if contains_capability(
            &expr.ty,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            self.errors.push(
                SemaError::new("`assert` cannot use capabilities", expr.span)
                    .with_fix("remove capability access from the `assert` condition"),
            );
            return;
        }
        match &expr.kind {
            HirExprKind::Unary { expr: inner, .. }
            | HirExprKind::Widen { expr: inner, .. }
            | HirExprKind::Convert { expr: inner, .. }
            | HirExprKind::DistinctCast(inner)
            | HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::Ref(inner)
            | HirExprKind::RefTryNew(inner)
            | HirExprKind::Weak(inner)
            | HirExprKind::RefDeref(inner)
            | HirExprKind::OptionSome(inner)
            | HirExprKind::ResultErr(inner)
            | HirExprKind::Try { expr: inner, .. }
            | HirExprKind::Field { object: inner, .. } => self.check_assert_purity(inner),
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::Index {
                object: lhs,
                index: rhs,
            }
            | HirExprKind::RefSame { lhs, rhs } => {
                self.check_assert_purity(lhs);
                self.check_assert_purity(rhs);
            }
            HirExprKind::Global(_) => {
                self.errors.push(
                    SemaError::new("`assert` cannot access mutable global state", expr.span)
                        .with_fix("read the global into a local variable before the `assert`"),
                );
            }
            HirExprKind::StdIntrinsic {
                kind: crate::types::StdIntrinsic::BytesToStr | crate::types::StdIntrinsic::ListCap,
                args,
            } => {
                for a in args {
                    self.check_assert_purity(&a.value);
                }
            }
            HirExprKind::Print { .. }
            | HirExprKind::StreamWriteFmt { .. }
            | HirExprKind::BuilderWriteFmt { .. }
            | HirExprKind::StdIntrinsic { .. } => {
                self.errors.push(
                    SemaError::new("`assert` cannot perform I/O or runtime effects", expr.span)
                        .with_fix("keep `assert` conditions pure and side-effect-free"),
                );
            }
            HirExprKind::CallIndirect { callee, args } => {
                self.errors.push(
                    SemaError::new(
                        "`assert` cannot call a `fn(...)` value or closure",
                        expr.span,
                    )
                    .with_fix(
                        "compute the value before the `assert` or call a pure named function",
                    ),
                );
                self.check_assert_purity(callee);
                for a in args {
                    self.check_assert_purity(&a.value);
                }
            }
            HirExprKind::Call { args, .. } => {
                for a in args {
                    if a.mutable {
                        self.errors.push(
                            SemaError::new("`assert` cannot mutate values", a.span)
                                .with_fix("remove `mut` call from `assert`"),
                        );
                    }
                    self.check_assert_purity(&a.value);
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => self.check_assert_method_purity(receiver, method, args, expr.span),
            _ => self.check_assert_compound_purity(expr),
        }
    }

    fn check_assert_method_purity(
        &mut self,
        receiver: &HirExpr,
        method: &HirMethod,
        args: &[HirCallArg],
        span: Span,
    ) {
        if matches!(
            method,
            HirMethod::ListPush
                | HirMethod::ListTryPush
                | HirMethod::ListPop
                | HirMethod::ListClear
                | HirMethod::ListTruncate
                | HirMethod::ListReserve
                | HirMethod::ListTryReserve
                | HirMethod::RefMakeMut
                | HirMethod::RefTryMakeMut
                | HirMethod::AtomicStore
                | HirMethod::AtomicAdd
                | HirMethod::LockSet
                | HirMethod::LockReplace
        ) {
            self.errors.push(
                SemaError::new("`assert` cannot call mutating or I/O methods", span)
                    .with_fix("keep `assert` conditions pure and side-effect-free"),
            );
        }
        if let HirMethod::User(fid) = method
            && self.fn_sigs[fid.0].receiver.is_some_and(|r| r.mutable)
        {
            self.errors.push(
                SemaError::new("`assert` cannot call a `mut self` method", span)
                    .with_fix("use a read-only method in `assert`"),
            );
        }
        self.check_assert_purity(receiver);
        for a in args {
            if a.mutable {
                self.errors.push(
                    SemaError::new("`assert` cannot mutate values", a.span)
                        .with_fix("remove `mut` call from `assert`"),
                );
            }
            self.check_assert_purity(&a.value);
        }
    }

    fn check_assert_compound_purity(&mut self, expr: &HirExpr) {
        match &expr.kind {
            HirExprKind::Slice {
                object, start, end, ..
            } => {
                self.check_assert_purity(object);
                if let Some(s) = start {
                    self.check_assert_purity(s);
                }
                if let Some(e) = end {
                    self.check_assert_purity(e);
                }
            }
            HirExprKind::If(ie) => {
                for b in &ie.branches {
                    self.check_assert_purity(&b.cond);
                    self.check_assert_purity(&b.value);
                }
                self.check_assert_purity(&ie.else_expr);
            }
            HirExprKind::ArrayLit(es) | HirExprKind::EnumVariant { args: es, .. } => {
                for e in es {
                    self.check_assert_purity(e);
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for (_, e) in fields {
                    self.check_assert_purity(e);
                }
            }
            HirExprKind::ResultOk(Some(e)) => self.check_assert_purity(e),
            HirExprKind::Or { expr, fallback, .. } => {
                self.check_assert_purity(expr);
                match &**fallback {
                    HirOrFallback::Default(e) => self.check_assert_purity(e),
                    HirOrFallback::Block { body, .. } => {
                        for s in &body.stmts {
                            if let HirStmtKind::Expr(e) = &s.kind {
                                self.check_assert_purity(e);
                            }
                        }
                    }
                }
            }
            HirExprKind::Switch(sw) => {
                self.check_assert_purity(&sw.scrutinee);
                for arm in &sw.cases {
                    if let Some(v) = &arm.value {
                        self.check_assert_purity(v);
                    }
                    for s in &arm.body.stmts {
                        if let HirStmtKind::Expr(e) = &s.kind {
                            self.check_assert_purity(e);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Computes transitive function impurity (`STM-13`, `CNT-05`) and rejects calling impure
    /// functions inside any `assert` / `test assert` condition.
    pub(super) fn check_impure_asserts(&mut self, functions: &[HirFn]) {
        let mut impure: HashSet<FnId> = HashSet::new();
        let mut callees: HashMap<FnId, Vec<FnId>> = HashMap::new();

        for f in functions {
            let mut is_dir_impure = f.receiver.is_some_and(|r| r.mutable)
                || f.params.iter().any(|p| {
                    p.mutable
                        || contains_capability(
                            &p.ty,
                            &self.struct_defs,
                            &self.enum_defs,
                            &self.distinct_defs,
                        )
                });
            let mut called = Vec::new();
            Self::scan_block_impurity(&f.body, &mut is_dir_impure, &mut called);
            if is_dir_impure {
                impure.insert(f.id);
            }
            callees.insert(f.id, called);
        }

        // Fixed point: any function calling an impure function is itself impure.
        loop {
            let mut changed = false;
            for (&fid, cs) in &callees {
                if !impure.contains(&fid) && cs.iter().any(|c| impure.contains(c)) {
                    impure.insert(fid);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // Check every `assert` / `test assert` across all functions (and nested closures).
        for f in functions {
            self.check_block_assert_callees(&f.body, &impure);
        }
        // Check struct-level `assert(...)` / `test assert(...)` invariants (`CNT-06`).
        let inv_exprs: Vec<HirExpr> = self
            .struct_defs
            .iter()
            .flat_map(|s| s.invariants.iter().map(|i| i.cond.clone()))
            .collect();
        for cond in &inv_exprs {
            self.check_expr_assert_callees(cond, &impure);
        }
    }

    fn scan_block_impurity(blk: &HirBlock, is_impure: &mut bool, called: &mut Vec<FnId>) {
        for s in &blk.stmts {
            Self::scan_stmt_impurity(s, is_impure, called);
        }
    }

    fn scan_stmt_impurity(stmt: &HirStmt, is_impure: &mut bool, called: &mut Vec<FnId>) {
        match &stmt.kind {
            HirStmtKind::LocalDecl { value, .. }
            | HirStmtKind::Expr(value)
            | HirStmtKind::Assert { cond: value, .. } => {
                Self::scan_expr_impurity(value, is_impure, called);
            }
            HirStmtKind::Assign { target, value, .. } => {
                Self::scan_expr_impurity(target, is_impure, called);
                Self::scan_expr_impurity(value, is_impure, called);
            }
            HirStmtKind::Return(Some(e)) => Self::scan_expr_impurity(e, is_impure, called),
            HirStmtKind::Return(None) | HirStmtKind::Break | HirStmtKind::Continue => {}
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                for b in branches {
                    Self::scan_expr_impurity(&b.cond, is_impure, called);
                    Self::scan_block_impurity(&b.body, is_impure, called);
                }
                if let Some(eb) = else_block {
                    Self::scan_block_impurity(eb, is_impure, called);
                }
            }
            HirStmtKind::For { kind, body } => {
                match kind {
                    HirForKind::Infinite => {}
                    HirForKind::While(c) => Self::scan_expr_impurity(c, is_impure, called),
                    HirForKind::ForRange { start, end, .. } => {
                        Self::scan_expr_impurity(start, is_impure, called);
                        Self::scan_expr_impurity(end, is_impure, called);
                    }
                    HirForKind::ForEach { iter, .. } | HirForKind::ForCursor { iter, .. } => {
                        Self::scan_expr_impurity(iter, is_impure, called);
                    }
                }
                Self::scan_block_impurity(body, is_impure, called);
            }
            HirStmtKind::Switch(sw) => {
                Self::scan_expr_impurity(&sw.scrutinee, is_impure, called);
                for arm in &sw.cases {
                    Self::scan_block_impurity(&arm.body, is_impure, called);
                    if let Some(v) = &arm.value {
                        Self::scan_expr_impurity(v, is_impure, called);
                    }
                }
            }
            HirStmtKind::Defer(b) => Self::scan_block_impurity(b, is_impure, called),
            HirStmtKind::With { value, body, .. } => {
                Self::scan_expr_impurity(value, is_impure, called);
                Self::scan_block_impurity(body, is_impure, called);
            }
            HirStmtKind::WithContext { value, body, .. } => {
                *is_impure = true;
                Self::scan_expr_impurity(value, is_impure, called);
                Self::scan_block_impurity(body, is_impure, called);
            }
        }
    }

    fn scan_expr_impurity(expr: &HirExpr, is_impure: &mut bool, called: &mut Vec<FnId>) {
        match &expr.kind {
            HirExprKind::StdIntrinsic {
                kind: crate::types::StdIntrinsic::BytesToStr | crate::types::StdIntrinsic::ListCap,
                args,
            } => {
                for a in args {
                    Self::scan_expr_impurity(&a.value, is_impure, called);
                }
            }
            HirExprKind::Global(_)
            | HirExprKind::CallIndirect { .. }
            | HirExprKind::Print { .. }
            | HirExprKind::StreamWriteFmt { .. }
            | HirExprKind::BuilderWriteFmt { .. }
            | HirExprKind::StdIntrinsic { .. } => {
                *is_impure = true;
            }
            HirExprKind::Call { callee, args } => {
                called.push(*callee);
                for a in args {
                    Self::scan_expr_impurity(&a.value, is_impure, called);
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                if let HirMethod::User(fid) = method {
                    called.push(*fid);
                } else if matches!(
                    method,
                    HirMethod::AtomicStore
                        | HirMethod::AtomicAdd
                        | HirMethod::LockSet
                        | HirMethod::LockReplace
                ) {
                    *is_impure = true;
                }
                Self::scan_expr_impurity(receiver, is_impure, called);
                for a in args {
                    Self::scan_expr_impurity(&a.value, is_impure, called);
                }
            }
            HirExprKind::Unary { expr: operand, .. }
            | HirExprKind::Widen { expr: operand, .. }
            | HirExprKind::Convert { expr: operand, .. }
            | HirExprKind::ArrayToView(operand)
            | HirExprKind::ListToView(operand)
            | HirExprKind::Field {
                object: operand, ..
            }
            | HirExprKind::Ref(operand)
            | HirExprKind::RefTryNew(operand)
            | HirExprKind::Weak(operand)
            | HirExprKind::RefDeref(operand)
            | HirExprKind::AtomicNew(operand)
            | HirExprKind::LockNew(operand)
            | HirExprKind::OptionSome(operand)
            | HirExprKind::ResultErr(operand)
            | HirExprKind::Try { expr: operand, .. } => {
                Self::scan_expr_impurity(operand, is_impure, called);
            }
            HirExprKind::ResultOk(Some(e)) => Self::scan_expr_impurity(e, is_impure, called),
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::Index {
                object: lhs,
                index: rhs,
            }
            | HirExprKind::RefSame { lhs, rhs } => {
                Self::scan_expr_impurity(lhs, is_impure, called);
                Self::scan_expr_impurity(rhs, is_impure, called);
            }
            _ => Self::scan_compound_expr_impurity(expr, is_impure, called),
        }
    }

    fn scan_compound_expr_impurity(expr: &HirExpr, is_impure: &mut bool, called: &mut Vec<FnId>) {
        match &expr.kind {
            HirExprKind::Slice {
                object, start, end, ..
            } => {
                Self::scan_expr_impurity(object, is_impure, called);
                if let Some(s) = start {
                    Self::scan_expr_impurity(s, is_impure, called);
                }
                if let Some(e) = end {
                    Self::scan_expr_impurity(e, is_impure, called);
                }
            }
            HirExprKind::ArrayLit(es) | HirExprKind::EnumVariant { args: es, .. } => {
                for e in es {
                    Self::scan_expr_impurity(e, is_impure, called);
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for (_, e) in fields {
                    Self::scan_expr_impurity(e, is_impure, called);
                }
            }
            HirExprKind::If(ie) => {
                for b in &ie.branches {
                    Self::scan_expr_impurity(&b.cond, is_impure, called);
                    Self::scan_expr_impurity(&b.value, is_impure, called);
                }
                Self::scan_expr_impurity(&ie.else_expr, is_impure, called);
            }
            HirExprKind::Switch(sw) => {
                Self::scan_expr_impurity(&sw.scrutinee, is_impure, called);
                for arm in &sw.cases {
                    Self::scan_block_impurity(&arm.body, is_impure, called);
                    if let Some(v) = &arm.value {
                        Self::scan_expr_impurity(v, is_impure, called);
                    }
                }
            }
            HirExprKind::Or { expr, fallback, .. } => {
                Self::scan_expr_impurity(expr, is_impure, called);
                match &**fallback {
                    HirOrFallback::Default(e) => Self::scan_expr_impurity(e, is_impure, called),
                    HirOrFallback::Block { body, .. } => {
                        Self::scan_block_impurity(body, is_impure, called);
                    }
                }
            }
            HirExprKind::Closure(c) => {
                Self::scan_block_impurity(&c.body, is_impure, called);
            }
            _ => {}
        }
    }

    fn check_block_assert_callees(&mut self, blk: &HirBlock, impure: &HashSet<FnId>) {
        for s in &blk.stmts {
            match &s.kind {
                HirStmtKind::Assert { cond, .. } => {
                    self.check_expr_assert_callees(cond, impure);
                }
                HirStmtKind::If {
                    branches,
                    else_block,
                } => {
                    for b in branches {
                        self.check_block_assert_callees(&b.body, impure);
                    }
                    if let Some(eb) = else_block {
                        self.check_block_assert_callees(eb, impure);
                    }
                }
                HirStmtKind::For { body, .. } => self.check_block_assert_callees(body, impure),
                HirStmtKind::Switch(sw) => {
                    for arm in &sw.cases {
                        self.check_block_assert_callees(&arm.body, impure);
                    }
                }
                HirStmtKind::Defer(b)
                | HirStmtKind::With { body: b, .. }
                | HirStmtKind::WithContext { body: b, .. } => {
                    self.check_block_assert_callees(b, impure);
                }
                _ => {}
            }
        }
    }

    fn check_expr_assert_callees(&mut self, expr: &HirExpr, impure: &HashSet<FnId>) {
        match &expr.kind {
            HirExprKind::Call { callee, args } => {
                if impure.contains(callee) {
                    let name = self.fn_sigs[callee.0].name.clone();
                    self.errors.push(
                        SemaError::new(
                            format!("`assert` cannot call impure function `{name}`"),
                            expr.span,
                        )
                        .with_fix(format!("call `{name}` into a local variable before the `assert`, or use a pure function")),
                    );
                }
                for a in args {
                    self.check_expr_assert_callees(&a.value, impure);
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                if let HirMethod::User(fid) = method
                    && impure.contains(fid)
                {
                    let name = self.fn_sigs[fid.0].name.clone();
                    self.errors.push(
                        SemaError::new(
                            format!("`assert` cannot call impure method `{name}`"),
                            expr.span,
                        )
                        .with_fix("use a pure method in `assert`"),
                    );
                }
                self.check_expr_assert_callees(receiver, impure);
                for a in args {
                    self.check_expr_assert_callees(&a.value, impure);
                }
            }
            HirExprKind::Unary { expr: operand, .. }
            | HirExprKind::Widen { expr: operand, .. }
            | HirExprKind::Convert { expr: operand, .. }
            | HirExprKind::ArrayToView(operand)
            | HirExprKind::ListToView(operand)
            | HirExprKind::Field {
                object: operand, ..
            }
            | HirExprKind::Ref(operand)
            | HirExprKind::RefTryNew(operand)
            | HirExprKind::Weak(operand)
            | HirExprKind::RefDeref(operand)
            | HirExprKind::OptionSome(operand)
            | HirExprKind::ResultErr(operand)
            | HirExprKind::Try { expr: operand, .. } => {
                self.check_expr_assert_callees(operand, impure);
            }
            HirExprKind::ResultOk(Some(e)) => self.check_expr_assert_callees(e, impure),
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::Index {
                object: lhs,
                index: rhs,
            }
            | HirExprKind::RefSame { lhs, rhs } => {
                self.check_expr_assert_callees(lhs, impure);
                self.check_expr_assert_callees(rhs, impure);
            }
            _ => self.check_compound_assert_callees(expr, impure),
        }
    }

    fn check_compound_assert_callees(&mut self, expr: &HirExpr, impure: &HashSet<FnId>) {
        match &expr.kind {
            HirExprKind::Slice {
                object, start, end, ..
            } => {
                self.check_expr_assert_callees(object, impure);
                if let Some(s) = start {
                    self.check_expr_assert_callees(s, impure);
                }
                if let Some(e) = end {
                    self.check_expr_assert_callees(e, impure);
                }
            }
            HirExprKind::ArrayLit(es) | HirExprKind::EnumVariant { args: es, .. } => {
                for e in es {
                    self.check_expr_assert_callees(e, impure);
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for (_, e) in fields {
                    self.check_expr_assert_callees(e, impure);
                }
            }
            HirExprKind::If(ie) => {
                for b in &ie.branches {
                    self.check_expr_assert_callees(&b.cond, impure);
                    self.check_expr_assert_callees(&b.value, impure);
                }
                self.check_expr_assert_callees(&ie.else_expr, impure);
            }
            HirExprKind::Switch(sw) => {
                self.check_expr_assert_callees(&sw.scrutinee, impure);
                for arm in &sw.cases {
                    if let Some(v) = &arm.value {
                        self.check_expr_assert_callees(v, impure);
                    }
                    for s in &arm.body.stmts {
                        if let HirStmtKind::Expr(e) = &s.kind {
                            self.check_expr_assert_callees(e, impure);
                        }
                    }
                }
            }
            HirExprKind::Or { expr, fallback, .. } => {
                self.check_expr_assert_callees(expr, impure);
                if let HirOrFallback::Default(e) = &**fallback {
                    self.check_expr_assert_callees(e, impure);
                }
            }
            _ => {}
        }
    }
}
