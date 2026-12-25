//! Purity checks for `assert` / `test assert` conditions.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{BinaryOp, ParamMode};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirCallArg, HirExpr, HirExprKind, HirFn, HirForKind, HirMethod, HirOrFallback,
    HirStmt, HirStmtKind, HirStringPart,
};
use crate::hir_walk::{HirNode, walk_block_nodes, walk_expr};
use crate::types::{FnId, StdIntrinsic, Type};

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
            | HirExprKind::FloatConv { expr: inner, .. }
            | HirExprKind::DistinctCast(inner)
            | HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::Ref(inner)
            | HirExprKind::RefTryNew(inner)
            | HirExprKind::Weak(inner)
            | HirExprKind::Own(inner)
            | HirExprKind::RefDeref(inner)
            | HirExprKind::AddrOf { place: inner, .. }
            | HirExprKind::Deref(inner)
            | HirExprKind::OptionSome(inner)
            | HirExprKind::ResultErr(inner)
            | HirExprKind::Try { expr: inner, .. }
            | HirExprKind::Field { object: inner, .. } => self.check_assert_purity(inner),
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::Index {
                object: lhs,
                index: rhs,
            }
            | HirExprKind::RefSame { lhs, rhs }
            | HirExprKind::PtrSame { lhs, rhs } => {
                self.check_assert_purity(lhs);
                self.check_assert_purity(rhs);
            }
            HirExprKind::Global(_) => {
                self.errors.push(
                    SemaError::new("`assert` cannot access mutable global state", expr.span)
                        .with_fix("check it with `if ... { panic(...) }` instead, since `assert` must stay pure"),
                );
            }
            HirExprKind::StdIntrinsic { kind, args }
                if matches!(
                    kind,
                    crate::types::StdIntrinsic::BytesToStr | crate::types::StdIntrinsic::ListCap
                ) || kind.is_pure_int_op() =>
            {
                for a in args {
                    self.check_assert_purity(&a.value);
                }
            }
            HirExprKind::Unsafe { .. }
            | HirExprKind::RawRead(_)
            | HirExprKind::RawWrite { .. }
            | HirExprKind::RawSlice { .. }
            | HirExprKind::PtrCast { .. } => {
                self.errors.push(
                    SemaError::new(
                        "`assert` cannot use `unsafe` or raw pointer operations",
                        expr.span,
                    )
                    .with_fix(
                        "compute the value outside `assert`, or check with `if ... { panic(...) }`",
                    ),
                );
            }
            HirExprKind::Print { .. } | HirExprKind::StdIntrinsic { .. } => {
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
                        "call a pure named function, or check it with `if ... { panic(...) }`",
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
                                .with_fix("check mutating calls with `if ... { panic(...) }` instead, since `assert` must stay pure"),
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
                | HirMethod::ListInsert
                | HirMethod::ListTryInsert
                | HirMethod::ListAppend
                | HirMethod::ListTryAppend
                | HirMethod::ListPop
                | HirMethod::Take
                | HirMethod::MemReplace
                | HirMethod::ListClear
                | HirMethod::ListTruncate
                | HirMethod::ListReserve
                | HirMethod::ListTryReserve
                | HirMethod::ListSwap
                | HirMethod::RefMakeMut
                | HirMethod::RefTryMakeMut
                | HirMethod::AtomicStore
                | HirMethod::AtomicAdd
                | HirMethod::AtomicCompareExchange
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
            HirExprKind::Or { expr, fallback, .. }
            | HirExprKind::BindElse { expr, fallback, .. } => {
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

    /// Computes transitive function impurity, rejects calling impure
    /// functions inside any `assert` / `test assert` condition, and returns the impure set.
    ///
    /// A function that writes through a parameter is impure to call, but does not make its caller
    /// impure: what it writes is a local of the caller, or a parameter the caller writes through too.
    pub(super) fn check_impure_asserts(&mut self, functions: &[HirFn]) -> HashSet<FnId> {
        let mut impure: HashSet<FnId> = HashSet::new();
        let mut writes_params: HashSet<FnId> = HashSet::new();
        let mut callees: HashMap<FnId, Vec<FnId>> = HashMap::new();

        for f in functions {
            let is_drop = self.is_drop_fn_sig(&self.fn_sigs[f.id.0]);
            if (!is_drop && f.receiver.is_some_and(|r| r.mutable))
                || f.params.iter().any(|p| p.mutable)
            {
                writes_params.insert(f.id);
            }
            let mut is_dir_impure = f.is_unsafe
                || f.params.iter().any(|p| {
                    contains_capability(
                        &p.ty,
                        &self.struct_defs,
                        &self.enum_defs,
                        &self.distinct_defs,
                    )
                });
            let mut called = Vec::new();
            if let Some(owner) = f.owner
                && f.receiver.is_some_and(|r| r.mode == ParamMode::Own)
            {
                self.collect_drop_fns_in_type(&Self::owner_type(owner), &mut called);
            }
            for p in &f.params {
                if p.mode == ParamMode::Own {
                    self.collect_drop_fns_in_type(&p.ty, &mut called);
                }
            }
            self.scan_block_impurity(&f.body, &mut is_dir_impure, &mut called);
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

        impure.extend(writes_params);

        // Check every `assert` / `test assert` across all functions (and nested closures).
        for f in functions {
            self.check_block_assert_callees(&f.body, &impure);
        }
        // Check struct-level `assert(...)` / `test assert(...)` invariants.
        let inv_exprs: Vec<HirExpr> = self
            .struct_defs
            .iter()
            .flat_map(|s| s.invariants.iter().map(|i| i.cond.clone()))
            .collect();
        for cond in &inv_exprs {
            self.check_expr_assert_callees(cond, &impure);
        }
        impure
    }

    /// Emits a non-blocking hint for expression statements that call an inferred-pure
    /// function or method and discard its non-`void`, non-`Result`, non-`never` return value.
    pub(super) fn report_unused_pure_calls(&mut self, functions: &[HirFn], impure: &HashSet<FnId>) {
        let known_fns: HashSet<FnId> = functions.iter().map(|f| f.id).collect();
        for f in functions {
            let is_std = f.pkg.as_deref().is_some_and(|p| p.starts_with("std_"));
            if !is_std {
                self.check_block_unused_pure_calls(&f.body, &known_fns, impure);
            }
        }
    }

    fn check_block_unused_pure_calls(
        &mut self,
        blk: &HirBlock,
        known_fns: &HashSet<FnId>,
        impure: &HashSet<FnId>,
    ) {
        let mut hits: Vec<(Span, String)> = Vec::new();
        walk_block_nodes(blk, &mut |node| {
            let HirNode::Stmt(stmt) = node else {
                return;
            };
            let HirStmtKind::Expr(expr) = &stmt.kind else {
                return;
            };
            if self.is_unused_pure_call(expr, known_fns, impure) {
                hits.push((expr.span, self.format_unused_call_label(expr)));
            }
        });
        for (span, label) in hits {
            self.hints.push(SemaError::hint(
                format!("the result of `{label}` is never used"),
                span,
            ));
        }
    }

    fn is_unused_pure_call(
        &self,
        expr: &HirExpr,
        known_fns: &HashSet<FnId>,
        impure: &HashSet<FnId>,
    ) -> bool {
        if matches!(
            expr.ty,
            Type::Void | Type::Never | Type::Error | Type::Result { .. }
        ) {
            return false;
        }
        match &expr.kind {
            HirExprKind::Call { callee, args } => {
                known_fns.contains(callee)
                    && !impure.contains(callee)
                    && args
                        .iter()
                        .all(|a| !a.mutable && expr_has_no_effect(&a.value, known_fns, impure))
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                let method_pure = match method {
                    HirMethod::User(fid) | HirMethod::ConceptDispatched(fid) => {
                        known_fns.contains(fid) && !impure.contains(fid)
                    }
                    HirMethod::UserGeneric { .. } => false,
                    other => !is_mutating_builtin_method(other),
                };
                method_pure
                    && expr_has_no_effect(receiver, known_fns, impure)
                    && args
                        .iter()
                        .all(|a| !a.mutable && expr_has_no_effect(&a.value, known_fns, impure))
            }
            _ => false,
        }
    }

    fn format_unused_call_label(&self, expr: &HirExpr) -> String {
        let raw = self.slice(expr.span).trim();
        if !raw.is_empty() && !raw.contains(['\n', '\r']) {
            return raw.to_string();
        }
        match &expr.kind {
            HirExprKind::Call { callee, .. } => format!("{}(...)", self.fn_sigs[callee.0].name),
            HirExprKind::MethodCall {
                method: HirMethod::User(fid),
                ..
            } => format!("{}(...)", self.fn_sigs[fid.0].name),
            _ => "this call".to_string(),
        }
    }

    fn scan_block_impurity(&self, blk: &HirBlock, is_impure: &mut bool, called: &mut Vec<FnId>) {
        for s in &blk.stmts {
            self.scan_stmt_impurity(s, is_impure, called);
        }
    }

    fn scan_stmt_impurity(&self, stmt: &HirStmt, is_impure: &mut bool, called: &mut Vec<FnId>) {
        match &stmt.kind {
            HirStmtKind::LocalDecl { value, .. } | HirStmtKind::Expr(value) => {
                self.collect_drop_fns_in_type(&value.ty, called);
                self.scan_expr_impurity(value, is_impure, called);
            }
            HirStmtKind::Assert { cond: value, .. } => {
                self.scan_expr_impurity(value, is_impure, called);
            }
            HirStmtKind::Assign { target, value, .. } => {
                self.collect_drop_fns_in_type(&target.ty, called);
                self.scan_expr_impurity(target, is_impure, called);
                self.scan_expr_impurity(value, is_impure, called);
            }
            HirStmtKind::Return(Some(e)) => self.scan_expr_impurity(e, is_impure, called),
            HirStmtKind::Return(None)
            | HirStmtKind::DeclareLater { .. }
            | HirStmtKind::Break
            | HirStmtKind::Continue => {}
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                for b in branches {
                    self.scan_expr_impurity(&b.cond, is_impure, called);
                    self.scan_block_impurity(&b.body, is_impure, called);
                }
                if let Some(eb) = else_block {
                    self.scan_block_impurity(eb, is_impure, called);
                }
            }
            HirStmtKind::For { kind, body } => {
                match kind {
                    HirForKind::Infinite => {}
                    HirForKind::While(c) => self.scan_expr_impurity(c, is_impure, called),
                    HirForKind::ForRange { start, end, .. } => {
                        self.scan_expr_impurity(start, is_impure, called);
                        self.scan_expr_impurity(end, is_impure, called);
                    }
                    HirForKind::ForEach { iter, .. } | HirForKind::ForCursor { iter, .. } => {
                        self.scan_expr_impurity(iter, is_impure, called);
                    }
                    HirForKind::ForOpt { expr, .. } => {
                        self.scan_expr_impurity(expr, is_impure, called);
                    }
                }
                self.scan_block_impurity(body, is_impure, called);
            }
            HirStmtKind::Switch(sw) => {
                self.scan_expr_impurity(&sw.scrutinee, is_impure, called);
                for arm in &sw.cases {
                    self.scan_block_impurity(&arm.body, is_impure, called);
                    if let Some(v) = &arm.value {
                        self.scan_expr_impurity(v, is_impure, called);
                    }
                }
            }
            HirStmtKind::Defer(b) => self.scan_block_impurity(b, is_impure, called),
            HirStmtKind::With { value, body, .. } => {
                self.scan_expr_impurity(value, is_impure, called);
                self.scan_block_impurity(body, is_impure, called);
            }
            HirStmtKind::WithContext { value, body, .. } => {
                *is_impure = true;
                self.scan_expr_impurity(value, is_impure, called);
                self.scan_block_impurity(body, is_impure, called);
            }
        }
    }

    fn scan_expr_impurity(&self, expr: &HirExpr, is_impure: &mut bool, called: &mut Vec<FnId>) {
        self.collect_expr_drop_fns(expr, called);
        match &expr.kind {
            HirExprKind::StdIntrinsic { kind, args }
                if matches!(
                    kind,
                    crate::types::StdIntrinsic::BytesToStr | crate::types::StdIntrinsic::ListCap
                ) || kind.is_pure_int_op() =>
            {
                for a in args {
                    self.scan_expr_impurity(&a.value, is_impure, called);
                }
            }
            HirExprKind::Global(_)
            | HirExprKind::CallIndirect { .. }
            | HirExprKind::Print { .. }
            | HirExprKind::StdIntrinsic { .. }
            | HirExprKind::Unsafe { .. }
            | HirExprKind::RawRead(_)
            | HirExprKind::RawWrite { .. }
            | HirExprKind::RawSlice { .. }
            | HirExprKind::PtrCast { .. } => {
                *is_impure = true;
            }
            HirExprKind::Call { callee, args } => {
                called.push(*callee);
                for a in args {
                    self.scan_expr_impurity(&a.value, is_impure, called);
                }
            }
            HirExprKind::MethodCall {
                receiver,
                method,
                args,
            } => {
                if let HirMethod::User(fid) = method {
                    called.push(*fid);
                } else if matches!(method, HirMethod::KeyHash) {
                    self.collect_hash_fns_in_type(&receiver.ty, called);
                } else if matches!(
                    method,
                    HirMethod::AtomicStore
                        | HirMethod::AtomicAdd
                        | HirMethod::AtomicCompareExchange
                        | HirMethod::LockSet
                        | HirMethod::LockReplace
                ) {
                    *is_impure = true;
                } else {
                    self.collect_method_clone_fns(receiver, method, called);
                }
                self.scan_expr_impurity(receiver, is_impure, called);
                for a in args {
                    self.scan_expr_impurity(&a.value, is_impure, called);
                }
            }
            HirExprKind::Unary { expr: operand, .. }
            | HirExprKind::Widen { expr: operand, .. }
            | HirExprKind::Convert { expr: operand, .. }
            | HirExprKind::FloatConv { expr: operand, .. }
            | HirExprKind::ArrayToView(operand)
            | HirExprKind::ListToView(operand)
            | HirExprKind::Field {
                object: operand, ..
            }
            | HirExprKind::Ref(operand)
            | HirExprKind::RefTryNew(operand)
            | HirExprKind::Weak(operand)
            | HirExprKind::Own(operand)
            | HirExprKind::RefDeref(operand)
            | HirExprKind::AddrOf { place: operand, .. }
            | HirExprKind::Deref(operand)
            | HirExprKind::AtomicNew(operand)
            | HirExprKind::LockNew(operand)
            | HirExprKind::OptionSome(operand)
            | HirExprKind::ResultErr(operand)
            | HirExprKind::Try { expr: operand, .. } => {
                self.scan_expr_impurity(operand, is_impure, called);
            }
            HirExprKind::ResultOk(Some(e)) => self.scan_expr_impurity(e, is_impure, called),
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::Index {
                object: lhs,
                index: rhs,
            }
            | HirExprKind::RefSame { lhs, rhs }
            | HirExprKind::PtrSame { lhs, rhs } => {
                self.scan_expr_impurity(lhs, is_impure, called);
                self.scan_expr_impurity(rhs, is_impure, called);
            }
            _ => self.scan_compound_expr_impurity(expr, is_impure, called),
        }
    }

    fn scan_compound_expr_impurity(
        &self,
        expr: &HirExpr,
        is_impure: &mut bool,
        called: &mut Vec<FnId>,
    ) {
        match &expr.kind {
            HirExprKind::Slice {
                object, start, end, ..
            } => {
                self.scan_expr_impurity(object, is_impure, called);
                if let Some(s) = start {
                    self.scan_expr_impurity(s, is_impure, called);
                }
                if let Some(e) = end {
                    self.scan_expr_impurity(e, is_impure, called);
                }
            }
            HirExprKind::ArrayLit(es) | HirExprKind::EnumVariant { args: es, .. } => {
                for e in es {
                    self.scan_expr_impurity(e, is_impure, called);
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                for (_, e) in fields {
                    self.scan_expr_impurity(e, is_impure, called);
                }
            }
            HirExprKind::If(ie) => {
                for b in &ie.branches {
                    self.scan_expr_impurity(&b.cond, is_impure, called);
                    self.scan_expr_impurity(&b.value, is_impure, called);
                }
                self.scan_expr_impurity(&ie.else_expr, is_impure, called);
            }
            HirExprKind::Switch(sw) => {
                self.scan_expr_impurity(&sw.scrutinee, is_impure, called);
                for arm in &sw.cases {
                    self.scan_block_impurity(&arm.body, is_impure, called);
                    if let Some(v) = &arm.value {
                        self.scan_expr_impurity(v, is_impure, called);
                    }
                }
            }
            HirExprKind::Or { expr, fallback, .. }
            | HirExprKind::BindElse { expr, fallback, .. } => {
                self.scan_expr_impurity(expr, is_impure, called);
                match &**fallback {
                    HirOrFallback::Default(e) => self.scan_expr_impurity(e, is_impure, called),
                    HirOrFallback::Block { body, .. } => {
                        self.scan_block_impurity(body, is_impure, called);
                    }
                }
            }
            HirExprKind::Closure(c) => {
                self.scan_block_impurity(&c.body, is_impure, called);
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
        let mut drop_fns = Vec::new();
        self.collect_expr_drop_fns(expr, &mut drop_fns);
        for fid in drop_fns {
            if impure.contains(&fid) {
                self.errors.push(
                    SemaError::new(
                        "`assert` cannot drop a value with an impure `drop` method",
                        expr.span,
                    )
                    .with_fix("bind and inspect the value outside `assert`, or keep `drop` pure"),
                );
                break;
            }
        }
        match &expr.kind {
            HirExprKind::Call { callee, args } => {
                let has_mut_arg = args.iter().any(|a| a.mutable);
                if impure.contains(callee) && !has_mut_arg {
                    let name = self.fn_sigs[callee.0].name.clone();
                    self.errors.push(
                        SemaError::new(
                            format!("`assert` cannot call impure function `{name}`"),
                            expr.span,
                        )
                        .with_fix(format!(
                            "check `{name}(...)` with `if ... {{ panic(...) }}` instead, since `assert` must stay pure"
                        )),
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
                if let HirMethod::User(fid) = method {
                    if impure.contains(fid) {
                        let name = self.fn_sigs[fid.0].name.clone();
                        self.errors.push(
                            SemaError::new(
                                format!("`assert` cannot call impure method `{name}`"),
                                expr.span,
                            )
                            .with_fix("use a pure method in `assert`"),
                        );
                    }
                } else {
                    let mut clone_fns = Vec::new();
                    self.collect_method_clone_fns(receiver, method, &mut clone_fns);
                    for fid in clone_fns {
                        if impure.contains(&fid) {
                            let name = self.fn_sigs[fid.0].name.clone();
                            self.errors.push(
                                SemaError::new(
                                    format!("`assert` cannot call impure method `{name}`"),
                                    expr.span,
                                )
                                .with_fix("use a pure method in `assert`"),
                            );
                            break;
                        }
                    }
                }
                self.check_expr_assert_callees(receiver, impure);
                for a in args {
                    self.check_expr_assert_callees(&a.value, impure);
                }
            }
            HirExprKind::Unary { expr: operand, .. }
            | HirExprKind::Widen { expr: operand, .. }
            | HirExprKind::Convert { expr: operand, .. }
            | HirExprKind::FloatConv { expr: operand, .. }
            | HirExprKind::ArrayToView(operand)
            | HirExprKind::ListToView(operand)
            | HirExprKind::Field {
                object: operand, ..
            }
            | HirExprKind::Ref(operand)
            | HirExprKind::RefTryNew(operand)
            | HirExprKind::Weak(operand)
            | HirExprKind::Own(operand)
            | HirExprKind::RefDeref(operand)
            | HirExprKind::AddrOf { place: operand, .. }
            | HirExprKind::Deref(operand)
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
            | HirExprKind::RefSame { lhs, rhs }
            | HirExprKind::PtrSame { lhs, rhs } => {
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
            HirExprKind::Or { expr, fallback, .. }
            | HirExprKind::BindElse { expr, fallback, .. } => {
                self.check_expr_assert_callees(expr, impure);
                if let HirOrFallback::Default(e) = &**fallback {
                    self.check_expr_assert_callees(e, impure);
                }
            }
            _ => {}
        }
    }
}

fn is_mutating_builtin_method(method: &HirMethod) -> bool {
    matches!(
        method,
        HirMethod::ListPush
            | HirMethod::ListTryPush
            | HirMethod::ListInsert
            | HirMethod::ListTryInsert
            | HirMethod::ListAppend
            | HirMethod::ListTryAppend
            | HirMethod::ListPop
            | HirMethod::Take
            | HirMethod::MemReplace
            | HirMethod::ListClear
            | HirMethod::ListTruncate
            | HirMethod::ListReserve
            | HirMethod::ListTryReserve
            | HirMethod::ListSwap
            | HirMethod::RefMakeMut
            | HirMethod::RefTryMakeMut
            | HirMethod::AtomicStore
            | HirMethod::AtomicAdd
            | HirMethod::AtomicCompareExchange
            | HirMethod::LockSet
            | HirMethod::LockReplace
    )
}

fn expr_has_no_effect(expr: &HirExpr, known_fns: &HashSet<FnId>, impure: &HashSet<FnId>) -> bool {
    let mut pure = true;
    walk_expr(expr, &mut |sub| {
        if !pure {
            return;
        }
        match &sub.kind {
            HirExprKind::Global(_)
            | HirExprKind::CallIndirect { .. }
            | HirExprKind::Print { .. }
            | HirExprKind::Panic { .. } => pure = false,
            HirExprKind::StdIntrinsic { kind, .. }
                if !matches!(kind, StdIntrinsic::BytesToStr | StdIntrinsic::ListCap)
                    && !kind.is_pure_int_op() =>
            {
                pure = false;
            }
            HirExprKind::Call { callee, args } => {
                if !known_fns.contains(callee)
                    || impure.contains(callee)
                    || args.iter().any(|a| a.mutable)
                {
                    pure = false;
                }
            }
            HirExprKind::MethodCall { method, args, .. } => {
                let bad_method = match method {
                    HirMethod::User(fid) | HirMethod::ConceptDispatched(fid) => {
                        !known_fns.contains(fid) || impure.contains(fid)
                    }
                    HirMethod::UserGeneric { .. } => true,
                    other => is_mutating_builtin_method(other),
                };
                if bad_method || args.iter().any(|a| a.mutable) {
                    pure = false;
                }
            }
            _ => {}
        }
    });
    pure
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PureMethodViolation {
    Cap,
    Global,
    Lock,
    Atomic,
    FnValue,
    Unsafe,
}

/// Policy and diagnostic wording for pure method passes (`format` and `eq`).
pub(super) struct PureMethodPolicy {
    pub reject_fn_calls: bool,
    pub cap_desc: &'static str,
    pub direct_prefix: &'static str,
    pub direct_fix: &'static str,
    pub callee_prefix: &'static str,
    pub callee_fix: &'static str,
}

impl PureMethodPolicy {
    const fn violation_desc(&self, v: PureMethodViolation) -> &'static str {
        match v {
            PureMethodViolation::Cap => self.cap_desc,
            PureMethodViolation::Global => "a global variable",
            PureMethodViolation::Lock => "`Lock`",
            PureMethodViolation::Atomic => "`Atomic`",
            PureMethodViolation::FnValue => "a `fn(...)` call",
            PureMethodViolation::Unsafe => "`unsafe`",
        }
    }
}

fn is_pure_method_intrinsic(kind: StdIntrinsic) -> bool {
    kind.is_pure_int_op()
        || matches!(
            kind,
            StdIntrinsic::BytesToStr
                | StdIntrinsic::ListCap
                | StdIntrinsic::BytesIntoStr
                | StdIntrinsic::ParseF64
                | StdIntrinsic::TargetOs
                | StdIntrinsic::FmtWriterWriteStr
                | StdIntrinsic::FmtWriterWriteBytes
                | StdIntrinsic::FmtWriterWriteByte
        )
}

fn is_impure_std_pkg(pkg: &str) -> bool {
    matches!(
        pkg,
        "std_io" | "std_os" | "std_fs" | "std_proc" | "std_sim" | "std_rand"
    )
}

impl<'a> Checker<'a> {
    /// Shared transitive purity check for special pure methods (`format`, `eq`).
    pub(super) fn check_pure_methods(
        &mut self,
        hir_fns: &[HirFn],
        policy: &PureMethodPolicy,
        is_target: impl Fn(&Self, FnId) -> bool,
    ) {
        let mut direct_bad: HashMap<FnId, (PureMethodViolation, Span)> = HashMap::new();
        let mut edges: HashMap<FnId, Vec<(FnId, Span)>> = HashMap::new();

        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
                continue;
            }
            let mut fn_edges = Vec::new();
            let mut first_bad: Option<(PureMethodViolation, Span)> =
                f.is_unsafe.then_some((PureMethodViolation::Unsafe, f.span));
            if let Some(owner) = f.owner
                && f.receiver.is_some_and(|r| r.mode == ParamMode::Own)
            {
                let mut drop_fns = Vec::new();
                self.collect_drop_fns_in_type(&Self::owner_type(owner), &mut drop_fns);
                for fid in drop_fns {
                    fn_edges.push((fid, f.span));
                }
            }
            for p in &f.params {
                if let Some(v) = Self::type_pure_method_violation(&p.ty) {
                    first_bad.get_or_insert((v, p.span));
                }
                if p.mode == ParamMode::Own {
                    let mut drop_fns = Vec::new();
                    self.collect_drop_fns_in_type(&p.ty, &mut drop_fns);
                    for fid in drop_fns {
                        fn_edges.push((fid, p.span));
                    }
                }
            }
            walk_block_nodes(&f.body, &mut |node| match node {
                HirNode::Stmt(stmt) => match &stmt.kind {
                    HirStmtKind::WithContext { .. } => {
                        first_bad.get_or_insert((PureMethodViolation::Cap, stmt.span));
                    }
                    HirStmtKind::LocalDecl { value, .. } | HirStmtKind::Expr(value) => {
                        let mut drop_fns = Vec::new();
                        self.collect_drop_fns_in_type(&value.ty, &mut drop_fns);
                        for fid in drop_fns {
                            fn_edges.push((fid, stmt.span));
                        }
                    }
                    HirStmtKind::Assign { target, .. } => {
                        let mut drop_fns = Vec::new();
                        self.collect_drop_fns_in_type(&target.ty, &mut drop_fns);
                        for fid in drop_fns {
                            fn_edges.push((fid, stmt.span));
                        }
                    }
                    _ => {}
                },
                HirNode::Expr(e) => {
                    if let Some(v) = self.expr_pure_method_violation(e, policy.reject_fn_calls) {
                        first_bad.get_or_insert((v, e.span));
                    }
                    self.collect_pure_method_callees(e, &mut fn_edges);
                }
            });
            if let Some(bad) = first_bad {
                direct_bad.insert(f.id, bad);
            }
            if !fn_edges.is_empty() {
                edges.insert(f.id, fn_edges);
            }
        }

        let mut trans_bad: HashMap<FnId, PureMethodViolation> =
            direct_bad.iter().map(|(&id, &(v, _))| (id, v)).collect();
        for _ in 0..=hir_fns.len() {
            let mut changed = false;
            for (&caller, callees) in &edges {
                if trans_bad.contains_key(&caller) {
                    continue;
                }
                for &(callee, _) in callees {
                    if let Some(&v) = trans_bad.get(&callee) {
                        trans_bad.insert(caller, v);
                        changed = true;
                        break;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let mut reported_direct = HashSet::new();
        let mut reported_callee = HashSet::new();
        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) || !is_target(self, f.id) {
                continue;
            }
            if let Some(&(v, span)) = direct_bad.get(&f.id) {
                if reported_direct.insert((v as u8, span.start, span.end)) {
                    self.errors.push(
                        SemaError::new(
                            format!("{} {}", policy.direct_prefix, policy.violation_desc(v)),
                            span,
                        )
                        .with_fix(policy.direct_fix),
                    );
                }
                continue;
            }
            if let Some(callees) = edges.get(&f.id) {
                for &(callee, span) in callees {
                    if let Some(&v) = trans_bad.get(&callee)
                        && reported_callee.insert((v as u8, span.start, span.end))
                    {
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "{} `{}` because it uses {}",
                                    policy.callee_prefix,
                                    self.fn_sigs[callee.0].name,
                                    policy.violation_desc(v)
                                ),
                                span,
                            )
                            .with_fix(policy.callee_fix),
                        );
                    }
                }
            }
        }
    }

    fn type_pure_method_violation(ty: &Type) -> Option<PureMethodViolation> {
        match ty.peel_alias() {
            Type::Cap(_) => Some(PureMethodViolation::Cap),
            Type::Lock(_) => Some(PureMethodViolation::Lock),
            Type::Atomic(_) => Some(PureMethodViolation::Atomic),
            _ => None,
        }
    }

    fn expr_pure_method_violation(
        &self,
        e: &HirExpr,
        reject_fn_calls: bool,
    ) -> Option<PureMethodViolation> {
        match &e.kind {
            HirExprKind::Unsafe { .. }
            | HirExprKind::RawRead(_)
            | HirExprKind::RawWrite { .. }
            | HirExprKind::RawSlice { .. }
            | HirExprKind::PtrCast { .. } => Some(PureMethodViolation::Unsafe),
            HirExprKind::Global(_) => Some(PureMethodViolation::Global),
            HirExprKind::LockNew(_) => Some(PureMethodViolation::Lock),
            HirExprKind::AtomicNew(_) => Some(PureMethodViolation::Atomic),
            HirExprKind::Print { .. } => Some(PureMethodViolation::Cap),
            HirExprKind::CallIndirect { .. } if reject_fn_calls => {
                Some(PureMethodViolation::FnValue)
            }
            HirExprKind::MethodCall { method, .. } => match method {
                HirMethod::LockGet | HirMethod::LockSet | HirMethod::LockReplace => {
                    Some(PureMethodViolation::Lock)
                }
                HirMethod::AtomicLoad
                | HirMethod::AtomicStore
                | HirMethod::AtomicAdd
                | HirMethod::AtomicCompareExchange => Some(PureMethodViolation::Atomic),
                HirMethod::User(fid) | HirMethod::ConceptDispatched(fid) => {
                    self.std_callee_pure_method_violation(*fid)
                }
                _ => None,
            },
            HirExprKind::Call { callee, .. } => self.std_callee_pure_method_violation(*callee),
            HirExprKind::StdIntrinsic { kind, .. } => {
                if is_pure_method_intrinsic(*kind) {
                    None
                } else {
                    Some(PureMethodViolation::Cap)
                }
            }
            _ => Self::type_pure_method_violation(&e.ty),
        }
    }

    fn std_callee_pure_method_violation(&self, fid: FnId) -> Option<PureMethodViolation> {
        let pkg = self.fn_sigs[fid.0].pkg.as_deref()?;
        if is_impure_std_pkg(pkg) {
            Some(PureMethodViolation::Cap)
        } else {
            None
        }
    }

    fn collect_pure_method_callees(&self, e: &HirExpr, out: &mut Vec<(FnId, Span)>) {
        let mut drop_fns = Vec::new();
        self.collect_expr_drop_fns(e, &mut drop_fns);
        for fid in drop_fns {
            out.push((fid, e.span));
        }
        match &e.kind {
            HirExprKind::Call { callee, .. } | HirExprKind::GenericCall { callee, .. } => {
                out.push((*callee, e.span));
            }
            HirExprKind::MethodCall {
                receiver, method, ..
            } => match method {
                HirMethod::User(fid)
                | HirMethod::UserGeneric { fn_id: fid, .. }
                | HirMethod::ConceptDispatched(fid) => {
                    out.push((*fid, e.span));
                }
                HirMethod::KeyHash => {
                    let mut fids = Vec::new();
                    self.collect_hash_fns_in_type(&receiver.ty, &mut fids);
                    for fid in fids {
                        out.push((fid, e.span));
                    }
                }
                _ => {
                    let mut fids = Vec::new();
                    self.collect_method_clone_fns(receiver, method, &mut fids);
                    for fid in fids {
                        out.push((fid, e.span));
                    }
                }
            },
            HirExprKind::Binary {
                op: BinaryOp::Eq | BinaryOp::NotEq,
                lhs,
                rhs,
            } => {
                let mut fids = Vec::new();
                self.collect_eq_fns_in_type(&lhs.ty, &mut fids);
                self.collect_eq_fns_in_type(&rhs.ty, &mut fids);
                for fid in fids {
                    out.push((fid, e.span));
                }
            }
            HirExprKind::StringInterp(parts) | HirExprKind::Print { parts, .. } => {
                for p in parts {
                    if let HirStringPart::Expr {
                        format_fn: Some(fid),
                        expr,
                        ..
                    } = p
                    {
                        out.push((*fid, expr.span));
                    }
                }
            }
            _ => {}
        }
    }
}
