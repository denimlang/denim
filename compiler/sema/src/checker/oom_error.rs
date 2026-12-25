//! Static `[checks] oom = "error"` pass (outside the trusted core).
//!
//! Infers per function whether it may stop on out-of-memory (a stopping allocation in its
//! body or in a function it calls; `try_` forms and `Result`-folding std calls do not count)
//! and rejects stopping operations and calls in the root package.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{ParamMode, Visibility};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirFn, HirForKind, HirMethod, HirOrFallback, HirStmt,
    HirStmtKind,
};
use crate::std_lib::StdPkg;
use crate::types::{FnId, LocalId, Type, TypeOwner};

use super::alloc_none::{collect_hir_ghost_locals, for_each_child_expr};
use super::packages::PackageInput;
use super::{Checker, sanitize_pkg_c_prefix};
use crate::types::StdIntrinsic;

impl<'a> Checker<'a> {
    pub(super) fn check_oom_error_mode(&mut self, packages: &[PackageInput], hir_fns: &[HirFn]) {
        let mut ghosts_by_fn: HashMap<FnId, HashSet<LocalId>> = HashMap::new();
        for f in hir_fns {
            ghosts_by_fn.insert(f.id, collect_hir_ghost_locals(f));
        }

        let stopping_fns = self.infer_oom_stopping_fns(hir_fns, &ghosts_by_fn);
        let root_pkg = packages
            .iter()
            .find(|p| p.is_root)
            .and_then(|p| p.name.as_deref().map(sanitize_pkg_c_prefix));
        let pkg_display: HashMap<String, String> = packages
            .iter()
            .filter_map(|p| {
                let name = p.name.as_ref()?;
                Some((sanitize_pkg_c_prefix(name), name.clone()))
            })
            .collect();

        let instantiated_fns: HashSet<FnId> = hir_fns
            .iter()
            .filter(|f| f.instantiated_from.is_some())
            .map(|f| f.id)
            .collect();
        for f in hir_fns {
            if f.is_generic_template || f.instantiated_from.is_some() || f.pkg != root_pkg {
                continue;
            }
            let ghosts = &ghosts_by_fn[&f.id];
            self.check_block_oom(
                &f.body,
                &root_pkg,
                ghosts,
                &stopping_fns,
                &instantiated_fns,
                &pkg_display,
            );
        }
    }

    fn type_drop_stops_on_oom(&self, ty: &Type, stopping: &HashSet<FnId>) -> bool {
        let mut fids = Vec::new();
        self.collect_drop_fns_in_type(ty, &mut fids);
        fids.iter().any(|fid| stopping.contains(fid))
    }

    fn infer_oom_stopping_fns(
        &self,
        hir_fns: &[HirFn],
        ghosts_by_fn: &HashMap<FnId, HashSet<LocalId>>,
    ) -> HashSet<FnId> {
        let mut stopping: HashSet<FnId> = HashSet::new();
        for _ in 0..=hir_fns.len() {
            let mut changed = false;
            for f in hir_fns {
                // `os.cwd`, `os.vars` and `fs.temp_dir` are results of the system, which
                // `oom = "error"` has always let through.
                if stopping.contains(&f.id) || is_system_result(f) {
                    continue;
                }
                let own_drop_stops = f.owner.is_some_and(|o| {
                    f.receiver.is_some_and(|r| r.mode == ParamMode::Own)
                        && self.type_drop_stops_on_oom(&Self::owner_type(o), &stopping)
                }) || f.params.iter().any(|p| {
                    p.mode == ParamMode::Own && self.type_drop_stops_on_oom(&p.ty, &stopping)
                });
                let ghosts = &ghosts_by_fn[&f.id];
                if own_drop_stops || self.block_may_stop_on_oom(&f.body, ghosts, &stopping) {
                    stopping.insert(f.id);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        stopping
    }

    fn block_may_stop_on_oom(
        &self,
        block: &HirBlock,
        ghosts: &HashSet<LocalId>,
        stopping: &HashSet<FnId>,
    ) -> bool {
        block
            .stmts
            .iter()
            .any(|stmt| self.stmt_may_stop_on_oom(stmt, ghosts, stopping))
    }

    fn stmt_may_stop_on_oom(
        &self,
        stmt: &HirStmt,
        ghosts: &HashSet<LocalId>,
        stopping: &HashSet<FnId>,
    ) -> bool {
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                !ghosts.contains(local)
                    && (self.expr_may_stop_on_oom(value, ghosts, stopping)
                        || self.type_drop_stops_on_oom(&value.ty, stopping))
            }
            HirStmtKind::Assign { target, value, .. } => {
                self.expr_may_stop_on_oom(target, ghosts, stopping)
                    || self.expr_may_stop_on_oom(value, ghosts, stopping)
                    || self.type_drop_stops_on_oom(&target.ty, stopping)
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                branches.iter().any(|b| {
                    self.expr_may_stop_on_oom(&b.cond, ghosts, stopping)
                        || self.block_may_stop_on_oom(&b.body, ghosts, stopping)
                }) || else_block
                    .as_ref()
                    .is_some_and(|eb| self.block_may_stop_on_oom(eb, ghosts, stopping))
            }
            HirStmtKind::For { kind, body } => {
                let head = match kind {
                    HirForKind::Infinite => false,
                    HirForKind::While(c) => self.expr_may_stop_on_oom(c, ghosts, stopping),
                    HirForKind::ForRange { start, end, .. } => {
                        self.expr_may_stop_on_oom(start, ghosts, stopping)
                            || self.expr_may_stop_on_oom(end, ghosts, stopping)
                    }
                    HirForKind::ForEach { iter, .. } => {
                        self.expr_may_stop_on_oom(iter, ghosts, stopping)
                    }
                    HirForKind::ForCursor {
                        iter,
                        start_fn,
                        next_fn,
                        ..
                    } => {
                        self.expr_may_stop_on_oom(iter, ghosts, stopping)
                            || stopping.contains(start_fn)
                            || stopping.contains(next_fn)
                    }
                    HirForKind::ForOpt { expr, .. } => {
                        self.expr_may_stop_on_oom(expr, ghosts, stopping)
                    }
                };
                head || self.block_may_stop_on_oom(body, ghosts, stopping)
            }
            HirStmtKind::Switch(sw) => {
                self.expr_may_stop_on_oom(&sw.scrutinee, ghosts, stopping)
                    || sw.cases.iter().any(|c| {
                        self.block_may_stop_on_oom(&c.body, ghosts, stopping)
                            || c.value
                                .as_ref()
                                .is_some_and(|v| self.expr_may_stop_on_oom(v, ghosts, stopping))
                    })
            }
            HirStmtKind::Defer(b) => self.block_may_stop_on_oom(b, ghosts, stopping),
            HirStmtKind::With { value, body, .. }
            | HirStmtKind::WithContext { value, body, .. } => {
                self.expr_may_stop_on_oom(value, ghosts, stopping)
                    || self.block_may_stop_on_oom(body, ghosts, stopping)
            }
            HirStmtKind::Assert { .. }
            | HirStmtKind::DeclareLater { .. }
            | HirStmtKind::Break
            | HirStmtKind::Continue => false,
            HirStmtKind::Return(opt) => opt
                .as_ref()
                .is_some_and(|e| self.expr_may_stop_on_oom(e, ghosts, stopping)),
            HirStmtKind::Expr(e) => {
                self.expr_may_stop_on_oom(e, ghosts, stopping)
                    || self.type_drop_stops_on_oom(&e.ty, stopping)
            }
        }
    }

    fn expr_may_stop_on_oom(
        &self,
        expr: &HirExpr,
        ghosts: &HashSet<LocalId>,
        stopping: &HashSet<FnId>,
    ) -> bool {
        if self.expr_directly_stops_on_oom(expr, stopping) {
            return true;
        }
        if let Some((_, parts)) = self.streaming_writer_interp(expr) {
            if let HirExprKind::MethodCall { receiver, .. } = &expr.kind
                && self.expr_may_stop_on_oom(receiver, ghosts, stopping)
            {
                return true;
            }
            return parts.iter().any(|p| match p {
                crate::hir::HirStringPart::Expr { expr: e, .. }
                | crate::hir::HirStringPart::DebugExpr { expr: e, .. } => {
                    self.expr_may_stop_on_oom(e, ghosts, stopping)
                }
                crate::hir::HirStringPart::Literal(_) => false,
            });
        }
        let mut found = false;
        for_each_child_expr(expr, &mut |child| {
            if !found {
                found = self.expr_may_stop_on_oom(child, ghosts, stopping);
            }
        });
        if found {
            return true;
        }
        match &expr.kind {
            HirExprKind::Closure(c) => self.block_may_stop_on_oom(&c.body, ghosts, stopping),
            HirExprKind::Unsafe { body, .. } => self.block_may_stop_on_oom(body, ghosts, stopping),
            HirExprKind::Or { fallback, .. } | HirExprKind::BindElse { fallback, .. } => {
                match fallback.as_ref() {
                    HirOrFallback::Block { body, .. } => {
                        self.block_may_stop_on_oom(body, ghosts, stopping)
                    }
                    HirOrFallback::Default(_) => false,
                }
            }
            HirExprKind::Switch(sw) => sw
                .cases
                .iter()
                .any(|c| self.block_may_stop_on_oom(&c.body, ghosts, stopping)),
            _ => false,
        }
    }

    fn expr_directly_stops_on_oom(&self, expr: &HirExpr, stopping: &HashSet<FnId>) -> bool {
        let direct = match &expr.kind {
            HirExprKind::ListLit { .. } | HirExprKind::Ref(_) | HirExprKind::StringInterp(_) => {
                true
            }
            HirExprKind::Print { parts, .. } => parts_stop_on_oom(parts, stopping),
            HirExprKind::Closure(c) => c.is_own && !c.captures.is_empty(),
            HirExprKind::Call { callee, .. } => stopping.contains(callee),
            // Operation 4 of `__rt_alloc_through` is `mem.oom()`, which stops the program.
            HirExprKind::StdIntrinsic {
                kind: StdIntrinsic::AllocThrough,
                args,
            } => matches!(
                args.get(1).map(|a| &a.value.kind),
                Some(HirExprKind::IntLit(lit)) if lit.as_val() == Some(4)
            ),
            HirExprKind::MethodCall {
                receiver, method, ..
            } => {
                if let Some((fid, parts)) = self.streaming_writer_interp(expr) {
                    return stopping.contains(&fid) || parts_stop_on_oom(parts, stopping);
                }
                match method {
                    HirMethod::ListPush
                    | HirMethod::ListInsert
                    | HirMethod::ListAppend
                    | HirMethod::ListReserve
                    | HirMethod::ListClone
                    | HirMethod::RefMakeMut => true,
                    HirMethod::ValueClone | HirMethod::CloneIn => self.clone_type_may_alloc(
                        &receiver.ty,
                        false,
                        matches!(method, HirMethod::ValueClone),
                        true,
                        &|fid| stopping.contains(&fid),
                    ),
                    HirMethod::ValueTryClone
                    | HirMethod::TryCloneIn
                    | HirMethod::ListTryClone
                    | HirMethod::RefTryMakeMut
                    | HirMethod::ListTryAppend => {
                        let mut fids = Vec::new();
                        self.collect_method_clone_fns(receiver, method, &mut fids);
                        fids.iter().any(|fid| stopping.contains(fid))
                    }
                    HirMethod::User(callee) | HirMethod::ConceptDispatched(callee) => {
                        stopping.contains(callee)
                    }
                    HirMethod::KeyHash => {
                        let mut fids = Vec::new();
                        self.collect_hash_fns_in_type(&receiver.ty, &mut fids);
                        fids.iter().any(|fid| stopping.contains(fid))
                    }
                    _ => false,
                }
            }
            HirExprKind::Binary {
                op: denim_syntax::ast::BinaryOp::Eq | denim_syntax::ast::BinaryOp::NotEq,
                lhs,
                rhs,
            } => {
                let mut fids = Vec::new();
                self.collect_eq_fns_in_type(&lhs.ty, &mut fids);
                self.collect_eq_fns_in_type(&rhs.ty, &mut fids);
                fids.iter().any(|fid| stopping.contains(fid))
            }
            _ => false,
        };
        if direct {
            return true;
        }
        let mut drop_fns = Vec::new();
        self.collect_expr_drop_fns(expr, &mut drop_fns);
        drop_fns.iter().any(|fid| stopping.contains(fid))
    }

    #[allow(clippy::too_many_arguments)]
    fn check_block_oom(
        &mut self,
        block: &HirBlock,
        root_pkg: &Option<String>,
        ghosts: &HashSet<LocalId>,
        stopping: &HashSet<FnId>,
        instantiated: &HashSet<FnId>,
        pkg_display: &HashMap<String, String>,
    ) {
        for stmt in &block.stmts {
            self.check_stmt_oom(stmt, root_pkg, ghosts, stopping, instantiated, pkg_display);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_for_oom(
        &mut self,
        kind: &HirForKind,
        body: &HirBlock,
        root_pkg: &Option<String>,
        ghosts: &HashSet<LocalId>,
        stopping: &HashSet<FnId>,
        instantiated: &HashSet<FnId>,
        pkg_display: &HashMap<String, String>,
    ) {
        match kind {
            HirForKind::Infinite => {}
            HirForKind::While(c)
            | HirForKind::ForEach { iter: c, .. }
            | HirForKind::ForOpt { expr: c, .. } => {
                self.check_expr_oom(c, root_pkg, ghosts, stopping, instantiated, pkg_display);
            }
            HirForKind::ForCursor {
                iter,
                start_fn,
                next_fn,
                ..
            } => {
                self.check_expr_oom(iter, root_pkg, ghosts, stopping, instantiated, pkg_display);
                for &fid in &[start_fn, next_fn] {
                    if stopping.contains(fid) {
                        let fn_name = &self.fn_sigs[fid.0].name;
                        self.errors.push(
                            SemaError::new(
                                format!(
                                    "calling `{fn_name}` can stop on out-of-memory, which is disallowed under `oom = \"error\"`"
                                ),
                                iter.span,
                            )
                            .with_fix("avoid allocating in `start`/`next` or handle allocation failure"),
                        );
                    }
                }
            }
            HirForKind::ForRange { start, end, .. } => {
                self.check_expr_oom(start, root_pkg, ghosts, stopping, instantiated, pkg_display);
                self.check_expr_oom(end, root_pkg, ghosts, stopping, instantiated, pkg_display);
            }
        }
        self.check_block_oom(body, root_pkg, ghosts, stopping, instantiated, pkg_display);
    }

    #[allow(clippy::too_many_arguments)]
    fn check_switch_oom(
        &mut self,
        sw: &crate::hir::HirSwitch,
        root_pkg: &Option<String>,
        ghosts: &HashSet<LocalId>,
        stopping: &HashSet<FnId>,
        instantiated: &HashSet<FnId>,
        pkg_display: &HashMap<String, String>,
    ) {
        self.check_expr_oom(
            &sw.scrutinee,
            root_pkg,
            ghosts,
            stopping,
            instantiated,
            pkg_display,
        );
        for c in &sw.cases {
            self.check_block_oom(
                &c.body,
                root_pkg,
                ghosts,
                stopping,
                instantiated,
                pkg_display,
            );
            if let Some(v) = &c.value {
                self.check_expr_oom(v, root_pkg, ghosts, stopping, instantiated, pkg_display);
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_stmt_oom(
        &mut self,
        stmt: &HirStmt,
        root_pkg: &Option<String>,
        ghosts: &HashSet<LocalId>,
        stopping: &HashSet<FnId>,
        instantiated: &HashSet<FnId>,
        pkg_display: &HashMap<String, String>,
    ) {
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                if !ghosts.contains(local) {
                    self.check_expr_oom(
                        value,
                        root_pkg,
                        ghosts,
                        stopping,
                        instantiated,
                        pkg_display,
                    );
                    self.check_type_drop_oom(
                        &value.ty,
                        stmt.span,
                        root_pkg,
                        stopping,
                        instantiated,
                        pkg_display,
                    );
                }
            }
            HirStmtKind::Assign { target, value, .. } => {
                self.check_expr_oom(
                    target,
                    root_pkg,
                    ghosts,
                    stopping,
                    instantiated,
                    pkg_display,
                );
                self.check_expr_oom(value, root_pkg, ghosts, stopping, instantiated, pkg_display);
                self.check_type_drop_oom(
                    &target.ty,
                    stmt.span,
                    root_pkg,
                    stopping,
                    instantiated,
                    pkg_display,
                );
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                for b in branches {
                    self.check_expr_oom(
                        &b.cond,
                        root_pkg,
                        ghosts,
                        stopping,
                        instantiated,
                        pkg_display,
                    );
                    self.check_block_oom(
                        &b.body,
                        root_pkg,
                        ghosts,
                        stopping,
                        instantiated,
                        pkg_display,
                    );
                }
                if let Some(eb) = else_block {
                    self.check_block_oom(eb, root_pkg, ghosts, stopping, instantiated, pkg_display);
                }
            }
            HirStmtKind::For { kind, body } => {
                self.check_for_oom(
                    kind,
                    body,
                    root_pkg,
                    ghosts,
                    stopping,
                    instantiated,
                    pkg_display,
                );
            }
            HirStmtKind::Switch(sw) => {
                self.check_switch_oom(sw, root_pkg, ghosts, stopping, instantiated, pkg_display);
            }
            HirStmtKind::Defer(b) => {
                self.check_block_oom(b, root_pkg, ghosts, stopping, instantiated, pkg_display);
            }
            HirStmtKind::With { value, body, .. }
            | HirStmtKind::WithContext { value, body, .. } => {
                self.check_expr_oom(value, root_pkg, ghosts, stopping, instantiated, pkg_display);
                self.check_block_oom(body, root_pkg, ghosts, stopping, instantiated, pkg_display);
            }
            HirStmtKind::Assert { .. }
            | HirStmtKind::DeclareLater { .. }
            | HirStmtKind::Break
            | HirStmtKind::Continue => {}
            HirStmtKind::Return(Some(e)) => {
                self.check_expr_oom(e, root_pkg, ghosts, stopping, instantiated, pkg_display);
            }
            HirStmtKind::Expr(e) => {
                self.check_expr_oom(e, root_pkg, ghosts, stopping, instantiated, pkg_display);
                self.check_type_drop_oom(
                    &e.ty,
                    stmt.span,
                    root_pkg,
                    stopping,
                    instantiated,
                    pkg_display,
                );
            }
            HirStmtKind::Return(None) => {}
        }
    }

    fn check_type_drop_oom(
        &mut self,
        ty: &Type,
        span: Span,
        root_pkg: &Option<String>,
        stopping: &HashSet<FnId>,
        instantiated: &HashSet<FnId>,
        pkg_display: &HashMap<String, String>,
    ) {
        let mut fids = Vec::new();
        self.collect_drop_fns_in_type(ty, &mut fids);
        for fid in fids {
            if stopping.contains(&fid)
                && let Some(err) = self.oom_error_for_callee(
                    fid,
                    span,
                    root_pkg,
                    stopping,
                    instantiated,
                    pkg_display,
                )
            {
                self.errors.push(err);
                break;
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_expr_oom(
        &mut self,
        expr: &HirExpr,
        root_pkg: &Option<String>,
        ghosts: &HashSet<LocalId>,
        stopping: &HashSet<FnId>,
        instantiated: &HashSet<FnId>,
        pkg_display: &HashMap<String, String>,
    ) {
        if let Some(err) =
            self.oom_error_for_expr(expr, root_pkg, stopping, instantiated, pkg_display)
        {
            self.errors.push(err);
        }
        if let Some((_, parts)) = self.streaming_writer_interp(expr) {
            if let HirExprKind::MethodCall { receiver, .. } = &expr.kind {
                self.check_expr_oom(
                    receiver,
                    root_pkg,
                    ghosts,
                    stopping,
                    instantiated,
                    pkg_display,
                );
            }
            for p in parts {
                if let crate::hir::HirStringPart::Expr { expr: e, .. }
                | crate::hir::HirStringPart::DebugExpr { expr: e, .. } = p
                {
                    self.check_expr_oom(e, root_pkg, ghosts, stopping, instantiated, pkg_display);
                }
            }
            return;
        }
        let mut children = Vec::new();
        for_each_child_expr(expr, &mut |c| children.push(c));
        for child in children {
            self.check_expr_oom(child, root_pkg, ghosts, stopping, instantiated, pkg_display);
        }
        match &expr.kind {
            HirExprKind::Closure(c) => {
                self.check_block_oom(
                    &c.body,
                    root_pkg,
                    ghosts,
                    stopping,
                    instantiated,
                    pkg_display,
                );
            }
            HirExprKind::Unsafe { body, .. } => {
                self.check_block_oom(body, root_pkg, ghosts, stopping, instantiated, pkg_display);
            }
            HirExprKind::Or { fallback, .. } | HirExprKind::BindElse { fallback, .. } => {
                if let HirOrFallback::Block { body, .. } = fallback.as_ref() {
                    self.check_block_oom(
                        body,
                        root_pkg,
                        ghosts,
                        stopping,
                        instantiated,
                        pkg_display,
                    );
                }
            }
            HirExprKind::Switch(sw) => {
                for c in &sw.cases {
                    self.check_block_oom(
                        &c.body,
                        root_pkg,
                        ghosts,
                        stopping,
                        instantiated,
                        pkg_display,
                    );
                }
            }
            _ => {}
        }
    }

    fn oom_builtin_method_msg(
        &self,
        receiver: &HirExpr,
        method: &HirMethod,
        stopping: &HashSet<FnId>,
    ) -> Option<(&'static str, &'static str)> {
        match method {
            HirMethod::ListPush => Some((
                "`.push(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use `.try_push(...)?` instead",
            )),
            HirMethod::ListInsert => Some((
                "`.insert(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use `.try_insert(...)?` instead",
            )),
            HirMethod::ListAppend => Some((
                "`.append(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use `.try_append(...)?` instead",
            )),
            HirMethod::ListReserve => Some((
                "`.reserve(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use `.try_reserve(...)?` instead",
            )),
            HirMethod::ListClone => Some((
                "`.clone()` stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use `.try_clone()?` instead",
            )),
            HirMethod::ValueClone
                if self.clone_type_may_alloc(&receiver.ty, false, true, true, &|fid| {
                    stopping.contains(&fid)
                }) =>
            {
                Some((
                    "`.clone()` stops on out-of-memory (`[checks] oom = \"error\"`)",
                    "use `.try_clone()?` instead",
                ))
            }
            HirMethod::CloneIn
                if self.clone_type_may_alloc(&receiver.ty, false, false, true, &|fid| {
                    stopping.contains(&fid)
                }) =>
            {
                Some((
                    "`.clone_in(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                    "use `.try_clone_in(...)?` instead",
                ))
            }
            HirMethod::RefMakeMut => Some((
                "`.make_mut()` stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use `.try_make_mut()?` instead",
            )),
            _ => None,
        }
    }

    fn oom_error_for_expr(
        &self,
        expr: &HirExpr,
        root_pkg: &Option<String>,
        stopping: &HashSet<FnId>,
        instantiated: &HashSet<FnId>,
        pkg_display: &HashMap<String, String>,
    ) -> Option<SemaError> {
        let mk = |msg: &str, fix: &str| SemaError::new(msg, expr.span).with_fix(fix);
        match &expr.kind {
            HirExprKind::MethodCall {
                receiver, method, ..
            } => {
                if let Some((fid, parts)) = self.streaming_writer_interp(expr) {
                    if stopping.contains(&fid) {
                        return self.oom_error_for_callee(
                            fid,
                            expr.span,
                            root_pkg,
                            stopping,
                            instantiated,
                            pkg_display,
                        );
                    }
                    return parts_oom_error(parts, stopping);
                }
                if let Some((op, fix)) = self.oom_builtin_method_msg(receiver, method, stopping) {
                    return Some(mk(op, fix));
                }
                match method {
                    HirMethod::User(callee) | HirMethod::ConceptDispatched(callee)
                        if stopping.contains(callee) =>
                    {
                        self.oom_error_for_callee(
                            *callee,
                            expr.span,
                            root_pkg,
                            stopping,
                            instantiated,
                            pkg_display,
                        )
                    }
                    HirMethod::ValueTryClone
                    | HirMethod::TryCloneIn
                    | HirMethod::ListTryClone
                    | HirMethod::RefTryMakeMut
                    | HirMethod::ListTryAppend => {
                        let mut fids = Vec::new();
                        self.collect_method_clone_fns(receiver, method, &mut fids);
                        for fid in fids {
                            if stopping.contains(&fid)
                                && let Some(err) = self.oom_error_for_callee(
                                    fid,
                                    expr.span,
                                    root_pkg,
                                    stopping,
                                    instantiated,
                                    pkg_display,
                                )
                            {
                                return Some(err);
                            }
                        }
                        None
                    }
                    HirMethod::KeyHash => {
                        let mut fids = Vec::new();
                        self.collect_hash_fns_in_type(&receiver.ty, &mut fids);
                        for fid in fids {
                            if stopping.contains(&fid)
                                && let Some(err) = self.oom_error_for_callee(
                                    fid,
                                    expr.span,
                                    root_pkg,
                                    stopping,
                                    instantiated,
                                    pkg_display,
                                )
                            {
                                return Some(err);
                            }
                        }
                        None
                    }
                    _ => None,
                }
            }
            HirExprKind::Call { callee, .. } if stopping.contains(callee) => self
                .oom_error_for_callee(
                    *callee,
                    expr.span,
                    root_pkg,
                    stopping,
                    instantiated,
                    pkg_display,
                ),
            HirExprKind::ListLit { .. } => Some(mk(
                "`[..]T{...}` stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use `[...][..].try_clone()?` or `try_reserve` and `push` instead",
            )),
            HirExprKind::Ref(_) => Some(mk(
                "`ref` allocation stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use `ref.try_new(...)?` instead",
            )),
            HirExprKind::Print { parts, .. } => parts_oom_error(parts, stopping),
            HirExprKind::StringInterp(_) => Some(mk(
                "string interpolation allocates and stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use `strings.Builder` with `b.try_write(\"...\")?`, or format directly with `print(\"...\")` / `stream.write(\"...\")?`",
            )),
            HirExprKind::Closure(c) if c.is_own && !c.captures.is_empty() => Some(mk(
                "`own` closure with captures allocates and stops on out-of-memory (`[checks] oom = \"error\"`)",
                "use a borrowing closure or pass captured values explicitly",
            )),
            HirExprKind::Binary {
                op: denim_syntax::ast::BinaryOp::Eq | denim_syntax::ast::BinaryOp::NotEq,
                lhs,
                rhs,
            } => {
                let mut fids = Vec::new();
                self.collect_eq_fns_in_type(&lhs.ty, &mut fids);
                self.collect_eq_fns_in_type(&rhs.ty, &mut fids);
                for fid in fids {
                    if stopping.contains(&fid)
                        && let Some(err) = self.oom_error_for_callee(
                            fid,
                            expr.span,
                            root_pkg,
                            stopping,
                            instantiated,
                            pkg_display,
                        )
                    {
                        return Some(err);
                    }
                }
                None
            }
            _ => None,
        }
        .or_else(|| {
            let mut drop_fns = Vec::new();
            self.collect_expr_drop_fns(expr, &mut drop_fns);
            for fid in drop_fns {
                if stopping.contains(&fid)
                    && let Some(err) = self.oom_error_for_callee(
                        fid,
                        expr.span,
                        root_pkg,
                        stopping,
                        instantiated,
                        pkg_display,
                    )
                {
                    return Some(err);
                }
            }
            None
        })
    }

    fn oom_error_for_callee(
        &self,
        callee: FnId,
        span: Span,
        root_pkg: &Option<String>,
        stopping: &HashSet<FnId>,
        instantiated: &HashSet<FnId>,
        pkg_display: &HashMap<String, String>,
    ) -> Option<SemaError> {
        let sig = &self.fn_sigs[callee.0];
        if &sig.pkg == root_pkg && !instantiated.contains(&callee) {
            return None;
        }
        if let Some(try_name) = self.find_try_twin(callee, stopping) {
            return Some(self.format_try_twin_error(callee, &try_name, span, pkg_display));
        }
        let qual = self.format_callee_name(callee, pkg_display);
        let msg = format!("`{qual}` may stop on out-of-memory (`[checks] oom = \"error\"`)");
        let is_strings_builder_helper = sig.pkg.as_deref() == Some("std_strings")
            && sig.owner.is_none()
            && matches!(sig.name.as_str(), "join" | "replace" | "repeat");
        if is_strings_builder_helper {
            Some(
                SemaError::new(msg, span)
                    .with_fix("use `strings.Builder` with `b.try_write(...)?` instead"),
            )
        } else {
            Some(SemaError::new(msg, span))
        }
    }

    fn find_try_twin(&self, callee: FnId, stopping: &HashSet<FnId>) -> Option<String> {
        let sig = &self.fn_sigs[callee.0];
        let try_name = format!("try_{}", sig.name);
        let twin_id = if let Some(owner) = sig.owner {
            self.method_map.get(&(owner, try_name.clone())).copied()
        } else {
            self.fn_sigs.iter().enumerate().find_map(|(i, s)| {
                (s.owner.is_none() && s.pkg == sig.pkg && s.name == try_name).then_some(FnId(i))
            })
        }?;
        let twin_sig = &self.fn_sigs[twin_id.0];
        if twin_sig.vis == Visibility::Pub && !stopping.contains(&twin_id) {
            Some(try_name)
        } else {
            None
        }
    }

    fn format_try_twin_error(
        &self,
        callee: FnId,
        try_name: &str,
        span: Span,
        pkg_display: &HashMap<String, String>,
    ) -> SemaError {
        let sig = &self.fn_sigs[callee.0];
        if sig.receiver.is_some() {
            SemaError::new(
                format!(
                    "`.{}(...)` stops on out-of-memory (`[checks] oom = \"error\"`)",
                    sig.name
                ),
                span,
            )
            .with_fix(format!("use `.{try_name}(...)?` instead"))
        } else {
            let qual = self.format_callee_name(callee, pkg_display);
            let try_qual = match qual.rsplit_once('.') {
                Some((prefix, _)) => format!("{prefix}.{try_name}"),
                None => try_name.to_string(),
            };
            SemaError::new(
                format!("`{qual}(...)` stops on out-of-memory (`[checks] oom = \"error\"`)"),
                span,
            )
            .with_fix(format!("use `{try_qual}(...)?` instead"))
        }
    }

    fn format_callee_name(&self, callee: FnId, pkg_display: &HashMap<String, String>) -> String {
        let sig = &self.fn_sigs[callee.0];
        let pkg_name = sig.pkg.as_deref().and_then(|p| {
            if let Some(rest) = p.strip_prefix("std_") {
                (rest != "core").then_some(rest)
            } else {
                Some(pkg_display.get(p).map_or(p, String::as_str))
            }
        });
        let owner_name = sig.owner.map(|o| match o {
            TypeOwner::Struct(sid) => self.struct_names[sid.0].as_str(),
            TypeOwner::Enum(eid) => self.enum_names[eid.0].as_str(),
            TypeOwner::Distinct(did) => self.distinct_names[did.0].as_str(),
            TypeOwner::BuiltinString => "string",
            TypeOwner::BuiltinAlloc => "Alloc",
            TypeOwner::BuiltinBytes => "[]u8",
            TypeOwner::BuiltinInt(k) => k.name(),
        });
        match (pkg_name, owner_name) {
            (Some(p), Some(o)) => format!("{p}.{o}.{}", sig.name),
            (Some(p), None) => format!("{p}.{}", sig.name),
            (None, Some(o)) => format!("{o}.{}", sig.name),
            (None, None) => sig.name.clone(),
        }
    }
}

fn parts_stop_on_oom(parts: &[crate::hir::HirStringPart], stopping: &HashSet<FnId>) -> bool {
    parts.iter().any(|p| {
        matches!(
            p,
            crate::hir::HirStringPart::Expr {
                format_fn: Some(fid),
                ..
            } if stopping.contains(fid)
        )
    })
}

fn parts_oom_error(
    parts: &[crate::hir::HirStringPart],
    stopping: &HashSet<FnId>,
) -> Option<SemaError> {
    for p in parts {
        if let crate::hir::HirStringPart::Expr {
            expr: pe,
            format_fn: Some(fid),
            ..
        } = p
            && stopping.contains(fid)
        {
            return Some(SemaError::new(
                "formatting with `format` may stop on out-of-memory (`[checks] oom = \"error\"`)",
                pe.span,
            ));
        }
    }
    None
}

fn is_system_result(f: &HirFn) -> bool {
    let os = f.pkg.as_deref() == Some(StdPkg::Os.c_prefix());
    let fs = f.pkg.as_deref() == Some(StdPkg::Fs.c_prefix());
    (os && matches!(f.name.as_str(), "cwd" | "vars")) || (fs && f.name == "temp_dir")
}
