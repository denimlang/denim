//! Static `with Alloc.none` allocation checker (outside the trusted core).

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::ParamMode;

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirFn, HirForKind, HirMethod, HirOrFallback, HirStmt,
    HirStmtKind, HirStringPart,
};
use crate::hir_walk::{HirNode, walk_block_nodes};
use crate::std_lib::StdPkg;
use crate::types::{FnId, LocalId, StdIntrinsic, Type};

use super::std_fs::std_fs_fn;

use super::Checker;

impl<'a> Checker<'a> {
    /// Checks every `with Alloc.none { ... }` block across user functions so allocating
    /// operations or calls to allocating functions fail at compile time.
    /// Returns the functions inferred to allocate (also recorded in `package.lock`), each with
    /// the place in it that does and what that is.
    pub(super) fn check_alloc_none_blocks(
        &mut self,
        hir_fns: &[HirFn],
    ) -> HashMap<FnId, (Span, String)> {
        let mut ghosts_by_fn: HashMap<FnId, HashSet<LocalId>> = HashMap::new();
        for f in hir_fns {
            ghosts_by_fn.insert(f.id, collect_hir_ghost_locals(f));
        }

        let fn_allocs = self.infer_allocating_fns(hir_fns, &ghosts_by_fn);

        for f in hir_fns {
            if f.is_generic_template || f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
                continue;
            }
            let errs_before = self.errors.len();
            let ghosts = &ghosts_by_fn[&f.id];
            self.check_block_alloc_none(&f.body, false, ghosts, &fn_allocs);
            if let Some(inst) = &f.instantiated_from {
                for err in &mut self.errors[errs_before..] {
                    err.span = inst.call_span;
                }
            }
        }
        fn_allocs
    }

    /// `==`, hashing and dropping run with nothing written where they do, so a user's `eq`,
    /// `hash` or `drop` may not allocate, itself or through what it calls.
    pub(super) fn check_methods_that_may_not_allocate(
        &mut self,
        hir_fns: &[HirFn],
        allocating_fns: &HashMap<FnId, (Span, String)>,
    ) {
        let mut reported = HashSet::new();
        for f in hir_fns {
            if f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")) {
                continue;
            }
            let Some((site, what)) = allocating_fns.get(&f.id) else {
                continue;
            };
            let sig = &self.fn_sigs[f.id.0];
            let error = if self.is_hash_fn_sig(sig) {
                SemaError::new("`hash` must be pure and cannot allocate", f.span)
                    .with_fix("remove heap allocations and allocating calls from `hash`")
            } else if self.is_eq_fn_sig(sig) {
                SemaError::new(format!("`eq` may not allocate: {what}"), *site)
                    .with_fix("compare the values as they are, without building new ones")
            } else if self.is_drop_fn_sig(sig) {
                SemaError::new(format!("`drop` may not allocate: {what}"), *site).with_fix(
                    "make what `drop` needs when the value is built, and keep it in a field",
                )
            } else {
                continue;
            };
            // A generic method and its instances are one method written once.
            if reported.insert((f.span.start, f.span.end)) {
                self.errors.push(error);
            }
        }
    }

    fn drop_alloc_desc(
        &self,
        ty: &Type,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) -> Option<(FnId, String)> {
        let mut fids = Vec::new();
        self.collect_drop_fns_in_type(ty, &mut fids);
        for fid in fids {
            if fn_allocs.contains_key(&fid) {
                return Some((
                    fid,
                    format!("dropping `{}` (allocating `drop`)", self.type_name(ty)),
                ));
            }
        }
        None
    }

    fn infer_allocating_fns(
        &self,
        hir_fns: &[HirFn],
        ghosts_by_fn: &HashMap<FnId, HashSet<LocalId>>,
    ) -> HashMap<FnId, (Span, String)> {
        let mut allocs: HashMap<FnId, (Span, String)> = HashMap::new();
        for _ in 0..=hir_fns.len() {
            let mut changed = false;
            for f in hir_fns {
                if allocs.contains_key(&f.id) {
                    continue;
                }
                if let Some(owner) = f.owner
                    && f.receiver.is_some_and(|r| r.mode == ParamMode::Own)
                    && let Some((_, desc)) = self.drop_alloc_desc(&Self::owner_type(owner), &allocs)
                {
                    allocs.insert(f.id, (f.span, desc));
                    changed = true;
                    continue;
                }
                if let Some(site) = f.params.iter().find_map(|p| {
                    (p.mode == ParamMode::Own)
                        .then(|| {
                            self.drop_alloc_desc(&p.ty, &allocs)
                                .map(|(_, d)| (p.span, d))
                        })
                        .flatten()
                }) {
                    allocs.insert(f.id, site);
                    changed = true;
                    continue;
                }
                let (pkg, is_method) = (f.pkg.as_deref(), f.owner.is_some());
                if let Some(label) = std_by_name_allocation(pkg, is_method, &f.name) {
                    allocs.insert(f.id, (f.span, label.to_string()));
                    changed = true;
                    continue;
                }
                let ghosts = &ghosts_by_fn[&f.id];
                if let Some(site) = self.find_alloc_in_block(&f.body, ghosts, &allocs) {
                    allocs.insert(f.id, site);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        allocs
    }

    fn find_alloc_in_block(
        &self,
        block: &HirBlock,
        ghosts: &HashSet<LocalId>,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) -> Option<(Span, String)> {
        for stmt in &block.stmts {
            if let Some(site) = self.find_alloc_in_stmt(stmt, ghosts, fn_allocs) {
                return Some(site);
            }
        }
        None
    }

    fn find_alloc_in_stmt(
        &self,
        stmt: &HirStmt,
        ghosts: &HashSet<LocalId>,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) -> Option<(Span, String)> {
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                if ghosts.contains(local) {
                    return None;
                }
                self.find_alloc_in_expr(value, ghosts, fn_allocs)
                    .or_else(|| {
                        self.drop_alloc_desc(&value.ty, fn_allocs)
                            .map(|(_, d)| (stmt.span, d))
                    })
            }
            HirStmtKind::Assign { target, value, .. } => self
                .find_alloc_in_expr(target, ghosts, fn_allocs)
                .or_else(|| self.find_alloc_in_expr(value, ghosts, fn_allocs))
                .or_else(|| {
                    self.drop_alloc_desc(&target.ty, fn_allocs)
                        .map(|(_, d)| (stmt.span, d))
                }),
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                for b in branches {
                    if let Some(s) = self
                        .find_alloc_in_expr(&b.cond, ghosts, fn_allocs)
                        .or_else(|| self.find_alloc_in_block(&b.body, ghosts, fn_allocs))
                    {
                        return Some(s);
                    }
                }
                else_block
                    .as_ref()
                    .and_then(|eb| self.find_alloc_in_block(eb, ghosts, fn_allocs))
            }
            HirStmtKind::For { kind, body } => {
                let head = match kind {
                    HirForKind::Infinite => None,
                    HirForKind::While(c) => self.find_alloc_in_expr(c, ghosts, fn_allocs),
                    HirForKind::ForRange { start, end, .. } => self
                        .find_alloc_in_expr(start, ghosts, fn_allocs)
                        .or_else(|| self.find_alloc_in_expr(end, ghosts, fn_allocs)),
                    HirForKind::ForEach { iter, .. } => {
                        self.find_alloc_in_expr(iter, ghosts, fn_allocs)
                    }
                    HirForKind::ForCursor {
                        iter,
                        start_fn,
                        next_fn,
                        ..
                    } => self
                        .find_alloc_in_expr(iter, ghosts, fn_allocs)
                        .or_else(|| fn_allocs.get(start_fn).map(|(_, d)| (iter.span, d.clone())))
                        .or_else(|| fn_allocs.get(next_fn).map(|(_, d)| (iter.span, d.clone()))),
                    HirForKind::ForOpt { expr, .. } => {
                        self.find_alloc_in_expr(expr, ghosts, fn_allocs)
                    }
                };
                head.or_else(|| self.find_alloc_in_block(body, ghosts, fn_allocs))
            }
            HirStmtKind::Switch(sw) => self
                .find_alloc_in_expr(&sw.scrutinee, ghosts, fn_allocs)
                .or_else(|| {
                    sw.cases.iter().find_map(|c| {
                        self.find_alloc_in_block(&c.body, ghosts, fn_allocs)
                            .or_else(|| {
                                c.value
                                    .as_ref()
                                    .and_then(|v| self.find_alloc_in_expr(v, ghosts, fn_allocs))
                            })
                    })
                }),
            HirStmtKind::Defer(b) => self.find_alloc_in_block(b, ghosts, fn_allocs),
            HirStmtKind::With { value, body, .. }
            | HirStmtKind::WithContext { value, body, .. } => self
                .find_alloc_in_expr(value, ghosts, fn_allocs)
                .or_else(|| self.find_alloc_in_block(body, ghosts, fn_allocs)),
            HirStmtKind::Assert { .. }
            | HirStmtKind::DeclareLater { .. }
            | HirStmtKind::Break
            | HirStmtKind::Continue => None,
            HirStmtKind::Return(opt) => opt
                .as_ref()
                .and_then(|e| self.find_alloc_in_expr(e, ghosts, fn_allocs)),
            HirStmtKind::Expr(e) => self.find_alloc_in_expr(e, ghosts, fn_allocs).or_else(|| {
                self.drop_alloc_desc(&e.ty, fn_allocs)
                    .map(|(_, d)| (stmt.span, d))
            }),
        }
    }

    fn find_alloc_in_expr(
        &self,
        expr: &HirExpr,
        ghosts: &HashSet<LocalId>,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) -> Option<(Span, String)> {
        if let Some(desc) = self.direct_alloc_desc(expr, fn_allocs) {
            return Some((expr.span, desc));
        }
        let mut found = None;
        if let Some((_, parts)) = self.streaming_writer_interp(expr) {
            if let HirExprKind::MethodCall { receiver, .. } = &expr.kind {
                found = self.find_alloc_in_expr(receiver, ghosts, fn_allocs);
            }
            visit_string_parts(parts, &mut |child| {
                if found.is_none() {
                    found = self.find_alloc_in_expr(child, ghosts, fn_allocs);
                }
            });
            return found;
        }
        for_each_child_expr(expr, &mut |child| {
            if found.is_none() {
                found = self.find_alloc_in_expr(child, ghosts, fn_allocs);
            }
        });
        found.or_else(|| {
            blocks_in_expr(expr)
                .into_iter()
                .find_map(|body| self.find_alloc_in_block(body, ghosts, fn_allocs))
        })
    }

    fn direct_alloc_desc(
        &self,
        expr: &HirExpr,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) -> Option<String> {
        match &expr.kind {
            HirExprKind::ListLit { .. } => Some("`[..]T{...}` allocation".to_string()),
            HirExprKind::Ref(_) => Some("`ref` allocation".to_string()),
            HirExprKind::RefTryNew(_) => Some("`ref.try_new` allocation".to_string()),
            HirExprKind::Print { parts, .. } => self.parts_alloc_desc(parts, fn_allocs),
            HirExprKind::StringInterp(_) => Some("string interpolation".to_string()),
            HirExprKind::Closure(c) if c.is_own && !c.captures.is_empty() => {
                Some("`own` closure allocation".to_string())
            }
            HirExprKind::StdIntrinsic { kind, args } => {
                if *kind == StdIntrinsic::AllocThrough {
                    let is_non_alloc = matches!(
                        args.get(1).map(|a| &a.value.kind),
                        Some(HirExprKind::IntLit(lit)) if matches!(lit.as_val(), Some(2 | 3))
                    );
                    if is_non_alloc {
                        None
                    } else {
                        Some("`__rt_alloc_through` allocation".to_string())
                    }
                } else {
                    None
                }
            }
            HirExprKind::Call { callee, .. } => {
                if fn_allocs.contains_key(callee) {
                    Some(format!(
                        "call to allocating function `{}`",
                        self.fn_sigs[callee.0].name
                    ))
                } else {
                    None
                }
            }
            HirExprKind::MethodCall {
                receiver, method, ..
            } => {
                if let Some((fid, parts)) = self.streaming_writer_interp(expr) {
                    if fn_allocs.contains_key(&fid) {
                        return Some(format!(
                            "call to allocating method `{}`",
                            self.fn_sigs[fid.0].name
                        ));
                    }
                    return self.parts_alloc_desc(parts, fn_allocs);
                }
                if let Some(label) = builtin_method_alloc_label(method) {
                    return Some(label.to_string());
                }
                match method {
                    HirMethod::ValueClone
                    | HirMethod::ValueTryClone
                    | HirMethod::CloneIn
                    | HirMethod::TryCloneIn => {
                        let fallible =
                            matches!(method, HirMethod::ValueTryClone | HirMethod::TryCloneIn);
                        let allow_ref_shallow =
                            matches!(method, HirMethod::ValueClone | HirMethod::ValueTryClone);
                        if self.clone_type_may_alloc(
                            &receiver.ty,
                            fallible,
                            allow_ref_shallow,
                            false,
                            &|fid| fn_allocs.contains_key(&fid),
                        ) {
                            Some("`.clone()` allocation".to_string())
                        } else {
                            None
                        }
                    }
                    HirMethod::User(callee) | HirMethod::ConceptDispatched(callee)
                        if fn_allocs.contains_key(callee) =>
                    {
                        Some(format!(
                            "call to allocating method `{}`",
                            self.fn_sigs[callee.0].name
                        ))
                    }
                    HirMethod::KeyHash => {
                        let mut fids = Vec::new();
                        self.collect_hash_fns_in_type(&receiver.ty, &mut fids);
                        for fid in fids {
                            if fn_allocs.contains_key(&fid) {
                                return Some(format!(
                                    "call to allocating `hash` method `{}`",
                                    self.fn_sigs[fid.0].name
                                ));
                            }
                        }
                        None
                    }
                    _ => None,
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
                for fid in fids {
                    if fn_allocs.contains_key(&fid) {
                        return Some(format!(
                            "call to allocating `eq` method `{}`",
                            self.fn_sigs[fid.0].name
                        ));
                    }
                }
                None
            }
            _ => None,
        }
        .or_else(|| {
            let mut drop_fns = Vec::new();
            self.collect_expr_drop_fns(expr, &mut drop_fns);
            drop_fns.into_iter().find_map(|fid| {
                fn_allocs.contains_key(&fid).then(|| {
                    format!(
                        "dropping `{}` (allocating `drop`)",
                        self.type_name(&expr.ty)
                    )
                })
            })
        })
    }

    fn parts_alloc_desc(
        &self,
        parts: &[HirStringPart],
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) -> Option<String> {
        for p in parts {
            if let HirStringPart::Expr {
                format_fn: Some(fid),
                ..
            } = p
                && fn_allocs.contains_key(fid)
            {
                return Some(format!(
                    "call to allocating `format` method `{}`",
                    self.fn_sigs[fid.0].name
                ));
            }
        }
        None
    }

    fn check_block_alloc_none(
        &mut self,
        block: &HirBlock,
        in_alloc_none: bool,
        ghosts: &HashSet<LocalId>,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) {
        for stmt in &block.stmts {
            self.check_stmt_alloc_none(stmt, in_alloc_none, ghosts, fn_allocs);
        }
    }

    fn check_stmt_alloc_none(
        &mut self,
        stmt: &HirStmt,
        in_alloc_none: bool,
        ghosts: &HashSet<LocalId>,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) {
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                if in_alloc_none && !ghosts.contains(local) {
                    self.check_expr_alloc_none(value, ghosts, fn_allocs);
                    if self.direct_alloc_desc(value, fn_allocs).is_none()
                        && let Some((fid, desc)) = self.drop_alloc_desc(&value.ty, fn_allocs)
                    {
                        self.push_drop_alloc_none_error(fid, desc, stmt.span, fn_allocs);
                    }
                } else if !in_alloc_none {
                    self.scan_expr_for_nested_alloc_none(value, ghosts, fn_allocs);
                }
            }
            HirStmtKind::Assign { target, value, .. } => {
                if in_alloc_none {
                    self.check_expr_alloc_none(target, ghosts, fn_allocs);
                    self.check_expr_alloc_none(value, ghosts, fn_allocs);
                    if let Some((fid, desc)) = self.drop_alloc_desc(&target.ty, fn_allocs) {
                        self.push_drop_alloc_none_error(fid, desc, stmt.span, fn_allocs);
                    }
                } else {
                    self.scan_expr_for_nested_alloc_none(target, ghosts, fn_allocs);
                    self.scan_expr_for_nested_alloc_none(value, ghosts, fn_allocs);
                }
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                for b in branches {
                    if in_alloc_none {
                        self.check_expr_alloc_none(&b.cond, ghosts, fn_allocs);
                    } else {
                        self.scan_expr_for_nested_alloc_none(&b.cond, ghosts, fn_allocs);
                    }
                    self.check_block_alloc_none(&b.body, in_alloc_none, ghosts, fn_allocs);
                }
                if let Some(eb) = else_block {
                    self.check_block_alloc_none(eb, in_alloc_none, ghosts, fn_allocs);
                }
            }
            HirStmtKind::For { kind, body } => {
                self.check_for_head_alloc_none(kind, in_alloc_none, ghosts, fn_allocs);
                self.check_block_alloc_none(body, in_alloc_none, ghosts, fn_allocs);
            }
            HirStmtKind::Switch(sw) => {
                if in_alloc_none {
                    self.check_expr_alloc_none(&sw.scrutinee, ghosts, fn_allocs);
                } else {
                    self.scan_expr_for_nested_alloc_none(&sw.scrutinee, ghosts, fn_allocs);
                }
                for c in &sw.cases {
                    self.check_block_alloc_none(&c.body, in_alloc_none, ghosts, fn_allocs);
                    if let Some(v) = &c.value {
                        if in_alloc_none {
                            self.check_expr_alloc_none(v, ghosts, fn_allocs);
                        } else {
                            self.scan_expr_for_nested_alloc_none(v, ghosts, fn_allocs);
                        }
                    }
                }
            }
            HirStmtKind::Defer(b) => {
                self.check_block_alloc_none(b, in_alloc_none, ghosts, fn_allocs);
            }
            HirStmtKind::With { value, body, .. } => {
                if in_alloc_none {
                    self.check_expr_alloc_none(value, ghosts, fn_allocs);
                } else {
                    self.scan_expr_for_nested_alloc_none(value, ghosts, fn_allocs);
                }
                self.check_block_alloc_none(body, in_alloc_none, ghosts, fn_allocs);
            }
            HirStmtKind::WithContext { value, body, .. } => {
                let is_none = matches!(
                    value.kind,
                    HirExprKind::StdIntrinsic {
                        kind: StdIntrinsic::AllocNone,
                        ..
                    }
                );
                if in_alloc_none && !is_none {
                    self.check_expr_alloc_none(value, ghosts, fn_allocs);
                }
                self.check_block_alloc_none(body, in_alloc_none || is_none, ghosts, fn_allocs);
            }
            HirStmtKind::Assert { .. }
            | HirStmtKind::DeclareLater { .. }
            | HirStmtKind::Break
            | HirStmtKind::Continue => {}
            HirStmtKind::Return(Some(e)) => {
                if in_alloc_none {
                    self.check_expr_alloc_none(e, ghosts, fn_allocs);
                } else {
                    self.scan_expr_for_nested_alloc_none(e, ghosts, fn_allocs);
                }
            }
            HirStmtKind::Expr(e) => {
                if in_alloc_none {
                    self.check_expr_alloc_none(e, ghosts, fn_allocs);
                    if self.direct_alloc_desc(e, fn_allocs).is_none()
                        && let Some((fid, desc)) = self.drop_alloc_desc(&e.ty, fn_allocs)
                    {
                        self.push_drop_alloc_none_error(fid, desc, stmt.span, fn_allocs);
                    }
                } else {
                    self.scan_expr_for_nested_alloc_none(e, ghosts, fn_allocs);
                }
            }
            HirStmtKind::Return(None) => {}
        }
    }

    fn push_drop_alloc_none_error(
        &mut self,
        fid: FnId,
        desc: String,
        span: Span,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) {
        let mut err = SemaError::new(
            format!("{desc} is not allowed inside `with Alloc = mem.none`"),
            span,
        )
        .with_fix("remove the allocation in `drop` or avoid dropping this value inside `with Alloc = mem.none`");
        if let Some((site_span, _)) = fn_allocs.get(&fid)
            && self.fn_sigs[fid.0].pkg.is_none()
        {
            err = err.with_secondary(*site_span, "allocates here");
        }
        self.errors.push(err);
    }

    fn check_for_head_alloc_none(
        &mut self,
        kind: &HirForKind,
        in_alloc_none: bool,
        ghosts: &HashSet<LocalId>,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) {
        let mut check_e = |e: &HirExpr| {
            if in_alloc_none {
                self.check_expr_alloc_none(e, ghosts, fn_allocs);
            } else {
                self.scan_expr_for_nested_alloc_none(e, ghosts, fn_allocs);
            }
        };
        match kind {
            HirForKind::Infinite => {}
            HirForKind::While(c) => check_e(c),
            HirForKind::ForRange { start, end, .. } => {
                check_e(start);
                check_e(end);
            }
            HirForKind::ForEach { iter, .. } => check_e(iter),
            HirForKind::ForCursor {
                iter,
                start_fn,
                next_fn,
                ..
            } => {
                check_e(iter);
                if in_alloc_none {
                    for &fid in &[start_fn, next_fn] {
                        if let Some((alloc_span, desc)) = fn_allocs.get(fid) {
                            let fn_name = &self.fn_sigs[fid.0].name;
                            self.errors.push(
                                SemaError::new(
                                    format!(
                                        "calling `{fn_name}` (which allocates) is not allowed inside `with Alloc = mem.none`"
                                    ),
                                    iter.span,
                                )
                                .with_secondary(*alloc_span, format!("{desc} allocates here"))
                                .with_fix("remove the allocation or move the loop outside `with Alloc = mem.none`"),
                            );
                        }
                    }
                }
            }
            HirForKind::ForOpt { expr, .. } => check_e(expr),
        }
    }

    fn check_expr_alloc_none(
        &mut self,
        expr: &HirExpr,
        ghosts: &HashSet<LocalId>,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) {
        if let Some(desc) = self.direct_alloc_desc(expr, fn_allocs) {
            let mut err = SemaError::new(
                format!("{desc} is not allowed inside `with Alloc = mem.none`"),
                expr.span,
            )
            .with_fix("remove the allocation or move it outside `with Alloc = mem.none`");
            let callee_id = match &expr.kind {
                HirExprKind::Call { callee, .. }
                | HirExprKind::MethodCall {
                    method: HirMethod::User(callee) | HirMethod::ConceptDispatched(callee),
                    ..
                } => Some(*callee),
                _ => None,
            };
            if let Some(cid) = callee_id
                && let Some((site_span, _)) = fn_allocs.get(&cid)
                && self.fn_sigs[cid.0].pkg.is_none()
            {
                err = err.with_secondary(*site_span, "allocates here");
            }
            self.errors.push(err);
        }
        if let Some((_, parts)) = self.streaming_writer_interp(expr) {
            if let HirExprKind::MethodCall { receiver, .. } = &expr.kind {
                self.check_expr_alloc_none(receiver, ghosts, fn_allocs);
            }
            let mut children = Vec::new();
            visit_string_parts(parts, &mut |c| children.push(c));
            for child in children {
                self.check_expr_alloc_none(child, ghosts, fn_allocs);
            }
            return;
        }
        let mut children = Vec::new();
        for_each_child_expr(expr, &mut |c| children.push(c));
        for child in children {
            self.check_expr_alloc_none(child, ghosts, fn_allocs);
        }
        for body in blocks_in_expr(expr) {
            self.check_block_alloc_none(body, true, ghosts, fn_allocs);
        }
    }

    fn scan_expr_for_nested_alloc_none(
        &mut self,
        expr: &HirExpr,
        ghosts: &HashSet<LocalId>,
        fn_allocs: &HashMap<FnId, (Span, String)>,
    ) {
        for body in blocks_in_expr(expr) {
            self.check_block_alloc_none(body, false, ghosts, fn_allocs);
        }
        let mut children = Vec::new();
        for_each_child_expr(expr, &mut |c| children.push(c));
        for child in children {
            self.scan_expr_for_nested_alloc_none(child, ghosts, fn_allocs);
        }
    }
}

pub(super) fn collect_hir_ghost_locals(f: &HirFn) -> HashSet<LocalId> {
    let mut assert_reads = HashSet::new();
    let mut real_reads = HashSet::new();
    let mut decl_inits: HashMap<LocalId, &HirExpr> = HashMap::new();
    collect_block_reads(
        &f.body,
        false,
        &mut assert_reads,
        &mut real_reads,
        &mut decl_inits,
    );
    // Transitively mark any local read by a real local's initializer as real.
    let mut changed = true;
    while changed {
        changed = false;
        let snapshot: Vec<LocalId> = real_reads.iter().copied().collect();
        for lid in snapshot {
            if let Some(init) = decl_inits.get(&lid) {
                let mut inner = HashSet::new();
                collect_expr_local_reads(init, &mut inner);
                for r in inner {
                    if real_reads.insert(r) {
                        changed = true;
                    }
                }
            }
        }
    }
    assert_reads
        .into_iter()
        .filter(|id| !real_reads.contains(id))
        .collect()
}

fn pick_set<'b>(
    in_a: bool,
    a: &'b mut HashSet<LocalId>,
    r: &'b mut HashSet<LocalId>,
) -> &'b mut HashSet<LocalId> {
    if in_a { a } else { r }
}

fn collect_block_reads<'a>(
    block: &'a HirBlock,
    in_assert: bool,
    assert_reads: &mut HashSet<LocalId>,
    real_reads: &mut HashSet<LocalId>,
    decl_inits: &mut HashMap<LocalId, &'a HirExpr>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            HirStmtKind::LocalDecl { local, value, .. } => {
                decl_inits.insert(*local, value);
                if in_assert {
                    collect_expr_local_reads(value, assert_reads);
                }
            }
            HirStmtKind::Assert { cond, .. } => {
                collect_expr_local_reads(cond, assert_reads);
            }
            HirStmtKind::Assign { target, value, .. } => {
                let s = pick_set(in_assert, assert_reads, real_reads);
                collect_expr_local_reads(target, s);
                collect_expr_local_reads(value, s);
            }
            HirStmtKind::If {
                branches,
                else_block,
            } => {
                for b in branches {
                    collect_expr_local_reads(
                        &b.cond,
                        pick_set(in_assert, assert_reads, real_reads),
                    );
                    collect_block_reads(&b.body, in_assert, assert_reads, real_reads, decl_inits);
                }
                if let Some(eb) = else_block {
                    collect_block_reads(eb, in_assert, assert_reads, real_reads, decl_inits);
                }
            }
            HirStmtKind::For { kind, body } => {
                let s = pick_set(in_assert, assert_reads, real_reads);
                match kind {
                    HirForKind::Infinite => {}
                    HirForKind::While(c) => collect_expr_local_reads(c, s),
                    HirForKind::ForRange { start, end, .. } => {
                        collect_expr_local_reads(start, s);
                        collect_expr_local_reads(end, s);
                    }
                    HirForKind::ForEach { iter, .. } | HirForKind::ForCursor { iter, .. } => {
                        collect_expr_local_reads(iter, s);
                    }
                    HirForKind::ForOpt { expr, .. } => {
                        collect_expr_local_reads(expr, s);
                    }
                }
                collect_block_reads(body, in_assert, assert_reads, real_reads, decl_inits);
            }
            HirStmtKind::Switch(sw) => {
                collect_expr_local_reads(
                    &sw.scrutinee,
                    pick_set(in_assert, assert_reads, real_reads),
                );
                for c in &sw.cases {
                    collect_block_reads(&c.body, in_assert, assert_reads, real_reads, decl_inits);
                    if let Some(v) = &c.value {
                        collect_expr_local_reads(v, pick_set(in_assert, assert_reads, real_reads));
                    }
                }
            }
            HirStmtKind::Defer(b) => {
                collect_block_reads(b, in_assert, assert_reads, real_reads, decl_inits);
            }
            HirStmtKind::With { value, body, .. }
            | HirStmtKind::WithContext { value, body, .. } => {
                collect_expr_local_reads(value, pick_set(in_assert, assert_reads, real_reads));
                collect_block_reads(body, in_assert, assert_reads, real_reads, decl_inits);
            }
            HirStmtKind::Return(Some(e)) | HirStmtKind::Expr(e) => {
                collect_expr_local_reads(e, pick_set(in_assert, assert_reads, real_reads));
            }
            HirStmtKind::Return(None)
            | HirStmtKind::DeclareLater { .. }
            | HirStmtKind::Break
            | HirStmtKind::Continue => {}
        }
    }
}

fn collect_expr_local_reads(expr: &HirExpr, out: &mut HashSet<LocalId>) {
    if let HirExprKind::Local(id) = expr.kind {
        out.insert(id);
    }
    if let HirExprKind::Closure(c) = &expr.kind {
        for cap in &c.captures {
            out.insert(cap.outer_local);
        }
    }
    for body in blocks_in_expr(expr) {
        walk_block_nodes(body, &mut |node| {
            if let HirNode::Expr(e) = node
                && let HirExprKind::Local(id) = e.kind
            {
                out.insert(id);
            }
        });
    }
    for_each_child_expr(expr, &mut |child| collect_expr_local_reads(child, out));
}

pub(super) fn for_each_child_expr<'a>(expr: &'a HirExpr, f: &mut dyn FnMut(&'a HirExpr)) {
    match &expr.kind {
        HirExprKind::Unary { expr: operand, .. }
        | HirExprKind::Widen { expr: operand, .. }
        | HirExprKind::Convert { expr: operand, .. }
        | HirExprKind::FloatConv { expr: operand, .. }
        | HirExprKind::DistinctCast(operand)
        | HirExprKind::ArrayToView(operand)
        | HirExprKind::ListToView(operand)
        | HirExprKind::Ref(operand)
        | HirExprKind::RefTryNew(operand)
        | HirExprKind::Weak(operand)
        | HirExprKind::Own(operand)
        | HirExprKind::RefDeref(operand)
        | HirExprKind::AddrOf { place: operand, .. }
        | HirExprKind::Deref(operand)
        | HirExprKind::AtomicNew(operand)
        | HirExprKind::LockNew(operand)
        | HirExprKind::Field {
            object: operand, ..
        }
        | HirExprKind::OptionSome(operand)
        | HirExprKind::ResultOk(Some(operand))
        | HirExprKind::ResultErr(operand)
        | HirExprKind::Try { expr: operand, .. }
        | HirExprKind::RawRead(operand)
        | HirExprKind::PtrCast { expr: operand, .. }
        | HirExprKind::Unsafe {
            value: Some(operand),
            ..
        } => f(operand),
        HirExprKind::RawWrite {
            ptr: lhs,
            value: rhs,
        }
        | HirExprKind::RawSlice {
            ptr: lhs, len: rhs, ..
        }
        | HirExprKind::Binary { lhs, rhs, .. }
        | HirExprKind::RefSame { lhs, rhs }
        | HirExprKind::PtrSame { lhs, rhs }
        | HirExprKind::Index {
            object: lhs,
            index: rhs,
        } => {
            f(lhs);
            f(rhs);
        }
        HirExprKind::Slice {
            object, start, end, ..
        } => {
            f(object);
            if let Some(s) = start {
                f(s);
            }
            if let Some(e) = end {
                f(e);
            }
        }
        HirExprKind::Call { args, .. } | HirExprKind::StdIntrinsic { args, .. } => {
            args.iter().for_each(|a| f(&a.value));
        }
        HirExprKind::CallIndirect { callee, args } => {
            f(callee);
            args.iter().for_each(|a| f(&a.value));
        }
        HirExprKind::MethodCall { receiver, args, .. } => {
            f(receiver);
            args.iter().for_each(|a| f(&a.value));
        }
        HirExprKind::ArrayLit(elems)
        | HirExprKind::ListLit { elems, .. }
        | HirExprKind::EnumVariant { args: elems, .. } => elems.iter().for_each(f),
        HirExprKind::StructLit { fields, .. } => fields.iter().for_each(|(_, v)| f(v)),
        HirExprKind::If(ie) => {
            for b in &ie.branches {
                f(&b.cond);
                f(&b.value);
            }
            f(&ie.else_expr);
        }
        HirExprKind::Switch(sw) => {
            f(&sw.scrutinee);
            for c in &sw.cases {
                if let Some(v) = &c.value {
                    f(v);
                }
            }
        }
        HirExprKind::Or { expr: e, fallback } | HirExprKind::BindElse { expr: e, fallback } => {
            f(e);
            if let HirOrFallback::Default(d) = fallback.as_ref() {
                f(d);
            }
        }
        HirExprKind::StringInterp(parts)
        | HirExprKind::Print { parts, .. }
        | HirExprKind::Panic { parts } => visit_string_parts(parts, f),
        _ => {}
    }
}

/// The statement blocks written inside `expr` itself. `for_each_child_expr` gives only the
/// expressions, so anything that looks for what a body does needs these too.
fn blocks_in_expr(expr: &HirExpr) -> Vec<&HirBlock> {
    match &expr.kind {
        HirExprKind::Closure(c) => vec![&c.body],
        HirExprKind::Unsafe { body, .. } => vec![body],
        HirExprKind::Or { fallback, .. } | HirExprKind::BindElse { fallback, .. } => {
            match fallback.as_ref() {
                HirOrFallback::Block { body, .. } => vec![body],
                HirOrFallback::Default(_) => Vec::new(),
            }
        }
        HirExprKind::Switch(sw) => sw.cases.iter().map(|c| &c.body).collect(),
        _ => Vec::new(),
    }
}

/// Functions of std that allocate in a way their bodies do not show: through memory from C
/// or on one system only. Named so that the message says which.
pub fn std_by_name_allocation(
    pkg: Option<&str>,
    is_method: bool,
    name: &str,
) -> Option<&'static str> {
    if let Some(label) = std_fs_fn(pkg, is_method, name).and_then(|fs| fs.allocation) {
        return Some(label);
    }
    let pkg = pkg?;
    let is = |p: StdPkg| pkg == p.c_prefix() && !is_method;
    match name {
        "run" if is(StdPkg::Proc) => Some("`proc.run` allocation"),
        "status" if is(StdPkg::Proc) => Some("`proc.status` allocation"),
        "vars" if is(StdPkg::Os) => Some("`os.vars` allocation"),
        _ => None,
    }
}

fn builtin_method_alloc_label(method: &HirMethod) -> Option<&'static str> {
    match method {
        HirMethod::ListPush => Some("`.push()` allocation"),
        HirMethod::ListTryPush => Some("`.try_push()` allocation"),
        HirMethod::ListInsert => Some("`.insert()` allocation"),
        HirMethod::ListTryInsert => Some("`.try_insert()` allocation"),
        HirMethod::ListAppend => Some("`.append()` allocation"),
        HirMethod::ListTryAppend => Some("`.try_append()` allocation"),
        HirMethod::ListReserve => Some("`.reserve()` allocation"),
        HirMethod::ListTryReserve => Some("`.try_reserve()` allocation"),
        HirMethod::ListClone => Some("`.clone()` allocation"),
        HirMethod::ListTryClone => Some("`.try_clone()` allocation"),
        HirMethod::RefMakeMut => Some("`.clone_mut()` allocation"),
        HirMethod::RefTryMakeMut => Some("`.try_clone_mut()` allocation"),
        _ => None,
    }
}

fn visit_string_parts<'a>(parts: &'a [HirStringPart], f: &mut dyn FnMut(&'a HirExpr)) {
    for p in parts {
        if let HirStringPart::Expr { expr: e, .. } | HirStringPart::DebugExpr { expr: e, .. } = p {
            f(e);
        }
    }
}
