//! Per-package capability inference and manifest `allow` enforcement (`CAP-03`, outside trusted core).

use std::collections::{BTreeMap, HashMap, HashSet};

use proto_syntax::Span;
use proto_syntax::ast::Visibility;

use crate::diagnostic::SemaError;
use crate::hir::{
    HirBlock, HirExpr, HirExprKind, HirFn, HirForKind, HirMethod, HirOrFallback, HirStmt,
    HirStmtKind, HirStringPart,
};
use crate::types::{FnId, StdIntrinsic, TypeOwner};

use super::Checker;
use super::packages::PackageInput;

/// Fine-grained gated capability usage inferred per package (`CAP-03`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct InferredCaps {
    pub fs_read: bool,
    pub fs_write: bool,
    pub net: bool,
    pub proc: bool,
    pub vars: bool,
}

impl InferredCaps {
    /// Merges `other` into `self`, returning `true` if any bit changed.
    pub fn merge(&mut self, other: Self) -> bool {
        let before = *self;
        self.fs_read |= other.fs_read;
        self.fs_write |= other.fs_write;
        self.net |= other.net;
        self.proc |= other.proc;
        self.vars |= other.vars;
        *self != before
    }

    /// Returns `true` if either file reads or writes are used.
    #[must_use]
    pub const fn uses_fs(self) -> bool {
        self.fs_read || self.fs_write
    }

    /// Returns lockfile-format capability tokens in deterministic order.
    #[must_use]
    pub fn to_lockfile_list(self) -> Vec<&'static str> {
        let mut out = Vec::new();
        if self.fs_read {
            out.push("fs:read");
        }
        if self.fs_write {
            out.push("fs:write");
        }
        if self.net {
            out.push("net");
        }
        if self.proc {
            out.push("proc");
        }
        if self.vars {
            out.push("vars");
        }
        out
    }
}

/// Capabilities granted to a package by its parent manifest (`[deps]` `allow = [...]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct AllowedCaps {
    pub fs: bool,
    pub net: bool,
    pub proc: bool,
    pub vars: bool,
}

impl AllowedCaps {
    /// All gated capabilities (held by the root package, `CAP-02`).
    #[must_use]
    pub const fn all() -> Self {
        Self {
            fs: true,
            net: true,
            proc: true,
            vars: true,
        }
    }

    /// Intersects two grants (used when a diamond dependency is imported by multiple parents).
    #[must_use]
    pub const fn intersect(self, other: Self) -> Self {
        Self {
            fs: self.fs && other.fs,
            net: self.net && other.net,
            proc: self.proc && other.proc,
            vars: self.vars && other.vars,
        }
    }

    /// Formats the `allow = [...]` array with `extra` included in canonical order.
    fn format_allow_with(self, extra: &str) -> String {
        let mut items = Vec::new();
        if self.fs || extra == "fs" {
            items.push("\"fs\"");
        }
        if self.net || extra == "net" {
            items.push("\"net\"");
        }
        if self.proc || extra == "proc" {
            items.push("\"proc\"");
        }
        if self.vars || extra == "vars" {
            items.push("\"vars\"");
        }
        items.join(", ")
    }
}

/// Per-package inferred metadata exported for `package.lock` (`CAP-03`, `CAP-05`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PackageReport {
    pub caps: InferredCaps,
    pub pub_fn_allocs: BTreeMap<String, bool>,
}

impl<'a> Checker<'a> {
    /// Infers gated capabilities for every function and package, enforces manifest `allow`
    /// on dependencies, and builds per-package lockfile reports.
    pub(super) fn check_authority_and_build_reports(
        &mut self,
        packages: &[PackageInput],
        hir_fns: &[HirFn],
        allocating_fns: &HashSet<FnId>,
    ) -> HashMap<String, PackageReport> {
        let fn_caps = infer_fn_caps(hir_fns);
        let mut reports: HashMap<String, PackageReport> = HashMap::new();

        // Map sanitized C prefix -> package metadata so we can match each `HirFn.pkg`.
        let mut pkg_by_prefix: HashMap<String, &PackageInput> = HashMap::new();
        for pkg in packages {
            if let Some(ref name) = pkg.name {
                let prefix = super::sanitize_pkg_c_prefix(name);
                pkg_by_prefix.insert(prefix, pkg);
                reports.entry(name.clone()).or_default();
            }
        }

        // Accumulate inferred caps and `pub fn` allocation status per package.
        for f in hir_fns {
            let Some(ref pfx) = f.pkg else {
                continue;
            };
            let Some(pkg_input) = pkg_by_prefix.get(pfx) else {
                continue;
            };
            let Some(ref pkg_name) = pkg_input.name else {
                continue;
            };
            let rep = reports.entry(pkg_name.clone()).or_default();
            if let Some(&caps) = fn_caps.get(&f.id) {
                rep.caps.merge(caps);
            }
            if f.vis == Visibility::Pub {
                let display = self.format_pub_fn_name(f);
                rep.pub_fn_allocs.insert(display, allocating_fns.contains(&f.id));
            }
        }

        // Enforce `allow` on every non-root dependency package.
        let mut reported_missing: HashSet<(String, &'static str)> = HashSet::new();
        for f in hir_fns {
            let Some(ref pfx) = f.pkg else {
                continue;
            };
            let Some(&pkg_input) = pkg_by_prefix.get(pfx) else {
                continue;
            };
            if pkg_input.is_root {
                continue;
            }
            self.check_fn_authority(f, pkg_input, &fn_caps, &mut reported_missing);
        }

        reports
    }

    fn format_pub_fn_name(&self, f: &HirFn) -> String {
        match f.owner {
            Some(TypeOwner::Struct(sid)) => format!("{}.{}", self.struct_defs[sid.0].name, f.name),
            Some(TypeOwner::Enum(eid)) => format!("{}.{}", self.enum_defs[eid.0].name, f.name),
            None => f.name.clone(),
        }
    }

    fn check_fn_authority(
        &mut self,
        f: &HirFn,
        pkg: &PackageInput,
        fn_caps: &HashMap<FnId, InferredCaps>,
        reported: &mut HashSet<(String, &'static str)>,
    ) {
        let mut call_sites: Vec<(Span, InferredCaps)> = Vec::new();
        walk_block_exprs(&f.body, &mut |expr| {
            let callee_id = match &expr.kind {
                HirExprKind::Call { callee, .. } | HirExprKind::FnRef(callee) => Some(*callee),
                HirExprKind::MethodCall {
                    method: HirMethod::User(fid),
                    ..
                } => Some(*fid),
                _ => None,
            };
            if let Some(fid) = callee_id
                && let Some(&caps) = fn_caps.get(&fid)
            {
                call_sites.push((expr.span, caps));
            }
        });
        let pkg_name = pkg.name.as_deref().unwrap_or("dep");
        let manifest_alias = pkg.dep_alias.as_deref().unwrap_or(pkg_name);
        let manifest_path = pkg
            .dep_path
            .as_deref()
            .map_or_else(|| format!("../{manifest_alias}"), ToString::to_string);

        for (span, caps) in call_sites {
            let checks: [(&'static str, bool, &str); 4] = [
                (
                    "fs",
                    caps.uses_fs() && !pkg.allowed.fs,
                    if caps.fs_write {
                        "writes files"
                    } else {
                        "reads files"
                    },
                ),
                ("net", caps.net && !pkg.allowed.net, "uses the network"),
                ("proc", caps.proc && !pkg.allowed.proc, "starts processes"),
                (
                    "vars",
                    caps.vars && !pkg.allowed.vars,
                    "reads environment variables",
                ),
            ];
            for (kind, denied, detail) in checks {
                if !denied || !reported.insert((pkg_name.to_string(), kind)) {
                    continue;
                }
                let allow_str = pkg.allowed.format_allow_with(kind);
                let fix_line = format!(
                    "{manifest_alias} = {{ path = \"{manifest_path}\", allow = [{allow_str}] }}"
                );
                let manifest_display = pkg.manifest_path.as_deref().unwrap_or("package.toml");
                let mut err = SemaError::new(
                    format!(
                        "package `{pkg_name}` uses `{kind}` ({detail}), which is not allowed by `{manifest_display}`"
                    ),
                    span,
                );
                if let (Some(m_path), Some(line)) = (&pkg.manifest_path, pkg.dep_line) {
                    err = err
                        .with_external_fix(m_path.clone(), line, fix_line)
                        .with_hint(format!(
                            "dependencies must list `{kind}` in `allow` to use it"
                        ));
                } else {
                    err = err.with_fix(fix_line);
                }
                self.errors.push(err);
            }
        }
    }
}

fn infer_fn_caps(hir_fns: &[HirFn]) -> HashMap<FnId, InferredCaps> {
    let mut fn_caps: HashMap<FnId, InferredCaps> = HashMap::new();
    let mut call_edges: HashMap<FnId, Vec<FnId>> = HashMap::new();

    for f in hir_fns {
        let mut direct = InferredCaps::default();
        let mut callees = Vec::new();
        walk_block_exprs(&f.body, &mut |expr| match &expr.kind {
            HirExprKind::StdIntrinsic { kind, .. } => {
                direct.merge(intrinsic_caps(*kind));
            }
            HirExprKind::Call { callee, .. } | HirExprKind::FnRef(callee) => callees.push(*callee),
            HirExprKind::MethodCall {
                method: HirMethod::User(fid),
                ..
            } => callees.push(*fid),
            _ => {}
        });
        fn_caps.insert(f.id, direct);
        call_edges.insert(f.id, callees);
    }

    loop {
        let mut changed = false;
        for (&fid, callees) in &call_edges {
            let mut merged = fn_caps[&fid];
            for &callee in callees {
                if let Some(&c) = fn_caps.get(&callee)
                    && merged.merge(c)
                {
                    changed = true;
                }
            }
            fn_caps.insert(fid, merged);
        }
        if !changed {
            break;
        }
    }
    fn_caps
}

fn intrinsic_caps(kind: StdIntrinsic) -> InferredCaps {
    let mut c = InferredCaps::default();
    match kind {
        StdIntrinsic::FsRead => c.fs_read = true,
        StdIntrinsic::FsWrite => c.fs_write = true,
        StdIntrinsic::OsVar => c.vars = true,
        StdIntrinsic::IoStdout
        | StdIntrinsic::IoStderr
        | StdIntrinsic::IoStdin
        | StdIntrinsic::StreamWrite
        | StdIntrinsic::StreamRead
        | StdIntrinsic::StreamClose
        | StdIntrinsic::OsArgs
        | StdIntrinsic::FakeDiskAdd
        | StdIntrinsic::FakeDiskFs
        | StdIntrinsic::MemHeap
        | StdIntrinsic::AllocNone
        | StdIntrinsic::MemArenaNew
        | StdIntrinsic::MemArenaAlloc
        | StdIntrinsic::MemArenaReset
        | StdIntrinsic::MemFixedNew
        | StdIntrinsic::MemFixedAlloc
        | StdIntrinsic::MemFixedReset
        | StdIntrinsic::MemLimitNew
        | StdIntrinsic::MemLimitAlloc
        | StdIntrinsic::MemLimitUsed => {}
    }
    c
}

/// Visits every `HirExpr` nested inside `block` in pre-order (used by authority & `oom = "error"` passes).
pub(super) fn walk_block_exprs(block: &HirBlock, visit: &mut impl FnMut(&HirExpr)) {
    for stmt in &block.stmts {
        walk_stmt_exprs(stmt, visit);
    }
}

fn walk_stmt_exprs(stmt: &HirStmt, visit: &mut impl FnMut(&HirExpr)) {
    match &stmt.kind {
        HirStmtKind::LocalDecl { value, .. } | HirStmtKind::Expr(value) => {
            walk_expr(value, visit);
        }
        HirStmtKind::Assign { target, value, .. } => {
            walk_expr(target, visit);
            walk_expr(value, visit);
        }
        HirStmtKind::If {
            branches,
            else_block,
        } => {
            for b in branches {
                walk_expr(&b.cond, visit);
                walk_block_exprs(&b.body, visit);
            }
            if let Some(eb) = else_block {
                walk_block_exprs(eb, visit);
            }
        }
        HirStmtKind::For { kind, body } => {
            match kind {
                HirForKind::Infinite => {}
                HirForKind::While(c) => walk_expr(c, visit),
                HirForKind::ForRange { start, end, .. } => {
                    walk_expr(start, visit);
                    walk_expr(end, visit);
                }
                HirForKind::ForEach { iter, .. } => walk_expr(iter, visit),
            }
            walk_block_exprs(body, visit);
        }
        HirStmtKind::Switch(sw) => walk_switch_exprs(sw, visit),
        HirStmtKind::Defer(b) => walk_block_exprs(b, visit),
        HirStmtKind::With { value, body, .. } | HirStmtKind::WithContext { value, body, .. } => {
            walk_expr(value, visit);
            walk_block_exprs(body, visit);
        }
        HirStmtKind::Assert { cond, .. } => walk_expr(cond, visit),
        HirStmtKind::Return(opt) => {
            if let Some(e) = opt {
                walk_expr(e, visit);
            }
        }
        HirStmtKind::Break | HirStmtKind::Continue => {}
    }
}

fn walk_switch_exprs(sw: &crate::hir::HirSwitch, visit: &mut impl FnMut(&HirExpr)) {
    walk_expr(&sw.scrutinee, visit);
    for c in &sw.cases {
        walk_block_exprs(&c.body, visit);
        if let Some(v) = &c.value {
            walk_expr(v, visit);
        }
    }
}

fn walk_parts_exprs(parts: &[HirStringPart], visit: &mut impl FnMut(&HirExpr)) {
    for p in parts {
        if let HirStringPart::Expr(e) | HirStringPart::DebugExpr { expr: e, .. } = p {
            walk_expr(e, visit);
        }
    }
}

fn walk_call_args(args: &[crate::hir::HirCallArg], visit: &mut impl FnMut(&HirExpr)) {
    for a in args {
        walk_expr(&a.value, visit);
    }
}

fn walk_expr(expr: &HirExpr, visit: &mut impl FnMut(&HirExpr)) {
    visit(expr);
    match &expr.kind {
        HirExprKind::StdIntrinsic { args, .. } | HirExprKind::Call { args, .. } => {
            walk_call_args(args, visit);
        }
        HirExprKind::MethodCall { receiver, args, .. } => {
            walk_expr(receiver, visit);
            walk_call_args(args, visit);
        }
        HirExprKind::CallIndirect { callee, args } => {
            walk_expr(callee, visit);
            walk_call_args(args, visit);
        }
        HirExprKind::Closure(c) => walk_block_exprs(&c.body, visit),
        HirExprKind::Unary { expr: e, .. }
        | HirExprKind::Widen { expr: e, .. }
        | HirExprKind::Convert { expr: e, .. }
        | HirExprKind::ArrayToView(e)
        | HirExprKind::ListToView(e)
        | HirExprKind::Ref(e)
        | HirExprKind::RefTryNew(e)
        | HirExprKind::Weak(e)
        | HirExprKind::RefDeref(e)
        | HirExprKind::AtomicNew(e)
        | HirExprKind::LockNew(e)
        | HirExprKind::Field { object: e, .. }
        | HirExprKind::OptionSome(e)
        | HirExprKind::ResultErr(e)
        | HirExprKind::Try { expr: e, .. } => walk_expr(e, visit),
        HirExprKind::ResultOk(Some(e)) => walk_expr(e, visit),
        HirExprKind::Binary { lhs, rhs, .. }
        | HirExprKind::RefSame { lhs, rhs }
        | HirExprKind::Index {
            object: lhs,
            index: rhs,
        } => {
            walk_expr(lhs, visit);
            walk_expr(rhs, visit);
        }
        HirExprKind::Slice {
            object, start, end, ..
        } => {
            walk_expr(object, visit);
            if let Some(s) = start {
                walk_expr(s, visit);
            }
            if let Some(e) = end {
                walk_expr(e, visit);
            }
        }
        HirExprKind::ArrayLit(es) | HirExprKind::EnumVariant { args: es, .. } => {
            for e in es {
                walk_expr(e, visit);
            }
        }
        HirExprKind::StructLit { fields, .. } => {
            for (_, e) in fields {
                walk_expr(e, visit);
            }
        }
        HirExprKind::StringInterp(parts)
        | HirExprKind::Print { parts }
        | HirExprKind::Panic { parts } => walk_parts_exprs(parts, visit),
        HirExprKind::StreamWriteFmt { receiver, parts } => {
            walk_expr(receiver, visit);
            walk_parts_exprs(parts, visit);
        }
        HirExprKind::If(ife) => {
            for b in &ife.branches {
                walk_expr(&b.cond, visit);
                walk_expr(&b.value, visit);
            }
            walk_expr(&ife.else_expr, visit);
        }
        HirExprKind::Switch(sw) => walk_switch_exprs(sw, visit),
        HirExprKind::Or { expr: e, fallback } => {
            walk_expr(e, visit);
            match fallback.as_ref() {
                HirOrFallback::Default(d) => walk_expr(d, visit),
                HirOrFallback::Block { body, .. } => walk_block_exprs(body, visit),
            }
        }
        HirExprKind::IntLit(_)
        | HirExprKind::BoolLit(_)
        | HirExprKind::StringLit(_)
        | HirExprKind::Local(_)
        | HirExprKind::Const(_)
        | HirExprKind::Global(_)
        | HirExprKind::SelfRef
        | HirExprKind::FnRef(_)
        | HirExprKind::ListZero { .. }
        | HirExprKind::ArrayZero { .. }
        | HirExprKind::OptionNone
        | HirExprKind::ResultOk(None)
        | HirExprKind::Error => {}
    }
}
