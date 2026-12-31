//! Per-package capability inference and manifest `allow` enforcement (outside trusted core).

use std::collections::{BTreeMap, HashMap};

use denim_syntax::Span;
use denim_syntax::ast::Visibility;

use crate::diagnostic::SemaError;
use crate::hir::{HirExprKind, HirExtern, HirFn, HirMethod};
use crate::hir_walk::{HirNode, walk_block_nodes};
use crate::types::{FnId, StdIntrinsic, TypeOwner};

use super::Checker;
use super::packages::PackageInput;
use super::std_fs::{std_fs_fn, std_fs_of};

/// Fine-grained gated capability usage inferred per package.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct InferredCaps {
    pub fs_read: bool,
    pub fs_write: bool,
    pub net: bool,
    pub proc: bool,
    pub vars: bool,
    pub random: bool,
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
        self.random |= other.random;
        *self != before
    }

    /// Returns `true` if any gated capability bit is set.
    #[must_use]
    pub const fn any(self) -> bool {
        self.fs_read || self.fs_write || self.net || self.proc || self.vars || self.random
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
        if self.random {
            out.push("random");
        }
        out
    }
}

/// What a C function may touch: its `caps [..]` line, or everything when it has none,
/// because the compiler cannot see what C does.
pub fn c_function_caps(declared: Option<&[String]>) -> InferredCaps {
    let has = |cap: &str| declared.is_none_or(|list| list.iter().any(|c| c == cap));
    InferredCaps {
        fs_read: has("fs"),
        fs_write: has("fs"),
        net: has("net"),
        proc: has("proc"),
        vars: has("vars"),
        random: has("random"),
    }
}

/// Capabilities granted to a package by its parent manifest (`[deps]` `allow = [...]`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct AllowedCaps {
    pub fs: bool,
    pub net: bool,
    pub proc: bool,
    pub vars: bool,
    pub random: bool,
}

impl AllowedCaps {
    /// All gated capabilities (held by the root package).
    #[must_use]
    pub const fn all() -> Self {
        Self {
            fs: true,
            net: true,
            proc: true,
            vars: true,
            random: true,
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
            random: self.random && other.random,
        }
    }

    /// Formats the `allow = [...]` array with all `extras` included in canonical order.
    fn format_allow_with_all(self, extras: &[&str]) -> String {
        let mut items = Vec::new();
        if self.fs || extras.contains(&"fs") {
            items.push("\"fs\"");
        }
        if self.net || extras.contains(&"net") {
            items.push("\"net\"");
        }
        if self.proc || extras.contains(&"proc") {
            items.push("\"proc\"");
        }
        if self.vars || extras.contains(&"vars") {
            items.push("\"vars\"");
        }
        if self.random || extras.contains(&"random") {
            items.push("\"random\"");
        }
        items.join(", ")
    }
}

/// Per-package inferred metadata exported for `package.lock`.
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
        allocating_fns: &HashMap<FnId, (Span, String)>,
    ) -> HashMap<String, PackageReport> {
        let fn_caps = infer_fn_caps(hir_fns, &self.c_externs);
        self.check_string_interp_purity(hir_fns, &fn_caps);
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
            if f.is_generic_template || f.instantiated_from.is_some() {
                continue;
            }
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
                rep.pub_fn_allocs
                    .insert(display, allocating_fns.contains_key(&f.id));
            }
        }

        // Enforce `allow` on every non-root dependency package, combining multiple
        // missing capabilities for one dependency into a single `allow = [...]` fix.
        let mut missing_by_pkg: BTreeMap<String, Vec<(&'static str, Span, &'static str)>> =
            BTreeMap::new();
        let mut pkg_meta: HashMap<String, &PackageInput> = HashMap::new();
        for f in hir_fns {
            if f.is_generic_template || f.instantiated_from.is_some() {
                continue;
            }
            let Some(ref pfx) = f.pkg else {
                continue;
            };
            let Some(&pkg_input) = pkg_by_prefix.get(pfx) else {
                continue;
            };
            if pkg_input.is_root {
                continue;
            }
            let pkg_name = pkg_input.name.as_deref().unwrap_or("dep").to_string();
            pkg_meta.entry(pkg_name.clone()).or_insert(pkg_input);
            collect_fn_missing_caps(
                f,
                pkg_input,
                &fn_caps,
                missing_by_pkg.entry(pkg_name).or_default(),
            );
        }
        for (pkg_name, missing) in missing_by_pkg {
            if missing.is_empty() {
                continue;
            }
            let pkg = pkg_meta[&pkg_name];
            self.report_pkg_missing_caps(&pkg_name, pkg, &missing);
        }

        reports
    }

    fn format_pub_fn_name(&self, f: &HirFn) -> String {
        match f.owner {
            Some(TypeOwner::Struct(sid)) => format!("{}.{}", self.struct_defs[sid.0].name, f.name),
            Some(TypeOwner::Enum(eid)) => format!("{}.{}", self.enum_defs[eid.0].name, f.name),
            Some(TypeOwner::Distinct(did)) => {
                format!("{}.{}", self.distinct_defs[did.0].name, f.name)
            }
            Some(TypeOwner::BuiltinString) => format!("string.{}", f.name),
            Some(TypeOwner::BuiltinAlloc) => format!("Alloc.{}", f.name),
            Some(TypeOwner::BuiltinBytes) => format!("[]u8.{}", f.name),
            Some(TypeOwner::BuiltinInt(k)) => format!("{}.{}", k.name(), f.name),
            None => f.name.clone(),
        }
    }

    fn report_pkg_missing_caps(
        &mut self,
        pkg_name: &str,
        pkg: &PackageInput,
        missing: &[(&'static str, Span, &'static str)],
    ) {
        let manifest_alias = pkg.dep_alias.as_deref().unwrap_or(pkg_name);
        let manifest_path = pkg
            .dep_path
            .as_deref()
            .map_or_else(|| format!("../{manifest_alias}"), ToString::to_string);
        let kinds: Vec<&str> = missing.iter().map(|(k, _, _)| *k).collect();
        let allow_str = pkg.allowed.format_allow_with_all(&kinds);
        let fix_line =
            format!("{manifest_alias} = {{ path = \"{manifest_path}\", allow = [{allow_str}] }}");
        let manifest_display = pkg.manifest_path.as_deref().unwrap_or("package.toml");
        let (first_kind, first_span, first_detail) = missing[0];
        let mut err = if missing.len() == 1 {
            SemaError::new(
                format!(
                    "package `{pkg_name}` uses `{first_kind}` ({first_detail}), which is not allowed by `{manifest_display}`"
                ),
                first_span,
            )
        } else {
            let joined = join_backtick_list(&kinds);
            let mut e = SemaError::new(
                format!(
                    "package `{pkg_name}` uses {joined}, which are not allowed by `{manifest_display}`"
                ),
                first_span,
            );
            for &(kind, span, detail) in &missing[1..] {
                if span != first_span {
                    e = e.with_secondary(span, format!("uses `{kind}` ({detail})"));
                }
            }
            e
        };
        if let (Some(m_path), Some(line)) = (&pkg.manifest_path, pkg.dep_line) {
            let hint = if missing.len() == 1 {
                format!("dependencies must list `{first_kind}` in `allow` to use it")
            } else {
                "dependencies must list these capabilities in `allow` to use them".to_string()
            };
            err = err
                .with_external_fix(m_path.clone(), line, fix_line)
                .with_hint(hint);
        } else {
            err = err.with_fix(fix_line);
        }
        self.errors.push(err);
    }
}

fn collect_fn_missing_caps(
    f: &HirFn,
    pkg: &PackageInput,
    fn_caps: &HashMap<FnId, InferredCaps>,
    missing: &mut Vec<(&'static str, Span, &'static str)>,
) {
    let mut call_sites: Vec<(Span, InferredCaps)> = Vec::new();
    walk_block_nodes(&f.body, &mut |node| match node {
        HirNode::Stmt(stmt) => {
            if let crate::hir::HirStmtKind::For {
                kind:
                    crate::hir::HirForKind::ForCursor {
                        iter,
                        start_fn,
                        next_fn,
                        ..
                    },
                ..
            } = &stmt.kind
            {
                for fid in [start_fn, next_fn] {
                    if let Some(&caps) = fn_caps.get(fid) {
                        call_sites.push((iter.span, caps));
                    }
                }
            }
        }
        HirNode::Expr(expr) => {
            let callee_id = match &expr.kind {
                HirExprKind::Call { callee, .. } | HirExprKind::FnRef(callee) => Some(*callee),
                HirExprKind::MethodCall {
                    method: HirMethod::User(fid) | HirMethod::ConceptDispatched(fid),
                    ..
                } => Some(*fid),
                _ => None,
            };
            if let Some(fid) = callee_id
                && let Some(&caps) = fn_caps.get(&fid)
            {
                call_sites.push((expr.span, caps));
            }
        }
    });
    for (span, caps) in call_sites {
        let checks: [(&'static str, bool, &'static str); 5] = [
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
            (
                "random",
                caps.random && !pkg.allowed.random,
                "reads random bytes from the system",
            ),
        ];
        for (kind, denied, detail) in checks {
            if denied && !missing.iter().any(|(k, _, _)| *k == kind) {
                missing.push((kind, span, detail));
            }
        }
    }
}

fn join_backtick_list(items: &[&str]) -> String {
    match items {
        [] => String::new(),
        [a] => format!("`{a}`"),
        [a, b] => format!("`{a}` and `{b}`"),
        [rest @ .., last] => {
            let head = rest
                .iter()
                .map(|s| format!("`{s}`"))
                .collect::<Vec<_>>()
                .join(", ");
            format!("{head}, and `{last}`")
        }
    }
}

fn infer_fn_caps(hir_fns: &[HirFn], c_externs: &[HirExtern]) -> HashMap<FnId, InferredCaps> {
    let mut fn_caps: HashMap<FnId, InferredCaps> = HashMap::new();
    let mut call_edges: HashMap<FnId, Vec<FnId>> = HashMap::new();

    for f in hir_fns {
        let mut direct = c_externs
            .iter()
            .find(|c| c.fn_id == f.id)
            .map_or_else(InferredCaps::default, |c| {
                c_function_caps(c.caps.as_deref())
            });
        if let Some(fs) = std_fs_of(f) {
            direct.merge(fs.caps());
        }
        let mut callees = Vec::new();
        walk_block_nodes(&f.body, &mut |node| match node {
            HirNode::Stmt(stmt) => {
                if let crate::hir::HirStmtKind::For {
                    kind:
                        crate::hir::HirForKind::ForCursor {
                            start_fn, next_fn, ..
                        },
                    ..
                } = &stmt.kind
                {
                    callees.push(*start_fn);
                    callees.push(*next_fn);
                }
            }
            HirNode::Expr(expr) => match &expr.kind {
                HirExprKind::StdIntrinsic { kind, .. } => {
                    direct.merge(intrinsic_caps(*kind));
                }
                HirExprKind::Call { callee, .. } | HirExprKind::FnRef(callee) => {
                    callees.push(*callee);
                }
                HirExprKind::MethodCall {
                    method: HirMethod::User(fid) | HirMethod::ConceptDispatched(fid),
                    ..
                } => callees.push(*fid),
                _ => {}
            },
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

/// What a std function needs that neither its body nor its calls into C can say.
pub fn std_caps_by_name(pkg: Option<&str>, is_method: bool, name: &str) -> InferredCaps {
    std_fs_fn(pkg, is_method, name).map_or_else(InferredCaps::default, |fs| fs.caps())
}

pub fn intrinsic_caps(kind: StdIntrinsic) -> InferredCaps {
    let mut c = InferredCaps::default();
    // What a function of `std.fs` needs goes by its name (`std_fs.rs`): its intrinsics are
    // for simulated disks and are called by reading and writing functions alike.
    match kind {
        StdIntrinsic::OsExit => c.proc = true,
        StdIntrinsic::StreamWrite
        | StdIntrinsic::StreamRead
        | StdIntrinsic::StreamClose
        | StdIntrinsic::FsExists
        | StdIntrinsic::FsIsDir
        | StdIntrinsic::FsStat
        | StdIntrinsic::FsRead
        | StdIntrinsic::FsWrite
        | StdIntrinsic::FsOpen
        | StdIntrinsic::FsDir
        | StdIntrinsic::FsDirNext
        | StdIntrinsic::FsLink
        | StdIntrinsic::FsReadLink
        | StdIntrinsic::FsSetMode
        | StdIntrinsic::FsSetLen
        | StdIntrinsic::FsTempDir
        | StdIntrinsic::OsArgs
        | StdIntrinsic::TargetOs
        | StdIntrinsic::SimDiskNew
        | StdIntrinsic::SimDiskAdd
        | StdIntrinsic::SimDiskFs
        | StdIntrinsic::MemHeap
        | StdIntrinsic::AllocNone
        | StdIntrinsic::AllocCurrent
        | StdIntrinsic::AllocFrom
        | StdIntrinsic::AllocThrough
        | StdIntrinsic::BytesToStr
        | StdIntrinsic::ListCap
        | StdIntrinsic::FmtWriterWriteStr
        | StdIntrinsic::FmtWriterWriteBytes
        | StdIntrinsic::FmtWriterWriteByte
        | StdIntrinsic::BytesIntoStr
        | StdIntrinsic::FloatSqrt
        | StdIntrinsic::FloatAbs
        | StdIntrinsic::FloatFloor
        | StdIntrinsic::FloatCeil
        | StdIntrinsic::FloatTrunc
        | StdIntrinsic::FloatRound
        | StdIntrinsic::FloatIsNan
        | StdIntrinsic::FloatIsFinite
        | StdIntrinsic::FloatToBits
        | StdIntrinsic::FloatFromBits
        | StdIntrinsic::FloatCheckedInt
        | StdIntrinsic::FloatTotalLt
        | StdIntrinsic::IntToFloat
        | StdIntrinsic::FloatToFloat
        | StdIntrinsic::FloatInIntRange
        | StdIntrinsic::FloatToInt
        | StdIntrinsic::ParseF64 => {}
    }
    c
}
