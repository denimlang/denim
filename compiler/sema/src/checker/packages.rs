//! Multi-package workspace checking (`TYP-25`).
//!
//! Checks dependency packages in topological order before the root package, scoping
//! `use` imports per file and exporting only `pub` items across package boundaries.

use std::collections::{HashMap, HashSet};

use proto_syntax::Span;
use proto_syntax::ast::{
    Block, ClosureBody, Expr, ExprKind, Item, SourceFile, Stmt, StmtKind, SwitchCaseBody, TestDecl,
    TypeExpr, TypeKind, UseDecl, Visibility,
};

use crate::diagnostic::SemaError;
use crate::hir::{HirConst, HirExpr, HirExprKind, HirFn, HirGlobal, HirModule, HirStmt, HirStmtKind, HirTest};
use crate::std_lib::StdPkg;
use crate::types::{FnId, Type};

use super::authority::{AllowedCaps, PackageReport};
use super::context::{EvalState, FnContext, FnSigInfo};
use super::control_flow::block_always_returns;
use super::std_pkgs::{PkgExports, full_line_span};
use super::{CheckResult, Checker, sanitize_pkg_c_prefix};

/// One package in a multi-package workspace, provided in dependency-first order.
#[derive(Debug, Clone)]
pub struct PackageInput {
    /// Package name (e.g. `"helper"`, `"app"`), or `None` for a single file without a manifest.
    pub name: Option<String>,
    /// True for the root package (owns `main` and holds all authority).
    pub is_root: bool,
    /// Capabilities granted to this package by its parent manifest (`CAP-03`).
    pub allowed: AllowedCaps,
    /// Alias name used in parent's `[deps]` (for the exact manifest fix line).
    pub dep_alias: Option<String>,
    /// Raw path string in parent's `[deps]` (e.g. `"../helper"`, for the exact manifest fix line).
    pub dep_path: Option<String>,
    /// Normalized path of the declaring `package.toml` (e.g. `"package.toml"` or `"../mid/package.toml"`).
    pub manifest_path: Option<String>,
    /// 1-based line number of this dependency entry in the declaring `package.toml`.
    pub dep_line: Option<usize>,
    /// Direct dependencies from `[deps]`: import name -> canonical package name in the workspace.
    pub deps: HashMap<String, String>,
    /// Test-only dependencies from `[test-deps]`: available only inside `test "name" { }` blocks.
    pub test_deps: HashMap<String, String>,
    /// Parsed AST files in this flat package folder.
    pub files: Vec<SourceFile>,
}

/// Options controlling workspace-level semantic checks (`[checks]` and `proto test`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct WorkspaceOptions {
    pub oom_error: bool,
    pub is_test_build: bool,
}

/// Type-checks a multi-package workspace in dependency-first topological order.
#[must_use]
pub fn check_workspace(source: &str, packages: &[PackageInput]) -> CheckResult {
    check_workspace_with_options(source, packages, WorkspaceOptions::default())
}

/// Type-checks a multi-package workspace with explicit `[checks]` options.
#[must_use]
pub fn check_workspace_with_options(
    source: &str,
    packages: &[PackageInput],
    options: WorkspaceOptions,
) -> CheckResult {
    let mut checker = Checker::new(source, None);
    let (module, pkg_reports) = checker.check_workspace_packages(packages, options);
    checker.errors.sort_by_key(|e| (e.span.start, e.span.end));
    checker.hints.sort_by_key(|e| (e.span.start, e.span.end));
    CheckResult {
        module,
        errors: checker.errors,
        hints: checker.hints,
        pkg_reports,
    }
}

struct CollectedUses {
    file_imports: Vec<HashMap<String, PkgExports>>,
    file_test_imports: Vec<HashMap<String, PkgExports>>,
    records: Vec<UseRecord>,
}

struct UseRecord {
    file_idx: usize,
    name: String,
    is_std: bool,
    is_test_only_dep: bool,
    span: Span,
}

impl<'a> Checker<'a> {
    pub(super) fn check_workspace_packages(
        &mut self,
        packages: &[PackageInput],
        options: WorkspaceOptions,
    ) -> (HirModule, HashMap<String, PackageReport>) {
        let mut all_consts: Vec<HirConst> = Vec::new();
        let mut all_globals: Vec<HirGlobal> = Vec::new();
        let mut all_functions: Vec<HirFn> = Vec::new();
        let mut all_tests: Vec<HirTest> = Vec::new();
        let mut entry_fn: Option<FnId> = None;

        for pkg in packages {
            self.check_one_package(
                pkg,
                options.is_test_build,
                &mut all_consts,
                &mut all_globals,
                &mut all_functions,
                &mut all_tests,
                &mut entry_fn,
            );
        }

        // Run cross-package type, purity, allocation, and authority checks once on the full workspace.
        self.check_recursive_types();
        self.check_ref_leak_cycles();
        self.check_storable_container_fields();
        self.check_impure_asserts(&all_functions);
        let allocating_fns = self.check_alloc_none_blocks(&all_functions);
        if options.oom_error {
            self.check_oom_error_mode(&all_functions);
        }
        let pkg_reports =
            self.check_authority_and_build_reports(packages, &all_functions, &allocating_fns);

        (
            HirModule {
                structs: self.struct_defs.clone(),
                enums: self.enum_defs.clone(),
                consts: all_consts,
                globals: all_globals,
                functions: all_functions,
                tests: all_tests,
                entry_fn,
            },
            pkg_reports,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_one_package(
        &mut self,
        pkg: &PackageInput,
        is_test_build: bool,
        all_consts: &mut Vec<HirConst>,
        all_globals: &mut Vec<HirGlobal>,
        all_functions: &mut Vec<HirFn>,
        all_tests: &mut Vec<HirTest>,
        entry_fn: &mut Option<FnId>,
    ) {
        self.begin_package(pkg);
        let CollectedUses {
            file_imports,
            file_test_imports,
            records: use_records,
        } = self.collect_package_uses(pkg, is_test_build, all_functions);

        // Pass 1: Collect top-level declarations across all `.pk` files in this flat folder.
        let decls = self.collect_top_level_items(&pkg.files);

        // Pass 2a: Pre-evaluate integer constants for array sizes.
        let mut const_eval_state = vec![EvalState::Unvisited; decls.consts.len()];
        for idx in 0..decls.consts.len() {
            let f_idx = decls.consts[idx].0;
            self.activate_file(&file_imports, f_idx);
            self.eval_const_decl_int(idx, &decls.consts, &mut const_eval_state);
        }

        // Pass 2b: Resolve struct fields and enum variants, then refresh copy/drop flags.
        for &(f_idx, sid, decl) in &decls.structs {
            self.activate_file(&file_imports, f_idx);
            self.resolve_struct_fields(sid, decl);
        }
        for &(f_idx, eid, decl) in &decls.enums {
            self.activate_file(&file_imports, f_idx);
            self.resolve_enum_variants(eid, decl);
        }
        crate::hir::compute_copy_and_drop_flags(&mut self.struct_defs, &mut self.enum_defs);

        // Pass 2c: Resolve declared constant types.
        let declared_const_tys = self.resolve_const_declared_types(&decls.consts, &file_imports);

        // Pass 2d: Resolve function signatures and `impl` methods.
        for &(f_idx, fid, decl) in &decls.free_fns {
            self.activate_file(&file_imports, f_idx);
            self.resolve_fn_signature(fid, decl);
            if pkg.is_root && decl.name.name == "main" {
                self.check_main_signature(fid, decl);
                *entry_fn = Some(fid);
            }
        }
        let method_ast = self.collect_and_resolve_impl_methods_with_imports(&pkg.files, &file_imports);

        // Pass 2e & 2f: Check constants and synchronized globals.
        let pkg_consts = self.check_all_consts(&decls.consts, &declared_const_tys, &file_imports);
        all_consts.extend(pkg_consts);
        for &(f_idx, gid, decl) in &decls.globals {
            self.activate_file(&file_imports, f_idx);
            all_globals.push(self.check_global_decl(gid, decl));
        }

        // Pass 3: Check function and method bodies (in callee-first order so `Result[T, _]`
        // error sets are populated before callers propagate or `switch` on them).
        let pkg_fns: Vec<_> = decls.free_fns.iter().copied().chain(method_ast).collect();
        let order = super::error_sets::order_fns_for_body_check(&pkg_fns);
        let mut checked_slots: Vec<Option<HirFn>> = vec![None; pkg_fns.len()];
        for idx in order {
            let (f_idx, fid, decl) = pkg_fns[idx];
            self.activate_file(&file_imports, f_idx);
            checked_slots[idx] = Some(self.check_fn_body(fid, decl));
        }
        all_functions.extend(checked_slots.into_iter().flatten());

        // Pass 3b: Compile `test "name" { }` blocks only in `proto test` (root package).
        if is_test_build && pkg.is_root {
            self.check_pkg_test_blocks(
                &pkg.files,
                &file_imports,
                &file_test_imports,
                all_functions,
                all_tests,
            );
        } else {
            self.mark_test_referenced_imports(&pkg.files);
        }

        self.report_unused_package_imports(&use_records, is_test_build && pkg.is_root);
        if let Some(ref pkg_name) = pkg.name {
            let exports = Self::build_exports(&decls);
            self.compiled_pkg_exports.insert(pkg_name.clone(), exports);
        }
    }

    fn begin_package(&mut self, pkg: &PackageInput) {
        self.struct_map.clear();
        self.enum_map.clear();
        self.const_map.clear();
        self.global_map.clear();
        self.fn_map.clear();
        self.pkg_exports.clear();
        self.current_pkg = pkg.name.as_deref().map(sanitize_pkg_c_prefix);
        self.current_pkg_display = pkg.name.clone();
        self.current_pkg_is_root = pkg.is_root;
        self.current_pkg_deps = pkg.deps.clone();
        self.current_pkg_test_deps = pkg.test_deps.clone();
        self.file_used_pkgs = vec![HashSet::new(); pkg.files.len()];
        self.active_file_idx = 0;
    }

    pub(super) fn activate_file(
        &mut self,
        file_imports: &[HashMap<String, PkgExports>],
        file_idx: usize,
    ) {
        self.active_file_idx = file_idx;
        if let Some(imports) = file_imports.get(file_idx) {
            self.pkg_exports = imports.clone();
        } else {
            self.pkg_exports.clear();
        }
    }

    fn collect_package_uses(
        &mut self,
        pkg: &PackageInput,
        is_test_build: bool,
        out_fns: &mut Vec<HirFn>,
    ) -> CollectedUses {
        let mut file_imports = vec![HashMap::new(); pkg.files.len()];
        let mut file_test_imports = vec![HashMap::new(); pkg.files.len()];
        let mut records = Vec::new();
        for (f_idx, file) in pkg.files.iter().enumerate() {
            for item in &file.items {
                let Item::Use(decl) = item else {
                    continue;
                };
                self.process_pkg_use(
                    f_idx,
                    decl,
                    pkg,
                    is_test_build,
                    &mut file_imports[f_idx],
                    &mut file_test_imports[f_idx],
                    &mut records,
                    out_fns,
                );
            }
        }
        CollectedUses {
            file_imports,
            file_test_imports,
            records,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn process_pkg_use(
        &mut self,
        file_idx: usize,
        decl: &UseDecl,
        pkg: &PackageInput,
        is_test_build: bool,
        imports: &mut HashMap<String, PkgExports>,
        test_imports: &mut HashMap<String, PkgExports>,
        records: &mut Vec<UseRecord>,
        out_fns: &mut Vec<HirFn>,
    ) {
        if decl.path.len() == 2 && decl.path[0].name == "std" {
            let pkg_name = &decl.path[1].name;
            let Some(std_pkg) = StdPkg::from_name(pkg_name) else {
                self.errors.push(
                    SemaError::new(
                        format!("unknown standard library package `std.{pkg_name}`"),
                        decl.span,
                    )
                    .with_fix("available built-in packages are `std.io`, `std.os`, `std.fs`, `std.mem`, and `std.fake`"),
                );
                return;
            };
            if imports.contains_key(std_pkg.name()) {
                return;
            }
            let exports = self.ensure_std_pkg_loaded(std_pkg, out_fns);
            imports.insert(std_pkg.name().to_string(), exports);
            records.push(UseRecord {
                file_idx,
                name: std_pkg.name().to_string(),
                is_std: true,
                is_test_only_dep: false,
                span: decl.span,
            });
            return;
        }

        if decl.path.len() == 1 {
            let dep_name = &decl.path[0].name;
            if let Some(canonical) = pkg.deps.get(dep_name) {
                if imports.contains_key(dep_name) {
                    return;
                }
                if let Some(exports) = self.compiled_pkg_exports.get(canonical).cloned() {
                    imports.insert(dep_name.clone(), exports);
                    records.push(UseRecord {
                        file_idx,
                        name: dep_name.clone(),
                        is_std: false,
                        is_test_only_dep: false,
                        span: decl.span,
                    });
                }
                return;
            }
            if let Some(canonical) = pkg.test_deps.get(dep_name) {
                if test_imports.contains_key(dep_name) {
                    return;
                }
                if is_test_build
                    && pkg.is_root
                    && let Some(exports) = self.compiled_pkg_exports.get(canonical).cloned()
                {
                    test_imports.insert(dep_name.clone(), exports);
                }
                records.push(UseRecord {
                    file_idx,
                    name: dep_name.clone(),
                    is_std: false,
                    is_test_only_dep: true,
                    span: decl.span,
                });
                return;
            }
            if StdPkg::from_name(dep_name).is_some() {
                self.errors.push(
                    SemaError::new(
                        format!("standard library package `{dep_name}` must be imported as `std.{dep_name}`"),
                        decl.span,
                    )
                    .with_fix(format!("write `use std.{dep_name}`")),
                );
                return;
            }
            self.errors.push(
                SemaError::new(
                    format!("package `{dep_name}` is not listed in `[deps]` in `package.toml`"),
                    decl.span,
                )
                .with_fix(format!(
                    "add `{dep_name} = {{ path = \"../{dep_name}\" }}` under `[deps]` in `package.toml`"
                )),
            );
            return;
        }

        let path_text: Vec<&str> = decl.path.iter().map(|id| id.name.as_str()).collect();
        self.errors.push(
            SemaError::new(
                format!(
                    "invalid import `use {}`: packages are flat folders with no sub-modules",
                    path_text.join(".")
                ),
                decl.span,
            )
            .with_fix(format!("write `use {}`", decl.path[0].name)),
        );
    }

    fn report_unused_package_imports(&mut self, records: &[UseRecord], check_test_deps: bool) {
        for rec in records {
            if rec.is_test_only_dep && !check_test_deps {
                continue;
            }
            if self
                .file_used_pkgs
                .get(rec.file_idx)
                .is_some_and(|set| set.contains(&rec.name))
            {
                continue;
            }
            let display = if rec.is_std {
                format!("std.{}", rec.name)
            } else {
                rec.name.clone()
            };
            let line_span = full_line_span(self.source, rec.span);
            self.errors.push(
                SemaError::new(format!("unused import `{display}`"), rec.span)
                    .with_fix(format!("delete `use {display}`"))
                    .with_safe_fix(line_span, "", format!("removed unused `use {display}`")),
            );
        }
    }

    fn check_pkg_test_blocks(
        &mut self,
        files: &[SourceFile],
        file_imports: &[HashMap<String, PkgExports>],
        file_test_imports: &[HashMap<String, PkgExports>],
        all_functions: &mut Vec<HirFn>,
        all_tests: &mut Vec<HirTest>,
    ) {
        for (f_idx, file) in files.iter().enumerate() {
            for item in &file.items {
                let Item::Test(t) = item else {
                    continue;
                };
                self.active_file_idx = f_idx;
                let mut merged = file_imports.get(f_idx).cloned().unwrap_or_default();
                if let Some(test_imps) = file_test_imports.get(f_idx) {
                    merged.extend(test_imps.clone());
                }
                self.pkg_exports = merged;
                let (hir_fn, hir_test) = self.check_one_test_block(t, all_tests.len());
                all_functions.push(hir_fn);
                all_tests.push(hir_test);
            }
        }
    }

    fn check_one_test_block(&mut self, t: &TestDecl, test_idx: usize) -> (HirFn, HirTest) {
        let fid = FnId(self.fn_sigs.len());
        let errset_eid = self.alloc_inferred_error_enum(fid, t.span);
        let ret_ty = Type::Result {
            ok: Box::new(Type::Void),
            err: Box::new(Type::Enum(errset_eid)),
        };
        let fn_name = format!("__test_{test_idx}");
        self.fn_sigs.push(FnSigInfo {
            vis: Visibility::Private,
            pkg: self.active_pkg_prefix(),
            owner: None,
            name: fn_name.clone(),
            receiver: None,
            params: Vec::new(),
            return_type: ret_ty.clone(),
            span: t.span,
        });

        let mut ctx = FnContext::new(None, None, ret_ty.clone());
        let mut body = self.check_block(&t.body, &mut ctx, false);
        if !ctx.reported_implicit_return {
            self.report_unused_locals(&ctx);
        }
        if !block_always_returns(&body) {
            body.stmts.push(HirStmt {
                kind: HirStmtKind::Return(Some(HirExpr {
                    kind: HirExprKind::ResultOk(None),
                    ty: ret_ty.clone(),
                    span: t.span,
                })),
                span: t.span,
            });
        }
        let info = super::error_sets::InferredErrInfo {
            enum_id: errset_eid,
            ok_ty: Type::Void,
            err_span: t.span,
            is_test_block: true,
        };
        let dummy_decl = proto_syntax::ast::FnDecl {
            vis: Visibility::Private,
            name: proto_syntax::ast::Ident {
                name: fn_name.clone(),
                span: t.name_span,
            },
            receiver: None,
            params: Vec::new(),
            return_type: None,
            body: t.body.clone(),
            span: t.span,
        };
        self.finalize_inferred_error_fn(&dummy_decl, &info);

        let hir_fn = HirFn {
            id: fid,
            vis: Visibility::Private,
            pkg: self.active_pkg_prefix(),
            owner: None,
            name: fn_name,
            receiver: None,
            params: Vec::new(),
            return_type: ret_ty,
            locals: ctx.locals,
            body,
            span: t.span,
        };
        let hir_test = HirTest {
            name: t.name.clone(),
            fn_id: fid,
            span: t.span,
        };
        (hir_fn, hir_test)
    }

    fn mark_test_referenced_imports(&mut self, files: &[SourceFile]) {
        for (f_idx, file) in files.iter().enumerate() {
            let mut idents = HashSet::new();
            for item in &file.items {
                if let Item::Test(t) = item {
                    collect_ident_names_in_block(&t.body, &mut idents);
                }
            }
            if let Some(used) = self.file_used_pkgs.get_mut(f_idx) {
                used.extend(idents);
            }
        }
    }

    fn build_exports(decls: &super::decls::CollectedDecls<'_>) -> PkgExports {
        let mut exports = PkgExports::default();
        for &(_, sid, decl) in &decls.structs {
            if decl.vis == Visibility::Pub {
                exports.structs.insert(decl.name.name.clone(), sid);
            } else {
                exports.private_names.insert(decl.name.name.clone());
            }
        }
        for &(_, eid, decl) in &decls.enums {
            if decl.vis == Visibility::Pub {
                exports.enums.insert(decl.name.name.clone(), eid);
            } else {
                exports.private_names.insert(decl.name.name.clone());
            }
        }
        for &(_, cid, decl) in &decls.consts {
            if decl.vis == Visibility::Pub {
                exports.consts.insert(decl.name.name.clone(), cid);
            } else {
                exports.private_names.insert(decl.name.name.clone());
            }
        }
        for &(_, fid, decl) in &decls.free_fns {
            if decl.vis == Visibility::Pub {
                exports.fns.insert(decl.name.name.clone(), fid);
            } else {
                exports.private_names.insert(decl.name.name.clone());
            }
        }
        exports
    }
}

fn collect_ident_names_in_block(block: &Block, out: &mut HashSet<String>) {
    for stmt in &block.stmts {
        collect_ident_names_in_stmt(stmt, out);
    }
}

fn collect_ident_names_in_stmt(stmt: &Stmt, out: &mut HashSet<String>) {
    match &stmt.kind {
        StmtKind::LocalDecl { value, .. } | StmtKind::Expr(value) => {
            collect_ident_names_in_expr(value, out);
        }
        StmtKind::Assert { cond, .. } => {
            collect_ident_names_in_expr(cond, out);
        }
        StmtKind::Assign { target, value, .. } => {
            collect_ident_names_in_expr(target, out);
            collect_ident_names_in_expr(value, out);
        }
        StmtKind::If(ifs) => {
            for b in &ifs.branches {
                collect_ident_names_in_expr(&b.cond, out);
                collect_ident_names_in_block(&b.body, out);
            }
            if let Some(eb) = &ifs.else_block {
                collect_ident_names_in_block(eb, out);
            }
        }
        StmtKind::For(fs) => {
            match &fs.kind {
                proto_syntax::ast::ForKind::Infinite => {}
                proto_syntax::ast::ForKind::While(c) => collect_ident_names_in_expr(c, out),
                proto_syntax::ast::ForKind::ForIn { iter, .. } => {
                    collect_ident_names_in_expr(iter, out);
                }
            }
            collect_ident_names_in_block(&fs.body, out);
        }
        StmtKind::Switch(sw) => {
            collect_ident_names_in_expr(&sw.scrutinee, out);
            for c in &sw.cases {
                if let proto_syntax::ast::SwitchCaseHeader::Patterns(pats) = &c.header {
                    for p in pats {
                        collect_ident_names_in_pattern(p, out);
                    }
                }
                match &c.body {
                    SwitchCaseBody::Stmts(b) => collect_ident_names_in_block(b, out),
                    SwitchCaseBody::Expr(e) => collect_ident_names_in_expr(e, out),
                }
            }
        }
        StmtKind::Defer(b) => collect_ident_names_in_block(b, out),
        StmtKind::With(w) => {
            collect_ident_names_in_expr(&w.value, out);
            collect_ident_names_in_block(&w.body, out);
        }
        StmtKind::WithContext(w) => {
            if let Some(v) = &w.value {
                collect_ident_names_in_expr(v, out);
            }
            collect_ident_names_in_block(&w.body, out);
        }
        StmtKind::Return(Some(e)) => collect_ident_names_in_expr(e, out),
        StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => {}
    }
}

fn collect_ident_names_in_type(ty: &TypeExpr, out: &mut HashSet<String>) {
    match &ty.kind {
        TypeKind::Qualified(q) => {
            out.insert(q.pkg.name.clone());
        }
        TypeKind::Generic(g) => {
            for a in &g.args {
                collect_ident_names_in_type(a, out);
            }
        }
        TypeKind::Array { elem, .. }
        | TypeKind::View { elem }
        | TypeKind::List { elem } => collect_ident_names_in_type(elem, out),
        TypeKind::Ref { inner } | TypeKind::Weak { inner } => {
            collect_ident_names_in_type(inner, out);
        }
        TypeKind::Fn(ft) => {
            for p in &ft.params {
                collect_ident_names_in_type(&p.ty, out);
            }
            if let Some(r) = &ft.return_type {
                collect_ident_names_in_type(r, out);
            }
        }
        TypeKind::Named(_) => {}
    }
}

fn collect_ident_names_in_pattern(pat: &proto_syntax::ast::Pattern, out: &mut HashSet<String>) {
    if let proto_syntax::ast::PatternKind::Variant { pkg, args, .. } = &pat.kind {
        if let Some(p) = pkg {
            out.insert(p.name.clone());
        }
        if let Some(sub) = args {
            for s in sub {
                collect_ident_names_in_pattern(s, out);
            }
        }
    }
}

fn collect_ident_names_in_expr(expr: &Expr, out: &mut HashSet<String>) {
    match &expr.kind {
        ExprKind::Ident(id) => {
            out.insert(id.name.clone());
        }
        ExprKind::Call { callee, args } => {
            collect_ident_names_in_expr(callee, out);
            for a in args {
                collect_ident_names_in_expr(&a.value, out);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_ident_names_in_expr(receiver, out);
            for a in args {
                collect_ident_names_in_expr(&a.value, out);
            }
        }
        ExprKind::Group(e)
        | ExprKind::Unary { expr: e, .. }
        | ExprKind::Try(e)
        | ExprKind::Ref(e)
        | ExprKind::Weak(e)
        | ExprKind::Field { object: e, .. } => collect_ident_names_in_expr(e, out),
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Index {
            object: lhs,
            index: rhs,
        } => {
            collect_ident_names_in_expr(lhs, out);
            collect_ident_names_in_expr(rhs, out);
        }
        ExprKind::StructLit { ty, fields } => {
            collect_ident_names_in_type(ty, out);
            for f in fields {
                collect_ident_names_in_expr(&f.value, out);
            }
        }
        ExprKind::ArrayLit(es) => {
            for e in es {
                collect_ident_names_in_expr(e, out);
            }
        }
        ExprKind::If(ife) => {
            for b in &ife.branches {
                collect_ident_names_in_expr(&b.cond, out);
                collect_ident_names_in_expr(&b.value, out);
            }
            collect_ident_names_in_expr(&ife.else_expr, out);
        }
        ExprKind::Switch(sw) => {
            collect_ident_names_in_expr(&sw.scrutinee, out);
            for c in &sw.cases {
                if let proto_syntax::ast::SwitchCaseHeader::Patterns(pats) = &c.header {
                    for p in pats {
                        collect_ident_names_in_pattern(p, out);
                    }
                }
                match &c.body {
                    SwitchCaseBody::Stmts(b) => collect_ident_names_in_block(b, out),
                    SwitchCaseBody::Expr(e) => collect_ident_names_in_expr(e, out),
                }
            }
        }
        ExprKind::Or { expr: e, fallback } => {
            collect_ident_names_in_expr(e, out);
            match fallback.as_ref() {
                proto_syntax::ast::OrFallback::Default(d) => collect_ident_names_in_expr(d, out),
                proto_syntax::ast::OrFallback::Block { body, .. } => {
                    collect_ident_names_in_block(body, out);
                }
            }
        }
        ExprKind::Closure(c) => match &c.body {
            ClosureBody::Expr(e) => collect_ident_names_in_expr(e, out),
            ClosureBody::Block(b) => collect_ident_names_in_block(b, out),
        },
        ExprKind::StringInterp(parts) => {
            for p in parts {
                if let proto_syntax::ast::StringPart::Expr(e)
                | proto_syntax::ast::StringPart::DebugExpr { expr: e, .. } = p
                {
                    collect_ident_names_in_expr(e, out);
                }
            }
        }
        _ => {}
    }
}
