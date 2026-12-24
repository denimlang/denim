//! Multi-package workspace checking.
//!
//! Checks dependency packages in topological order before the root package, scoping
//! `use` imports per file and exporting only `pub` items across package boundaries.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{Item, SourceFile, TestDecl, UseDecl, Visibility};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirConst, HirExpr, HirExprKind, HirFn, HirGlobal, HirModule, HirStmt, HirStmtKind, HirTest,
};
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
    /// Capabilities granted to this package by its parent manifest.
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
    /// Target `int` width mode for this package (`Portable32Or64` or `Pin64`).
    pub int_width: crate::types::IntWidth,
    /// Parsed AST files in this flat package folder.
    pub files: Vec<SourceFile>,
}

/// Options controlling workspace-level semantic checks (`[checks]` and `denim test`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct WorkspaceOptions {
    pub oom_error: bool,
    pub is_test_build: bool,
    /// Optional `SourceMap` starting byte offsets for embedded `std.<pkg>` files so
    /// spans in `std` map to `std/<pkg>/<pkg>.den` instead of colliding with offset 0.
    pub std_offsets: Vec<(StdPkg, usize)>,
    /// Optional multi-file source overrides for `std.<pkg>` (used by `tidy` to check
    /// every target's `_windows` / `_posix` / per-architecture files as one unit).
    pub std_sources: Vec<(StdPkg, Vec<(usize, String)>)>,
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
    for &(pkg, offset) in &options.std_offsets {
        checker.std_offsets.entry(pkg).or_default().push(offset);
    }
    for (pkg, files) in &options.std_sources {
        checker.std_sources.insert(*pkg, files.clone());
    }
    let (module, pkg_reports) = checker.check_workspace_packages(packages, options);
    checker.record_decl_self_defs();
    checker.errors.sort_by_key(|e| (e.span.start, e.span.end));
    checker.hints.sort_by_key(|e| (e.span.start, e.span.end));
    CheckResult {
        module,
        errors: checker.errors,
        hints: checker.hints,
        pkg_reports,
        definitions: checker.definitions,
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

        all_consts.extend(std::mem::take(&mut self.deferred_std_consts));
        all_consts.sort_by_key(|c| c.id.0);
        all_globals.extend(std::mem::take(&mut self.deferred_std_globals));
        all_globals.sort_by_key(|g| g.id.0);
        all_functions.extend(std::mem::take(&mut self.deferred_std_fns));
        all_functions.sort_by_key(|f| f.id.0);

        // Monomorphize generic functions/methods into concrete copies before workspace checks.
        self.monomorphize_workspace(&mut all_functions, &mut all_globals, &mut all_consts);
        self.drop_repeated_errors();

        // Run cross-package type, purity, allocation, and authority checks once on the full workspace.
        self.check_format_method_restrictions(&all_functions);
        self.check_eq_methods(&all_functions);
        self.check_hash_methods(&all_functions);
        self.check_drop_and_clone_methods(&all_functions);
        self.check_unconditional_self_recursion(&all_functions);
        self.suggest_never_for_exit_fns(&all_functions);
        self.check_target_os_branches(&all_functions);
        self.check_recursive_types();
        self.check_ref_leak_cycles();
        self.check_storable_container_fields();
        let impure_fns = self.check_impure_asserts(&all_functions);
        self.report_unused_pure_calls(&all_functions, &impure_fns);
        self.compute_struct_invariant_walks_list(&mut all_functions);
        let allocating_fns = self.check_alloc_none_blocks(&all_functions);
        self.check_hash_no_alloc(&all_functions, &allocating_fns);
        if options.oom_error {
            self.check_oom_error_mode(packages, &all_functions);
        }
        let pkg_reports =
            self.check_authority_and_build_reports(packages, &all_functions, &allocating_fns);

        self.check_c_type_uses(&all_functions);
        let c_calls = self.collect_c_calls(&all_functions);
        let unsafe_sites = self.collect_unsafe_sites(&all_functions);
        let c_externs = std::mem::take(&mut self.c_externs);
        (
            HirModule {
                concepts: self.concept_defs.clone(),
                type_concepts: std::mem::take(&mut self.type_concepts),
                type_params: self.type_params.clone(),
                structs: self.struct_defs.clone(),
                enums: self.enum_defs.clone(),
                distincts: self.distinct_defs.clone(),
                type_alias_rules: self.collect_type_alias_rules(),
                consts: all_consts,
                globals: all_globals,
                functions: all_functions,
                tests: all_tests,
                entry_fn,
                pin_64_bit: packages
                    .iter()
                    .any(|p| p.int_width == crate::types::IntWidth::Pin64),
                unsafe_sites,
                c_externs,
                c_calls,
            },
            pkg_reports,
        )
    }

    fn collect_unsafe_sites(&self, functions: &[HirFn]) -> Vec<crate::hir::HirUnsafeSite> {
        let mut sites = Vec::new();
        for f in functions {
            // The declarations made from facts files are listed as C calls instead.
            if f.instantiated_from.is_some() || self.c_wrappers.contains(&f.id) {
                continue;
            }
            // The `unsafe` std needs to call C for itself is not the program's to review.
            let calls_c_for_itself = [
                StdPkg::Core,
                StdPkg::Fs,
                StdPkg::Io,
                StdPkg::Os,
                StdPkg::Proc,
            ];
            if calls_c_for_itself
                .iter()
                .any(|p| f.pkg.as_deref() == Some(p.c_prefix()))
            {
                continue;
            }
            if self.c_externs.iter().any(|c| c.fn_id == f.id) {
                continue;
            }
            let fn_name = match f.owner {
                Some(crate::types::TypeOwner::Struct(sid)) => {
                    format!("{}.{}", self.struct_names[sid.0], f.name)
                }
                Some(crate::types::TypeOwner::Enum(eid)) => {
                    format!("{}.{}", self.enum_names[eid.0], f.name)
                }
                Some(crate::types::TypeOwner::Distinct(did)) => {
                    format!("{}.{}", self.distinct_names[did.0], f.name)
                }
                _ => f.name.clone(),
            };
            if f.is_unsafe {
                sites.push(crate::hir::HirUnsafeSite {
                    kind: crate::hir::HirUnsafeSiteKind::Fn,
                    name: fn_name.clone(),
                    pkg: f.pkg.clone(),
                    span: f.span,
                });
            }
            crate::hir_walk::walk_block_exprs(&f.body, &mut |e| {
                if matches!(e.kind, HirExprKind::Unsafe { .. }) {
                    sites.push(crate::hir::HirUnsafeSite {
                        kind: crate::hir::HirUnsafeSiteKind::Block,
                        name: fn_name.clone(),
                        pkg: f.pkg.clone(),
                        span: e.span,
                    });
                }
            });
        }
        sites.sort_by_key(|s| (s.span.start, s.span.end));
        sites
    }

    fn collect_type_alias_rules(&self) -> HashMap<String, crate::hir::HirRule> {
        let mut rules = HashMap::new();
        for (name, td) in &self.type_map {
            if let Some(ref rule) = td.rule {
                rules.insert(name.clone(), rule.clone());
            }
        }
        for (pkg, ex) in self
            .pkg_exports
            .iter()
            .chain(self.compiled_pkg_exports.iter())
        {
            for (name, td) in &ex.types {
                if let Some(ref rule) = td.rule {
                    rules
                        .entry(format!("{pkg}.{name}"))
                        .or_insert_with(|| rule.clone());
                }
            }
        }
        rules
    }

    fn resolve_package_type_defs(
        &mut self,
        decls: &super::decls::CollectedDecls<'_>,
        file_imports: &[HashMap<String, PkgExports>],
    ) {
        self.resolve_all_type_decls(&decls.types, file_imports);
        // A generic struct or enum comes first: naming `B[int]`, in a concept method or an
        // earlier struct, needs the parameters and fields of `B`.
        for generic in [true, false] {
            for &(f_idx, sid, decl) in &decls.structs {
                if decl.type_params.is_empty() != generic {
                    self.activate_file(file_imports, f_idx);
                    self.resolve_struct_fields(sid, decl);
                }
            }
            for &(f_idx, eid, decl) in &decls.enums {
                if decl.type_params.is_empty() != generic {
                    self.activate_file(file_imports, f_idx);
                    self.resolve_enum_variants(eid, decl);
                }
            }
            if generic {
                for &(f_idx, cid, decl) in &decls.concepts {
                    self.activate_file(file_imports, f_idx);
                    self.resolve_concept_methods(cid, decl);
                }
            }
        }
        crate::hir::compute_copy_and_drop_flags(
            &mut self.struct_defs,
            &mut self.enum_defs,
            &mut self.distinct_defs,
        );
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
        let errs_before = self.errors.len();
        let const_start = all_consts.len();
        let global_start = all_globals.len();
        let fn_start = all_functions.len();
        self.begin_package(pkg);
        let CollectedUses {
            file_imports,
            file_test_imports,
            records: use_records,
        } = self.collect_package_uses(pkg, is_test_build, all_functions);

        // Pass 1: Collect top-level declarations across all `.den` files in this flat folder.
        let decls = self.collect_top_level_items(&pkg.files);

        // Pass 2a: Pre-evaluate integer constants for array sizes.
        let mut const_eval_state = vec![EvalState::Unvisited; decls.consts.len()];
        for idx in 0..decls.consts.len() {
            let f_idx = decls.consts[idx].0;
            self.activate_file(&file_imports, f_idx);
            self.eval_const_decl_int(idx, &decls.consts, &mut const_eval_state);
        }

        // Pass 2a.5-2b: Resolve types, concepts, struct fields, and enum variants.
        // Defer concept-bound checks until all methods in the package are collected.
        let prev_defer = std::mem::replace(&mut self.defer_concept_bounds, true);
        let prev_checks = std::mem::take(&mut self.deferred_concept_checks);
        self.resolve_package_type_defs(&decls, &file_imports);

        // Pass 2c: Resolve declared constant types.
        let declared_const_tys = self.resolve_const_declared_types(&decls.consts, &file_imports);

        // Pass 2d: Resolve function signatures and methods.
        for &(f_idx, fid, decl) in &decls.free_fns {
            self.activate_file(&file_imports, f_idx);
            self.resolve_fn_signature(fid, decl);
            if pkg.is_root && decl.name.name == "main" {
                self.check_main_signature(fid, decl);
                *entry_fn = Some(fid);
            }
        }
        let method_ast = self.collect_and_resolve_methods_with_imports(&pkg.files, &file_imports);
        self.defer_concept_bounds = prev_defer;
        let pending_concept_checks =
            std::mem::replace(&mut self.deferred_concept_checks, prev_checks);
        for (bound, arg, span) in pending_concept_checks {
            self.check_concept_bound(bound, &arg, span);
        }
        self.check_claims(&decls, &file_imports);

        // Pass 2e: Check constants.
        let pkg_consts = self.check_all_consts(&decls.consts, &declared_const_tys, &file_imports);
        all_consts.extend(pkg_consts);

        // Pass 2f: Resolve struct field rules, struct `assert(...)` invariants, and enum
        // variant field rules now that all fields, consts, and function signatures are known,
        // and backfill any generic instantiations created during signature or const resolution.
        for &(f_idx, sid, decl) in &decls.structs {
            self.activate_file(&file_imports, f_idx);
            self.resolve_struct_contracts(sid, decl);
        }
        for &(f_idx, eid, decl) in &decls.enums {
            self.activate_file(&file_imports, f_idx);
            self.resolve_enum_contracts(eid, decl);
        }
        self.propagate_instantiated_contracts();

        // Pass 2g: Check synchronized globals.
        for &(f_idx, gid, decl) in &decls.globals {
            self.activate_file(&file_imports, f_idx);
            all_globals.push(self.check_global_decl(gid, decl));
        }

        // Pass 3: Check function and method bodies (in callee-first order so `Result[T, _]`
        // error sets are populated before callers propagate or `switch` on them).
        let pkg_fns: Vec<_> = decls
            .free_fns
            .iter()
            .copied()
            .chain(method_ast.iter().copied())
            .collect();
        let order = super::error_sets::order_fns_for_body_check(&pkg_fns);
        let mut checked_slots: Vec<Option<HirFn>> = vec![None; pkg_fns.len()];
        for idx in order {
            let (f_idx, fid, decl) = pkg_fns[idx];
            self.activate_file(&file_imports, f_idx);
            checked_slots[idx] = Some(self.check_fn_body(fid, decl));
        }
        all_functions.extend(checked_slots.into_iter().flatten());

        // Pass 3b: Compile `test "name" { }` blocks only in `denim test` (root package).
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
        if self.errors.len() == errs_before {
            self.report_unused_private_items(
                pkg,
                is_test_build,
                &decls,
                &method_ast,
                &all_functions[fn_start..],
                &all_consts[const_start..],
                &all_globals[global_start..],
            );
        }
        if let Some(ref pkg_name) = pkg.name {
            let exports = self.build_exports(&decls);
            self.compiled_pkg_exports.insert(pkg_name.clone(), exports);
        }
    }

    fn begin_package(&mut self, pkg: &PackageInput) {
        self.struct_map.clear();
        self.enum_map.clear();
        self.type_map.clear();
        self.concept_map.clear();
        self.const_map.clear();
        self.global_map.clear();
        self.fn_map.clear();
        self.pkg_exports.clear();
        self.current_pkg = pkg.name.as_deref().map(sanitize_pkg_c_prefix);
        self.current_pkg_display = pkg.name.clone();
        if let (Some(own), Some(shown)) = (&self.current_pkg, &pkg.dep_alias) {
            self.shown_pkgs.insert(own.clone(), shown.clone());
        }
        self.current_pkg_is_root = pkg.is_root;
        self.current_pkg_deps = pkg.deps.clone();
        self.current_pkg_test_deps = pkg.test_deps.clone();
        self.active_int_width = pkg.int_width;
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

    fn process_std_pkg_use(
        &mut self,
        file_idx: usize,
        decl: &UseDecl,
        imports: &mut HashMap<String, PkgExports>,
        records: &mut Vec<UseRecord>,
        out_fns: &mut Vec<HirFn>,
    ) {
        let pkg_name = &decl.path[1].name;
        if pkg_name == "args" {
            self.errors.push(
                SemaError::new("`std.args` is now `std.cli`", decl.span)
                    .with_fix("run `denim fix`, which rewrites `use std.args` and `args.of`"),
            );
            insert_error_pkg(imports, pkg_name);
            return;
        }
        let Some(std_pkg) = StdPkg::from_name(pkg_name) else {
            self.errors.push(
                SemaError::new(
                    format!("unknown standard library package `std.{pkg_name}`"),
                    decl.span,
                )
                .with_fix("available built-in packages are `std.io`, `std.os`, `std.fs`, `std.proc`, `std.mem`, `std.sim`, `std.strings`, `std.path`, and `std.utf8`"),
            );
            insert_error_pkg(imports, pkg_name);
            return;
        };
        if imports.contains_key(std_pkg.name()) {
            return;
        }
        let mut exports = self.ensure_std_pkg_loaded(std_pkg, out_fns);
        let alias_span = decl.path.last().map(|id| id.span);
        exports.use_span = alias_span;
        if let Some(sp) = alias_span {
            // The whole `std.<pkg>` is the name, so the cursor may also be on `std`.
            self.record_def(Span::new(decl.path[0].span.start, sp.end), sp);
        }
        imports.insert(std_pkg.name().to_string(), exports);
        records.push(UseRecord {
            file_idx,
            name: std_pkg.name().to_string(),
            is_std: true,
            is_test_only_dep: false,
            span: decl.span,
        });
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
            self.process_std_pkg_use(file_idx, decl, imports, records, out_fns);
            return;
        }

        if decl.path.len() == 1 {
            let dep_name = &decl.path[0].name;
            if let Some(canonical) = pkg.deps.get(dep_name) {
                if imports.contains_key(dep_name) {
                    return;
                }
                if let Some(mut exports) = self.compiled_pkg_exports.get(canonical).cloned() {
                    let alias_span = decl.path.last().map(|id| id.span);
                    exports.use_span = alias_span;
                    if let Some(sp) = alias_span {
                        self.record_def(sp, sp);
                    }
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
                    && let Some(mut exports) = self.compiled_pkg_exports.get(canonical).cloned()
                {
                    let alias_span = decl.path.last().map(|id| id.span);
                    exports.use_span = alias_span;
                    if let Some(sp) = alias_span {
                        self.record_def(sp, sp);
                    }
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
                insert_error_pkg(imports, dep_name);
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
            insert_error_pkg(imports, dep_name);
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
        if let Some(last) = decl.path.last() {
            insert_error_pkg(imports, &last.name);
        }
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
            self.hints.push(
                SemaError::hint(format!("unused import `{display}`"), rec.span).with_safe_fix(
                    line_span,
                    "",
                    format!("removed unused `use {display}`"),
                ),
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
            is_unsafe: false,
            type_params: Vec::new(),
            is_generic_template: false,
            receiver: None,
            params: Vec::new(),
            return_type: ret_ty.clone(),
            return_rule: None,
            span: t.span,
        });

        let mut predecided: HashMap<Span, (Type, Span)> = HashMap::new();
        let mut decider_spans: Vec<Span> = Vec::new();
        let mut final_out = None;
        for pass in 0..8 {
            let err_len = self.errors.len();
            let hint_len = self.hints.len();
            let def_len = self.definitions.len();
            let mut ctx = FnContext::new(None, None, ret_ty.clone());
            ctx.predecided_locals = predecided.clone();
            ctx.decider_spans.clone_from(&decider_spans);
            let body = self.check_block(&t.body, &mut ctx, false);
            let changed =
                super::first_use::record_decided_locals(&ctx, &mut predecided, &mut decider_spans);
            if changed && pass + 1 < 8 {
                self.errors.truncate(err_len);
                self.hints.truncate(hint_len);
                self.definitions.truncate(def_len);
                continue;
            }
            self.finish_pending_locals(&ctx);
            self.annotate_decided_local_errors(err_len, &ctx);
            self.emit_redundant_decl_hints(&ctx);
            final_out = Some((ctx, body));
            break;
        }
        let (ctx, mut body) = final_out.expect("at least one pass");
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
        let dummy_decl = denim_syntax::ast::FnDecl {
            vis: Visibility::Private,
            is_unsafe: false,
            name: denim_syntax::ast::Ident {
                name: fn_name.clone(),
                span: t.name_span,
            },
            type_params: Vec::new(),
            receiver: None,
            params: Vec::new(),
            return_type: None,
            body: t.body.clone(),
            c_extern: None,
            span: t.span,
        };
        self.finalize_inferred_error_fn(&dummy_decl, &info);

        let hir_fn = HirFn {
            id: fid,
            vis: Visibility::Private,
            pkg: self.active_pkg_prefix(),
            owner: None,
            name: fn_name,
            is_unsafe: false,
            type_params: Vec::new(),
            is_generic_template: false,
            c_name: None,
            instantiated_from: None,
            receiver: None,
            params: Vec::new(),
            return_type: ret_ty,
            return_rule: None,
            top_stmt_count: 0,
            has_loop: false,
            locals: ctx.locals,
            body,
            int_width: self.active_int_width,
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
                    crate::hir_walk::collect_ast_block_idents(&t.body, &mut idents);
                }
            }
            if let Some(used) = self.file_used_pkgs.get_mut(f_idx) {
                used.extend(idents);
            }
        }
    }

    fn build_exports(&self, decls: &super::decls::CollectedDecls<'_>) -> PkgExports {
        let mut exports = PkgExports::default();
        for &(_, cid, decl) in &decls.concepts {
            if decl.vis == Visibility::Pub {
                exports.concepts.insert(decl.name.name.clone(), cid);
            } else {
                exports.private_names.insert(decl.name.name.clone());
            }
        }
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
        for &(_, decl) in &decls.types {
            if decl.vis == Visibility::Pub
                && let Some(td) = self.type_map.get(&decl.name.name)
            {
                exports.types.insert(decl.name.name.clone(), td.clone());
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

fn insert_error_pkg(imports: &mut HashMap<String, PkgExports>, name: &str) {
    imports
        .entry(name.to_string())
        .or_insert_with(|| PkgExports {
            is_error: true,
            ..Default::default()
        });
}
