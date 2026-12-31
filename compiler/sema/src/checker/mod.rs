//! Name resolution and bidirectional type checking.

mod access;
mod alloc_none;
mod authority;
mod binary;
mod bind_else;
mod builtin_methods;
mod c_extern;
mod calls;
mod claims;
mod closure;
mod coerce;
mod const_eval;
mod const_rules;
mod constructors;
mod context;
mod contracts;
mod control_flow;
mod cycles;
mod decls;
mod drop_clone_check;
mod drop_fn_values;
mod drop_self;
mod eq_check;
mod error_sets;
mod exhaustiveness;
mod expr;
mod first_use;
mod first_use_args;
mod fns;
mod format_check;
mod generics;
mod hash_check;
mod interp_purity;
mod lift;
mod literals;
mod methods;
mod mono;
mod no_zero;
mod oom_error;
mod packages;
mod patterns;
mod prelude_ops;
mod ptr;
mod purity;
mod raw_ptr;
mod renamed;
mod set_later;
mod std_fs;
mod std_pkgs;
mod stmt;
mod switch;
mod target_os;
pub use target_os::ListedOs;
mod types;
mod unused;

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{SourceFile, Visibility};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirConcept, HirDistinct, HirEnum, HirEnumVariant, HirModule, HirStruct, HirTypeParam,
};
use crate::std_lib::StdPkg;
use crate::types::{
    ConceptId, ConstId, DistinctId, EnumId, FnId, GlobalId, IntKind, StructId, Type, TypeOwner,
    TypeParamId,
};

pub use alloc_none::std_by_name_allocation;
pub use authority::{
    AllowedCaps, InferredCaps, PackageReport, c_function_caps, intrinsic_caps, std_caps_by_name,
};
use context::{ConstInfo, FnSigInfo, GlobalInfo, TypeDefInfo};
use error_sets::InferredErrInfo;
pub use packages::{PackageInput, WorkspaceOptions, check_workspace, check_workspace_with_options};
use std_pkgs::PkgExports;

/// Output of semantic analysis on a source file or multi-package workspace.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckResult {
    pub module: HirModule,
    pub errors: Vec<SemaError>,
    pub hints: Vec<SemaError>,
    pub pkg_reports: HashMap<String, PackageReport>,
    pub definitions: Vec<(Span, Span)>,
}

/// Parses and type-checks `source`, returning a typed HIR module and all errors in line order.
#[must_use]
pub fn check(source: &str) -> CheckResult {
    check_with_options(source, WorkspaceOptions::default())
}

/// Parses and type-checks a single source file with custom `WorkspaceOptions`
/// (e.g. `is_test_build: true` for `denim fix`).
#[must_use]
pub fn check_with_options(source: &str, options: WorkspaceOptions) -> CheckResult {
    let parsed = denim_syntax::parse(source);
    let mut errors: Vec<SemaError> = parsed.errors.into_iter().map(SemaError::from).collect();
    if !errors.is_empty() {
        errors.sort_by_key(|e| (e.span.start, e.span.end));
        return CheckResult {
            module: HirModule {
                type_concepts: Vec::new(),
                concepts: Vec::new(),
                type_params: Vec::new(),
                structs: Vec::new(),
                enums: Vec::new(),
                distincts: Vec::new(),
                type_alias_rules: HashMap::new(),
                consts: Vec::new(),
                globals: Vec::new(),
                functions: Vec::new(),
                tests: Vec::new(),
                entry_fn: None,
                pin_64_bit: false,
                unlisted_code: HashSet::new(),
                unsafe_sites: Vec::new(),
                c_externs: Vec::new(),
                c_calls: Vec::new(),
            },
            errors,
            hints: Vec::new(),
            pkg_reports: HashMap::new(),
            definitions: Vec::new(),
        };
    }
    let pkg = PackageInput {
        name: None,
        is_root: true,
        allowed: AllowedCaps::all(),
        dep_alias: None,
        dep_path: None,
        manifest_path: None,
        dep_line: None,
        deps: HashMap::new(),
        test_deps: HashMap::new(),
        int_width: crate::types::IntWidth::Portable32Or64,
        listed_os: ListedOs::ALL,
        files: vec![parsed.file],
    };
    check_workspace_with_options(source, &[pkg], options)
}

/// Sanitizes a package name into a C-safe identifier prefix (hyphens become `_`).
#[must_use]
pub fn sanitize_pkg_c_prefix(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        out.insert(0, 'p');
    }
    out
}

/// Type-checks an already-parsed AST `file` against `source`.
#[must_use]
pub fn check_ast(source: &str, file: &SourceFile) -> CheckResult {
    check_package_files(None, source, std::slice::from_ref(file))
}

/// Type-checks one flat package made of `files` (whose spans index into `source`).
///
/// When `pkg_name` is `Some`, all items defined by this package carry a sanitized package
/// prefix so C symbols are prefixed per package.
#[must_use]
pub fn check_package_files(
    pkg_name: Option<&str>,
    source: &str,
    files: &[SourceFile],
) -> CheckResult {
    let pkg = PackageInput {
        name: pkg_name.map(ToString::to_string),
        is_root: true,
        allowed: AllowedCaps::all(),
        dep_alias: None,
        dep_path: None,
        manifest_path: None,
        dep_line: None,
        deps: HashMap::new(),
        test_deps: HashMap::new(),
        int_width: crate::types::IntWidth::Portable32Or64,
        listed_os: ListedOs::ALL,
        files: files.to_vec(),
    };
    check_workspace(source, &[pkg])
}

/// Returns `"an"` when `word` starts with a spoken English vowel (e.g. `int`, `i32`, `Option`, `Env`),
/// otherwise `"a"` (`u8`..`u64` are read "you-eight").
pub(super) fn a_or_an(word: &str) -> &'static str {
    match word.as_bytes().first().copied() {
        Some(b'a' | b'e' | b'i' | b'o' | b'A' | b'E' | b'I' | b'O') => "an",
        _ => "a",
    }
}

struct Checker<'a> {
    source: &'a str,
    errors: Vec<SemaError>,
    hints: Vec<SemaError>,
    /// Set while checking arguments whose types decide a type parameter, so no variant's enum
    /// name is called redundant.
    suppress_variant_hint: bool,
    /// Calls such as `Map.new()` whose type arguments wait for the first use.
    undecided_calls: first_use_args::UndecidedCalls,
    /// How many `name: T` declarations were checked, so bodies without one skip the set-once check.
    set_later_decls: usize,
    /// The value of the top-level `const` or `mut` global being checked, and whether it is a
    /// `const`, so a hint there can show how to hold the value in a global.
    global_value: Option<(Span, bool)>,

    // Collected declarations
    concept_map: HashMap<String, ConceptId>,
    concept_defs: Vec<HirConcept>,
    concept_used_fns: HashSet<FnId>,
    used_concepts: HashSet<crate::types::ConceptId>,
    type_concepts: Vec<crate::hir::HirTypeConcept>,
    type_params: Vec<HirTypeParam>,
    active_type_params: Vec<HashMap<String, TypeParamId>>,
    struct_inst_cache: HashMap<(StructId, Vec<String>), StructId>,
    enum_inst_cache: HashMap<(EnumId, Vec<String>), EnumId>,

    struct_map: HashMap<String, StructId>,
    struct_names: Vec<String>,
    struct_defs: Vec<HirStruct>,

    enum_map: HashMap<String, EnumId>,
    enum_names: Vec<String>,
    enum_defs: Vec<HirEnum>,

    distinct_names: Vec<String>,
    distinct_defs: Vec<HirDistinct>,

    type_map: HashMap<String, TypeDefInfo>,

    const_map: HashMap<String, ConstId>,
    const_infos: Vec<ConstInfo>,

    global_map: HashMap<String, GlobalId>,
    global_infos: Vec<GlobalInfo>,

    fn_map: HashMap<String, FnId>,
    method_map: HashMap<(TypeOwner, String), FnId>,
    fn_sigs: Vec<FnSigInfo>,
    inferred_err_fns: HashMap<FnId, InferredErrInfo>,
    pending_never_calls: Vec<(Span, FnId)>,
    alloc_error_enum: Option<EnumId>,
    std_cache: HashMap<StdPkg, PkgExports>,
    std_offsets: HashMap<StdPkg, Vec<usize>>,
    std_sources: HashMap<StdPkg, Vec<(usize, String)>>,
    deferred_std_fns: Vec<crate::hir::HirFn>,
    deferred_std_consts: Vec<crate::hir::HirConst>,
    deferred_std_globals: Vec<crate::hir::HirGlobal>,
    defer_concept_bounds: bool,
    deferred_concept_checks: Vec<(crate::ConceptBound, Type, Span)>,
    compiled_pkg_exports: HashMap<String, PkgExports>,
    pkg_exports: HashMap<String, PkgExports>,
    checking_std_pkg: Option<StdPkg>,
    loading_core: bool,
    active_int_width: crate::types::IntWidth,
    /// Each package's systems from `targets`, by the prefix its functions carry.
    listed_os: HashMap<Option<String>, ListedOs>,
    unlisted_code: HashSet<Span>,
    current_pkg: Option<String>,
    current_pkg_display: Option<String>,
    current_pkg_is_root: bool,
    current_pkg_deps: HashMap<String, String>,
    current_pkg_test_deps: HashMap<String, String>,
    active_file_idx: usize,
    /// Where each file met so far starts in `source`, which holds all of them.
    file_starts: Vec<usize>,
    file_used_pkgs: Vec<HashSet<String>>,
    interp_part_spans: HashSet<Span>,
    definitions: Vec<(Span, Span)>,
    /// The C functions declared in facts files.
    c_externs: Vec<crate::hir::HirExtern>,
    /// The name each package is shown as, where that differs from its own (C packages).
    shown_pkgs: HashMap<String, String>,
    /// The `unsafe fn`s made for them, which source code calls.
    c_wrappers: HashSet<FnId>,
    /// How many `.den` files the std package being checked has; its facts files follow them.
    std_den_files: usize,
}

impl<'a> Checker<'a> {
    fn new(source: &'a str, current_pkg: Option<String>) -> Self {
        Self {
            source,
            errors: Vec::new(),
            hints: Vec::new(),
            concept_map: HashMap::new(),
            concept_defs: Vec::new(),
            concept_used_fns: HashSet::new(),
            used_concepts: HashSet::new(),
            type_concepts: Vec::new(),
            type_params: Vec::new(),
            active_type_params: Vec::new(),
            struct_inst_cache: HashMap::new(),
            enum_inst_cache: HashMap::new(),
            struct_map: HashMap::new(),
            struct_names: Vec::new(),
            struct_defs: Vec::new(),
            enum_map: HashMap::new(),
            enum_names: Vec::new(),
            enum_defs: Vec::new(),
            distinct_names: Vec::new(),
            distinct_defs: Vec::new(),
            type_map: HashMap::new(),
            const_map: HashMap::new(),
            const_infos: Vec::new(),
            global_map: HashMap::new(),
            global_infos: Vec::new(),
            fn_map: HashMap::new(),
            method_map: HashMap::new(),
            fn_sigs: Vec::new(),
            inferred_err_fns: HashMap::new(),
            pending_never_calls: Vec::new(),
            alloc_error_enum: None,
            std_cache: HashMap::new(),
            std_offsets: HashMap::new(),
            std_sources: HashMap::new(),
            deferred_std_fns: Vec::new(),
            deferred_std_consts: Vec::new(),
            deferred_std_globals: Vec::new(),
            defer_concept_bounds: false,
            deferred_concept_checks: Vec::new(),
            compiled_pkg_exports: HashMap::new(),
            pkg_exports: HashMap::new(),
            checking_std_pkg: None,
            loading_core: false,
            global_value: None,
            active_int_width: crate::types::IntWidth::Portable32Or64,
            listed_os: HashMap::new(),
            unlisted_code: HashSet::new(),
            current_pkg,
            current_pkg_display: None,
            current_pkg_is_root: true,
            current_pkg_deps: HashMap::new(),
            current_pkg_test_deps: HashMap::new(),
            active_file_idx: 0,
            file_starts: Vec::new(),
            file_used_pkgs: Vec::new(),
            interp_part_spans: HashSet::new(),
            definitions: Vec::new(),
            suppress_variant_hint: false,
            undecided_calls: first_use_args::UndecidedCalls::default(),
            set_later_decls: 0,
            c_externs: Vec::new(),
            shown_pkgs: HashMap::new(),
            c_wrappers: HashSet::new(),
            std_den_files: 0,
        }
    }

    pub(super) fn record_def(&mut self, use_span: Span, def_span: Span) {
        if use_span.start < use_span.end && def_span.start < def_span.end {
            self.definitions.push((use_span, def_span));
        }
    }

    pub(super) fn record_decl_self_defs(&mut self) {
        let mut spans = Vec::new();
        for s in &self.struct_defs {
            spans.push(s.span);
            for f in &s.fields {
                spans.push(f.span);
            }
        }
        for e in &self.enum_defs {
            if !e.is_error_set {
                spans.push(e.span);
                for v in &e.variants {
                    spans.push(v.span);
                }
            }
        }
        for d in &self.distinct_defs {
            spans.push(d.span);
        }
        for c in &self.const_infos {
            spans.push(c.span);
        }
        for g in &self.global_infos {
            spans.push(g.span);
        }
        for f in &self.fn_sigs {
            spans.push(f.span);
        }
        for sp in spans {
            self.record_def(sp, sp);
        }
    }

    pub(super) fn active_pkg_prefix(&self) -> Option<String> {
        self.checking_std_pkg
            .map(|p| p.c_prefix().to_string())
            .or_else(|| self.current_pkg.clone())
    }

    pub(super) fn mark_pkg_used(&mut self, name: &str) {
        if self.checking_std_pkg.is_none()
            && let Some(set) = self.file_used_pkgs.get_mut(self.active_file_idx)
        {
            set.insert(name.to_string());
        }
    }

    pub(super) fn mark_pkg_used_at(&mut self, name: &str, use_span: Span) {
        self.mark_pkg_used(name);
        if let Some(def_span) = self.pkg_exports.get(name).and_then(|e| e.use_span) {
            self.record_def(use_span, def_span);
        }
    }

    fn ensure_alloc_error_enum(&mut self) -> EnumId {
        if let Some(eid) = self.alloc_error_enum {
            self.enum_map.entry("AllocError".to_string()).or_insert(eid);
            return eid;
        }
        let id = EnumId(self.enum_defs.len());
        self.enum_map.insert("AllocError".to_string(), id);
        self.enum_names.push("AllocError".to_string());
        self.enum_defs.push(HirEnum {
            id,
            vis: Visibility::Pub,
            pkg: None,
            name: "AllocError".to_string(),
            type_params: Vec::new(),
            is_generic_template: false,
            c_name: None,
            template: None,
            variants: vec![HirEnumVariant {
                name: "OutOfMemory".to_string(),
                fields: Vec::new(),
                span: Span::new(0, 0),
            }],
            is_error_set: false,
            eq_fn: None,
            hash_fn: None,
            drop_fn: None,
            clone_fn: None,
            try_clone_fn: None,
            is_copy: true,
            needs_drop: false,
            span: Span::new(0, 0),
        });
        self.alloc_error_enum = Some(id);
        id
    }

    fn slice(&self, span: Span) -> &'a str {
        self.source.get(span.start..span.end).unwrap_or("")
    }

    fn type_name(&self, ty: &Type) -> String {
        ty.display(&self.struct_names, &self.enum_names, &self.distinct_names)
    }

    pub(super) fn type_name_in_scope(&self, ty: &Type) -> Option<String> {
        match ty {
            Type::Int(k) => Some(k.name().to_string()),
            Type::Float(k) => Some(k.name().to_string()),
            Type::Bool => Some("bool".to_string()),
            Type::String => Some("string".to_string()),
            Type::Void => Some("void".to_string()),
            Type::Never => Some("never".to_string()),
            Type::Cap(kind) => Some(kind.name().to_string()),
            Type::TypeParam { name, .. } => Some(name.clone()),
            Type::Error => None,
            Type::Array { len, elem } => Some(format!("[{len}]{}", self.type_name_in_scope(elem)?)),
            Type::View(elem) => Some(format!("[]{}", self.type_name_in_scope(elem)?)),
            Type::List(elem) => Some(format!("[..]{}", self.type_name_in_scope(elem)?)),
            Type::Ptr(inner) => Some(format!("Ptr[{}]", self.type_name_in_scope(inner)?)),
            Type::MutPtr(inner) => Some(format!("MutPtr[{}]", self.type_name_in_scope(inner)?)),
            Type::RawPtr(inner) => Some(format!("RawPtr[{}]", self.type_name_in_scope(inner)?)),
            Type::RawMutPtr(inner) => {
                Some(format!("RawMutPtr[{}]", self.type_name_in_scope(inner)?))
            }
            Type::Ref(inner) => Some(format!("ref {}", self.type_name_in_scope(inner)?)),
            Type::Weak(inner) => Some(format!("weak {}", self.type_name_in_scope(inner)?)),
            Type::Atomic(inner) => Some(format!("Atomic[{}]", self.type_name_in_scope(inner)?)),
            Type::Lock(inner) => Some(format!("Lock[{}]", self.type_name_in_scope(inner)?)),
            Type::Option(inner) => Some(format!("Option[{}]", self.type_name_in_scope(inner)?)),
            Type::Result { ok, err } => Some(format!(
                "Result[{}, {}]",
                self.type_name_in_scope(ok)?,
                self.type_name_in_scope(err)?
            )),
            Type::Fn {
                is_mut,
                params,
                ret,
            } => {
                let fn_prefix = if *is_mut { "mut fn" } else { "fn" };
                let mut ps = Vec::with_capacity(params.len());
                for p in params {
                    let prefix = match p.mode {
                        denim_syntax::ast::ParamMode::Read => "",
                        denim_syntax::ast::ParamMode::Mut => "mut ",
                        denim_syntax::ast::ParamMode::Own => "own ",
                    };
                    ps.push(format!("{prefix}{}", self.type_name_in_scope(&p.ty)?));
                }
                if matches!(ret.peel_alias(), Type::Void) {
                    Some(format!("{fn_prefix}({})", ps.join(", ")))
                } else {
                    Some(format!(
                        "{fn_prefix}({}) -> {}",
                        ps.join(", "),
                        self.type_name_in_scope(ret)?
                    ))
                }
            }
            Type::Alias { name, .. } => {
                if self.type_map.contains_key(name) || name.contains('.') {
                    return Some(name.clone());
                }
                let mut pkgs: Vec<&String> = self.pkg_exports.keys().collect();
                pkgs.sort();
                for pkg in pkgs {
                    if let Some(exp) = self.pkg_exports.get(pkg) {
                        if exp.types.contains_key(name) {
                            return Some(format!("{pkg}.{name}"));
                        }
                        if let Some((tname, _)) =
                            exp.types.iter().find(|(_, td)| td.display_name == *name)
                        {
                            return Some(format!("{pkg}.{tname}"));
                        }
                    }
                }
                Some(name.clone())
            }
            Type::Distinct(did) => {
                if let Some((name, _)) = self
                    .type_map
                    .iter()
                    .find(|(_, td)| td.distinct_id == Some(*did))
                {
                    return Some(name.clone());
                }
                let mut pkgs: Vec<&String> = self.pkg_exports.keys().collect();
                pkgs.sort();
                for pkg in pkgs {
                    if let Some(exp) = self.pkg_exports.get(pkg)
                        && let Some((name, _)) = exp
                            .types
                            .iter()
                            .find(|(_, td)| td.distinct_id == Some(*did))
                    {
                        return Some(format!("{pkg}.{name}"));
                    }
                }
                self.distinct_names.get(did.0).cloned()
            }
            Type::Struct(sid) => {
                let sdef = self.struct_defs.get(sid.0)?;
                if let Some((tmpl_id, ref type_args)) = sdef.template {
                    let base = self.struct_base_name_in_scope(tmpl_id)?;
                    let mut args = Vec::with_capacity(type_args.len());
                    for arg in type_args {
                        args.push(self.type_name_in_scope(arg)?);
                    }
                    Some(format!("{base}[{}]", args.join(", ")))
                } else {
                    self.struct_base_name_in_scope(*sid)
                }
            }
            Type::Enum(eid) => {
                let edef = self.enum_defs.get(eid.0)?;
                if edef.is_error_set {
                    return None;
                }
                if let Some((tmpl_id, ref type_args)) = edef.template {
                    let base = self.enum_base_name_in_scope(tmpl_id)?;
                    let mut args = Vec::with_capacity(type_args.len());
                    for arg in type_args {
                        args.push(self.type_name_in_scope(arg)?);
                    }
                    Some(format!("{base}[{}]", args.join(", ")))
                } else {
                    self.enum_base_name_in_scope(*eid)
                }
            }
        }
    }

    fn struct_base_name_in_scope(&self, sid: StructId) -> Option<String> {
        let sdef = self.struct_defs.get(sid.0)?;
        if self.struct_map.get(&sdef.name) == Some(&sid) {
            return Some(sdef.name.clone());
        }
        if self
            .std_cache
            .get(&StdPkg::Core)
            .and_then(|c| c.structs.get(&sdef.name))
            == Some(&sid)
        {
            return Some(sdef.name.clone());
        }
        let mut pkgs: Vec<&String> = self.pkg_exports.keys().collect();
        pkgs.sort();
        for pkg in pkgs {
            if let Some(exp) = self.pkg_exports.get(pkg)
                && let Some((name, _)) = exp.structs.iter().find(|(_, id)| **id == sid)
            {
                return Some(format!("{pkg}.{name}"));
            }
        }
        Some(sdef.name.clone())
    }

    fn enum_base_name_in_scope(&self, eid: EnumId) -> Option<String> {
        let edef = self.enum_defs.get(eid.0)?;
        if self.enum_map.get(&edef.name) == Some(&eid) {
            return Some(edef.name.clone());
        }
        if self
            .std_cache
            .get(&StdPkg::Core)
            .and_then(|c| c.enums.get(&edef.name))
            == Some(&eid)
        {
            return Some(edef.name.clone());
        }
        let mut pkgs: Vec<&String> = self.pkg_exports.keys().collect();
        pkgs.sort();
        for pkg in pkgs {
            if let Some(exp) = self.pkg_exports.get(pkg)
                && let Some((name, _)) = exp.enums.iter().find(|(_, id)| **id == eid)
            {
                return Some(format!("{pkg}.{name}"));
            }
        }
        Some(edef.name.clone())
    }

    /// Peels both transparent aliases and `distinct` wrappers to the concrete representation type.
    pub(super) fn peel_distinct<'t>(&'t self, ty: &'t Type) -> &'t Type {
        let peeled = ty.peel_alias();
        if let Type::Distinct(did) = peeled
            && let Some(d) = self.distinct_defs.get(did.0)
        {
            return d.repr_ty.peel_alias();
        }
        peeled
    }

    /// Returns the underlying `IntKind` for plain integers, aliases of integers, and `distinct` integers.
    pub(super) fn underlying_int_kind(&self, ty: &Type) -> Option<IntKind> {
        self.peel_distinct(ty).as_int()
    }

    /// Returns `Some(did)` if `ty` (after peeling transparent aliases) is a `distinct` type.
    pub(super) fn distinct_id_of(&self, ty: &Type) -> Option<DistinctId> {
        match ty.peel_alias() {
            Type::Distinct(did) => Some(*did),
            _ => None,
        }
    }

    fn owner_type(owner: TypeOwner) -> Type {
        match owner {
            TypeOwner::Struct(sid) => Type::Struct(sid),
            TypeOwner::Enum(eid) => Type::Enum(eid),
            TypeOwner::Distinct(did) => Type::Distinct(did),
            TypeOwner::BuiltinString => Type::String,
            TypeOwner::BuiltinAlloc => Type::Cap(crate::types::CapKind::Alloc),
            TypeOwner::BuiltinBytes => Type::View(Box::new(Type::Int(IntKind::U8))),
            TypeOwner::BuiltinInt(k) => Type::Int(k),
        }
    }
}
