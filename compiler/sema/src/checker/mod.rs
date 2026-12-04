//! Name resolution and bidirectional type checking.

mod access;
mod alloc_none;
mod binary;
mod builtin_methods;
mod calls;
mod closure;
mod coerce;
mod const_eval;
mod context;
mod control_flow;
mod cycles;
mod decls;
mod exhaustiveness;
mod expr;
mod fns;
mod literals;
mod methods;
mod no_zero;
mod patterns;
mod prelude_ops;
mod purity;
mod std_pkgs;
mod stmt;
mod switch;
mod types;

use std::collections::{HashMap, HashSet};

use proto_syntax::Span;
use proto_syntax::ast::{SourceFile, Visibility};

use crate::diagnostic::SemaError;
use crate::hir::{HirEnum, HirEnumVariant, HirModule, HirStruct};
use crate::std_lib::StdPkg;
use crate::types::{ConstId, EnumId, FnId, GlobalId, StructId, Type, TypeOwner};

use context::{ConstInfo, FnSigInfo, GlobalInfo};
use std_pkgs::PkgExports;

/// Output of semantic analysis on a source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckResult {
    pub module: HirModule,
    pub errors: Vec<SemaError>,
}

/// Parses and type-checks `source`, returning a typed HIR module and all errors in line order.
#[must_use]
pub fn check(source: &str) -> CheckResult {
    let parsed = proto_syntax::parse(source);
    let mut errors: Vec<SemaError> = parsed.errors.into_iter().map(SemaError::from).collect();
    if !errors.is_empty() {
        errors.sort_by_key(|e| (e.span.start, e.span.end));
        return CheckResult {
            module: HirModule {
                structs: Vec::new(),
                enums: Vec::new(),
                consts: Vec::new(),
                globals: Vec::new(),
                functions: Vec::new(),
            },
            errors,
        };
    }
    check_ast(source, &parsed.file)
}

/// Type-checks an already-parsed AST `file` against `source`.
#[must_use]
pub fn check_ast(source: &str, file: &SourceFile) -> CheckResult {
    let mut checker = Checker::new(source);
    let module = checker.check_file(file);
    checker.errors.sort_by_key(|e| (e.span.start, e.span.end));
    CheckResult {
        module,
        errors: checker.errors,
    }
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

    // Collected declarations
    struct_map: HashMap<String, StructId>,
    struct_names: Vec<String>,
    struct_defs: Vec<HirStruct>,

    enum_map: HashMap<String, EnumId>,
    enum_names: Vec<String>,
    enum_defs: Vec<HirEnum>,

    const_map: HashMap<String, ConstId>,
    const_infos: Vec<ConstInfo>,

    global_map: HashMap<String, GlobalId>,
    global_infos: Vec<GlobalInfo>,

    fn_map: HashMap<String, FnId>,
    method_map: HashMap<(TypeOwner, String), FnId>,
    fn_sigs: Vec<FnSigInfo>,
    alloc_error_enum: Option<EnumId>,
    imported_pkgs: HashMap<String, StdPkg>,
    imported_pkg_decls: Vec<(String, Span)>,
    used_pkgs: HashSet<String>,
    pkg_exports: HashMap<String, PkgExports>,
    checking_std_pkg: Option<StdPkg>,
}

impl<'a> Checker<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            errors: Vec::new(),
            struct_map: HashMap::new(),
            struct_names: Vec::new(),
            struct_defs: Vec::new(),
            enum_map: HashMap::new(),
            enum_names: Vec::new(),
            enum_defs: Vec::new(),
            const_map: HashMap::new(),
            const_infos: Vec::new(),
            global_map: HashMap::new(),
            global_infos: Vec::new(),
            fn_map: HashMap::new(),
            method_map: HashMap::new(),
            fn_sigs: Vec::new(),
            alloc_error_enum: None,
            imported_pkgs: HashMap::new(),
            imported_pkg_decls: Vec::new(),
            used_pkgs: HashSet::new(),
            pkg_exports: HashMap::new(),
            checking_std_pkg: None,
        }
    }

    pub(super) fn mark_pkg_used(&mut self, name: &str) {
        if self.checking_std_pkg.is_none() {
            self.used_pkgs.insert(name.to_string());
        }
    }

    fn ensure_alloc_error_enum(&mut self) -> EnumId {
        if let Some(eid) = self.alloc_error_enum {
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
            variants: vec![HirEnumVariant {
                name: "OutOfMemory".to_string(),
                fields: Vec::new(),
                span: Span::new(0, 0),
            }],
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
        ty.display(&self.struct_names, &self.enum_names)
    }

    fn owner_type(owner: TypeOwner) -> Type {
        match owner {
            TypeOwner::Struct(sid) => Type::Struct(sid),
            TypeOwner::Enum(eid) => Type::Enum(eid),
        }
    }
}
