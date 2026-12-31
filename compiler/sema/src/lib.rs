//! Names, types, generics and the typed HIR.

pub mod checker;
pub mod diagnostic;
pub mod hir;
pub mod hir_walk;
pub mod std_lib;
pub mod types;

pub use checker::{
    AllowedCaps, CheckResult, InferredCaps, ListedOs, PackageInput, PackageReport,
    WorkspaceOptions, check, check_ast, check_package_files, check_with_options, check_workspace,
    check_workspace_with_options, sanitize_pkg_c_prefix,
};
pub use checker::{c_function_caps, intrinsic_caps, std_by_name_allocation, std_caps_by_name};
pub use denim_syntax::ast::{
    AssignOp, BinaryOp, FormatAlign, FormatRadix, FormatSpec, ParamMode, UnaryOp, Visibility,
};
pub use denim_syntax::{DiagnosticKind, Span};
pub use diagnostic::{
    SemaError, render_error, render_error_short, render_errors, render_errors_short,
};
pub use hir::{
    HirCCall, HirConcept, HirConceptMethod, HirDistinct, HirExtern, HirInstantiation, HirModule,
    HirTypeParam, is_copy_type, is_view_struct, is_view_type, type_needs_drop,
};
pub use std_lib::{StdCLib, StdPkg, StdValueIntrinsic};
pub use types::{
    CapKind, ConceptBound, ConceptId, ConstId, DistinctId, EnumId, FloatKind, FnId, FnParamType,
    GlobalId, IntKind, IntWidth, LocalId, StdIntrinsic, StructId, Type, TypeOwner, TypeParamId,
};

#[cfg(test)]
mod tests;
