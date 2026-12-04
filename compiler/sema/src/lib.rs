//! Names, types, generics and the typed HIR.

pub mod checker;
pub mod diagnostic;
pub mod hir;
pub mod std_lib;
pub mod types;

pub use checker::{CheckResult, check, check_ast};
pub use diagnostic::{
    SemaError, render_error, render_error_short, render_errors, render_errors_short,
};
pub use hir::{HirModule, is_copy_type, is_view_struct, is_view_type, type_needs_drop};
pub use proto_syntax::{DiagnosticKind, Span};
pub use proto_syntax::ast::{AssignOp, BinaryOp, ParamMode, UnaryOp};
pub use types::{
    CapKind, ConstId, EnumId, FnId, FnParamType, GlobalId, IntKind, LocalId, StdIntrinsic,
    StructId, Type, TypeOwner,
};

#[cfg(test)]
mod tests;
