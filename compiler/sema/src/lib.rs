//! Names, types, generics and the typed HIR.

pub mod checker;
pub mod diagnostic;
pub mod hir;
pub mod types;

pub use checker::{CheckResult, check, check_ast};
pub use diagnostic::{SemaError, render_error, render_errors};
pub use hir::HirModule;
pub use proto_syntax::{DiagnosticKind, Span};
pub use proto_syntax::ast::{AssignOp, BinaryOp, UnaryOp};
pub use types::{ConstId, EnumId, FnId, IntKind, LocalId, StructId, Type, TypeOwner};

#[cfg(test)]
mod tests;
