//! Lexer, parser, AST and formatter for proto-lang.

pub mod ast;
pub mod fmt;
pub mod lexer;
pub mod parser;
pub mod render;
pub mod span;
pub mod token;

pub use fmt::format_source;
pub use lexer::{LexResult, lex};
pub use parser::{MAX_NESTING_DEPTH, ParseResult, parse};
pub use render::{render_error, render_error_short, render_errors, render_errors_short};
pub use span::{CodeFix, DiagnosticKind, SafeFix, Span, SyntaxError};
pub use token::{Token, TokenKind};

#[cfg(test)]
mod tests;
