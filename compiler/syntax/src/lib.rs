//! Lexer, parser, AST and formatter for proto-lang.

pub mod ast;
pub mod fmt;
pub mod lexer;
pub mod parser;
pub mod span;
pub mod token;

pub use fmt::format_source;
pub use lexer::{LexResult, lex};
pub use parser::{MAX_NESTING_DEPTH, ParseResult, parse};
pub use span::{DiagnosticKind, SafeFix, Span, SyntaxError, render_error, render_errors};
pub use token::{Token, TokenKind};

#[cfg(test)]
mod tests;
