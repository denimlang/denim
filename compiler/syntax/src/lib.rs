//! Lexer, parser, AST and formatter for proto-lang.

pub mod ast;
pub mod lexer;
pub mod parser;
pub mod span;
pub mod token;

pub use lexer::{LexResult, lex};
pub use parser::{MAX_NESTING_DEPTH, ParseResult, parse};
pub use span::{DiagnosticKind, Span, SyntaxError, render_error, render_errors};
pub use token::{Token, TokenKind};

#[cfg(test)]
mod tests;
