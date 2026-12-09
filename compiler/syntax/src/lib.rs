//! Lexer, parser, AST and formatter for proto-lang.

pub mod ast;
pub mod fmt;
pub mod lexer;
pub mod parser;
pub mod render;
pub mod source_map;
pub mod span;
pub mod token;

pub use fmt::format_source;
pub use lexer::{LexResult, lex};
pub use parser::{MAX_NESTING_DEPTH, ParseResult, parse, parse_with_offset};
pub use render::{render_error, render_error_short, render_errors, render_errors_short};
pub use source_map::{SourceEntry, SourceMap};
pub use span::{DiagnosticKind, Fix, FixTarget, NoteTag, Span, SyntaxError, TaggedNote};
pub use token::{Token, TokenKind};

#[cfg(test)]
mod tests;
