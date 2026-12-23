//! Lexer, parser, AST and formatter for Denim.

pub mod ast;
pub mod fmt;
mod fmt_layout;
pub mod impl_fix;
pub mod lexer;
pub mod parser;
pub mod render;
pub mod source_map;
pub mod span;
pub mod std_cli_fix;
pub mod token;

pub use fmt::format_source;
pub use lexer::{LexResult, lex};
pub use parser::{
    MAX_NESTING_DEPTH, ParseResult, parse, parse_facts_with_offset, parse_with_offset,
};
pub use render::{
    ansi, diff_fix_parts, render_error, render_error_colored, render_error_short,
    render_error_short_colored, render_errors, render_errors_colored, render_errors_short,
    render_errors_short_colored,
};
pub use source_map::{SourceEntry, SourceMap};
pub use span::{DiagnosticKind, Fix, FixTarget, NoteTag, Span, SyntaxError, TaggedNote};
pub use token::{Token, TokenKind, is_builtin_type_name};

#[cfg(test)]
mod tests;
