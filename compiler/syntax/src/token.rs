//! Token definitions for M1 syntax (with all `principles.md` keywords reserved).

use crate::span::Span;

/// A single lexical token with its source span.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

impl Token {
    /// Creates a token with the given kind and span.
    #[must_use]
    pub const fn new(kind: TokenKind, span: Span) -> Self {
        Self { kind, span }
    }
}

/// All token kinds recognized by the lexer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Active M1/M2 keywords
    Fn,
    Struct,
    Enum,
    Const,
    Pub,
    Mut,
    If,
    Then,
    Else,
    For,
    In,
    Switch,
    Case,
    Default,
    Or,
    Return,
    Break,
    Continue,
    True,
    False,
    SelfKw,

    // Reserved keywords from principles.md (for later milestones)
    Own,
    Use,
    With,
    Defer,
    Unsafe,
    Type,

    // Identifiers and literals
    Ident(String),
    IntLit(u128),
    /// Decimal float literal with `_` separators removed (`1.5`, `1e-9`, `2.5e3`).
    FloatLit(String),
    /// Single-byte ASCII or `\xHH` character literal (`'a'`, `'\n'`, `'\x7f'`).
    CharLit(u8),
    StringLit(String),
    /// Opening segment of an interpolated string, from `"` up to the first `{`.
    InterpStart(String),
    /// Middle segment of an interpolated string, from `}` up to the next `{`.
    InterpMid(String),
    /// Closing segment of an interpolated string, from `}` up to `"`.
    InterpEnd(String),
    /// Format spec `:spec` directly inside `{expr:spec}` (stores text after `:`).
    FmtSpec(String),

    // Arithmetic operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    /// `++` recognized so the parser can give a helpful `fix: write i += 1` error.
    PlusPlus,

    // Bitwise operators
    Amp,
    Pipe,
    Caret,
    Tilde,
    Shl,
    Shr,

    // Boolean operators
    AmpAmp,
    PipePipe,
    Bang,

    // Comparison operators
    EqEq,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,

    // Declaration and assignment operators
    ColonEq,
    Eq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    ShlEq,
    ShrEq,

    // Range operators
    DotDot,
    DotDotEq,

    // Punctuation and delimiters
    Arrow,
    FatArrow,
    Dot,
    Comma,
    Colon,
    Question,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,

    // Statement terminator (Go's newline rule) and end of input
    Newline,
    Eof,
}

impl TokenKind {
    /// Returns whether a line break after this token ends a statement (Go's rule).
    #[must_use]
    pub const fn can_end_statement(&self) -> bool {
        matches!(
            self,
            Self::Ident(_)
                | Self::IntLit(_)
                | Self::FloatLit(_)
                | Self::CharLit(_)
                | Self::StringLit(_)
                | Self::InterpEnd(_)
                | Self::True
                | Self::False
                | Self::SelfKw
                | Self::Return
                | Self::Break
                | Self::Continue
                | Self::PlusPlus
                | Self::Question
                | Self::RParen
                | Self::RBracket
                | Self::RBrace
        )
    }

    /// Maps an identifier string to a keyword token kind, if it is one.
    #[must_use]
    pub fn keyword_from_str(s: &str) -> Option<Self> {
        match s {
            "fn" => Some(Self::Fn),
            "struct" => Some(Self::Struct),
            "const" => Some(Self::Const),
            "pub" => Some(Self::Pub),
            "mut" => Some(Self::Mut),
            "if" => Some(Self::If),
            "then" => Some(Self::Then),
            "else" => Some(Self::Else),
            "for" => Some(Self::For),
            "in" => Some(Self::In),
            "return" => Some(Self::Return),
            "break" => Some(Self::Break),
            "continue" => Some(Self::Continue),
            "true" => Some(Self::True),
            "false" => Some(Self::False),
            "self" => Some(Self::SelfKw),
            "switch" => Some(Self::Switch),
            "case" => Some(Self::Case),
            "default" => Some(Self::Default),
            "or" => Some(Self::Or),
            "own" => Some(Self::Own),
            "use" => Some(Self::Use),
            "with" => Some(Self::With),
            "defer" => Some(Self::Defer),
            "unsafe" => Some(Self::Unsafe),
            "enum" => Some(Self::Enum),
            "type" => Some(Self::Type),
            _ => None,
        }
    }
}

/// Returns whether `name` is a built-in type name.
#[must_use]
pub fn is_builtin_type_name(name: &str) -> bool {
    matches!(
        name,
        "int"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "w8"
            | "w16"
            | "w32"
            | "w64"
            | "c_char"
            | "c_int"
            | "c_uint"
            | "c_long"
            | "c_ulong"
            | "c_size"
            | "c_ssize"
            | "f32"
            | "f64"
            | "bool"
            | "string"
            | "void"
            | "Option"
            | "Result"
            | "Atomic"
            | "Lock"
            | "Ptr"
            | "MutPtr"
            | "RawPtr"
            | "RawMutPtr"
            | "AllocError"
            | "Fs"
            | "Net"
            | "Proc"
            | "Vars"
            | "Clock"
            | "Random"
            | "Alloc"
    )
}
