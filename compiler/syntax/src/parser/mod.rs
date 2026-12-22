//! Hand-written recursive-descent and Pratt parser for M1 syntax.

mod bitwise;
mod errors;
mod expr;
mod facts;
mod items;
mod literals;
mod patterns;
mod stmts;
mod switch;
mod types;

use std::borrow::Cow;

use crate::ast::{Ident, SourceFile};
use crate::lexer::lex;
use crate::span::{Span, SyntaxError};
use crate::token::{Token, TokenKind};

/// Maximum nesting depth for expressions, types, and blocks to prevent stack overflow.
/// C requires at least 127 nested blocks; 256 leaves ample headroom while staying safe in debug builds.
pub const MAX_NESTING_DEPTH: usize = 256;

/// Output of parsing a source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseResult {
    pub file: SourceFile,
    pub errors: Vec<SyntaxError>,
}

/// Lexes and parses `source` into an AST, returning all errors sorted by source position.
#[must_use]
pub fn parse(source: &str) -> ParseResult {
    parse_with_offset(source, 0)
}

/// Lexes and parses `source`, shifting every token, AST node, and diagnostic span by `base_offset`
/// so multiple files can share one `SourceMap`.
#[must_use]
pub fn parse_with_offset(source: &str, base_offset: usize) -> ParseResult {
    let mut lexed = lex(source);
    if base_offset > 0 {
        for tok in &mut lexed.tokens {
            tok.span = Span::new(tok.span.start + base_offset, tok.span.end + base_offset);
        }
        for err in &mut lexed.errors {
            shift_error_spans(err, base_offset);
        }
    }
    let mut parser = Parser::new(source, base_offset, lexed.tokens, lexed.errors);
    let file = parser.parse_source_file();
    parser.errors.sort_by_key(|e| (e.span.start, e.span.end));
    ParseResult {
        file,
        errors: parser.errors,
    }
}

/// Parses a facts file (`facts/*.facts`): `extern fn` lines and nothing else.
#[must_use]
pub fn parse_facts_with_offset(source: &str, base_offset: usize) -> ParseResult {
    let mut lexed = lex(source);
    if base_offset > 0 {
        for tok in &mut lexed.tokens {
            tok.span = Span::new(tok.span.start + base_offset, tok.span.end + base_offset);
        }
        for err in &mut lexed.errors {
            shift_error_spans(err, base_offset);
        }
    }
    let mut parser = Parser::new(source, base_offset, lexed.tokens, lexed.errors);
    let file = parser.parse_facts_file();
    parser.errors.sort_by_key(|e| (e.span.start, e.span.end));
    ParseResult {
        file,
        errors: parser.errors,
    }
}

fn shift_error_spans(err: &mut SyntaxError, offset: usize) {
    err.span = Span::new(err.span.start + offset, err.span.end + offset);
    for (sp, _) in &mut err.secondary {
        *sp = Span::new(sp.start + offset, sp.end + offset);
    }
    if let Some(f) = &mut err.fix {
        match &mut f.target {
            crate::span::FixTarget::SameLine(sp)
            | crate::span::FixTarget::Line { span: sp, .. } => {
                *sp = Span::new(sp.start + offset, sp.end + offset);
            }
            crate::span::FixTarget::File { .. } => {}
        }
    }
}

struct Parser<'a> {
    source: &'a str,
    base_offset: usize,
    tokens: Vec<Token>,
    pos: usize,
    errors: Vec<SyntaxError>,
    depth: usize,
    depth_exceeded: bool,
    aborted_by_unclosed: bool,
}

impl<'a> Parser<'a> {
    fn new(
        source: &'a str,
        base_offset: usize,
        tokens: Vec<Token>,
        errors: Vec<SyntaxError>,
    ) -> Self {
        Self {
            source,
            base_offset,
            tokens,
            pos: 0,
            errors,
            depth: 0,
            depth_exceeded: false,
            aborted_by_unclosed: false,
        }
    }

    fn slice(&self, span: Span) -> &'a str {
        let start = span.start.saturating_sub(self.base_offset);
        let end = span.end.saturating_sub(self.base_offset);
        self.source.get(start..end).unwrap_or("")
    }

    fn has_newline_between(&self, prev_end: usize, next_start: usize) -> bool {
        let lo = prev_end.saturating_sub(self.base_offset);
        let hi = next_start.saturating_sub(self.base_offset);
        if lo > hi || hi > self.source.len() {
            return false;
        }
        self.source[lo..hi].contains(['\n', '\r'])
    }

    fn current(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("token stream always ends in Eof"))
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.current().kind
    }

    fn peek_kind_at(&self, offset: usize) -> &TokenKind {
        self.tokens
            .get(self.pos + offset)
            .map_or(&TokenKind::Eof, |t| &t.kind)
    }

    fn at(&self, kind: &TokenKind) -> bool {
        self.peek_kind() == kind
    }

    fn at_eof(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Eof)
    }

    fn at_item_start(&self) -> bool {
        let is_concept = matches!(self.peek_kind(), TokenKind::Ident(s) if s == "concept")
            && matches!(self.peek_kind_at(1), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(2), TokenKind::LBrace);
        let is_unsafe_fn = matches!(self.peek_kind(), TokenKind::Unsafe)
            && matches!(self.peek_kind_at(1), TokenKind::Fn);
        is_concept
            || is_unsafe_fn
            || (matches!(
                self.peek_kind(),
                TokenKind::Use
                    | TokenKind::Pub
                    | TokenKind::Fn
                    | TokenKind::Struct
                    | TokenKind::Enum
                    | TokenKind::Const
                    | TokenKind::Type
            ) && !matches!(self.peek_kind_at(1), TokenKind::ColonEq | TokenKind::Eq))
    }

    fn advance(&mut self) -> Token {
        let tok = self.current().clone();
        if !matches!(tok.kind, TokenKind::Eof) {
            self.pos += 1;
        }
        tok
    }

    fn advance_span(&mut self) -> Span {
        let span = self.current().span;
        if !self.at_eof() {
            self.pos += 1;
        }
        span
    }

    fn eat_span(&mut self, kind: &TokenKind) -> Option<Span> {
        if self.at(kind) {
            Some(self.advance_span())
        } else {
            None
        }
    }

    fn push_error(&mut self, err: SyntaxError) {
        if !self.depth_exceeded {
            self.errors.push(err);
        }
    }

    fn enter_nesting(&mut self, span: Span) -> bool {
        if self.depth_exceeded {
            return false;
        }
        if self.depth >= MAX_NESTING_DEPTH {
            self.err_nesting_too_deep(span);
            return false;
        }
        self.depth += 1;
        true
    }

    fn leave_nesting(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn expect(&mut self, kind: &TokenKind, expected_desc: &str) -> Option<Span> {
        if self.at(kind) {
            Some(self.advance_span())
        } else {
            self.err_expected(expected_desc);
            None
        }
    }

    fn expect_closing(
        &mut self,
        kind: &TokenKind,
        opener_desc: &str,
        closer_desc: &str,
        open_span: Span,
        open_label: &str,
    ) -> Option<Span> {
        if self.at(kind) {
            Some(self.advance_span())
        } else {
            self.err_unclosed(opener_desc, closer_desc, open_span, open_label);
            None
        }
    }

    fn expect_ident(&mut self, context: &str) -> Option<Ident> {
        match self.peek_kind() {
            TokenKind::Ident(_) => {
                let tok = self.advance();
                if let TokenKind::Ident(name) = tok.kind {
                    Some(Ident::new(name, tok.span))
                } else {
                    unreachable!()
                }
            }
            kind if is_reserved_keyword(kind) => {
                self.err_reserved_ident(context);
                None
            }
            _ => {
                self.err_expected(context);
                None
            }
        }
    }

    fn skip_newlines(&mut self) {
        while self.at(&TokenKind::Newline) {
            self.pos += 1;
        }
    }

    fn sync_to_statement_end(&mut self) {
        let mut brace_depth = 0usize;
        while !self.at_eof() {
            match self.peek_kind() {
                TokenKind::LBrace => {
                    brace_depth += 1;
                    self.pos += 1;
                }
                TokenKind::RBrace => {
                    if brace_depth == 0 {
                        break;
                    }
                    brace_depth -= 1;
                    self.pos += 1;
                    if brace_depth == 0 {
                        break;
                    }
                }
                TokenKind::Newline if brace_depth == 0 => break,
                TokenKind::Pub
                | TokenKind::Fn
                | TokenKind::Struct
                | TokenKind::Enum
                | TokenKind::Const
                | TokenKind::Type
                    if brace_depth == 0 =>
                {
                    break;
                }
                _ => self.pos += 1,
            }
        }
    }

    fn sync_to_switch_case(&mut self) {
        let mut brace_depth = 0usize;
        while !self.at_eof() {
            match self.peek_kind() {
                TokenKind::LBrace => {
                    brace_depth += 1;
                    self.pos += 1;
                }
                TokenKind::RBrace => {
                    if brace_depth == 0 {
                        break;
                    }
                    brace_depth -= 1;
                    self.pos += 1;
                }
                TokenKind::Case | TokenKind::Default if brace_depth == 0 => break,
                _ if brace_depth == 0 && self.at_item_start() => break,
                _ => self.pos += 1,
            }
        }
    }

    fn sync_to_item(&mut self) {
        while !self.at_item_start() && !self.at_eof() {
            self.pos += 1;
        }
    }

    fn skip_balanced_braces(&mut self) {
        if !self.at(&TokenKind::LBrace) {
            return;
        }
        let mut depth = 0usize;
        while !self.at_eof() {
            match self.peek_kind() {
                TokenKind::LBrace => {
                    depth += 1;
                    self.pos += 1;
                }
                TokenKind::RBrace => {
                    self.pos += 1;
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        break;
                    }
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
    }
}

const fn is_reserved_keyword(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Or
            | TokenKind::Own
            | TokenKind::Use
            | TokenKind::With
            | TokenKind::Unsafe
            | TokenKind::Enum
            | TokenKind::Type
    )
}

const fn can_start_type(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Ident(_) | TokenKind::LBracket | TokenKind::Fn
    )
}

/// Whether a value may end right before `kind`, so a type there was written as a value.
const fn ends_value(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Newline
            | TokenKind::Eof
            | TokenKind::Comma
            | TokenKind::RParen
            | TokenKind::RBracket
            | TokenKind::RBrace
    )
}

const fn can_start_expr(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::IntLit(_)
            | TokenKind::FloatLit(_)
            | TokenKind::CharLit(_)
            | TokenKind::True
            | TokenKind::False
            | TokenKind::StringLit(_)
            | TokenKind::InterpStart(_)
            | TokenKind::Ident(_)
            | TokenKind::SelfKw
            | TokenKind::LParen
            | TokenKind::LBracket
            | TokenKind::Minus
            | TokenKind::Bang
            | TokenKind::Tilde
            | TokenKind::Star
            | TokenKind::PlusPlus
            | TokenKind::Dot
            | TokenKind::DotDot
            | TokenKind::DotDotEq
            | TokenKind::If
            | TokenKind::Switch
            | TokenKind::Own
            | TokenKind::Unsafe
    )
}

fn describe_token(kind: &TokenKind) -> Cow<'static, str> {
    match kind {
        TokenKind::Fn => Cow::Borrowed("`fn`"),
        TokenKind::Struct => Cow::Borrowed("`struct`"),
        TokenKind::Const => Cow::Borrowed("`const`"),
        TokenKind::Pub => Cow::Borrowed("`pub`"),
        TokenKind::Mut => Cow::Borrowed("`mut`"),
        TokenKind::If => Cow::Borrowed("`if`"),
        TokenKind::Then => Cow::Borrowed("`then`"),
        TokenKind::Else => Cow::Borrowed("`else`"),
        TokenKind::For => Cow::Borrowed("`for`"),
        TokenKind::In => Cow::Borrowed("`in`"),
        TokenKind::Return => Cow::Borrowed("`return`"),
        TokenKind::Break => Cow::Borrowed("`break`"),
        TokenKind::Continue => Cow::Borrowed("`continue`"),
        TokenKind::True => Cow::Borrowed("`true`"),
        TokenKind::False => Cow::Borrowed("`false`"),
        TokenKind::SelfKw => Cow::Borrowed("`self`"),
        TokenKind::Switch => Cow::Borrowed("`switch`"),
        TokenKind::Case => Cow::Borrowed("`case`"),
        TokenKind::Default => Cow::Borrowed("`default`"),
        TokenKind::Or => Cow::Borrowed("`or`"),
        TokenKind::Own => Cow::Borrowed("`own`"),
        TokenKind::Use => Cow::Borrowed("`use`"),
        TokenKind::With => Cow::Borrowed("`with`"),
        TokenKind::Defer => Cow::Borrowed("`defer`"),
        TokenKind::Unsafe => Cow::Borrowed("`unsafe`"),
        TokenKind::Enum => Cow::Borrowed("`enum`"),
        TokenKind::Type => Cow::Borrowed("`type`"),
        TokenKind::Ident(name) => Cow::Owned(format!("`{name}`")),
        TokenKind::IntLit(v) => Cow::Owned(format!("`{v}`")),
        TokenKind::FloatLit(s) => Cow::Owned(format!("`{s}`")),
        TokenKind::CharLit(b) => Cow::Owned(format!("character literal ({b})")),
        TokenKind::StringLit(_) | TokenKind::InterpStart(_) => Cow::Borrowed("a string"),
        TokenKind::InterpMid(_) | TokenKind::InterpEnd(_) => Cow::Borrowed("`}`"),
        TokenKind::FmtSpec(_) => Cow::Borrowed("a format spec"),
        TokenKind::Plus => Cow::Borrowed("`+`"),
        TokenKind::Minus => Cow::Borrowed("`-`"),
        TokenKind::Star => Cow::Borrowed("`*`"),
        TokenKind::Slash => Cow::Borrowed("`/`"),
        TokenKind::Percent => Cow::Borrowed("`%`"),
        TokenKind::PlusPlus => Cow::Borrowed("`++`"),
        TokenKind::Amp => Cow::Borrowed("`&`"),
        TokenKind::Pipe => Cow::Borrowed("`|`"),
        TokenKind::Caret => Cow::Borrowed("`^`"),
        TokenKind::Tilde => Cow::Borrowed("`~`"),
        TokenKind::Shl => Cow::Borrowed("`<<`"),
        TokenKind::Shr => Cow::Borrowed("`>>`"),
        TokenKind::AmpAmp => Cow::Borrowed("`&&`"),
        TokenKind::PipePipe => Cow::Borrowed("`||`"),
        TokenKind::Bang => Cow::Borrowed("`!`"),
        TokenKind::EqEq => Cow::Borrowed("`==`"),
        TokenKind::BangEq => Cow::Borrowed("`!=`"),
        TokenKind::Lt => Cow::Borrowed("`<`"),
        TokenKind::LtEq => Cow::Borrowed("`<=`"),
        TokenKind::Gt => Cow::Borrowed("`>`"),
        TokenKind::GtEq => Cow::Borrowed("`>=`"),
        TokenKind::ColonEq => Cow::Borrowed("`:=`"),
        TokenKind::Eq => Cow::Borrowed("`=`"),
        TokenKind::PlusEq => Cow::Borrowed("`+=`"),
        TokenKind::MinusEq => Cow::Borrowed("`-=`"),
        TokenKind::StarEq => Cow::Borrowed("`*=`"),
        TokenKind::SlashEq => Cow::Borrowed("`/=`"),
        TokenKind::PercentEq => Cow::Borrowed("`%=`"),
        TokenKind::AmpEq => Cow::Borrowed("`&=`"),
        TokenKind::PipeEq => Cow::Borrowed("`|=`"),
        TokenKind::CaretEq => Cow::Borrowed("`^=`"),
        TokenKind::ShlEq => Cow::Borrowed("`<<=`"),
        TokenKind::ShrEq => Cow::Borrowed("`>>=`"),
        TokenKind::DotDot => Cow::Borrowed("`..`"),
        TokenKind::DotDotEq => Cow::Borrowed("`..=`"),
        TokenKind::Arrow => Cow::Borrowed("`->`"),
        TokenKind::FatArrow => Cow::Borrowed("`=>`"),
        TokenKind::Dot => Cow::Borrowed("`.`"),
        TokenKind::Comma => Cow::Borrowed("`,`"),
        TokenKind::Colon => Cow::Borrowed("`:`"),
        TokenKind::Question => Cow::Borrowed("`?`"),
        TokenKind::LParen => Cow::Borrowed("`(`"),
        TokenKind::RParen => Cow::Borrowed("`)`"),
        TokenKind::LBracket => Cow::Borrowed("`[`"),
        TokenKind::RBracket => Cow::Borrowed("`]`"),
        TokenKind::LBrace => Cow::Borrowed("`{`"),
        TokenKind::RBrace => Cow::Borrowed("`}`"),
        TokenKind::Newline => Cow::Borrowed("end of line"),
        TokenKind::Eof => Cow::Borrowed("end of file"),
    }
}
