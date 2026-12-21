//! Hand-written lexer for M1 syntax.

mod literals;

use crate::span::{Span, SyntaxError};
use crate::token::{Token, TokenKind};

/// Output of lexing a source string.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexResult {
    pub tokens: Vec<Token>,
    pub errors: Vec<SyntaxError>,
}

/// Lexes `source` into tokens, collecting any lexical errors.
#[must_use]
pub fn lex(source: &str) -> LexResult {
    Lexer::new(source).lex_all()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Delim {
    Paren,
    Bracket,
    Brace,
    Interp,
}

struct Lexer<'a> {
    source: &'a str,
    bytes: &'a [u8],
    pos: usize,
    tokens: Vec<Token>,
    errors: Vec<SyntaxError>,
    delims: Vec<Delim>,
    at_line_start: bool,
}

impl<'a> Lexer<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            source,
            bytes: source.as_bytes(),
            pos: 0,
            tokens: Vec::new(),
            errors: Vec::new(),
            delims: Vec::new(),
            at_line_start: true,
        }
    }

    fn lex_all(mut self) -> LexResult {
        while !self.at_end() {
            self.skip_whitespace_and_comments();
            if self.at_end() {
                break;
            }
            self.lex_token();
        }
        let eof_pos = self.pos;
        self.tokens
            .push(Token::new(TokenKind::Eof, Span::new(eof_pos, eof_pos)));
        LexResult {
            tokens: self.tokens,
            errors: self.errors,
        }
    }

    fn at_end(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn advance(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn eat_byte(&mut self, expected: u8) -> bool {
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn in_statement_context(&self) -> bool {
        matches!(self.delims.last(), None | Some(Delim::Brace))
    }

    fn should_emit_newline(&self) -> bool {
        if !self.in_statement_context() {
            return false;
        }
        self.tokens
            .last()
            .is_some_and(|tok| tok.kind.can_end_statement())
    }

    fn maybe_emit_newline(&mut self, span: Span) {
        self.at_line_start = true;
        if self.should_emit_newline() {
            self.tokens.push(Token::new(TokenKind::Newline, span));
        }
    }

    /// Unwinds unclosed `Paren`/`Bracket` entries up to the matching `target` delimiter,
    /// without crossing an enclosing `Brace` or `Interp` boundary (except when `target` is `Brace`).
    fn pop_delim(&mut self, target: Delim) {
        for i in (0..self.delims.len()).rev() {
            let d = self.delims[i];
            if d == target {
                self.delims.truncate(i);
                return;
            }
            if target != Delim::Brace && matches!(d, Delim::Brace | Delim::Interp) {
                return;
            }
            if d == Delim::Interp {
                return;
            }
        }
    }

    /// Unwinds trailing unclosed `Paren`/`Bracket` entries when a top-level item keyword
    /// starts a new line, preventing an unclosed `(` or `[` from suppressing newlines in later items.
    fn unwind_open_expr_delims(&mut self) {
        while matches!(self.delims.last(), Some(Delim::Paren | Delim::Bracket)) {
            self.delims.pop();
        }
    }

    fn skip_whitespace_and_comments(&mut self) {
        while let Some(b) = self.peek() {
            match b {
                b' ' | b'\t' => {
                    self.pos += 1;
                }
                b'\r' => {
                    let start = self.pos;
                    self.pos += 1;
                    if self.peek() == Some(b'\n') {
                        self.pos += 1;
                    }
                    self.maybe_emit_newline(Span::new(start, self.pos));
                }
                b'\n' => {
                    let start = self.pos;
                    self.pos += 1;
                    self.maybe_emit_newline(Span::new(start, self.pos));
                }
                b'/' if self.peek_at(1) == Some(b'/') => {
                    self.pos += 2;
                    while let Some(c) = self.peek() {
                        if c == b'\n' || c == b'\r' {
                            break;
                        }
                        self.pos += 1;
                    }
                }
                b'/' if self.peek_at(1) == Some(b'*') => {
                    self.skip_block_comment();
                }
                _ => break,
            }
        }
    }

    fn skip_block_comment(&mut self) {
        let start = self.pos;
        self.pos += 2;
        let mut depth = 1usize;
        let mut saw_newline = false;
        let mut newline_span = Span::new(start, start);

        while !self.at_end() && depth > 0 {
            if self.peek() == Some(b'/') && self.peek_at(1) == Some(b'*') {
                self.pos += 2;
                depth += 1;
            } else if self.peek() == Some(b'*') && self.peek_at(1) == Some(b'/') {
                self.pos += 2;
                depth -= 1;
            } else if self.peek() == Some(b'\n') || self.peek() == Some(b'\r') {
                let nl_start = self.pos;
                if self.peek() == Some(b'\r') && self.peek_at(1) == Some(b'\n') {
                    self.pos += 2;
                } else {
                    self.pos += 1;
                }
                if !saw_newline {
                    saw_newline = true;
                    newline_span = Span::new(nl_start, self.pos);
                }
            } else {
                self.pos += 1;
            }
        }

        if depth > 0 {
            self.errors.push(
                SyntaxError::new("unclosed block comment", Span::new(start, start + 2))
                    .with_label("block comment starts here")
                    .with_fix("add a closing `*/`"),
            );
        } else if saw_newline {
            self.maybe_emit_newline(newline_span);
        }
    }

    fn lex_token(&mut self) {
        let start = self.pos;
        let Some(b) = self.peek() else {
            return;
        };

        if b.is_ascii_alphabetic() || b == b'_' {
            self.lex_ident_or_keyword();
            return;
        }
        if b.is_ascii_digit() {
            self.lex_int();
            return;
        }
        if b == b'"' {
            self.lex_string(false);
            return;
        }
        if b == b'`' {
            self.lex_raw_string();
            return;
        }
        if b == b'\'' {
            self.lex_char();
            return;
        }

        self.pos += 1;
        if !self.lex_delimiter_or_punct(b, start) {
            self.lex_operator(b, start);
        }
    }

    fn lex_delimiter_or_punct(&mut self, b: u8, start: usize) -> bool {
        match b {
            b';' => {
                let semi_span = Span::new(start, self.pos);
                let err = SyntaxError::new(
                    "semicolons are not used; statements end at the end of the line",
                    semi_span,
                );
                if self.has_more_code_on_line() {
                    self.errors
                        .push(err.with_fix("put each statement on its own line"));
                    if !matches!(self.delims.last(), Some(Delim::Paren | Delim::Bracket)) {
                        self.push(TokenKind::Newline, start);
                    }
                } else {
                    self.errors
                        .push(err.with_safe_fix(semi_span, "", "removed `;`"));
                }
            }
            b'?' => self.push(TokenKind::Question, start),
            b'(' => {
                self.delims.push(Delim::Paren);
                self.push(TokenKind::LParen, start);
            }
            b')' => {
                self.pop_delim(Delim::Paren);
                self.push(TokenKind::RParen, start);
            }
            b'[' => {
                self.delims.push(Delim::Bracket);
                self.push(TokenKind::LBracket, start);
            }
            b']' => {
                self.pop_delim(Delim::Bracket);
                self.push(TokenKind::RBracket, start);
            }
            b'{' => {
                self.delims.push(Delim::Brace);
                self.push(TokenKind::LBrace, start);
            }
            b'}' => {
                if self.delims.last() == Some(&Delim::Interp) {
                    self.delims.pop();
                    // Rewind so `lex_string` owns the closing `}` span start.
                    self.pos = start;
                    self.lex_string(true);
                } else {
                    self.pop_delim(Delim::Brace);
                    self.push(TokenKind::RBrace, start);
                }
            }
            b',' => self.push(TokenKind::Comma, start),
            b'~' => self.push(TokenKind::Tilde, start),
            b':' => {
                if self.delims.last() == Some(&Delim::Interp) {
                    self.lex_fmt_spec(start);
                } else {
                    let kind = if self.eat_byte(b'=') {
                        TokenKind::ColonEq
                    } else {
                        TokenKind::Colon
                    };
                    self.push(kind, start);
                }
            }
            b'.' => {
                if self.eat_byte(b'.') {
                    let kind = if self.eat_byte(b'=') {
                        TokenKind::DotDotEq
                    } else {
                        TokenKind::DotDot
                    };
                    self.push(kind, start);
                } else if self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.lex_leading_dot_float(start);
                } else {
                    self.push(TokenKind::Dot, start);
                }
            }
            _ => return false,
        }
        true
    }

    fn lex_operator(&mut self, b: u8, start: usize) {
        let kind = match b {
            b'+' if self.eat_byte(b'+') => TokenKind::PlusPlus,
            b'+' if self.eat_byte(b'=') => TokenKind::PlusEq,
            b'+' => TokenKind::Plus,
            b'-' if self.eat_byte(b'>') => TokenKind::Arrow,
            b'-' if self.eat_byte(b'=') => TokenKind::MinusEq,
            b'-' => TokenKind::Minus,
            b'*' if self.eat_byte(b'=') => TokenKind::StarEq,
            b'*' => TokenKind::Star,
            b'/' if self.eat_byte(b'=') => TokenKind::SlashEq,
            b'/' => TokenKind::Slash,
            b'%' if self.eat_byte(b'=') => TokenKind::PercentEq,
            b'%' => TokenKind::Percent,
            b'&' if self.eat_byte(b'&') => TokenKind::AmpAmp,
            b'&' if self.eat_byte(b'=') => TokenKind::AmpEq,
            b'&' => TokenKind::Amp,
            b'|' if self.eat_byte(b'|') => TokenKind::PipePipe,
            b'|' if self.eat_byte(b'=') => TokenKind::PipeEq,
            b'|' => TokenKind::Pipe,
            b'^' if self.eat_byte(b'=') => TokenKind::CaretEq,
            b'^' => TokenKind::Caret,
            b'!' if self.eat_byte(b'=') => TokenKind::BangEq,
            b'!' => TokenKind::Bang,
            b'=' if self.eat_byte(b'=') => TokenKind::EqEq,
            b'=' if self.eat_byte(b'>') => TokenKind::FatArrow,
            b'=' => TokenKind::Eq,
            b'<' if self.eat_byte(b'<') => {
                if self.eat_byte(b'=') {
                    TokenKind::ShlEq
                } else {
                    TokenKind::Shl
                }
            }
            b'<' if self.eat_byte(b'=') => TokenKind::LtEq,
            b'<' => TokenKind::Lt,
            b'>' if self.eat_byte(b'>') => {
                if self.eat_byte(b'=') {
                    TokenKind::ShrEq
                } else {
                    TokenKind::Shr
                }
            }
            b'>' if self.eat_byte(b'=') => TokenKind::GtEq,
            b'>' => TokenKind::Gt,
            b'\\'
                if self.bytes.get(start + 1) == Some(&b'"')
                    && self.delims.contains(&Delim::Interp)
                    && self.recover_escaped_quote_in_interp(start) =>
            {
                return;
            }
            _ => {
                let rest = &self.source[start..];
                let ch = rest.chars().next().unwrap_or('\u{FFFD}');
                self.pos = start + ch.len_utf8();
                self.errors.push(
                    SyntaxError::new(
                        format!("unrecognized character `{ch}`"),
                        Span::new(start, self.pos),
                    )
                    .with_fix(format!("remove `{ch}`")),
                );
                return;
            }
        };
        self.push(kind, start);
    }

    fn has_more_code_on_line(&self) -> bool {
        let mut i = self.pos;
        while i < self.bytes.len() {
            match self.bytes[i] {
                b' ' | b'\t' => i += 1,
                b'\n' | b'\r' | b'}' => return false,
                b'/' if self.bytes.get(i + 1) == Some(&b'/') => return false,
                b'/' if self.bytes.get(i + 1) == Some(&b'*') => {
                    i += 2;
                    let mut depth = 1usize;
                    while i < self.bytes.len() && depth > 0 {
                        if self.bytes[i] == b'\n' || self.bytes[i] == b'\r' {
                            return false;
                        }
                        if self.bytes[i] == b'/' && self.bytes.get(i + 1) == Some(&b'*') {
                            depth += 1;
                            i += 2;
                        } else if self.bytes[i] == b'*' && self.bytes.get(i + 1) == Some(&b'/') {
                            depth -= 1;
                            i += 2;
                        } else {
                            i += 1;
                        }
                    }
                }
                _ => return true,
            }
        }
        false
    }

    fn push(&mut self, kind: TokenKind, start: usize) {
        self.at_line_start = false;
        self.tokens
            .push(Token::new(kind, Span::new(start, self.pos)));
    }

    fn lex_fmt_spec(&mut self, start: usize) {
        let spec_start = self.pos;
        while let Some(b) = self.peek() {
            if matches!(b, b'}' | b'"' | b'\n' | b'\r') {
                break;
            }
            self.pos += 1;
        }
        let raw = self.source[spec_start..self.pos].to_string();
        self.push(TokenKind::FmtSpec(raw), start);
    }

    fn lex_ident_or_keyword(&mut self) {
        let start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        let text = &self.source[start..self.pos];
        let kind =
            TokenKind::keyword_from_str(text).unwrap_or_else(|| TokenKind::Ident(text.to_string()));
        if self.at_line_start
            && matches!(
                kind,
                TokenKind::Fn
                    | TokenKind::Struct
                    | TokenKind::Enum
                    | TokenKind::Const
                    | TokenKind::Pub
            )
        {
            self.unwind_open_expr_delims();
        }
        self.push(kind, start);
    }
}
