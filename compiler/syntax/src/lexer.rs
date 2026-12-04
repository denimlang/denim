//! Hand-written lexer for M1 syntax.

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

        self.pos += 1;
        match b {
            b';' => {
                self.errors.push(
                    SyntaxError::new(
                        "semicolons are not used; statements end at the end of the line",
                        Span::new(start, self.pos),
                    )
                    .with_fix("remove `;`"),
                );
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
                if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::ColonEq, start);
                } else {
                    self.push(TokenKind::Colon, start);
                }
            }
            b'.' => {
                if self.peek() == Some(b'.') {
                    self.pos += 1;
                    if self.peek() == Some(b'=') {
                        self.pos += 1;
                        self.push(TokenKind::DotDotEq, start);
                    } else {
                        self.push(TokenKind::DotDot, start);
                    }
                } else {
                    self.push(TokenKind::Dot, start);
                }
            }
            b'+' => {
                if self.peek() == Some(b'+') {
                    self.pos += 1;
                    self.push(TokenKind::PlusPlus, start);
                } else if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::PlusEq, start);
                } else {
                    self.push(TokenKind::Plus, start);
                }
            }
            b'-' => {
                if self.peek() == Some(b'>') {
                    self.pos += 1;
                    self.push(TokenKind::Arrow, start);
                } else if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::MinusEq, start);
                } else {
                    self.push(TokenKind::Minus, start);
                }
            }
            b'*' => {
                if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::StarEq, start);
                } else {
                    self.push(TokenKind::Star, start);
                }
            }
            b'/' => {
                if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::SlashEq, start);
                } else {
                    self.push(TokenKind::Slash, start);
                }
            }
            b'%' => {
                if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::PercentEq, start);
                } else {
                    self.push(TokenKind::Percent, start);
                }
            }
            b'&' => {
                if self.peek() == Some(b'&') {
                    self.pos += 1;
                    self.push(TokenKind::AmpAmp, start);
                } else if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::AmpEq, start);
                } else {
                    self.push(TokenKind::Amp, start);
                }
            }
            b'|' => {
                if self.peek() == Some(b'|') {
                    self.pos += 1;
                    self.push(TokenKind::PipePipe, start);
                } else if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::PipeEq, start);
                } else {
                    self.push(TokenKind::Pipe, start);
                }
            }
            b'^' => {
                if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::CaretEq, start);
                } else {
                    self.push(TokenKind::Caret, start);
                }
            }
            b'!' => {
                if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::BangEq, start);
                } else {
                    self.push(TokenKind::Bang, start);
                }
            }
            b'=' => {
                if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::EqEq, start);
                } else {
                    self.push(TokenKind::Eq, start);
                }
            }
            b'<' => {
                if self.peek() == Some(b'<') {
                    self.pos += 1;
                    if self.peek() == Some(b'=') {
                        self.pos += 1;
                        self.push(TokenKind::ShlEq, start);
                    } else {
                        self.push(TokenKind::Shl, start);
                    }
                } else if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::LtEq, start);
                } else {
                    self.push(TokenKind::Lt, start);
                }
            }
            b'>' => {
                if self.peek() == Some(b'>') {
                    self.pos += 1;
                    if self.peek() == Some(b'=') {
                        self.pos += 1;
                        self.push(TokenKind::ShrEq, start);
                    } else {
                        self.push(TokenKind::Shr, start);
                    }
                } else if self.peek() == Some(b'=') {
                    self.pos += 1;
                    self.push(TokenKind::GtEq, start);
                } else {
                    self.push(TokenKind::Gt, start);
                }
            }
            _ => {
                let rest = &self.source[start..];
                let ch = rest.chars().next().unwrap_or('\u{FFFD}');
                self.pos = start + ch.len_utf8();
                let err = if ch == '\'' {
                    SyntaxError::new(
                        "single quotes are not used for strings or characters",
                        Span::new(start, self.pos),
                    )
                    .with_fix("use double quotes `\"...\"` for strings")
                } else {
                    SyntaxError::new(
                        format!("unrecognized character `{ch}`"),
                        Span::new(start, self.pos),
                    )
                    .with_fix(format!("remove `{ch}`"))
                };
                self.errors.push(err);
            }
        }
    }

    fn push(&mut self, kind: TokenKind, start: usize) {
        self.at_line_start = false;
        self.tokens
            .push(Token::new(kind, Span::new(start, self.pos)));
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
        let kind = TokenKind::keyword_from_str(text)
            .unwrap_or_else(|| TokenKind::Ident(text.to_string()));
        if self.at_line_start
            && matches!(
                kind,
                TokenKind::Fn
                    | TokenKind::Struct
                    | TokenKind::Enum
                    | TokenKind::Impl
                    | TokenKind::Const
                    | TokenKind::Pub
            )
        {
            self.unwind_open_expr_delims();
        }
        self.push(kind, start);
    }

    fn lex_int(&mut self) {
        let start = self.pos;
        let radix: u32;
        let digits_start: usize;

        if self.peek() == Some(b'0') {
            match self.peek_at(1) {
                Some(b'x' | b'X') => {
                    self.pos += 2;
                    radix = 16;
                    digits_start = self.pos;
                }
                Some(b'b' | b'B') => {
                    self.pos += 2;
                    radix = 2;
                    digits_start = self.pos;
                }
                Some(b'o' | b'O') => {
                    self.pos += 2;
                    radix = 8;
                    digits_start = self.pos;
                }
                _ => {
                    radix = 10;
                    digits_start = self.pos;
                }
            }
        } else {
            radix = 10;
            digits_start = self.pos;
        }

        while let Some(b) = self.peek() {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }

        let digits_str = &self.source[digits_start..self.pos];
        let span = Span::new(start, self.pos);

        if digits_str.is_empty() || digits_str.bytes().all(|b| b == b'_') {
            let prefix = &self.source[start..digits_start];
            let fix = match radix {
                16 => "write hex digits after `0x`, e.g. `0xFF`",
                2 => "write binary digits after `0b`, e.g. `0b1010`",
                8 => "write octal digits after `0o`, e.g. `0o755`",
                _ => "write digits for the number",
            };
            self.errors.push(
                SyntaxError::new(format!("missing digits after `{prefix}`"), span).with_fix(fix),
            );
            self.at_line_start = false;
            self.tokens.push(Token::new(TokenKind::IntLit(0), span));
            return;
        }

        let mut value: u128 = 0;
        let mut overflowed = false;
        let mut bad_digit: Option<char> = None;

        for ch in digits_str.chars() {
            if ch == '_' {
                continue;
            }
            match ch.to_digit(radix) {
                Some(d) => {
                    if let Some(next) = value
                        .checked_mul(u128::from(radix))
                        .and_then(|v| v.checked_add(u128::from(d)))
                    {
                        value = next;
                    } else {
                        overflowed = true;
                    }
                }
                None => {
                    if bad_digit.is_none() {
                        bad_digit = Some(ch);
                    }
                }
            }
        }

        if let Some(ch) = bad_digit {
            let (msg, fix) = match radix {
                2 => (
                    format!("`{ch}` is not a binary digit"),
                    "use only `0` and `1` after `0b`",
                ),
                8 => (
                    format!("`{ch}` is not an octal digit"),
                    "use only digits `0`–`7` after `0o`",
                ),
                16 => (
                    format!("`{ch}` is not a hex digit"),
                    "use digits `0`–`9` or `a`–`f` after `0x`",
                ),
                _ => (
                    format!("`{ch}` is not a decimal digit"),
                    "use only digits `0`–`9` (or add a space or operator after the number)",
                ),
            };
            self.errors.push(SyntaxError::new(msg, span).with_fix(fix));
        } else if overflowed {
            self.errors.push(
                SyntaxError::new("number is too large", span)
                    .with_fix("use a smaller number (the largest integer type is `u64`)"),
            );
        } else if radix == 10 && digits_str.starts_with('0') && digits_str.len() > 1 {
            let after_zero = digits_str[1..].trim_start_matches('_');
            let dec_trimmed = digits_str.trim_start_matches(['0', '_']);
            let dec = if dec_trimmed.is_empty() {
                "0"
            } else {
                dec_trimmed
            };
            let is_valid_octal = !after_zero.is_empty()
                && !dec_trimmed.is_empty()
                && after_zero.chars().all(|c| matches!(c, '0'..='7' | '_'));
            let fix = if is_valid_octal {
                format!("write `0o{after_zero}` for octal, or `{dec}`")
            } else {
                format!("write `{dec}`")
            };
            self.errors.push(
                SyntaxError::new("leading zero in number", span)
                    .with_note("C reads a leading zero as octal, so it is not allowed here")
                    .with_fix(fix),
            );
        }

        self.at_line_start = false;
        self.tokens.push(Token::new(TokenKind::IntLit(value), span));
    }

    fn lex_string(&mut self, continuing_interp: bool) {
        let start = self.pos;
        // Skip opening `"` or closing `}` of the preceding interpolation expression.
        self.advance();

        let mut content = String::new();
        while !self.at_end() {
            let cur = self.pos;
            let rest = &self.source[cur..];
            let Some(ch) = rest.chars().next() else {
                break;
            };

            match ch {
                '"' => {
                    self.pos += 1;
                    let kind = if continuing_interp {
                        TokenKind::InterpEnd(content)
                    } else {
                        TokenKind::StringLit(content)
                    };
                    self.push(kind, start);
                    return;
                }
                '{' => {
                    self.pos += 1;
                    self.delims.push(Delim::Interp);
                    let kind = if continuing_interp {
                        TokenKind::InterpMid(content)
                    } else {
                        TokenKind::InterpStart(content)
                    };
                    self.push(kind, start);
                    return;
                }
                '}' => {
                    self.pos += 1;
                    self.errors.push(
                        SyntaxError::new("unescaped `}` in string", Span::new(cur, self.pos))
                            .with_fix("write `\\}` for a literal `}`"),
                    );
                    content.push('}');
                }
                '\n' | '\r' => {
                    self.errors.push(
                        SyntaxError::new("unclosed string", Span::new(start, cur))
                            .with_note("strings cannot span multiple lines")
                            .with_fix("add a closing `\"`"),
                    );
                    let kind = if continuing_interp {
                        TokenKind::InterpEnd(content)
                    } else {
                        TokenKind::StringLit(content)
                    };
                    self.at_line_start = false;
                    self.tokens
                        .push(Token::new(kind, Span::new(start, cur)));
                    return;
                }
                '\\' => {
                    self.pos += 1;
                    let Some(esc_ch) = self.source[self.pos..].chars().next() else {
                        self.errors.push(
                            SyntaxError::new(
                                "incomplete escape sequence at end of string",
                                Span::new(cur, self.pos),
                            )
                            .with_fix(
                                "finish the escape (such as `\\n` or `\\\\`) and close the string with `\"`",
                            ),
                        );
                        break;
                    };
                    self.pos += esc_ch.len_utf8();
                    match esc_ch {
                        'n' => content.push('\n'),
                        'r' => content.push('\r'),
                        't' => content.push('\t'),
                        '\\' => content.push('\\'),
                        '"' => content.push('"'),
                        '0' => content.push('\0'),
                        '{' => content.push('{'),
                        '}' => content.push('}'),
                        other => {
                            self.errors.push(
                                SyntaxError::new(
                                    format!("unknown escape `\\{other}` in string"),
                                    Span::new(cur, self.pos),
                                )
                                .with_fix(format!(
                                    "use a valid escape (`\\n`, `\\r`, `\\t`, `\\\\`, `\\\"`, `\\0`, `\\{{`, `\\}}`) or write `\\\\{other}` for a literal backslash"
                                )),
                            );
                        }
                    }
                }
                _ => {
                    self.pos += ch.len_utf8();
                    content.push(ch);
                }
            }
        }

        self.errors.push(
            SyntaxError::new("unclosed string", Span::new(start, self.pos))
                .with_fix("add a closing `\"`"),
        );
        let kind = if continuing_interp {
            TokenKind::InterpEnd(content)
        } else {
            TokenKind::StringLit(content)
        };
        self.push(kind, start);
    }
}
