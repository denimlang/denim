//! Integer, character, and string literal lexing.

use crate::span::{Span, SyntaxError};
use crate::token::{Token, TokenKind};

use super::{Delim, Lexer};

enum DecFloatOutcome {
    NotFloat,
    Valid,
    TrailingDot,
    MissingExpDigits,
}

impl Lexer<'_> {
    pub(super) fn lex_int(&mut self) {
        let start = self.pos;
        let (radix, digits_start) = self.read_int_radix();

        while let Some(b) = self.peek() {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }

        if self.try_lex_float(start, radix, digits_start) {
            return;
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

        let (value, overflowed, bad_digit) = parse_int_digits(digits_str, radix);
        if let Some(ch) = bad_digit {
            self.report_bad_int_digit(ch, radix, span);
        } else if overflowed {
            self.errors.push(
                SyntaxError::new("number is too large", span)
                    .with_fix("use a smaller number (the largest integer type is `u64`)"),
            );
        } else if radix == 10 && digits_str.starts_with('0') && digits_str.len() > 1 {
            self.report_leading_zero(digits_str, span);
        }

        self.at_line_start = false;
        self.tokens.push(Token::new(TokenKind::IntLit(value), span));
    }

    fn read_int_radix(&mut self) -> (u32, usize) {
        if self.peek() == Some(b'0') {
            match self.peek_at(1) {
                Some(b'x' | b'X') => {
                    self.pos += 2;
                    return (16, self.pos);
                }
                Some(b'b' | b'B') => {
                    self.pos += 2;
                    return (2, self.pos);
                }
                Some(b'o' | b'O') => {
                    self.pos += 2;
                    return (8, self.pos);
                }
                _ => {}
            }
        }
        (10, self.pos)
    }

    /// Lexes a malformed leading-dot float literal (`.5`, `.25e2`) and emits an error with a fix.
    pub(super) fn lex_leading_dot_float(&mut self, start: usize) {
        self.eat_digits_and_underscores(10);
        if matches!(self.peek(), Some(b'e' | b'E')) {
            let _ = self.eat_float_exponent();
        }
        let span = Span::new(start, self.pos);
        let raw = &self.source[start..self.pos];
        let fixed = format!("0{raw}");
        self.errors.push(
            SyntaxError::new("float literal needs a digit before '.'", span)
                .with_code_fix(span, fixed.clone()),
        );
        self.at_line_start = false;
        let clean: String = fixed.chars().filter(|&c| c != '_').collect();
        self.tokens
            .push(Token::new(TokenKind::FloatLit(clean), span));
    }

    /// Lexes decimal float literals (`1.5`, `1e-9`, `2.5e3`), reports malformed trailing-dot
    /// (`5.`) or hex floats (`0x1.8p4`) with fixes, without touching ranges (`0..10`),
    /// field/method access (`1.foo`), or bad int digits (`123abc`).
    fn try_lex_float(&mut self, start: usize, radix: u32, digits_start: usize) -> bool {
        let raw = &self.source[digits_start..self.pos];
        if raw.is_empty() || raw.bytes().all(|b| b == b'_') {
            return false;
        }

        if radix == 16 {
            if !self.try_finish_hex_float(raw) {
                return false;
            }
            let span = Span::new(start, self.pos);
            self.errors.push(
                SyntaxError::new("hex float literals are not supported", span)
                    .with_fix("write a decimal float literal, or use `f64.from_bits(...)`"),
            );
            self.at_line_start = false;
            self.tokens
                .push(Token::new(TokenKind::FloatLit("0.0".to_string()), span));
            return true;
        }

        if radix != 10 {
            return false;
        }

        match self.try_finish_dec_float(raw) {
            DecFloatOutcome::NotFloat => false,
            DecFloatOutcome::Valid => {
                let span = Span::new(start, self.pos);
                let clean: String = self.source[start..self.pos]
                    .chars()
                    .filter(|&c| c != '_')
                    .collect();
                self.at_line_start = false;
                self.tokens
                    .push(Token::new(TokenKind::FloatLit(clean), span));
                true
            }
            DecFloatOutcome::TrailingDot => {
                let span = Span::new(start, self.pos);
                let text = &self.source[start..self.pos];
                let fixed = format!("{text}0");
                self.errors.push(
                    SyntaxError::new("float literal needs digits after '.'", span)
                        .with_code_fix(span, fixed.clone()),
                );
                self.at_line_start = false;
                let clean: String = fixed.chars().filter(|&c| c != '_').collect();
                self.tokens
                    .push(Token::new(TokenKind::FloatLit(clean), span));
                true
            }
            DecFloatOutcome::MissingExpDigits => {
                let span = Span::new(start, self.pos);
                self.errors.push(
                    SyntaxError::new("missing exponent digits in float literal", span)
                        .with_fix("write digits after `e`, e.g. `1.5e0`"),
                );
                self.at_line_start = false;
                self.tokens
                    .push(Token::new(TokenKind::FloatLit("0.0".to_string()), span));
                true
            }
        }
    }

    fn try_finish_dec_float(&mut self, raw: &str) -> DecFloatOutcome {
        // Case 1: `1.5`, `1.5e-3`, or malformed `5.` (dot not followed by `.` or ident start).
        if raw.bytes().all(|b| b.is_ascii_digit() || b == b'_') && self.peek() == Some(b'.') {
            let next = self.peek_at(1);
            if next.is_some_and(|b| b.is_ascii_digit()) {
                self.pos += 1;
                self.eat_digits_and_underscores(10);
                if matches!(self.peek(), Some(b'e' | b'E')) && !self.eat_float_exponent() {
                    return DecFloatOutcome::MissingExpDigits;
                }
                return DecFloatOutcome::Valid;
            }
            let is_range_or_member =
                next.is_some_and(|b| b == b'.' || b.is_ascii_alphabetic() || b == b'_');
            if !is_range_or_member {
                self.pos += 1;
                return DecFloatOutcome::TrailingDot;
            }
            return DecFloatOutcome::NotFloat;
        }

        // Case 2: `1e3` or `1e-3` (digits followed by `e`/`E`).
        let Some(exp_idx) = raw.bytes().position(|b| matches!(b, b'e' | b'E')) else {
            return DecFloatOutcome::NotFloat;
        };
        if exp_idx == 0
            || !raw[..exp_idx]
                .bytes()
                .all(|b| b.is_ascii_digit() || b == b'_')
        {
            return DecFloatOutcome::NotFloat;
        }
        let after_exp = &raw[exp_idx + 1..];
        if after_exp.is_empty() {
            // `1e-3` / `1e+3`: sign sits right after `self.pos`.
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
                if self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.eat_digits_and_underscores(10);
                    return DecFloatOutcome::Valid;
                }
                return DecFloatOutcome::MissingExpDigits;
            }
            return DecFloatOutcome::MissingExpDigits;
        }
        if after_exp.bytes().all(|b| b.is_ascii_digit() || b == b'_')
            && after_exp.bytes().any(|b| b.is_ascii_digit())
        {
            DecFloatOutcome::Valid
        } else {
            DecFloatOutcome::NotFloat
        }
    }

    fn try_finish_hex_float(&mut self, raw: &str) -> bool {
        // Case 1: `0x1.8p4` / `0x1.8` (dot followed by a hex digit, never `..`).
        if raw.bytes().all(|b| b.is_ascii_hexdigit() || b == b'_')
            && self.peek() == Some(b'.')
            && self.peek_at(1).is_some_and(|b| b.is_ascii_hexdigit())
        {
            self.pos += 1;
            self.eat_digits_and_underscores(16);
            if matches!(self.peek(), Some(b'p' | b'P')) {
                let _ = self.eat_float_exponent();
            }
            return true;
        }

        // Case 2: `0x1p4` / `0x1p-4`.
        let Some(exp_idx) = raw.bytes().position(|b| matches!(b, b'p' | b'P')) else {
            return false;
        };
        if exp_idx == 0
            || !raw[..exp_idx]
                .bytes()
                .all(|b| b.is_ascii_hexdigit() || b == b'_')
        {
            return false;
        }
        let after_exp = &raw[exp_idx + 1..];
        if after_exp.is_empty() {
            if matches!(self.peek(), Some(b'+' | b'-'))
                && self.peek_at(1).is_some_and(|b| b.is_ascii_digit())
            {
                self.pos += 1;
                self.eat_digits_and_underscores(10);
                return true;
            }
            return false;
        }
        after_exp.bytes().all(|b| b.is_ascii_digit() || b == b'_')
            && after_exp.bytes().any(|b| b.is_ascii_digit())
    }

    fn eat_digits_and_underscores(&mut self, radix: u32) {
        while let Some(b) = self.peek() {
            let ok = if radix == 16 {
                b.is_ascii_hexdigit() || b == b'_'
            } else {
                b.is_ascii_digit() || b == b'_'
            };
            if ok {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn eat_float_exponent(&mut self) -> bool {
        self.pos += 1; // skip `e`/`E`/`p`/`P`
        if matches!(self.peek(), Some(b'+' | b'-')) {
            self.pos += 1;
        }
        if self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.eat_digits_and_underscores(10);
            true
        } else {
            false
        }
    }

    fn report_bad_int_digit(&mut self, ch: char, radix: u32, span: Span) {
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
    }

    fn report_leading_zero(&mut self, digits_str: &str, span: Span) {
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
                .with_fix(format!("C reads a leading zero as octal; {fix}")),
        );
    }

    pub(super) fn lex_char(&mut self) {
        let start = self.pos;
        // Skip opening `'`.
        self.pos += 1;

        let content_start = self.pos;
        let mut closed = false;
        let mut byte_val: Option<u8> = None;
        let mut had_escape = false;
        let mut escape_err = false;
        let mut units = 0usize;

        while !self.at_end() {
            let cur = self.pos;
            let Some(ch) = self.source[cur..].chars().next() else {
                break;
            };
            match ch {
                '\'' => {
                    self.pos += 1;
                    closed = true;
                    break;
                }
                '\n' | '\r' => break,
                '\\' => {
                    had_escape = true;
                    units += 1;
                    match self.lex_char_escape(cur) {
                        CharEscape::Byte(b) => {
                            if byte_val.is_none() {
                                byte_val = Some(b);
                            }
                        }
                        CharEscape::Error => escape_err = true,
                        CharEscape::Eof => break,
                    }
                }
                _ => {
                    units += 1;
                    self.pos += ch.len_utf8();
                    if ch.is_ascii() && byte_val.is_none() {
                        byte_val = Some(ch as u8);
                    }
                }
            }
        }

        let span = Span::new(start, self.pos);
        if !closed {
            self.errors.push(
                SyntaxError::new("unclosed character literal", span).with_fix("add a closing `'`"),
            );
            self.push(TokenKind::CharLit(byte_val.unwrap_or(0)), start);
            return;
        }

        let raw_content = &self.source[content_start..self.pos - 1];
        if escape_err {
            self.push(TokenKind::CharLit(0), start);
            return;
        }
        if units == 0 {
            self.errors.push(
                SyntaxError::new("empty character literal", span)
                    .with_fix("put one ASCII character inside `'...'`, e.g. `'a'`"),
            );
            self.push(TokenKind::CharLit(0), start);
            return;
        }
        if units == 1 {
            if let Some(b) = byte_val {
                self.push(TokenKind::CharLit(b), start);
                return;
            }
            self.report_non_ascii_char(raw_content, span);
            self.push(TokenKind::CharLit(0), start);
            return;
        }

        // Multiple characters/escapes inside single quotes (e.g. `'ab'`).
        let fix = if had_escape {
            format!("use double quotes `\"{raw_content}\"` for a string, or keep one character")
        } else {
            format!("use double quotes `\"{raw_content}\"` for a string")
        };
        self.errors.push(
            SyntaxError::new(format!("`'{raw_content}'` is not one byte"), span)
                .with_label("a character literal holds one ASCII character or one escape")
                .with_fix(fix),
        );
        self.push(TokenKind::CharLit(byte_val.unwrap_or(0)), start);
    }

    fn lex_char_escape(&mut self, cur: usize) -> CharEscape {
        self.pos += 1;
        let Some(esc) = self.source[self.pos..].chars().next() else {
            return CharEscape::Eof;
        };
        self.pos += esc.len_utf8();
        match esc {
            'n' => CharEscape::Byte(b'\n'),
            't' => CharEscape::Byte(b'\t'),
            'r' => CharEscape::Byte(b'\r'),
            '0' => CharEscape::Byte(b'\0'),
            '\\' => CharEscape::Byte(b'\\'),
            '\'' => CharEscape::Byte(b'\''),
            'x' => {
                let h1 = self.peek().and_then(|b| (b as char).to_digit(16));
                let h2 = self.peek_at(1).and_then(|b| (b as char).to_digit(16));
                if let (Some(d1), Some(d2)) = (h1, h2) {
                    self.pos += 2;
                    CharEscape::Byte(((d1 << 4) | d2) as u8)
                } else {
                    // Consume any remaining hex/alnum chars inside this escape up to `'`.
                    while let Some(b) = self.peek() {
                        if b == b'\'' || b == b'\n' || b == b'\r' {
                            break;
                        }
                        self.pos += 1;
                    }
                    self.errors.push(
                        SyntaxError::new(
                            "invalid hex escape in character literal",
                            Span::new(cur, self.pos),
                        )
                        .with_label("`\\x` expects exactly two hex digits")
                        .with_fix("write two hex digits after `\\x`, e.g. `\\x7F`"),
                    );
                    CharEscape::Error
                }
            }
            other => {
                self.errors.push(
                    SyntaxError::new(
                        format!("unknown escape `\\{other}` in character literal"),
                        Span::new(cur, self.pos),
                    )
                    .with_fix("use one of `\\n`, `\\t`, `\\r`, `\\0`, `\\\\`, `\\'`, or `\\xHH`"),
                );
                CharEscape::Error
            }
        }
    }

    fn report_non_ascii_char(&mut self, raw_content: &str, span: Span) {
        // Single non-ASCII Unicode character (e.g. `'é'`).
        let ch = raw_content.chars().next().unwrap_or('\u{FFFD}');
        let mut utf8 = [0u8; 4];
        let encoded = ch.encode_utf8(&mut utf8);
        let count_word = match encoded.len() {
            2 => "two",
            3 => "three",
            4 => "four",
            _ => "multiple",
        };
        let hex_bytes = encoded
            .as_bytes()
            .iter()
            .map(|b| format!("0x{b:02X}"))
            .collect::<Vec<_>>()
            .join(" ");
        self.errors.push(
            SyntaxError::new(format!("`'{ch}'` is not one byte"), span)
                .with_label(format!(
                    "in UTF-8, {ch} is {count_word} bytes ({hex_bytes})"
                ))
                .with_fix(format!(
                    "compare text instead:  if s.starts_with(\"{ch}\") {{"
                )),
        );
    }

    /// Handles `\"` written inside `{}` of a string: reports one error, drops the half-read
    /// expression and resumes at the closing quote, so no follow-on errors appear.
    /// Returns false (nothing changed) when no closing quote is on the line.
    pub(super) fn recover_escaped_quote_in_interp(&mut self, backslash: usize) -> bool {
        let mut q = backslash;
        while q < self.bytes.len() && self.bytes[q] != b'\n' && self.bytes[q] != b'"' {
            q += if self.bytes[q] == b'\\' { 2 } else { 1 };
        }
        if q >= self.bytes.len() || self.bytes[q] != b'"' {
            return false;
        }
        let Some(open) = self
            .tokens
            .iter()
            .rposition(|t| matches!(t.kind, TokenKind::InterpStart(_) | TokenKind::InterpMid(_)))
        else {
            return false;
        };
        self.errors.push(
            SyntaxError::new(
                "`\\\"` is not allowed inside `{}`",
                Span::new(backslash, backslash + 2),
            )
            .with_fix(
                "inside `{}` write a string with plain quotes, such as `\"ab\"`, or bind the value on the line above",
            ),
        );
        let hole = Span::new(backslash, q);
        self.tokens.truncate(open + 1);
        self.tokens
            .push(Token::new(TokenKind::Ident("_".to_string()), hole));
        while let Some(d) = self.delims.pop() {
            if d == Delim::Interp {
                break;
            }
        }
        self.pos = q - 1;
        self.lex_string(true);
        true
    }

    pub(super) fn lex_string(&mut self, continuing_interp: bool) {
        let start = self.pos;
        // Skip opening `"` or closing `}` of the preceding interpolation expression.
        self.advance();

        let mut content = String::new();
        let mut escaped_brace_depth: usize = 0;
        while !self.at_end() {
            let cur = self.pos;
            let Some(ch) = self.source[cur..].chars().next() else {
                break;
            };

            match ch {
                '"' => {
                    if escaped_brace_depth > 0
                        && let Some(close_pos) =
                            self.find_escaped_brace_string_end(cur + 1, escaped_brace_depth)
                    {
                        self.errors.push(
                            SyntaxError::new(
                                "unescaped `\"` ends the string inside `\\{ ... \\}`",
                                Span::new(cur, cur + 1),
                            )
                            .with_secondary(Span::new(start, start + 1), "string started here")
                            .with_fix(
                                "escape inner quotes as `\\\"` or use a raw string `` `...` ``",
                            ),
                        );
                        self.pos = close_pos + 1;
                        let kind = string_end_token(continuing_interp, content);
                        self.push(kind, start);
                        return;
                    }
                    self.pos += 1;
                    let kind = string_end_token(continuing_interp, content);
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
                            .with_fix("strings cannot span multiple lines; add a closing `\"`"),
                    );
                    let kind = string_end_token(continuing_interp, content);
                    self.at_line_start = false;
                    self.tokens.push(Token::new(kind, Span::new(start, cur)));
                    return;
                }
                '\\' => {
                    if !self.lex_string_escape(cur, &mut content, &mut escaped_brace_depth) {
                        break;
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
        let kind = string_end_token(continuing_interp, content);
        self.push(kind, start);
    }

    fn find_escaped_brace_string_end(&self, after_quote: usize, mut depth: usize) -> Option<usize> {
        let rest = &self.source[after_quote..];
        let trimmed = rest.trim_start_matches([' ', '\t']);
        let first = trimmed.as_bytes().first().copied()?;
        if matches!(
            first,
            b'\n'
                | b'\r'
                | b','
                | b')'
                | b']'
                | b'}'
                | b'+'
                | b'='
                | b'!'
                | b'<'
                | b'>'
                | b'&'
                | b'|'
                | b'?'
                | b'/'
        ) {
            return None;
        }
        if rest.starts_with([' ', '\t'])
            && (trimmed.starts_with("else")
                || trimmed.starts_with("then")
                || trimmed.starts_with("or")
                || trimmed.starts_with("in"))
        {
            return None;
        }
        let mut i = after_quote;
        let bytes = self.source.as_bytes();
        while i < bytes.len() {
            match bytes[i] {
                b'\n' | b'\r' => return None,
                b'\\' => {
                    if i + 1 >= bytes.len() {
                        return None;
                    }
                    match bytes[i + 1] {
                        b'{' => depth += 1,
                        b'}' => depth = depth.saturating_sub(1),
                        _ => {}
                    }
                    i += 2;
                }
                b'"' => {
                    if depth == 0 {
                        return Some(i);
                    }
                    i += 1;
                }
                _ => i += 1,
            }
        }
        None
    }

    pub(super) fn lex_raw_string(&mut self) {
        let start = self.pos;
        // Skip opening backtick.
        self.advance();

        let mut content = String::new();
        while !self.at_end() {
            let cur = self.pos;
            let Some(ch) = self.source[cur..].chars().next() else {
                break;
            };

            match ch {
                '`' => {
                    self.pos += 1;
                    self.push(TokenKind::StringLit(content), start);
                    return;
                }
                '\r' if self.peek_at(1) == Some(b'\n') => {
                    self.pos += 2;
                    content.push('\n');
                }
                _ => {
                    self.pos += ch.len_utf8();
                    content.push(ch);
                }
            }
        }

        self.errors.push(
            SyntaxError::new("unclosed raw string", Span::new(start, start + 1))
                .with_label("raw string starts here")
                .with_fix("add a closing backtick"),
        );
        self.push(TokenKind::StringLit(content), start);
    }

    fn lex_string_escape(
        &mut self,
        cur: usize,
        content: &mut String,
        escaped_brace_depth: &mut usize,
    ) -> bool {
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
            return false;
        };
        self.pos += esc_ch.len_utf8();
        match esc_ch {
            'n' => content.push('\n'),
            'r' => content.push('\r'),
            't' => content.push('\t'),
            '\\' => content.push('\\'),
            '"' => content.push('"'),
            '0' => content.push('\0'),
            '{' => {
                *escaped_brace_depth += 1;
                content.push('{');
            }
            '}' => {
                *escaped_brace_depth = escaped_brace_depth.saturating_sub(1);
                content.push('}');
            }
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
        true
    }
}

enum CharEscape {
    Byte(u8),
    Error,
    Eof,
}

fn parse_int_digits(digits_str: &str, radix: u32) -> (u128, bool, Option<char>) {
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

    (value, overflowed, bad_digit)
}

fn string_end_token(continuing_interp: bool, content: String) -> TokenKind {
    if continuing_interp {
        TokenKind::InterpEnd(content)
    } else {
        TokenKind::StringLit(content)
    }
}
