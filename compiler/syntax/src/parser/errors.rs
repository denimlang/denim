//! Cold error-reporting helpers for the parser.
//!
//! Marked `#[cold]` and `#[inline(never)]` so recursive parser frames stay small in debug builds.

use crate::span::{Span, SyntaxError};
use crate::token::TokenKind;

use super::{MAX_NESTING_DEPTH, Parser, can_start_expr, describe_token};

impl Parser<'_> {
    #[cold]
    #[inline(never)]
    pub(super) fn err_nesting_too_deep(&mut self, span: Span) {
        self.errors.push(
            SyntaxError::new(
                format!("nesting is too deep (maximum {MAX_NESTING_DEPTH})"),
                span,
            )
            .with_fix("simplify or split this expression or block"),
        );
        self.depth_exceeded = true;
    }

    #[cold]
    #[inline(never)]
    pub(super) fn err_expected(&mut self, expected_desc: &str) {
        let cur = self.current().clone();
        self.push_error(SyntaxError::new(
            format!(
                "expected {expected_desc}, found {}",
                describe_token(&cur.kind)
            ),
            cur.span,
        ));
    }

    #[cold]
    #[inline(never)]
    pub(super) fn err_unclosed(
        &mut self,
        opener_desc: &str,
        closer_desc: &str,
        open_span: Span,
        open_label: &str,
    ) {
        let cur = self.current().clone();
        self.aborted_by_unclosed = true;
        let label = if matches!(cur.kind, TokenKind::Eof) {
            format!("file ended before {closer_desc} was found")
        } else {
            format!(
                "expected {closer_desc} here, found {}",
                describe_token(&cur.kind)
            )
        };
        self.push_error(
            SyntaxError::new(format!("unclosed {opener_desc}"), cur.span)
                .with_label(label)
                .with_secondary(open_span, open_label)
                .with_fix(format!("add a closing {closer_desc}")),
        );
    }

    #[cold]
    #[inline(never)]
    pub(super) fn err_reserved_ident(&mut self, context: &str) {
        let tok = self.advance();
        let kw = describe_token(&tok.kind);
        self.push_error(
            SyntaxError::new(
                format!("{kw} is a reserved keyword and cannot be used as {context}"),
                tok.span,
            )
            .with_fix("choose a different name"),
        );
    }

    #[cold]
    #[inline(never)]
    pub(super) fn err_stmt_end(&mut self) {
        if self.report_brace_after_type(None) {
            return;
        }
        let cur = self.current().clone();
        let mut err = SyntaxError::new(
            format!(
                "expected end of line or `}}` after statement, found {}",
                describe_token(&cur.kind)
            ),
            cur.span,
        );
        // Only say so when a second statement could begin here.
        if can_start_expr(&cur.kind)
            || matches!(
                cur.kind,
                TokenKind::Mut
                    | TokenKind::For
                    | TokenKind::Return
                    | TokenKind::Break
                    | TokenKind::Continue
                    | TokenKind::Defer
                    | TokenKind::With
            )
        {
            err = err.with_fix("put each statement on its own line");
        }
        self.push_error(err);
    }

    /// Reports `Lock[5]{}` as what it is, a type used as a value. Without this it only
    /// reads as a stray `{`. Called where parsing has already failed.
    #[cold]
    #[inline(never)]
    pub(super) fn report_brace_after_type(&mut self, global_is_const: Option<bool>) -> bool {
        if !self.at(&TokenKind::LBrace) {
            return false;
        }
        let Some(rbracket) = self.pos.checked_sub(1) else {
            return false;
        };
        if self.tokens[rbracket].kind != TokenKind::RBracket {
            return false;
        }
        let mut depth = 0usize;
        let lbracket = (0..=rbracket).rev().find(|&i| {
            match self.tokens[i].kind {
                TokenKind::RBracket => depth += 1,
                TokenKind::LBracket => depth -= 1,
                _ => {}
            }
            depth == 0
        });
        let Some((lbracket, name_at)) = lbracket.and_then(|l| Some((l, l.checked_sub(1)?))) else {
            return false;
        };
        let name = self.tokens[name_at].clone();
        let TokenKind::Ident(type_name) = &name.kind else {
            return false;
        };
        let inner = &self.tokens[lbracket + 1..rbracket];
        let start = self.tokens[lbracket].span.end;
        let end = self.tokens[rbracket].span.start;
        let mut value = self.slice(Span::new(start, end)).trim().to_string();
        if value.contains('\n') {
            value = "...".to_string();
        }
        let is_scalar = matches!(
            inner,
            [token] if matches!(token.kind, TokenKind::IntLit(_) | TokenKind::True | TokenKind::False)
        );
        let mut spelling = match type_name.as_str() {
            "Atomic" if is_scalar => format!("Atomic.new({value})"),
            "Atomic" | "Lock" => format!("Lock.new({value})"),
            "Option" => format!("Some({value})"),
            "Map" => "Map[K, V].new()".to_string(),
            "Set" => "Set[K].new()".to_string(),
            "Pool" | "AddPool" => format!("{type_name}[T].new()"),
            _ => return false,
        };
        // A global also needs a wrapper or `mut` here, so say all of it at once.
        let mut lead = "write";
        if let Some(is_const) = global_is_const {
            let is_shared = matches!(type_name.as_str(), "Atomic" | "Lock");
            let fits_in_const = type_name == "Option";
            if !is_shared && !(is_const && fits_in_const) {
                spelling = format!("Lock.new({spelling})");
            }
            if is_const && !fits_in_const {
                lead = "a `const` cannot hold this; make it `mut` and write";
            }
        }
        self.push_error(
            SyntaxError::new(format!("`{type_name}` is a type, not a value"), name.span)
                .with_fix(format!("{lead} `{spelling}`")),
        );
        true
    }

    #[cold]
    #[inline(never)]
    pub(super) fn err_plus_plus(&mut self, target_span: Span, full_span: Span) {
        let target = self.slice(target_span).to_string();
        self.push_error(
            SyntaxError::new("there is no `++` operator", full_span)
                .with_fix(format!("write `{target} += 1`")),
        );
    }

    #[cold]
    #[inline(never)]
    pub(super) fn err_ternary(&mut self, full_span: Span) {
        self.push_error(
            SyntaxError::new("there is no ternary `? :` operator", full_span)
                .with_fix("write `if cond then a else b`"),
        );
    }

    #[cold]
    #[inline(never)]
    pub(super) fn err_chained_range(&mut self, span: Span) {
        self.push_error(
            SyntaxError::new("ranges cannot be chained", span)
                .with_fix("use a single range like `a..b` or `a..=b`"),
        );
    }

    #[cold]
    #[inline(never)]
    pub(super) fn err_open_inclusive_range(&mut self, span: Span) {
        self.push_error(
            SyntaxError::new("inclusive range `..=` needs an end value", span)
                .with_fix("write an end value like `0..=n`, or use `..` for an open end"),
        );
    }

    #[cold]
    #[inline(never)]
    pub(super) fn err_struct_lit_in_cond(&mut self, lit_span: Span) {
        let lit_text = self.slice(lit_span).to_string();
        self.push_error(
            SyntaxError::new(
                "struct literal cannot be used directly in an `if` or `for` condition",
                lit_span,
            )
            .with_fix(format!(
                "put the struct literal in parentheses: `({lit_text})`"
            )),
        );
    }
}
