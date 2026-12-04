//! Cold error-reporting helpers for the parser.
//!
//! Marked `#[cold]` and `#[inline(never)]` so recursive parser frames stay small in debug builds.

use crate::span::{Span, SyntaxError};
use crate::token::TokenKind;

use super::{MAX_NESTING_DEPTH, Parser, describe_token};

impl Parser<'_> {
    #[cold]
    #[inline(never)]
    pub(super) fn err_nesting_too_deep(&mut self, span: Span) {
        self.errors.push(
            SyntaxError::new("nesting is too deep", span)
                .with_note(format!(
                    "maximum nesting depth of {MAX_NESTING_DEPTH} exceeded"
                ))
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
        let cur = self.current().clone();
        self.push_error(
            SyntaxError::new(
                format!(
                    "expected end of line or `}}` after statement, found {}",
                    describe_token(&cur.kind)
                ),
                cur.span,
            )
            .with_fix("put each statement on its own line"),
        );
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
