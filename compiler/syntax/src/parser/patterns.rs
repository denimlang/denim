//! `switch` pattern parsing (literals, ranges, wildcards, and nested enum variants).

use crate::ast::{Pattern, PatternKind};
use crate::span::{Span, SyntaxError};
use crate::token::TokenKind;

use super::Parser;

impl Parser<'_> {
    pub(super) fn parse_pattern(&mut self) -> Option<Pattern> {
        let start_span = self.current().span;
        if !self.enter_nesting(start_span) {
            return None;
        }
        let res = self.parse_pattern_inner();
        self.leave_nesting();
        res
    }

    fn parse_pattern_inner(&mut self) -> Option<Pattern> {
        let lhs = self.parse_pattern_atom()?;
        if matches!(self.peek_kind(), TokenKind::DotDot | TokenKind::DotDotEq) {
            let inclusive = matches!(self.peek_kind(), TokenKind::DotDotEq);
            let op_span = self.advance_span();
            let Some(rhs) = self.parse_pattern_atom() else {
                self.push_error(
                    SyntaxError::new("expected an end value after range in `case`", op_span)
                        .with_fix("write a range like `'0'..='9'` or `0..10`"),
                );
                return None;
            };
            if matches!(self.peek_kind(), TokenKind::DotDot | TokenKind::DotDotEq) {
                let extra = self.advance_span();
                self.err_chained_range(extra);
            }
            let span = Span::new(lhs.span.start, rhs.span.end);
            return Some(Pattern {
                kind: PatternKind::Range {
                    start: Box::new(lhs),
                    end: Box::new(rhs),
                    inclusive,
                },
                span,
            });
        }
        Some(lhs)
    }

    #[inline(never)]
    fn parse_pattern_atom(&mut self) -> Option<Pattern> {
        match self.peek_kind() {
            TokenKind::True => {
                let span = self.advance_span();
                Some(Pattern {
                    kind: PatternKind::BoolLit(true),
                    span,
                })
            }
            TokenKind::False => {
                let span = self.advance_span();
                Some(Pattern {
                    kind: PatternKind::BoolLit(false),
                    span,
                })
            }
            TokenKind::IntLit(v) => {
                let val = *v;
                let span = self.advance_span();
                Some(Pattern {
                    kind: PatternKind::IntLit {
                        negative: false,
                        value: val,
                    },
                    span,
                })
            }
            TokenKind::FloatLit(_) => {
                let span = self.advance_span();
                self.push_error(
                    SyntaxError::new("cannot switch on float values", span)
                        .with_fix("use `if` / `else if` instead"),
                );
                None
            }
            TokenKind::CharLit(b) => {
                let val = u128::from(*b);
                let span = self.advance_span();
                Some(Pattern {
                    kind: PatternKind::IntLit {
                        negative: false,
                        value: val,
                    },
                    span,
                })
            }
            TokenKind::Minus => self.parse_neg_pattern(),
            TokenKind::StringLit(_) => {
                let tok = self.advance();
                let TokenKind::StringLit(s) = tok.kind else {
                    unreachable!()
                };
                Some(Pattern {
                    kind: PatternKind::StringLit(s),
                    span: tok.span,
                })
            }
            TokenKind::InterpStart(_) => {
                let expr = self.parse_string_interp()?;
                self.push_error(
                    SyntaxError::new(
                        "`case` string patterns cannot use `{...}` interpolation",
                        expr.span,
                    )
                    .with_fix("use a plain string literal like `\"help\"`"),
                );
                Some(Pattern {
                    kind: PatternKind::StringLit(String::new()),
                    span: expr.span,
                })
            }
            TokenKind::Ident(s) if s == "_" => {
                let span = self.advance_span();
                Some(Pattern {
                    kind: PatternKind::Wildcard,
                    span,
                })
            }
            TokenKind::Dot => self.parse_context_variant_pattern(),
            TokenKind::Ident(_) => self.parse_variant_pattern(),
            _ => {
                self.err_expected("a pattern");
                None
            }
        }
    }

    #[inline(never)]
    fn parse_neg_pattern(&mut self) -> Option<Pattern> {
        let minus = self.advance_span();
        match self.peek_kind() {
            TokenKind::IntLit(v) => {
                let val = *v;
                let lit_span = self.advance_span();
                Some(Pattern {
                    kind: PatternKind::IntLit {
                        negative: true,
                        value: val,
                    },
                    span: Span::new(minus.start, lit_span.end),
                })
            }
            TokenKind::CharLit(b) => {
                let val = u128::from(*b);
                let lit_span = self.advance_span();
                Some(Pattern {
                    kind: PatternKind::IntLit {
                        negative: true,
                        value: val,
                    },
                    span: Span::new(minus.start, lit_span.end),
                })
            }
            TokenKind::Ident(_) => {
                let ident = self.expect_ident("a constant name after `-`")?;
                let span = Span::new(minus.start, ident.span.end);
                Some(Pattern {
                    kind: PatternKind::NegConst(ident),
                    span,
                })
            }
            TokenKind::FloatLit(_) => {
                let lit_span = self.advance_span();
                self.push_error(
                    SyntaxError::new(
                        "cannot switch on float values",
                        Span::new(minus.start, lit_span.end),
                    )
                    .with_fix("use `if` / `else if` instead"),
                );
                None
            }
            _ => {
                self.push_error(
                    SyntaxError::new(
                        "expected a number or constant name after `-` in pattern",
                        minus,
                    )
                    .with_fix("write a negative number like `-1` or `-LIMIT`"),
                );
                None
            }
        }
    }

    #[inline(never)]
    fn parse_variant_pattern(&mut self) -> Option<Pattern> {
        let first = self.expect_ident("a pattern")?;
        let start = first.span.start;
        let (pkg, qualifier, name) = if self.eat_span(&TokenKind::Dot).is_some() {
            let second = self.expect_ident("a variant or type name after `.`")?;
            if self.eat_span(&TokenKind::Dot).is_some() {
                let third = self.expect_ident("a variant name after `.`")?;
                (Some(Box::new(first)), Some(second), third)
            } else {
                (None, Some(first), second)
            }
        } else {
            (None, None, first)
        };
        let mut end = name.span.end;
        let args = if let Some(lparen) = self.eat_span(&TokenKind::LParen) {
            if pkg.is_none()
                && qualifier.is_none()
                && name.name == "Ok"
                && matches!(self.peek_kind(), TokenKind::LParen)
                && matches!(self.peek_kind_at(1), TokenKind::RParen)
                && matches!(self.peek_kind_at(2), TokenKind::RParen)
            {
                let inner_lp = self.advance_span();
                let inner_rp = self.advance_span();
                let outer_rp = self.advance_span();
                let inner_span = Span::new(inner_lp.start, inner_rp.end);
                self.push_error(
                    SyntaxError::new("`Ok()` takes no value", inner_span)
                        .with_code_fix(Span::new(lparen.end, outer_rp.start), ""),
                );
                end = outer_rp.end;
                Some(Vec::new())
            } else {
                let mut subpats = Vec::new();
                while !self.at(&TokenKind::RParen)
                    && !self.at_eof()
                    && !self.at_item_start()
                    && !self.depth_exceeded
                {
                    let pat = self.parse_pattern()?;
                    subpats.push(pat);
                    if self.eat_span(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                let rparen = self.expect_closing(
                    &TokenKind::RParen,
                    "`(`",
                    "`)`",
                    lparen,
                    "pattern arguments opened here",
                )?;
                end = rparen.end;
                Some(subpats)
            }
        } else {
            None
        };
        Some(Pattern {
            kind: PatternKind::Variant {
                pkg,
                qualifier,
                name,
                args,
                leading_dot: false,
            },
            span: Span::new(start, end),
        })
    }

    #[inline(never)]
    fn parse_context_variant_pattern(&mut self) -> Option<Pattern> {
        let dot = self.advance_span();
        let name = self.expect_ident("a variant name after `.`")?;
        let mut end = name.span.end;
        let args = if let Some(lparen) = self.eat_span(&TokenKind::LParen) {
            let mut subpats = Vec::new();
            while !self.at(&TokenKind::RParen)
                && !self.at_eof()
                && !self.at_item_start()
                && !self.depth_exceeded
            {
                let pat = self.parse_pattern()?;
                subpats.push(pat);
                if self.eat_span(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            let rparen = self.expect_closing(
                &TokenKind::RParen,
                "`(`",
                "`)`",
                lparen,
                "pattern arguments opened here",
            )?;
            end = rparen.end;
            Some(subpats)
        } else {
            None
        };
        Some(Pattern {
            kind: PatternKind::Variant {
                pkg: None,
                qualifier: None,
                name,
                args,
                leading_dot: true,
            },
            span: Span::new(dot.start, end),
        })
    }
}
