//! Type expression parsing.

use crate::ast::{
    BinaryOp, ExprKind, FnType, FnTypeParam, GenericType, Ident, ParamMode, QualifiedType,
    TypeExpr, TypeKind, TypeRule, TypeRuleKind,
};
use crate::span::{Span, SyntaxError};
use crate::token::TokenKind;

use super::{Parser, can_start_type};

impl Parser<'_> {
    pub(super) fn parse_type(&mut self) -> Option<TypeExpr> {
        let start_span = self.current().span;
        if !self.enter_nesting(start_span) {
            return None;
        }

        let result = match self.peek_kind() {
            TokenKind::LBracket => {
                let lbracket = self.advance_span();
                if self.eat_span(&TokenKind::RBracket).is_some() {
                    self.parse_type().map(|elem| {
                        let span = Span::new(lbracket.start, elem.span.end);
                        TypeExpr {
                            kind: TypeKind::View {
                                elem: Box::new(elem),
                            },
                            span,
                        }
                    })
                } else {
                    self.parse_list_or_array_type(lbracket)
                }
            }
            TokenKind::Ident(_) if !matches!(self.peek_kind(), TokenKind::Ident(s) if (s == "ref" || s == "weak") && can_start_type(self.peek_kind_at(1))) => {
                self.parse_named_or_generic_type()
            }
            _ => self.parse_special_type(),
        };

        let result = result.map(|ty| self.parse_type_rule(ty));
        self.leave_nesting();
        result
    }

    /// Parses an optional inline rule on a type (`int in 0..10`, `int in lo..=hi`, `int >= lo`).
    #[inline(never)]
    fn parse_type_rule(&mut self, ty: TypeExpr) -> TypeExpr {
        if let Some(in_span) = self.eat_span(&TokenKind::In) {
            let Some(range_expr) = self.parse_expr_bp(0, false) else {
                return ty;
            };
            let rule_span = Span::new(in_span.start, range_expr.span.end);
            if let ExprKind::Range {
                start: Some(lo),
                end: Some(hi),
                inclusive,
            } = range_expr.kind
            {
                let full_span = Span::new(ty.span.start, rule_span.end);
                return TypeExpr {
                    kind: TypeKind::Ruled {
                        base: Box::new(ty),
                        rule: Box::new(TypeRule {
                            kind: TypeRuleKind::Range { lo, hi, inclusive },
                            span: rule_span,
                        }),
                    },
                    span: full_span,
                };
            }
            self.push_error(
                SyntaxError::new(
                    "expected a bounded range after `in` in type rule",
                    rule_span,
                )
                .with_fix("write `in lo..hi` or `in lo..=hi`"),
            );
            return ty;
        }
        let cmp_op = match self.peek_kind() {
            TokenKind::Lt => Some(BinaryOp::Lt),
            TokenKind::LtEq => Some(BinaryOp::LtEq),
            TokenKind::Gt => Some(BinaryOp::Gt),
            TokenKind::GtEq => Some(BinaryOp::GtEq),
            TokenKind::EqEq => Some(BinaryOp::Eq),
            TokenKind::BangEq => Some(BinaryOp::NotEq),
            _ => None,
        };
        if let Some(op) = cmp_op {
            let op_span = self.advance_span();
            let Some(rhs) = self.parse_expr_bp(0, false) else {
                return ty;
            };
            let rule_span = Span::new(op_span.start, rhs.span.end);
            let full_span = Span::new(ty.span.start, rule_span.end);
            return TypeExpr {
                kind: TypeKind::Ruled {
                    base: Box::new(ty),
                    rule: Box::new(TypeRule {
                        kind: TypeRuleKind::Cmp {
                            op,
                            rhs: Box::new(rhs),
                        },
                        span: rule_span,
                    }),
                },
                span: full_span,
            };
        }
        ty
    }

    #[inline(never)]
    fn parse_list_or_array_type(&mut self, lbracket: Span) -> Option<TypeExpr> {
        if self.eat_span(&TokenKind::DotDot).is_some() {
            self.expect_closing(
                &TokenKind::RBracket,
                "`[`",
                "`]`",
                lbracket,
                "list type opened here",
            )?;
            let elem = self.parse_type()?;
            let span = Span::new(lbracket.start, elem.span.end);
            Some(TypeExpr {
                kind: TypeKind::List {
                    elem: Box::new(elem),
                },
                span,
            })
        } else {
            let len = self.parse_expr_checked(true)?;
            self.expect_closing(
                &TokenKind::RBracket,
                "`[`",
                "`]`",
                lbracket,
                "array type opened here",
            )?;
            let elem = self.parse_type()?;
            let span = Span::new(lbracket.start, elem.span.end);
            Some(TypeExpr {
                kind: TypeKind::Array {
                    len: Box::new(len),
                    elem: Box::new(elem),
                },
                span,
            })
        }
    }

    #[inline(never)]
    fn parse_special_type(&mut self) -> Option<TypeExpr> {
        match self.peek_kind() {
            TokenKind::Mut if matches!(self.peek_kind_at(1), TokenKind::Fn) => {
                self.parse_fn_type(true)
            }
            TokenKind::Fn => self.parse_fn_type(false),
            TokenKind::Ident(s)
                if (s == "ref" || s == "weak") && can_start_type(self.peek_kind_at(1)) =>
            {
                let is_weak = s == "weak";
                let kw = self.advance_span();
                let inner = self.parse_type()?;
                let span = Span::new(kw.start, inner.span.end);
                let kind = if is_weak {
                    TypeKind::Weak {
                        inner: Box::new(inner),
                    }
                } else {
                    TypeKind::Ref {
                        inner: Box::new(inner),
                    }
                };
                Some(TypeExpr { kind, span })
            }
            TokenKind::LParen => {
                let lparen = self.advance_span();
                if let Some(rparen) = self.eat_span(&TokenKind::RParen) {
                    let unit_span = Span::new(lparen.start, rparen.end);
                    self.push_error(
                        SyntaxError::new("the empty type is written `void`, not `()`", unit_span)
                            .with_code_fix(unit_span, "void"),
                    );
                    return Some(TypeExpr {
                        kind: TypeKind::Named(Ident {
                            name: "void".to_string(),
                            span: unit_span,
                        }),
                        span: unit_span,
                    });
                }
                let mut end = lparen.end;
                while !self.at(&TokenKind::RParen)
                    && !self.at_eof()
                    && !self.at_item_start()
                    && !self.depth_exceeded
                {
                    let Some(t) = self.parse_type() else {
                        break;
                    };
                    end = t.span.end;
                    if self.eat_span(&TokenKind::Comma).is_none() {
                        break;
                    }
                }
                if let Some(rp) = self.eat_span(&TokenKind::RParen) {
                    end = rp.end;
                }
                self.push_error(
                    SyntaxError::new(
                        "there are no tuples; use a struct",
                        Span::new(lparen.start, end),
                    )
                    .with_fix("define a struct with named fields"),
                );
                None
            }
            _ => {
                self.err_expected("a type");
                None
            }
        }
    }

    #[inline(never)]
    fn parse_fn_type(&mut self, is_mut: bool) -> Option<TypeExpr> {
        let mut_kw = if is_mut {
            Some(self.advance_span())
        } else {
            None
        };
        let fn_kw = self.expect(&TokenKind::Fn, "`fn`")?;
        let start = mut_kw.map_or(fn_kw.start, |m| m.start);
        let lparen = self.expect(&TokenKind::LParen, "`(` in function type")?;
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen)
            && !self.at_eof()
            && !self.at_item_start()
            && !self.depth_exceeded
        {
            let pstart = self.current().span.start;
            let mode = if self.eat_span(&TokenKind::Mut).is_some() {
                ParamMode::Mut
            } else if self.eat_span(&TokenKind::Own).is_some() {
                ParamMode::Own
            } else {
                ParamMode::Read
            };
            // Allow optional `name: Type` in `fn(...)` type syntax.
            if matches!(self.peek_kind(), TokenKind::Ident(_))
                && matches!(self.peek_kind_at(1), TokenKind::Colon)
            {
                self.advance_span();
                self.advance_span();
            }
            let ty = self.parse_type()?;
            let pspan = Span::new(pstart, ty.span.end);
            params.push(FnTypeParam {
                mode,
                ty,
                span: pspan,
            });
            if self.eat_span(&TokenKind::Comma).is_none() {
                break;
            }
        }
        let rparen = self.expect_closing(
            &TokenKind::RParen,
            "`(`",
            "`)`",
            lparen,
            "function type opened here",
        )?;
        let (return_type, end) = if let Some(arrow) = self.eat_span(&TokenKind::Arrow) {
            if let Some(unit_end) = self.try_eat_unit_return_type(arrow) {
                (None, unit_end)
            } else {
                let ret = self.parse_type()?;
                let e = ret.span.end;
                (Some(ret), e)
            }
        } else {
            (None, rparen.end)
        };
        Some(TypeExpr {
            kind: TypeKind::Fn(Box::new(FnType {
                is_mut,
                params,
                return_type,
            })),
            span: Span::new(start, end),
        })
    }

    #[inline(never)]
    pub(super) fn parse_named_or_generic_type(&mut self) -> Option<TypeExpr> {
        let ident = self.expect_ident("a type name")?;
        if self.eat_span(&TokenKind::Dot).is_some() {
            let name = self.expect_ident("a type name after `.`")?;
            if let Some(lbracket) = self.eat_span(&TokenKind::LBracket) {
                let (args, rbracket) = self.parse_type_arg_list(lbracket)?;
                let span = Span::new(ident.span.start, rbracket.end);
                return Some(TypeExpr {
                    kind: TypeKind::Qualified(Box::new(QualifiedType {
                        pkg: ident,
                        name,
                        args,
                    })),
                    span,
                });
            }
            let span = Span::new(ident.span.start, name.span.end);
            return Some(TypeExpr {
                kind: TypeKind::Qualified(Box::new(QualifiedType {
                    pkg: ident,
                    name,
                    args: Vec::new(),
                })),
                span,
            });
        }
        if let Some(lbracket) = self.eat_span(&TokenKind::LBracket) {
            if ident.name == "Option"
                && matches!(self.peek_kind(), TokenKind::LParen)
                && matches!(self.peek_kind_at(1), TokenKind::RParen)
                && matches!(self.peek_kind_at(2), TokenKind::RBracket)
            {
                let _ = self.advance_span();
                let _ = self.advance_span();
                let rb = self.advance_span();
                let full_span = Span::new(ident.span.start, rb.end);
                self.push_error(
                    SyntaxError::new(
                        "`Option[()]` can only say \"present or not\"; use `bool`",
                        full_span,
                    )
                    .with_code_fix(full_span, "bool"),
                );
                return Some(TypeExpr {
                    kind: TypeKind::Named(Ident {
                        name: "bool".to_string(),
                        span: full_span,
                    }),
                    span: full_span,
                });
            }
            let (args, rbracket) = self.parse_type_arg_list(lbracket)?;
            let span = Span::new(ident.span.start, rbracket.end);
            Some(TypeExpr {
                kind: TypeKind::Generic(Box::new(GenericType { name: ident, args })),
                span,
            })
        } else {
            let span = ident.span;
            Some(TypeExpr {
                kind: TypeKind::Named(ident),
                span,
            })
        }
    }

    pub(super) fn parse_type_arg_list(&mut self, lbracket: Span) -> Option<(Vec<TypeExpr>, Span)> {
        let mut args = Vec::new();
        let mut arg_err = false;
        while !self.at(&TokenKind::RBracket)
            && !self.at_eof()
            && (!self.at_item_start() || self.at(&TokenKind::Fn))
            && !self.depth_exceeded
        {
            let Some(arg) = self.parse_type() else {
                arg_err = true;
                break;
            };
            args.push(arg);
            if self.eat_span(&TokenKind::Comma).is_none() {
                break;
            }
        }
        if arg_err {
            while !matches!(
                self.peek_kind(),
                TokenKind::RBracket
                    | TokenKind::RParen
                    | TokenKind::LBrace
                    | TokenKind::Newline
                    | TokenKind::Eof
            ) && (!self.at_item_start() || self.at(&TokenKind::Fn))
            {
                self.pos += 1;
            }
            let _ = self.eat_span(&TokenKind::RBracket);
            return None;
        }
        let rbracket = self.expect_closing(
            &TokenKind::RBracket,
            "`[`",
            "`]`",
            lbracket,
            "type argument list opened here",
        )?;
        Some((args, rbracket))
    }

    /// Diagnoses a Rust-style `-> ()` empty return type and offers a code fix removing it.
    pub(super) fn try_eat_unit_return_type(&mut self, arrow: Span) -> Option<usize> {
        if !matches!(self.peek_kind(), TokenKind::LParen)
            || !matches!(self.peek_kind_at(1), TokenKind::RParen)
        {
            return None;
        }
        let _lp = self.advance_span();
        let rp = self.advance_span();
        let ret_span = Span::new(arrow.start, rp.end);
        let fix_start = self.source[..arrow.start].trim_end_matches(' ').len();
        self.push_error(
            SyntaxError::new("functions that return nothing omit `-> ()`", ret_span)
                .with_code_fix(Span::new(fix_start, rp.end), ""),
        );
        Some(rp.end)
    }

    /// Replaces the `Option[()]` -> `bool` code fix with a plain hint when the body uses `None` or
    /// `Some(...)`, since replacing only the return type would leave the body invalid. Also
    /// suppresses redundant `` `()` is not a value here `` errors on `Some(())` in that body.
    pub(super) fn downgrade_option_unit_fix_if_body_uses_option(
        &mut self,
        ret_err_start: usize,
        body_tok_start: usize,
        body_tok_end: usize,
    ) {
        let end = body_tok_end.min(self.tokens.len());
        let start = body_tok_start.min(end);
        let mut body_uses_option = false;
        let mut some_unit_spans = Vec::new();
        for (i, tok) in self.tokens[start..end].iter().enumerate() {
            let abs = start + i;
            match &tok.kind {
                TokenKind::Ident(s) if s == "None" => body_uses_option = true,
                TokenKind::Ident(s) if s == "Some" => {
                    if matches!(
                        self.tokens.get(abs + 1).map(|t| &t.kind),
                        Some(TokenKind::LParen)
                    ) {
                        body_uses_option = true;
                        if let (Some(inner_lp), Some(inner_rp), Some(outer_rp)) = (
                            self.tokens.get(abs + 2),
                            self.tokens.get(abs + 3),
                            self.tokens.get(abs + 4),
                        ) && matches!(inner_lp.kind, TokenKind::LParen)
                            && matches!(inner_rp.kind, TokenKind::RParen)
                            && matches!(outer_rp.kind, TokenKind::RParen)
                        {
                            some_unit_spans.push(Span::new(inner_lp.span.start, inner_rp.span.end));
                        }
                    }
                }
                _ => {}
            }
        }
        if !body_uses_option {
            return;
        }
        let err_start = ret_err_start.min(self.errors.len());
        let mut option_unit_fired = false;
        for err in &mut self.errors[err_start..] {
            if err.message == "`Option[()]` can only say \"present or not\"; use `bool`" {
                option_unit_fired = true;
                err.fix = None;
                err.hint = Some(
                    "change the return type to `bool` and return `true` or `false`".to_string(),
                );
            }
        }
        if option_unit_fired && !some_unit_spans.is_empty() {
            let mut idx = 0usize;
            self.errors.retain(|err| {
                let keep = idx < err_start
                    || err.message != "`()` is not a value here"
                    || !some_unit_spans.contains(&err.span);
                idx += 1;
                keep
            });
        }
    }
}
