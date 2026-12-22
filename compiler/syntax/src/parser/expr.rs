//! Pratt expression parser, postfix operations, calls, and primary expressions.

use crate::ast::{
    BinaryOp, CallArg, Expr, ExprKind, OrFallback, ParamMode, QualifiedType, TypeConvExpr,
    TypeExpr, TypeKind, UnaryOp,
};
use crate::span::{Span, SyntaxError};
use crate::token::{TokenKind, is_builtin_type_name};

use super::{MAX_NESTING_DEPTH, Parser, can_start_expr, ends_value};

const PREFIX_BP: u8 = 24;
const RANGE_LEFT_BP: u8 = 2;
const RANGE_RIGHT_BP: u8 = 3;
const OR_LEFT_BP: u8 = 1;

impl Parser<'_> {
    /// Parses an expression and enforces the parenthesization rule for mixed bit operators.
    pub(super) fn parse_expr_checked(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        let expr = self.parse_expr_bp(0, allow_struct_lit)?;
        self.check_bitwise_parens(&expr);
        Some(expr)
    }

    /// Pratt expression parser. Handles `(` grouping and unary prefix operators directly
    /// so deep paren/unary nesting uses one small stack frame per level.
    pub(super) fn parse_expr_bp(&mut self, min_bp: u8, allow_struct_lit: bool) -> Option<Expr> {
        let mut lhs = match self.peek_kind() {
            TokenKind::LParen if !self.looks_like_paren_closure(0) => {
                let lparen = self.advance_span();
                if let Some(rparen) = self.eat_span(&TokenKind::RParen) {
                    return self.report_unit_value_error(lparen, rparen);
                }
                if !self.enter_nesting(lparen) {
                    return None;
                }
                let inner = self.parse_expr_bp(0, true);
                if self.at(&TokenKind::Comma) {
                    return self.parse_tuple_error(lparen, inner);
                }
                self.leave_nesting();
                let inner = inner?;
                if self.at(&TokenKind::In)
                    && matches!(&inner.kind, ExprKind::Ident(id) if is_builtin_type_name(&id.name))
                {
                    return self.report_rule_conversion_in_parens(lparen);
                }
                let rparen = self.expect_closing(
                    &TokenKind::RParen,
                    "`(`",
                    "`)`",
                    lparen,
                    "opening `(` here",
                )?;
                let base = Expr {
                    kind: ExprKind::Group(Box::new(inner)),
                    span: Span::new(lparen.start, rparen.end),
                };
                self.maybe_parse_postfix(base)?
            }
            TokenKind::Minus | TokenKind::Bang | TokenKind::Tilde | TokenKind::Star => {
                let op = unary_op_from_token(self.peek_kind());
                let op_span = self.advance_span();
                if !self.enter_nesting(op_span) {
                    return None;
                }
                let operand = self.parse_expr_bp(PREFIX_BP, allow_struct_lit);
                self.leave_nesting();
                let operand = operand?;
                let span = Span::new(op_span.start, operand.span.end);
                Expr {
                    kind: ExprKind::Unary {
                        op,
                        expr: Box::new(operand),
                    },
                    span,
                }
            }
            TokenKind::PlusPlus => self.parse_prefix_plus_plus(allow_struct_lit)?,
            TokenKind::DotDot | TokenKind::DotDotEq => self.parse_prefix_range(allow_struct_lit)?,
            _ => {
                let base = self.parse_primary(allow_struct_lit)?;
                self.maybe_parse_postfix(base)?
            }
        };

        let mut chain_depth = 0usize;
        loop {
            if self.depth_exceeded {
                return None;
            }
            if self.at(&TokenKind::Or) && OR_LEFT_BP >= min_bp {
                if !self.bump_chain_depth(&mut chain_depth, self.current().span) {
                    return None;
                }
                lhs = self.parse_or_rhs(lhs, OR_LEFT_BP, allow_struct_lit)?;
                continue;
            }
            if self.at(&TokenKind::Or) {
                break;
            }
            if self.at(&TokenKind::Question) {
                return self.parse_ternary_error(lhs, allow_struct_lit);
            }
            if matches!(self.peek_kind(), TokenKind::DotDot | TokenKind::DotDotEq) {
                if RANGE_LEFT_BP < min_bp {
                    break;
                }
                lhs = self.parse_infix_range(lhs, allow_struct_lit)?;
                continue;
            }
            let Some((op, left_bp, right_bp)) = infix_binding_power(self.peek_kind()) else {
                break;
            };
            if left_bp < min_bp || !self.bump_chain_depth(&mut chain_depth, self.current().span) {
                if left_bp < min_bp {
                    break;
                }
                return None;
            }
            self.advance_span();
            let rhs = self.parse_expr_bp(right_bp, allow_struct_lit)?;
            let span = Span::new(lhs.span.start, rhs.span.end);
            lhs = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            };
        }

        Some(lhs)
    }

    fn bump_chain_depth(&mut self, chain_depth: &mut usize, span: Span) -> bool {
        if self.depth + *chain_depth >= MAX_NESTING_DEPTH {
            self.err_nesting_too_deep(span);
            return false;
        }
        *chain_depth += 1;
        true
    }

    #[cold]
    #[inline(never)]
    fn parse_prefix_plus_plus(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        let tok = self.advance_span();
        let operand = self.parse_expr_bp(PREFIX_BP, allow_struct_lit)?;
        self.err_plus_plus(operand.span, Span::new(tok.start, operand.span.end));
        Some(operand)
    }

    #[inline(never)]
    fn parse_prefix_range(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        let inclusive = matches!(self.peek_kind(), TokenKind::DotDotEq);
        let op_span = self.advance_span();
        if can_start_expr(self.peek_kind()) {
            let rhs = self.parse_expr_bp(RANGE_RIGHT_BP, allow_struct_lit)?;
            let span = Span::new(op_span.start, rhs.span.end);
            Some(Expr {
                kind: ExprKind::Range {
                    start: None,
                    end: Some(Box::new(rhs)),
                    inclusive,
                },
                span,
            })
        } else {
            if inclusive {
                self.err_open_inclusive_range(op_span);
            }
            Some(Expr {
                kind: ExprKind::Range {
                    start: None,
                    end: None,
                    inclusive,
                },
                span: op_span,
            })
        }
    }

    #[cold]
    #[inline(never)]
    fn parse_ternary_error(&mut self, lhs: Expr, allow_struct_lit: bool) -> Option<Expr> {
        let q_span = self.advance_span();
        let mut end = q_span.end;
        if can_start_expr(self.peek_kind())
            && let Some(then_e) = self.parse_expr_bp(0, allow_struct_lit)
        {
            end = then_e.span.end;
            if self.eat_span(&TokenKind::Colon).is_some()
                && let Some(else_e) = self.parse_expr_bp(0, allow_struct_lit)
            {
                end = else_e.span.end;
            }
        }
        self.err_ternary(Span::new(lhs.span.start, end));
        Some(lhs)
    }

    #[inline(never)]
    fn parse_infix_range(&mut self, lhs: Expr, allow_struct_lit: bool) -> Option<Expr> {
        let inclusive = matches!(self.peek_kind(), TokenKind::DotDotEq);
        let op_span = self.advance_span();
        if matches!(lhs.kind, ExprKind::Range { .. }) {
            self.err_chained_range(op_span);
        }

        let (end, end_span) = if can_start_expr(self.peek_kind()) {
            let rhs = self.parse_expr_bp(RANGE_RIGHT_BP, allow_struct_lit)?;
            let s = rhs.span.end;
            (Some(Box::new(rhs)), s)
        } else {
            if inclusive {
                self.err_open_inclusive_range(op_span);
            }
            (None, op_span.end)
        };

        let span = Span::new(lhs.span.start, end_span);
        Some(Expr {
            kind: ExprKind::Range {
                start: Some(Box::new(lhs)),
                end,
                inclusive,
            },
            span,
        })
    }

    #[inline(never)]
    fn parse_ref_or_weak_expr(&mut self, prefix_bp: u8, allow_struct_lit: bool) -> Option<Expr> {
        let is_weak = matches!(self.peek_kind(), TokenKind::Ident(s) if s == "weak");
        let kw = self.advance_span();
        if !self.enter_nesting(kw) {
            return None;
        }
        let operand = self.parse_expr_bp(prefix_bp, allow_struct_lit);
        self.leave_nesting();
        let operand = operand?;
        let span = Span::new(kw.start, operand.span.end);
        let kind = if is_weak {
            ExprKind::Weak(Box::new(operand))
        } else {
            ExprKind::Ref(Box::new(operand))
        };
        Some(Expr { kind, span })
    }

    #[inline(never)]
    fn parse_own_expr(&mut self, prefix_bp: u8, allow_struct_lit: bool) -> Option<Expr> {
        let kw = self.advance_span();
        if !self.enter_nesting(kw) {
            return None;
        }
        let operand = self.parse_expr_bp(prefix_bp, allow_struct_lit);
        self.leave_nesting();
        let operand = operand?;
        let span = Span::new(kw.start, operand.span.end);
        Some(Expr {
            kind: ExprKind::Own(Box::new(operand)),
            span,
        })
    }

    #[inline(never)]
    fn parse_or_rhs(&mut self, lhs: Expr, or_bp: u8, allow_struct_lit: bool) -> Option<Expr> {
        self.advance_span(); // `or`
        let fallback = if self.at(&TokenKind::LBrace) {
            let body = self.parse_block()?;
            OrFallback::Block {
                binding: None,
                body,
            }
        } else if self.looks_like_or_binding_block() {
            let binding = self.expect_ident("an error name after `or`")?;
            let body = self.parse_block()?;
            OrFallback::Block {
                binding: Some(binding),
                body,
            }
        } else {
            let default_expr = self.parse_expr_bp(or_bp, allow_struct_lit)?;
            OrFallback::Default(Box::new(default_expr))
        };
        let end = match &fallback {
            OrFallback::Default(e) => e.span.end,
            OrFallback::Block { body, .. } => body.span.end,
        };
        let span = Span::new(lhs.span.start, end);
        Some(Expr {
            kind: ExprKind::Or {
                expr: Box::new(lhs),
                fallback: Box::new(fallback),
            },
            span,
        })
    }

    fn maybe_parse_postfix(&mut self, expr: Expr) -> Option<Expr> {
        if matches!(
            self.peek_kind(),
            TokenKind::Dot
                | TokenKind::LParen
                | TokenKind::LBracket
                | TokenKind::PlusPlus
                | TokenKind::Question
        ) {
            self.parse_postfix(expr)
        } else {
            Some(expr)
        }
    }

    fn looks_like_ternary_after_question(&self) -> bool {
        let mut idx = 1;
        let mut paren = 0usize;
        let mut bracket = 0usize;
        let mut brace = 0usize;
        let mut saw_expr_tok = false;
        while let Some(tok) = self.tokens.get(self.pos + idx) {
            match tok.kind {
                TokenKind::LParen => {
                    paren += 1;
                    saw_expr_tok = true;
                }
                TokenKind::RParen => {
                    if paren == 0 {
                        return false;
                    }
                    paren -= 1;
                }
                TokenKind::LBracket => {
                    bracket += 1;
                    saw_expr_tok = true;
                }
                TokenKind::RBracket => {
                    if bracket == 0 {
                        return false;
                    }
                    bracket -= 1;
                }
                TokenKind::LBrace => {
                    brace += 1;
                    saw_expr_tok = true;
                }
                TokenKind::RBrace => {
                    if brace == 0 {
                        return false;
                    }
                    brace -= 1;
                }
                TokenKind::Colon if paren == 0 && bracket == 0 && brace == 0 => {
                    return saw_expr_tok;
                }
                TokenKind::Newline | TokenKind::Comma | TokenKind::Eof
                    if paren == 0 && bracket == 0 && brace == 0 =>
                {
                    return false;
                }
                _ => {
                    saw_expr_tok = true;
                }
            }
            idx += 1;
        }
        false
    }

    /// Distinguishes `expr or e { ... }` from `expr or Point{x: 1}` / `expr or Point{}`.
    fn looks_like_or_binding_block(&self) -> bool {
        let TokenKind::Ident(name) = self.peek_kind() else {
            return false;
        };
        if self.peek_kind_at(1) != &TokenKind::LBrace {
            return false;
        }
        let mut idx = 2;
        while matches!(self.peek_kind_at(idx), TokenKind::Newline) {
            idx += 1;
        }
        match self.peek_kind_at(idx) {
            // `Point{x: 1}` has `Ident :` inside `{`.
            TokenKind::Ident(_) if self.peek_kind_at(idx + 1) == &TokenKind::Colon => false,
            // `Point{}` is a zero-value struct literal; `e {}` is an empty `or` block.
            TokenKind::RBrace => !name.chars().next().is_some_and(char::is_uppercase),
            _ => true,
        }
    }

    #[inline(never)]
    fn parse_postfix(&mut self, mut expr: Expr) -> Option<Expr> {
        let mut chain_depth = 0usize;
        loop {
            if self.depth_exceeded {
                return None;
            }
            if matches!(
                self.peek_kind(),
                TokenKind::Question | TokenKind::Dot | TokenKind::LParen | TokenKind::LBracket
            ) {
                let span = self.current().span;
                if !self.bump_chain_depth(&mut chain_depth, span) {
                    return None;
                }
            }
            match self.peek_kind() {
                TokenKind::PlusPlus => {
                    let pp = self.advance_span();
                    self.err_plus_plus(expr.span, Span::new(expr.span.start, pp.end));
                }
                TokenKind::Question => {
                    if self.looks_like_ternary_after_question() {
                        break;
                    }
                    let q = self.advance_span();
                    let span = Span::new(expr.span.start, q.end);
                    expr = Expr {
                        kind: ExprKind::Try(Box::new(expr)),
                        span,
                    };
                }
                TokenKind::Dot => expr = self.parse_dot_postfix(expr)?,
                TokenKind::LParen => {
                    if let ExprKind::Ident(id) = &expr.kind
                        && id.name == "Ok"
                        && matches!(self.peek_kind_at(1), TokenKind::LParen)
                        && matches!(self.peek_kind_at(2), TokenKind::RParen)
                        && matches!(self.peek_kind_at(3), TokenKind::RParen)
                    {
                        let outer_lp = self.advance_span();
                        let inner_lp = self.advance_span();
                        let inner_rp = self.advance_span();
                        let outer_rp = self.advance_span();
                        let inner_span = Span::new(inner_lp.start, inner_rp.end);
                        self.push_error(
                            SyntaxError::new("`Ok()` takes no value", inner_span)
                                .with_code_fix(Span::new(outer_lp.end, outer_rp.start), ""),
                        );
                        let span = Span::new(expr.span.start, outer_rp.end);
                        expr = Expr {
                            kind: ExprKind::Call {
                                callee: Box::new(expr),
                                args: Vec::new(),
                            },
                            span,
                        };
                        continue;
                    }
                    let (args, end) = self.parse_call_args()?;
                    let span = Span::new(expr.span.start, end);
                    expr = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(expr),
                            args,
                        },
                        span,
                    };
                }
                TokenKind::LBracket => expr = self.parse_index_postfix(expr)?,
                _ => break,
            }
        }

        Some(expr)
    }

    fn parse_dot_postfix(&mut self, expr: Expr) -> Option<Expr> {
        self.advance_span();
        let field = self.expect_ident("a field or method name after `.`")?;
        if self.at(&TokenKind::LBracket) {
            let saved_pos = self.pos;
            let saved_err_len = self.errors.len();
            let saved_depth_exceeded = self.depth_exceeded;
            let saved_aborted = self.aborted_by_unclosed;
            let lbracket = self.advance_span();
            if let Some((type_args, _)) = self.parse_type_arg_list(lbracket)
                && !type_args.is_empty()
                && self.errors.len() == saved_err_len
                && self.at(&TokenKind::LParen)
            {
                let (args, end) = self.parse_call_args()?;
                let span = Span::new(expr.span.start, end);
                return Some(Expr {
                    kind: ExprKind::MethodCall {
                        receiver: Box::new(expr),
                        method: field,
                        type_args,
                        args,
                    },
                    span,
                });
            }
            self.pos = saved_pos;
            self.errors.truncate(saved_err_len);
            self.depth_exceeded = saved_depth_exceeded;
            self.aborted_by_unclosed = saved_aborted;
        }
        if self.at(&TokenKind::LParen) {
            let (args, end) = self.parse_call_args()?;
            let span = Span::new(expr.span.start, end);
            Some(Expr {
                kind: ExprKind::MethodCall {
                    receiver: Box::new(expr),
                    method: field,
                    type_args: Vec::new(),
                    args,
                },
                span,
            })
        } else {
            let span = Span::new(expr.span.start, field.span.end);
            Some(Expr {
                kind: ExprKind::Field {
                    object: Box::new(expr),
                    field,
                },
                span,
            })
        }
    }

    fn parse_index_postfix(&mut self, expr: Expr) -> Option<Expr> {
        let lbracket = self.advance_span();
        if !self.enter_nesting(lbracket) {
            return None;
        }
        let index = self.parse_expr_bp(0, true);
        self.leave_nesting();
        let index = index?;
        let rbracket = self.expect_closing(
            &TokenKind::RBracket,
            "`[`",
            "`]`",
            lbracket,
            "index opened here",
        )?;
        let span = Span::new(expr.span.start, rbracket.end);
        Some(Expr {
            kind: ExprKind::Index {
                object: Box::new(expr),
                index: Box::new(index),
            },
            span,
        })
    }

    #[cold]
    #[inline(never)]
    fn report_rule_conversion_in_parens(&mut self, lparen: Span) -> Option<Expr> {
        let rule_start = lparen.end;
        while !self.at(&TokenKind::RParen) && !self.at_eof() && !self.at(&TokenKind::Newline) {
            self.pos += 1;
        }
        let rparen = self.eat_span(&TokenKind::RParen)?;
        let rule_text = self
            .slice(Span::new(rule_start, rparen.start))
            .trim()
            .to_string();
        let mut end = rparen.end;
        let mut args_text = String::new();
        if self.at(&TokenKind::LParen) {
            let args_start = self.current().span.start;
            let mut depth = 0_usize;
            while !self.at_eof() && !self.at(&TokenKind::Newline) {
                match self.peek_kind() {
                    TokenKind::LParen => depth += 1,
                    TokenKind::RParen => depth -= 1,
                    _ => {}
                }
                end = self.advance_span().end;
                if depth == 0 {
                    break;
                }
            }
            args_text = self.slice(Span::new(args_start, end)).to_string();
        }
        self.push_error(
            SyntaxError::new(
                "a conversion that checks a rule needs a named type",
                Span::new(lparen.start, rparen.end),
            )
            .with_fix(format!(
                "write `type Name = {rule_text}` at the top of the file, then `Name{args_text}`"
            )),
        );
        None
    }

    #[cold]
    #[inline(never)]
    fn report_unit_value_error(&mut self, lparen: Span, rparen: Span) -> Option<Expr> {
        let unit_span = Span::new(lparen.start, rparen.end);
        self.push_error(SyntaxError::new("`()` is not a value here", unit_span));
        None
    }

    #[cold]
    #[inline(never)]
    fn parse_tuple_error(&mut self, lparen: Span, inner: Option<Expr>) -> Option<Expr> {
        let mut end = inner.as_ref().map_or(lparen.end, |e| e.span.end);
        while self.eat_span(&TokenKind::Comma).is_some() {
            if self.at(&TokenKind::RParen)
                || self.at_eof()
                || self.at_item_start()
                || self.depth_exceeded
            {
                break;
            }
            if let Some(next_expr) = self.parse_expr_bp(0, true) {
                end = next_expr.span.end;
            } else {
                break;
            }
        }
        self.leave_nesting();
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
        let inner = inner?;
        let base = Expr {
            kind: ExprKind::Group(Box::new(inner)),
            span: Span::new(lparen.start, end),
        };
        self.maybe_parse_postfix(base)
    }

    pub(super) fn parse_call_args(&mut self) -> Option<(Vec<CallArg>, usize)> {
        let lparen = self.expect(&TokenKind::LParen, "`(`")?;
        if !self.enter_nesting(lparen) {
            return None;
        }

        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen)
            && !self.at_eof()
            && !self.at_item_start()
            && !self.depth_exceeded
        {
            let start = self.current().span.start;
            let mode = if self.at(&TokenKind::Mut) && !self.looks_like_mut_closure() {
                self.advance_span();
                ParamMode::Mut
            } else if self.at(&TokenKind::Own) && !self.looks_like_own_closure() {
                self.advance_span();
                ParamMode::Own
            } else {
                ParamMode::Read
            };
            let Some(value) = self.parse_expr_bp(0, true) else {
                self.leave_nesting();
                return None;
            };
            let span = Span::new(start, value.span.end);
            args.push(CallArg {
                mutable: mode.is_mut(),
                mode,
                value,
                span,
            });
            if self.eat_span(&TokenKind::Comma).is_none() {
                if !self.at(&TokenKind::RParen)
                    && !self.at_eof()
                    && !self.at_item_start()
                    && (self.at(&TokenKind::Mut)
                        || self.at(&TokenKind::Own)
                        || can_start_expr(self.peek_kind()))
                {
                    let cur = self.current().clone();
                    self.push_error(
                        SyntaxError::new("missing `,` between call arguments", cur.span)
                            .with_label("expected `,` before this argument")
                            .with_safe_fix(Span::new(span.end, span.end), ",", "added \",\""),
                    );
                    continue;
                }
                break;
            }
        }
        self.leave_nesting();

        if self.depth_exceeded {
            return None;
        }
        let rparen =
            self.expect_closing(&TokenKind::RParen, "`(`", "`)`", lparen, "call opened here")?;
        Some((args, rparen.end))
    }

    #[inline(never)]
    pub(super) fn parse_type_conv(&mut self, ty: TypeExpr) -> Option<Expr> {
        let start = ty.span.start;
        let (args, end) = self.parse_call_args()?;
        Some(Expr {
            kind: ExprKind::TypeConv(Box::new(TypeConvExpr { ty, args })),
            span: Span::new(start, end),
        })
    }

    #[inline(never)]
    fn parse_primary(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        match self.peek_kind() {
            TokenKind::IntLit(v) => {
                let val = *v;
                let span = self.advance_span();
                Some(Expr {
                    kind: ExprKind::IntLit(val),
                    span,
                })
            }
            TokenKind::FloatLit(_) => {
                let tok = self.advance();
                let TokenKind::FloatLit(s) = tok.kind else {
                    unreachable!()
                };
                Some(Expr {
                    kind: ExprKind::FloatLit(s),
                    span: tok.span,
                })
            }
            TokenKind::CharLit(b) => {
                let val = u128::from(*b);
                let span = self.advance_span();
                Some(Expr {
                    kind: ExprKind::IntLit(val),
                    span,
                })
            }
            TokenKind::True => {
                let span = self.advance_span();
                Some(Expr {
                    kind: ExprKind::BoolLit(true),
                    span,
                })
            }
            TokenKind::False => {
                let span = self.advance_span();
                Some(Expr {
                    kind: ExprKind::BoolLit(false),
                    span,
                })
            }
            TokenKind::StringLit(_) => {
                let tok = self.advance();
                let TokenKind::StringLit(s) = tok.kind else {
                    unreachable!()
                };
                Some(Expr {
                    kind: ExprKind::StringLit(s),
                    span: tok.span,
                })
            }
            TokenKind::InterpStart(_) => self.parse_string_interp(),
            TokenKind::SelfKw => {
                let span = self.advance_span();
                Some(Expr {
                    kind: ExprKind::SelfExpr,
                    span,
                })
            }
            TokenKind::Mut if self.looks_like_mut_closure() => {
                self.parse_closure_expr(true, false, allow_struct_lit)
            }
            TokenKind::Own if self.looks_like_own_closure() => {
                self.parse_closure_expr(false, true, allow_struct_lit)
            }
            TokenKind::Own => self.parse_own_expr(PREFIX_BP, allow_struct_lit),
            TokenKind::LParen if self.looks_like_paren_closure(0) => {
                self.parse_closure_expr(false, false, allow_struct_lit)
            }
            TokenKind::Ident(_) if matches!(self.peek_kind_at(1), TokenKind::FatArrow) => {
                self.parse_closure_expr(false, false, allow_struct_lit)
            }
            TokenKind::Ident(s)
                if (s == "ref" || s == "weak")
                    && can_start_expr(self.peek_kind_at(1))
                    && !(matches!(self.peek_kind_at(1), TokenKind::Dot)
                        && self
                            .tokens
                            .get(self.pos + 1)
                            .is_some_and(|t| t.span.start == self.tokens[self.pos].span.end)) =>
            {
                self.parse_ref_or_weak_expr(PREFIX_BP, allow_struct_lit)
            }
            TokenKind::Ident(s) if s == "match" && self.looks_like_match() => {
                self.report_match_replaced();
                None
            }
            TokenKind::Ident(_) => self.parse_ident_primary(allow_struct_lit),
            TokenKind::Dot => self.parse_context_variant(),
            TokenKind::LBracket => self.parse_array_or_zero_lit(),
            TokenKind::If => self.parse_if_expr(allow_struct_lit),
            TokenKind::Switch => self.parse_switch(true).map(|sw| {
                let span = sw.span;
                Expr {
                    kind: ExprKind::Switch(Box::new(sw)),
                    span,
                }
            }),
            TokenKind::Unsafe => self.parse_unsafe_expr(),
            _ => {
                self.err_expected("an expression");
                None
            }
        }
    }

    #[inline(never)]
    fn parse_unsafe_expr(&mut self) -> Option<Expr> {
        let kw = self.advance_span();
        let block = self.parse_block()?;
        let span = Span::new(kw.start, block.span.end);
        Some(Expr {
            kind: ExprKind::Unsafe(Box::new(block)),
            span,
        })
    }

    #[inline(never)]
    fn parse_context_variant(&mut self) -> Option<Expr> {
        let dot = self.advance_span();
        let variant = self.expect_ident("a variant name after `.`")?;
        let mut end = variant.span.end;
        let args = if self.at(&TokenKind::LParen) {
            let (call_args, args_end) = self.parse_call_args()?;
            end = args_end;
            Some(call_args)
        } else {
            None
        };
        Some(Expr {
            kind: ExprKind::ContextVariant { variant, args },
            span: Span::new(dot.start, end),
        })
    }

    #[inline(never)]
    fn parse_ident_primary(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        if let Some(expr) = self.try_parse_generic_ident_primary(allow_struct_lit) {
            return Some(expr);
        }

        if allow_struct_lit
            && matches!(self.peek_kind_at(1), TokenKind::Dot)
            && matches!(self.peek_kind_at(2), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(3), TokenKind::LBrace)
        {
            let pkg = self.expect_ident("a package name")?;
            self.advance_span(); // `.`
            let name = self.expect_ident("a struct name")?;
            let ty = TypeExpr {
                span: Span::new(pkg.span.start, name.span.end),
                kind: TypeKind::Qualified(Box::new(QualifiedType {
                    pkg,
                    name,
                    args: Vec::new(),
                })),
            };
            return self.parse_struct_lit_body(ty);
        }

        let ident = self.expect_ident("a name")?;
        if self.at(&TokenKind::LBrace) {
            if allow_struct_lit {
                let ty = TypeExpr {
                    span: ident.span,
                    kind: TypeKind::Named(ident),
                };
                return self.parse_struct_lit_body(ty);
            }
            if self.looks_like_struct_lit_in_cond() {
                let ty = TypeExpr {
                    span: ident.span,
                    kind: TypeKind::Named(ident),
                };
                let lit = self.parse_struct_lit_body(ty)?;
                self.err_struct_lit_in_cond(lit.span);
                return Some(lit);
            }
        }
        let span = ident.span;
        Some(Expr {
            kind: ExprKind::Ident(ident),
            span,
        })
    }

    fn try_parse_generic_ident_primary(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        let starts_generic_or_qual = matches!(self.peek_kind_at(1), TokenKind::LBracket)
            || (matches!(self.peek_kind_at(1), TokenKind::Dot)
                && matches!(self.peek_kind_at(2), TokenKind::Ident(_))
                && matches!(self.peek_kind_at(3), TokenKind::LBracket));
        if !starts_generic_or_qual {
            return None;
        }
        let saved_pos = self.pos;
        let saved_err_len = self.errors.len();
        let saved_depth_exceeded = self.depth_exceeded;
        let saved_aborted = self.aborted_by_unclosed;
        let is_builtin_generic = matches!(
            self.peek_kind(),
            TokenKind::Ident(s) if matches!(s.as_str(), "Option" | "Result" | "Atomic" | "Lock")
        );
        if let Some(gen_ty) = self.parse_named_or_generic_type()
            && self.errors.len() == saved_err_len
        {
            if allow_struct_lit && self.at(&TokenKind::LBrace) {
                return self.parse_struct_lit_body(gen_ty);
            }
            if is_builtin_generic && self.at(&TokenKind::LParen) {
                return self.parse_type_conv(gen_ty);
            }
            if self.at(&TokenKind::LParen)
                && matches!(&gen_ty.kind, TypeKind::Generic(g) if !g.args.is_empty())
            {
                let TypeKind::Generic(g) = gen_ty.kind else {
                    unreachable!();
                };
                let (args, end) = self.parse_call_args()?;
                let span = Span::new(g.name.span.start, end);
                return Some(Expr {
                    kind: ExprKind::GenericCall(Box::new(crate::ast::GenericCallExpr {
                        callee: g.name,
                        type_args: g.args,
                        args,
                    })),
                    span,
                });
            }
            let is_type_path = match &gen_ty.kind {
                TypeKind::Generic(g) => {
                    !g.args.is_empty() && g.name.name.starts_with(|c: char| c.is_ascii_uppercase())
                }
                TypeKind::Qualified(q) => {
                    !q.args.is_empty() && q.name.name.starts_with(|c: char| c.is_ascii_uppercase())
                }
                _ => false,
            };
            // Two or more type arguments cannot be an index, so this is a type written
            // as a value.
            let takes_many = match &gen_ty.kind {
                TypeKind::Generic(g) => g.args.len() > 1,
                TypeKind::Qualified(q) => q.args.len() > 1,
                _ => false,
            };
            if is_type_path
                && (self.at(&TokenKind::Dot) || (takes_many && ends_value(self.peek_kind())))
            {
                let span = gen_ty.span;
                return Some(Expr {
                    kind: ExprKind::GenericTypeRef(Box::new(gen_ty)),
                    span,
                });
            }
        }
        self.pos = saved_pos;
        self.errors.truncate(saved_err_len);
        self.depth_exceeded = saved_depth_exceeded;
        self.aborted_by_unclosed = saved_aborted;
        None
    }

    fn looks_like_struct_lit_in_cond(&self) -> bool {
        let mut idx = 1;
        while matches!(self.peek_kind_at(idx), TokenKind::Newline) {
            idx += 1;
        }
        match self.peek_kind_at(idx) {
            TokenKind::Ident(_) if matches!(self.peek_kind_at(idx + 1), TokenKind::Colon) => true,
            TokenKind::RBrace => {
                let after = self.peek_kind_at(idx + 1);
                infix_binding_power(after).is_some()
                    || matches!(
                        after,
                        TokenKind::Dot
                            | TokenKind::LBracket
                            | TokenKind::DotDot
                            | TokenKind::DotDotEq
                    )
            }
            _ => false,
        }
    }
}

fn unary_op_from_token(kind: &TokenKind) -> UnaryOp {
    match kind {
        TokenKind::Minus => UnaryOp::Neg,
        TokenKind::Bang => UnaryOp::Not,
        TokenKind::Tilde => UnaryOp::BitNot,
        TokenKind::Star => UnaryOp::Deref,
        _ => unreachable!(),
    }
}

/// C's operator precedence table expressed as Pratt `(op, left_bp, right_bp)`.
pub(super) fn infix_binding_power(kind: &TokenKind) -> Option<(BinaryOp, u8, u8)> {
    match kind {
        TokenKind::PipePipe => Some((BinaryOp::Or, 4, 5)),
        TokenKind::AmpAmp => Some((BinaryOp::And, 6, 7)),
        TokenKind::Pipe => Some((BinaryOp::BitOr, 8, 9)),
        TokenKind::Caret => Some((BinaryOp::BitXor, 10, 11)),
        TokenKind::Amp => Some((BinaryOp::BitAnd, 12, 13)),
        TokenKind::EqEq => Some((BinaryOp::Eq, 14, 15)),
        TokenKind::BangEq => Some((BinaryOp::NotEq, 14, 15)),
        TokenKind::Lt => Some((BinaryOp::Lt, 16, 17)),
        TokenKind::LtEq => Some((BinaryOp::LtEq, 16, 17)),
        TokenKind::Gt => Some((BinaryOp::Gt, 16, 17)),
        TokenKind::GtEq => Some((BinaryOp::GtEq, 16, 17)),
        TokenKind::Shl => Some((BinaryOp::Shl, 18, 19)),
        TokenKind::Shr => Some((BinaryOp::Shr, 18, 19)),
        TokenKind::Plus => Some((BinaryOp::Add, 20, 21)),
        TokenKind::Minus => Some((BinaryOp::Sub, 20, 21)),
        TokenKind::Star => Some((BinaryOp::Mul, 22, 23)),
        TokenKind::Slash => Some((BinaryOp::Div, 22, 23)),
        TokenKind::Percent => Some((BinaryOp::Rem, 22, 23)),
        _ => None,
    }
}
