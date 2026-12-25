//! String interpolation, closure, array/list/zero-value, and struct literal parsing.

use crate::ast::{
    ClosureBody, ClosureExpr, ClosureParam, Expr, ExprKind, FieldInit, FormatAlign, FormatRadix,
    FormatSpec, Ident, ListLitExpr, ParamMode, PrefixBracketExpr, PrefixBracketKind, StringPart,
    TypeExpr, TypeKind,
};
use crate::span::{Span, SyntaxError};
use crate::token::TokenKind;

use super::{Parser, can_start_expr, can_start_type, ends_value};

impl Parser<'_> {
    pub(super) fn parse_string_interp(&mut self) -> Option<Expr> {
        let start_tok = self.advance();
        if !self.enter_nesting(start_tok.span) {
            return None;
        }
        let start = start_tok.span.start;
        let mut open_brace_span =
            Span::new(start_tok.span.end.saturating_sub(1), start_tok.span.end);
        let TokenKind::InterpStart(first_lit) = start_tok.kind else {
            unreachable!()
        };

        let mut parts = Vec::new();
        if !first_lit.is_empty() {
            parts.push(StringPart::Literal(first_lit));
        }

        loop {
            if matches!(
                self.peek_kind(),
                TokenKind::InterpMid(_) | TokenKind::InterpEnd(_)
            ) {
                let span = self.current().span;
                self.push_error(
                    SyntaxError::new("empty `{}` in string interpolation", span).with_fix(
                        "put a value inside `{value}`, or write `\\{\\}` for literal braces",
                    ),
                );
            } else {
                let Some(part) = self.parse_interp_part(open_brace_span) else {
                    self.leave_nesting();
                    return None;
                };
                parts.push(part);
            }

            match self.peek_kind() {
                TokenKind::InterpMid(_) => {
                    let tok = self.advance();
                    open_brace_span = Span::new(tok.span.end.saturating_sub(1), tok.span.end);
                    let TokenKind::InterpMid(mid) = tok.kind else {
                        unreachable!()
                    };
                    if !mid.is_empty() {
                        parts.push(StringPart::Literal(mid));
                    }
                }
                TokenKind::InterpEnd(_) => {
                    let tok = self.advance();
                    let end = tok.span.end;
                    let TokenKind::InterpEnd(tail) = tok.kind else {
                        unreachable!()
                    };
                    if !tail.is_empty() {
                        parts.push(StringPart::Literal(tail));
                    }
                    self.leave_nesting();
                    return Some(Expr {
                        kind: ExprKind::StringInterp(parts),
                        span: Span::new(start, end),
                    });
                }
                _ => {
                    self.err_unclosed(
                        "`{` in string interpolation",
                        "`}`",
                        open_brace_span,
                        "interpolation opened here",
                    );
                    self.leave_nesting();
                    return None;
                }
            }
        }
    }

    fn parse_interp_part(&mut self, open_brace_span: Span) -> Option<StringPart> {
        let expr = self.parse_expr_bp(0, true)?;
        if matches!(self.peek_kind(), TokenKind::Eq)
            && matches!(
                self.peek_kind_at(1),
                TokenKind::InterpMid(_) | TokenKind::InterpEnd(_) | TokenKind::FmtSpec(_)
            )
        {
            self.advance();
            let text = self.slice(expr.span).trim().to_string();
            if matches!(self.peek_kind(), TokenKind::FmtSpec(_)) {
                let spec_tok = self.advance();
                self.push_error(
                    SyntaxError::new(format!("`{{{text}=}}` takes no spec"), spec_tok.span)
                        .with_code_fix(spec_tok.span, ""),
                );
            }
            return Some(StringPart::DebugExpr { expr, text });
        }
        if matches!(self.peek_kind(), TokenKind::FmtSpec(_)) {
            let spec_tok = self.advance();
            let TokenKind::FmtSpec(raw) = spec_tok.kind else {
                unreachable!()
            };
            let expr_text = self.slice(expr.span).trim().to_string();
            let spec = match parse_format_spec(&raw, spec_tok.span, open_brace_span, &expr_text) {
                Ok(s) => Some(s),
                Err(err) => {
                    self.push_error(*err);
                    None
                }
            };
            return Some(StringPart::Expr { expr, spec });
        }
        Some(StringPart::Expr { expr, spec: None })
    }

    fn looks_like_closure_at(&self, offset: usize) -> bool {
        match self.peek_kind_at(offset) {
            TokenKind::LParen => self.looks_like_paren_closure(offset),
            TokenKind::Ident(_) => matches!(self.peek_kind_at(offset + 1), TokenKind::FatArrow),
            _ => false,
        }
    }

    pub(super) fn looks_like_mut_closure(&self) -> bool {
        if !self.at(&TokenKind::Mut) {
            return false;
        }
        if matches!(self.peek_kind_at(1), TokenKind::Own) {
            return self.looks_like_closure_at(2);
        }
        self.looks_like_closure_at(1)
    }

    pub(super) fn looks_like_own_closure(&self) -> bool {
        if !self.at(&TokenKind::Own) {
            return false;
        }
        if matches!(self.peek_kind_at(1), TokenKind::Mut) {
            return self.looks_like_closure_at(2);
        }
        self.looks_like_closure_at(1)
    }

    pub(super) fn looks_like_paren_closure(&self, offset: usize) -> bool {
        if !matches!(self.peek_kind_at(offset), TokenKind::LParen) {
            return false;
        }
        let mut idx = offset + 1;
        let mut depth = 1usize;
        while let Some(tok) = self.tokens.get(self.pos + idx) {
            match tok.kind {
                TokenKind::LParen => depth += 1,
                TokenKind::RParen => {
                    depth -= 1;
                    if depth == 0 {
                        let next = self.peek_kind_at(idx + 1);
                        if matches!(next, TokenKind::FatArrow) {
                            return true;
                        }
                        // Also allow `(x: int) -> bool => ...`
                        if matches!(next, TokenKind::Arrow) {
                            let mut scan = idx + 2;
                            while let Some(t) = self.tokens.get(self.pos + scan) {
                                match t.kind {
                                    TokenKind::FatArrow => return true,
                                    TokenKind::Newline
                                    | TokenKind::LBrace
                                    | TokenKind::RBrace
                                    | TokenKind::Eof => return false,
                                    _ => scan += 1,
                                }
                            }
                        }
                        return false;
                    }
                }
                TokenKind::Newline | TokenKind::Eof => return false,
                _ => {}
            }
            idx += 1;
        }
        false
    }

    #[inline(never)]
    pub(super) fn parse_closure_expr(
        &mut self,
        is_mut: bool,
        is_own: bool,
        allow_struct_lit: bool,
    ) -> Option<Expr> {
        let start = self.current().span.start;
        if !self.enter_nesting(self.current().span) {
            return None;
        }
        let res = self.parse_closure_expr_inner(start, is_mut, is_own, allow_struct_lit);
        self.leave_nesting();
        res
    }

    fn parse_closure_expr_inner(
        &mut self,
        start: usize,
        mut is_mut: bool,
        mut is_own: bool,
        allow_struct_lit: bool,
    ) -> Option<Expr> {
        if is_mut {
            self.advance_span(); // `mut`
            if self.eat_span(&TokenKind::Own).is_some() {
                is_own = true;
            }
        } else if is_own {
            let own_span = self.advance_span(); // `own`
            if let Some(mut_span) = self.eat_span(&TokenKind::Mut) {
                is_mut = true;
                let pair = Span::new(own_span.start, mut_span.end);
                self.push_error(
                    SyntaxError::new("write `mut own`, not `own mut`", pair).with_safe_fix(
                        pair,
                        "mut own",
                        "reordered `own mut` to `mut own`",
                    ),
                );
            }
        }

        let params = self.parse_closure_params()?;
        let ret_err_start = self.errors.len();
        let return_type = if let Some(arrow) = self.eat_span(&TokenKind::Arrow) {
            if self.try_eat_unit_return_type(arrow).is_some() {
                None
            } else {
                Some(self.parse_type()?)
            }
        } else {
            None
        };

        self.expect(&TokenKind::FatArrow, "`=>` in closure")?;
        let body_tok_start = self.pos;
        let (body, end) = if self.at(&TokenKind::LBrace) {
            let blk = self.parse_block()?;
            let e = blk.span.end;
            (ClosureBody::Block(blk), e)
        } else {
            let expr = self.parse_expr_bp(0, allow_struct_lit)?;
            if let Some(op) = super::stmts::assign_op_from_token(self.peek_kind()) {
                let op_span = self.advance_span();
                let value = self.parse_expr_bp(0, allow_struct_lit)?;
                let sspan = Span::new(expr.span.start, value.span.end);
                let stmt = crate::ast::Stmt {
                    kind: crate::ast::StmtKind::Assign {
                        target: expr,
                        op,
                        op_span,
                        value_mut: false,
                        value,
                    },
                    span: sspan,
                };
                (
                    ClosureBody::Block(crate::ast::Block {
                        stmts: vec![stmt],
                        span: sspan,
                    }),
                    sspan.end,
                )
            } else {
                let e = expr.span.end;
                (ClosureBody::Expr(Box::new(expr)), e)
            }
        };
        self.downgrade_option_unit_fix_if_body_uses_option(ret_err_start, body_tok_start, self.pos);
        let span = Span::new(start, end);
        Some(Expr {
            kind: ExprKind::Closure(Box::new(ClosureExpr {
                is_mut,
                is_own,
                params,
                return_type,
                body,
                span,
            })),
            span,
        })
    }

    fn parse_closure_params(&mut self) -> Option<Vec<ClosureParam>> {
        let mut params = Vec::new();
        if let Some(lparen) = self.eat_span(&TokenKind::LParen) {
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
                let name = self.expect_ident("a closure parameter name")?;
                let (ty, pend) = if self.eat_span(&TokenKind::Colon).is_some() {
                    let t = self.parse_type()?;
                    let e = t.span.end;
                    (Some(t), e)
                } else {
                    (None, name.span.end)
                };
                params.push(ClosureParam {
                    mode,
                    name,
                    ty,
                    span: Span::new(pstart, pend),
                });
                if self.eat_span(&TokenKind::Comma).is_none() {
                    break;
                }
            }
            self.expect_closing(
                &TokenKind::RParen,
                "`(`",
                "`)`",
                lparen,
                "closure parameters opened here",
            )?;
        } else {
            let name = self.expect_ident("a closure parameter name")?;
            let pspan = name.span;
            params.push(ClosureParam {
                mode: ParamMode::Read,
                name,
                ty: None,
                span: pspan,
            });
        }
        Some(params)
    }

    pub(super) fn parse_array_or_zero_lit(&mut self) -> Option<Expr> {
        let lbracket = self.advance_span();
        if !self.enter_nesting(lbracket) {
            return None;
        }
        let result = self.parse_array_or_zero_lit_inner(lbracket);
        self.leave_nesting();
        result
    }

    fn parse_array_or_zero_lit_inner(&mut self, lbracket: Span) -> Option<Expr> {
        if let Some(rbracket) = self.eat_span(&TokenKind::RBracket) {
            return self.parse_empty_bracket_lit(lbracket, rbracket);
        }

        // `[..]T{...}` growable list literal (or missing-type `[..]{...}`).
        if self.at(&TokenKind::DotDot) && matches!(self.peek_kind_at(1), TokenKind::RBracket) {
            return self.parse_list_lit(lbracket);
        }

        let first = self.parse_row_or_expr()?;
        let missing_first_comma = !self.at(&TokenKind::Comma)
            && !self.at(&TokenKind::RBracket)
            && !self.at_eof()
            && !self.at_item_start()
            && (can_start_expr(self.peek_kind()) || self.at(&TokenKind::LBrace));
        if self.eat_span(&TokenKind::Comma).is_some() || missing_first_comma {
            return self.parse_array_elems_after_first(lbracket, first, missing_first_comma);
        }

        let rbracket = self.expect_closing(
            &TokenKind::RBracket,
            "`[`",
            "`]`",
            lbracket,
            "array literal opened here",
        )?;

        self.try_parse_array_zero_lit(lbracket, first, rbracket)
    }

    #[inline(never)]
    fn parse_empty_bracket_lit(&mut self, lbracket: Span, rbracket: Span) -> Option<Expr> {
        // Catch `[]T{}` (view type used as a list literal) with a single clear error.
        if can_start_type(self.peek_kind()) {
            let saved_pos = self.pos;
            let saved_err_len = self.errors.len();
            let saved_depth_exceeded = self.depth_exceeded;
            let saved_aborted = self.aborted_by_unclosed;
            if let Some(elem_ty) = self.parse_type() {
                if self.errors.len() == saved_err_len
                    && !matches!(elem_ty.kind, TypeKind::Named(_))
                    && ends_value(self.peek_kind())
                {
                    let span = Span::new(lbracket.start, elem_ty.span.end);
                    let elem = Box::new(elem_ty);
                    return Some(type_as_value(TypeExpr {
                        kind: TypeKind::View { elem },
                        span,
                    }));
                }
                if self.at(&TokenKind::LParen) {
                    let ty_span = Span::new(lbracket.start, elem_ty.span.end);
                    let view_ty = TypeExpr {
                        kind: TypeKind::View {
                            elem: Box::new(elem_ty),
                        },
                        span: ty_span,
                    };
                    return self.parse_type_conv(view_ty);
                }
                if self.at(&TokenKind::LBrace) {
                    let elem_text = self.slice(elem_ty.span).to_string();
                    let elem_span = elem_ty.span;
                    let ty_span = Span::new(lbracket.start, elem_ty.span.end);
                    let list_ty = TypeExpr {
                        kind: TypeKind::List {
                            elem: Box::new(elem_ty),
                        },
                        span: ty_span,
                    };
                    let lbrace = self.advance_span();
                    if !self.enter_nesting(lbrace) {
                        return None;
                    }
                    let body = self.parse_list_lit_body(
                        lbracket.start,
                        Some(elem_span),
                        Some(list_ty),
                        lbrace,
                    );
                    self.leave_nesting();
                    let err_span = body.as_ref().map_or(ty_span, |e| e.span);
                    let what = if matches!(
                        elem_text.as_str(),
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
                    ) {
                        "numbers"
                    } else {
                        "elements"
                    };
                    let fix_body = body.as_ref().map_or("{}", |e| {
                        let s = self.slice(e.span);
                        s.find('{').map_or("{}", |i| &s[i..])
                    });
                    let fix_str = format!("[..]{elem_text}{fix_body}");
                    let mut err = SyntaxError::new(
                        format!("`[]{elem_text}` is a view and can't hold its own {what}"),
                        err_span,
                    );
                    err = if fix_str.contains('\n') {
                        err.with_fix(format!("use `[..]{elem_text}{{...}}`"))
                    } else {
                        err.with_code_fix(err_span, fix_str)
                    };
                    self.push_error(err);
                    return body;
                }
            }
            self.pos = saved_pos;
            self.errors.truncate(saved_err_len);
            self.depth_exceeded = saved_depth_exceeded;
            self.aborted_by_unclosed = saved_aborted;
        }
        if matches!(self.peek_kind(), TokenKind::Ident(_)) {
            let ident = self.take_ident();
            let span = Span::new(lbracket.start, ident.span.end);
            return Some(Expr {
                kind: ExprKind::PrefixBracket(Box::new(PrefixBracketExpr {
                    kind: PrefixBracketKind::View,
                    name: ident,
                })),
                span,
            });
        }
        Some(Expr {
            kind: ExprKind::ArrayLit(Vec::new()),
            span: Span::new(lbracket.start, rbracket.end),
        })
    }

    #[inline(never)]
    fn parse_list_lit(&mut self, lbracket: Span) -> Option<Expr> {
        self.advance_span(); // `..`
        self.advance_span(); // `]`
        if self.at(&TokenKind::LBrace) {
            let lbrace = self.advance_span();
            if !self.enter_nesting(lbrace) {
                return None;
            }
            let result = self.parse_list_lit_body(lbracket.start, None, None, lbrace);
            self.leave_nesting();
            return result;
        }
        let elem_ty = self.parse_type()?;
        let elem_span = elem_ty.span;
        let ty_span = Span::new(lbracket.start, elem_span.end);
        if self.at(&TokenKind::LParen) {
            let list_ty = TypeExpr {
                kind: TypeKind::List {
                    elem: Box::new(elem_ty),
                },
                span: ty_span,
            };
            return self.parse_type_conv(list_ty);
        }
        if !self.at(&TokenKind::LBrace)
            && let TypeKind::Named(ident) = elem_ty.kind
        {
            return Some(Expr {
                kind: ExprKind::PrefixBracket(Box::new(PrefixBracketExpr {
                    kind: PrefixBracketKind::List,
                    name: ident,
                })),
                span: ty_span,
            });
        }
        let list_ty = TypeExpr {
            kind: TypeKind::List {
                elem: Box::new(elem_ty),
            },
            span: ty_span,
        };
        if ends_value(self.peek_kind()) {
            return Some(type_as_value(list_ty));
        }
        let lbrace = self.expect(&TokenKind::LBrace, "`{`")?;
        if !self.enter_nesting(lbrace) {
            return None;
        }
        let result =
            self.parse_list_lit_body(lbracket.start, Some(elem_span), Some(list_ty), lbrace);
        self.leave_nesting();
        result
    }

    /// An element of a list or array literal. `{1, 2}` is a row of a nested list, which has no
    /// type of its own; the type checker decides whether one may stand here.
    fn parse_row_or_expr(&mut self) -> Option<Expr> {
        if self.at(&TokenKind::LBrace) {
            return self.parse_list_row();
        }
        self.parse_expr_bp(0, true)
    }

    #[inline(never)]
    fn parse_list_row(&mut self) -> Option<Expr> {
        let lbrace = self.advance_span();
        if !self.enter_nesting(lbrace) {
            return None;
        }
        let row = self.parse_list_lit_body(lbrace.start, None, None, lbrace);
        self.leave_nesting();
        row
    }

    #[inline(never)]
    fn parse_list_lit_body(
        &mut self,
        start: usize,
        elem_span: Option<Span>,
        list_ty: Option<TypeExpr>,
        lbrace: Span,
    ) -> Option<Expr> {
        let is_row = start == lbrace.start;
        self.skip_newlines();
        if let Some(rbrace) = self.eat_span(&TokenKind::RBrace) {
            return Some(Expr {
                kind: ExprKind::ListLit(Box::new(ListLitExpr {
                    ty: list_ty,
                    is_row,
                    elems: Vec::new(),
                })),
                span: Span::new(start, rbrace.end),
            });
        }
        let is_field = matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(1), TokenKind::Colon);
        if is_field {
            let inner_start = self.current().span.start;
            let mut inner_end = self.current().span.end;
            let mut depth = 0usize;
            while !self.at_eof() {
                match self.peek_kind() {
                    TokenKind::RBrace if depth == 0 => break,
                    _ if depth == 0 && self.at_item_start() => break,
                    TokenKind::LBrace | TokenKind::LParen | TokenKind::LBracket => depth += 1,
                    TokenKind::RBrace | TokenKind::RParen | TokenKind::RBracket => {
                        depth = depth.saturating_sub(1);
                    }
                    _ => {}
                }
                inner_end = self.advance_span().end;
            }
            let elem_text = elem_span.map_or("T", |s| self.slice(s));
            let err_span = Span::new(inner_start, inner_end.max(inner_start));
            self.push_error(if is_row {
                SyntaxError::new("a row of a list cannot have fields", err_span)
                    .with_fix("write the struct's name before the `{`")
            } else {
                SyntaxError::new("list literal `[..]T{}` cannot have fields", err_span).with_fix(
                    format!("write `[..]{elem_text}{{}}` and add elements with `.push(...)`"),
                )
            });
            let end = self
                .expect_closing(
                    &TokenKind::RBrace,
                    "`{`",
                    "`}`",
                    lbrace,
                    "list literal opened here",
                )
                .map_or(inner_end, |s| s.end);
            return Some(Expr {
                kind: ExprKind::ListLit(Box::new(ListLitExpr {
                    ty: list_ty,
                    is_row,
                    elems: Vec::new(),
                })),
                span: Span::new(start, end),
            });
        }
        let mut elems = Vec::new();
        while !self.at(&TokenKind::RBrace)
            && !self.at_eof()
            && !self.at_item_start()
            && !self.depth_exceeded
        {
            let elem = if self.at(&TokenKind::Mut) && !self.looks_like_mut_closure() {
                let mut_span = self.advance_span();
                let inner = self.parse_expr_bp(0, true)?;
                let full = Span::new(mut_span.start, inner.span.end);
                let inner_text = self.slice(inner.span).to_string();
                let mut err =
                    SyntaxError::new("list literal does not take `mut` on elements", full);
                err = if inner_text.contains('\n') {
                    err.with_fix(format!("write `{inner_text}`"))
                } else {
                    err.with_code_fix(full, inner_text)
                };
                self.push_error(err);
                inner
            } else {
                self.parse_row_or_expr()?
            };
            let elem_end = elem.span;
            elems.push(elem);
            if self.eat_span(&TokenKind::Comma).is_some() {
                self.skip_newlines();
            } else {
                self.skip_newlines();
                if !self.at(&TokenKind::RBrace)
                    && !self.at_eof()
                    && !self.at_item_start()
                    && (can_start_expr(self.peek_kind()) || self.at(&TokenKind::LBrace))
                {
                    self.report_missing_list_comma(elem_end);
                    continue;
                }
                break;
            }
        }
        if self.depth_exceeded {
            return None;
        }
        let rbrace = self.expect_closing(
            &TokenKind::RBrace,
            "`{`",
            "`}`",
            lbrace,
            "list literal opened here",
        )?;
        Some(Expr {
            kind: ExprKind::ListLit(Box::new(ListLitExpr {
                ty: list_ty,
                is_row,
                elems,
            })),
            span: Span::new(start, rbrace.end),
        })
    }

    #[cold]
    #[inline(never)]
    fn report_missing_list_comma(&mut self, prev_span: Span) {
        let cur = self.current().clone();
        self.push_error(
            SyntaxError::new("missing `,` between list elements", cur.span)
                .with_label("expected `,` before this element")
                .with_safe_fix(Span::new(prev_span.end, prev_span.end), ",", "added \",\""),
        );
    }

    fn take_ident(&mut self) -> Ident {
        let tok = self.advance();
        let TokenKind::Ident(name) = tok.kind else {
            unreachable!("caller checked TokenKind::Ident")
        };
        Ident {
            name,
            span: tok.span,
        }
    }

    #[inline(never)]
    fn parse_array_elems_after_first(
        &mut self,
        lbracket: Span,
        first: Expr,
        missing_first_comma: bool,
    ) -> Option<Expr> {
        if missing_first_comma {
            self.report_missing_array_comma(first.span);
        }
        let mut elems = vec![first];
        while !self.at(&TokenKind::RBracket)
            && !self.at_eof()
            && !self.at_item_start()
            && !self.depth_exceeded
        {
            let elem = self.parse_row_or_expr()?;
            let elem_span = elem.span;
            elems.push(elem);
            if self.eat_span(&TokenKind::Comma).is_none() {
                if !self.at(&TokenKind::RBracket)
                    && !self.at_eof()
                    && !self.at_item_start()
                    && (can_start_expr(self.peek_kind()) || self.at(&TokenKind::LBrace))
                {
                    self.report_missing_array_comma(elem_span);
                    continue;
                }
                break;
            }
        }
        if self.depth_exceeded {
            return None;
        }
        let rbracket = self.expect_closing(
            &TokenKind::RBracket,
            "`[`",
            "`]`",
            lbracket,
            "array literal opened here",
        )?;
        Some(Expr {
            kind: ExprKind::ArrayLit(elems),
            span: Span::new(lbracket.start, rbracket.end),
        })
    }

    #[cold]
    #[inline(never)]
    fn report_missing_array_comma(&mut self, prev_span: Span) {
        let cur = self.current().clone();
        self.push_error(
            SyntaxError::new("missing `,` between array elements", cur.span)
                .with_label("expected `,` before this element")
                .with_safe_fix(Span::new(prev_span.end, prev_span.end), ",", "added \",\""),
        );
    }

    #[inline(never)]
    fn try_parse_array_zero_lit(
        &mut self,
        lbracket: Span,
        first: Expr,
        rbracket: Span,
    ) -> Option<Expr> {
        if can_start_type(self.peek_kind()) {
            let saved_pos = self.pos;
            let saved_err_len = self.errors.len();
            let saved_depth_exceeded = self.depth_exceeded;
            let saved_aborted = self.aborted_by_unclosed;
            // `[4][5]int` alone cannot parse as anything else. The checker reports it.
            if let Some(elem_ty) = self.parse_type()
                && (self.at(&TokenKind::LBrace)
                    || self.at(&TokenKind::LParen)
                    || (self.errors.len() == saved_err_len
                        && !matches!(elem_ty.kind, TypeKind::Named(_))
                        && ends_value(self.peek_kind())))
            {
                let ty_span = Span::new(lbracket.start, elem_ty.span.end);
                let arr_ty = TypeExpr {
                    kind: TypeKind::Array {
                        len: Box::new(first),
                        elem: Box::new(elem_ty),
                    },
                    span: ty_span,
                };
                if self.at(&TokenKind::LParen) {
                    return self.parse_type_conv(arr_ty);
                }
                if !self.at(&TokenKind::LBrace) {
                    return Some(type_as_value(arr_ty));
                }
                return self.parse_array_zero_lit_body(arr_ty);
            }
            self.pos = saved_pos;
            self.errors.truncate(saved_err_len);
            self.depth_exceeded = saved_depth_exceeded;
            self.aborted_by_unclosed = saved_aborted;
        }
        if matches!(self.peek_kind(), TokenKind::Ident(_)) {
            let ident = self.take_ident();
            let span = Span::new(lbracket.start, ident.span.end);
            return Some(Expr {
                kind: ExprKind::PrefixBracket(Box::new(PrefixBracketExpr {
                    kind: PrefixBracketKind::Array(Box::new(first)),
                    name: ident,
                })),
                span,
            });
        }

        Some(Expr {
            kind: ExprKind::ArrayLit(vec![first]),
            span: Span::new(lbracket.start, rbracket.end),
        })
    }

    #[inline(never)]
    fn parse_array_zero_lit_body(&mut self, arr_ty: TypeExpr) -> Option<Expr> {
        let start = arr_ty.span.start;
        let lbrace = self.expect(&TokenKind::LBrace, "`{`")?;
        if !self.enter_nesting(lbrace) {
            return None;
        }
        self.skip_newlines();
        if let Some(rbrace) = self.eat_span(&TokenKind::RBrace) {
            self.leave_nesting();
            return Some(Expr {
                kind: ExprKind::StructLit {
                    ty: arr_ty,
                    fields: Vec::new(),
                },
                span: Span::new(start, rbrace.end),
            });
        }
        let is_field = matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(1), TokenKind::Colon);
        if is_field {
            let result = self.parse_struct_lit_fields(start, arr_ty, lbrace);
            self.leave_nesting();
            return result;
        }
        let inner_start = self.current().span.start;
        let mut inner_end = self.current().span.end;
        let mut depth = 0usize;
        while !self.at_eof() {
            match self.peek_kind() {
                TokenKind::RBrace if depth == 0 => break,
                _ if depth == 0 && self.at_item_start() => break,
                TokenKind::LBrace | TokenKind::LParen | TokenKind::LBracket => depth += 1,
                TokenKind::RBrace | TokenKind::RParen | TokenKind::RBracket => {
                    depth = depth.saturating_sub(1);
                }
                _ => {}
            }
            inner_end = self.advance_span().end;
        }
        let end = self
            .expect_closing(
                &TokenKind::RBrace,
                "`{`",
                "`}`",
                lbrace,
                "array literal opened here",
            )
            .map_or(inner_end, |s| s.end);
        self.leave_nesting();
        let full_span = Span::new(start, end);
        let inner_text = self
            .slice(Span::new(inner_start, inner_end.max(inner_start)))
            .trim()
            .to_string();
        let mut err =
            SyntaxError::new("fixed array literal does not take a type prefix", full_span);
        err = if inner_text.contains('\n') {
            err.with_fix(format!("write `[{inner_text}]`"))
        } else {
            err.with_code_fix(full_span, format!("[{inner_text}]"))
        };
        self.push_error(err);
        Some(Expr {
            kind: ExprKind::StructLit {
                ty: arr_ty,
                fields: Vec::new(),
            },
            span: full_span,
        })
    }

    pub(super) fn parse_struct_lit_body(&mut self, ty: TypeExpr) -> Option<Expr> {
        let start = ty.span.start;
        let lbrace = self.expect(&TokenKind::LBrace, "`{`")?;
        if !self.enter_nesting(lbrace) {
            return None;
        }
        let result = self.parse_struct_lit_fields(start, ty, lbrace);
        self.leave_nesting();
        result
    }

    fn parse_struct_lit_fields(
        &mut self,
        start: usize,
        ty: TypeExpr,
        lbrace: Span,
    ) -> Option<Expr> {
        self.skip_newlines();

        let mut fields = Vec::new();
        while !self.at(&TokenKind::RBrace)
            && !self.at_eof()
            && !self.at_item_start()
            && !self.depth_exceeded
        {
            let field_name = self.expect_ident("a field name")?;
            self.expect(&TokenKind::Colon, "`:` after field name")?;
            let mutable = self.at(&TokenKind::Mut) && !self.looks_like_mut_closure();
            if mutable {
                self.advance_span();
            }
            let value = self.parse_expr_bp(0, true)?;
            let field_span = Span::new(field_name.span.start, value.span.end);
            fields.push(FieldInit {
                name: field_name,
                mutable,
                value,
                span: field_span,
            });

            if self.eat_span(&TokenKind::Comma).is_some() {
                self.skip_newlines();
            } else {
                self.skip_newlines();
                if !self.at(&TokenKind::RBrace) && !self.at_eof() && !self.at_item_start() {
                    let cur = self.current().clone();
                    self.push_error(
                        SyntaxError::new(
                            "struct literal fields must be separated by `,`",
                            cur.span,
                        )
                        .with_label("expected `,` before this field")
                        .with_safe_fix(
                            Span::new(field_span.end, field_span.end),
                            ",",
                            "added \",\"",
                        ),
                    );
                    if matches!(self.peek_kind(), TokenKind::Ident(_))
                        && matches!(self.peek_kind_at(1), TokenKind::Colon)
                    {
                        continue;
                    }
                    while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof)
                        && !self.at_item_start()
                    {
                        self.pos += 1;
                    }
                    break;
                }
            }
        }

        if self.depth_exceeded {
            return None;
        }
        let rbrace = self.expect_closing(
            &TokenKind::RBrace,
            "`{`",
            "`}`",
            lbrace,
            "struct literal opened here",
        )?;
        Some(Expr {
            kind: ExprKind::StructLit { ty, fields },
            span: Span::new(start, rbrace.end),
        })
    }
}

fn format_spec_shape_err(raw: &str, span: Span) -> Box<SyntaxError> {
    Box::new(SyntaxError::new(
        format!("invalid format spec `:{raw}`; format spec is `[-|0][width][.prec][x|X|o|b]`"),
        span,
    ))
}

fn parse_format_spec(
    raw: &str,
    spec_span: Span,
    open_brace_span: Span,
    expr_text: &str,
) -> Result<FormatSpec, Box<SyntaxError>> {
    if raw.is_empty() {
        return Err(Box::new(
            SyntaxError::new(
                "empty format spec; format spec is `[-|0][width][.prec][x|X|o|b]`",
                spec_span,
            )
            .with_code_fix(spec_span, ""),
        ));
    }
    if raw.contains('^') {
        return Err(Box::new(SyntaxError::new(
            "centring (`^`) is not supported in format specs",
            spec_span,
        )));
    }
    if let Some(rest) = raw.strip_prefix('>') {
        let repl = if rest.is_empty() {
            String::new()
        } else {
            format!(":{rest}")
        };
        return Err(Box::new(
            SyntaxError::new(
                "`>` alignment is not used; right-alignment is the default",
                spec_span,
            )
            .with_code_fix(spec_span, repl),
        ));
    }
    if let Some(rest) = raw.strip_prefix('<') {
        return Err(Box::new(
            SyntaxError::new(
                "`<` alignment is not used; use `-` to left-align",
                spec_span,
            )
            .with_code_fix(spec_span, format!(":-{rest}")),
        ));
    }
    if raw.contains('#') {
        let rest: String = raw.chars().filter(|&c| c != '#').collect();
        let prefix = match rest.chars().last() {
            Some('b') => "0b",
            Some('o') => "0o",
            Some('X') => "0X",
            _ => "0x",
        };
        let repl = if rest.is_empty() {
            format!("{prefix}{{{expr_text}")
        } else {
            format!("{prefix}{{{expr_text}:{rest}")
        };
        return Err(Box::new(
            SyntaxError::new(
                "`#` prefix is not supported; write the prefix before `{...}`",
                spec_span,
            )
            .with_code_fix(Span::new(open_brace_span.start, spec_span.end), repl),
        ));
    }
    parse_format_spec_parts(raw, spec_span)
}

fn parse_format_spec_parts(raw: &str, spec_span: Span) -> Result<FormatSpec, Box<SyntaxError>> {
    let bytes = raw.as_bytes();
    let mut i = 0;
    let mut align = FormatAlign::Right;
    let mut zero_pad = false;
    match bytes.get(i) {
        Some(b'-') => {
            align = FormatAlign::Left;
            i += 1;
            if bytes.get(i) == Some(&b'0') {
                return Err(format_spec_shape_err(raw, spec_span));
            }
        }
        Some(b'0') => {
            zero_pad = true;
            i += 1;
            if bytes.get(i) == Some(&b'-') {
                return Err(format_spec_shape_err(raw, spec_span));
            }
        }
        _ => {}
    }

    let w_start = i;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    let width = if i > w_start {
        Some(
            raw[w_start..i]
                .parse::<u32>()
                .map_err(|_| format_spec_shape_err(raw, spec_span))?,
        )
    } else {
        None
    };

    let precision = if bytes.get(i) == Some(&b'.') {
        i += 1;
        let p_start = i;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            i += 1;
        }
        if i == p_start {
            return Err(format_spec_shape_err(raw, spec_span));
        }
        Some(raw[p_start..i].parse::<u32>().unwrap_or(u32::MAX))
    } else {
        None
    };

    let radix = match bytes.get(i) {
        Some(b'x') => {
            i += 1;
            FormatRadix::HexLower
        }
        Some(b'X') => {
            i += 1;
            FormatRadix::HexUpper
        }
        Some(b'o') => {
            i += 1;
            FormatRadix::Octal
        }
        Some(b'b') => {
            i += 1;
            FormatRadix::Bin
        }
        Some(b'O') if i + 1 == bytes.len() => {
            return Err(Box::new(
                SyntaxError::new(
                    "octal digits have no upper case, so the format is `o`",
                    spec_span,
                )
                .with_code_fix(spec_span, format!(":{}o", &raw[..i])),
            ));
        }
        None => FormatRadix::Dec,
        Some(_) => return Err(format_spec_shape_err(raw, spec_span)),
    };

    if i != bytes.len() {
        return Err(format_spec_shape_err(raw, spec_span));
    }

    Ok(FormatSpec {
        align,
        zero_pad,
        width,
        precision,
        radix,
        span: spec_span,
    })
}

fn type_as_value(ty: TypeExpr) -> Expr {
    let span = ty.span;
    Expr {
        kind: ExprKind::GenericTypeRef(Box::new(ty)),
        span,
    }
}
