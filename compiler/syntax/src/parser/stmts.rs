//! Block and statement parsing (`if`, `for`, `defer`, `with`, `assert`, locals, assignments).

use crate::ast::{
    AssignOp, Block, Expr, ExprKind, ForKind, ForStmt, IfBind, IfBranch, IfStmt, OrFallback, Stmt,
    StmtKind, WithContextStmt, WithStmt,
};
use crate::span::{Span, SyntaxError};
use crate::token::TokenKind;

use super::{Parser, describe_token, is_reserved_keyword};

impl Parser<'_> {
    pub(super) fn parse_block(&mut self) -> Option<Block> {
        let lbrace = self.expect(&TokenKind::LBrace, "`{` to start block")?;
        if !self.enter_nesting(lbrace) {
            return None;
        }
        self.skip_newlines();

        let mut stmts = Vec::new();
        while !self.at(&TokenKind::RBrace)
            && !self.at_eof()
            && !self.at_item_start()
            && !self.depth_exceeded
        {
            let before = self.pos;
            if let Some(stmt) = self.parse_stmt_in_block() {
                stmts.push(stmt);
                if !self.depth_exceeded {
                    self.expect_stmt_end(false);
                }
            } else {
                if self.pos == before {
                    self.advance_span();
                }
                self.sync_to_statement_end();
                self.skip_newlines();
            }
        }

        self.leave_nesting();

        if self.depth_exceeded {
            return None;
        }
        if !self.at(&TokenKind::RBrace) && self.aborted_by_unclosed {
            return None;
        }

        let rbrace = self.expect_closing(
            &TokenKind::RBrace,
            "`{`",
            "`}`",
            lbrace,
            "block opened here",
        )?;
        Some(Block {
            stmts,
            span: Span::new(lbrace.start, rbrace.end),
        })
    }

    pub(super) fn parse_stmt_in_block(&mut self) -> Option<Stmt> {
        match self.peek_kind() {
            TokenKind::If => self.parse_if_stmt_or_expr(),
            TokenKind::For => self.parse_for_stmt().map(|for_stmt| {
                let span = for_stmt.span;
                Stmt {
                    kind: StmtKind::For(for_stmt),
                    span,
                }
            }),
            TokenKind::Switch => self.parse_switch_stmt(),
            TokenKind::Defer => self.parse_defer_stmt(),
            TokenKind::With => self.parse_with_stmt(),
            TokenKind::Unsafe if matches!(self.peek_kind_at(1), TokenKind::LBrace) => {
                self.parse_unsafe_stmt()
            }
            TokenKind::Ident(s)
                if s == "assert" && matches!(self.peek_kind_at(1), TokenKind::LParen) =>
            {
                self.parse_assert_stmt(false)
            }
            TokenKind::Ident(s)
                if s == "test"
                    && matches!(self.peek_kind_at(1), TokenKind::Ident(a) if a == "assert")
                    && matches!(self.peek_kind_at(2), TokenKind::LParen) =>
            {
                self.parse_assert_stmt(true)
            }
            TokenKind::Ident(s) if s == "match" && self.looks_like_match() => {
                self.report_match_replaced();
                None
            }
            _ => self.parse_simple_stmt(),
        }
    }

    pub(super) fn expect_stmt_end(&mut self, in_switch_case: bool) {
        if self.at(&TokenKind::Newline) {
            self.skip_newlines();
        } else if self.at(&TokenKind::RBrace)
            || self.at_eof()
            || self.at_item_start()
            || (in_switch_case && matches!(self.peek_kind(), TokenKind::Case | TokenKind::Default))
        {
            // Closing brace, next switch case, EOF, or next item ends the last statement.
        } else {
            self.err_stmt_end();
            self.sync_to_statement_end();
            self.skip_newlines();
        }
    }

    #[inline(never)]
    fn parse_simple_stmt(&mut self) -> Option<Stmt> {
        match self.peek_kind() {
            TokenKind::Else => {
                self.report_dangling_else();
                None
            }
            TokenKind::Case | TokenKind::Default => {
                let tok = self.advance();
                let desc = describe_token(&tok.kind);
                self.push_error(
                    SyntaxError::new(format!("{desc} can only be used inside `switch`"), tok.span)
                        .with_fix("move this inside a `switch` block or remove it"),
                );
                None
            }
            TokenKind::Return => self.parse_return_stmt(),
            TokenKind::Break => {
                let kw = self.advance_span();
                Some(Stmt {
                    kind: StmtKind::Break,
                    span: kw,
                })
            }
            TokenKind::Continue => {
                let kw = self.advance_span();
                Some(Stmt {
                    kind: StmtKind::Continue,
                    span: kw,
                })
            }
            TokenKind::Mut => self.parse_mut_local_decl(),
            TokenKind::Ident(s)
                if matches!(s.as_str(), "let" | "var" | "auto")
                    && matches!(self.peek_kind_at(1), TokenKind::Ident(_) | TokenKind::Mut) =>
            {
                self.report_foreign_var_decl();
                None
            }
            TokenKind::Ident(s) if s == "while" && self.looks_like_while_loop() => {
                self.report_while_loop();
                None
            }
            TokenKind::Ident(_) if matches!(self.peek_kind_at(1), TokenKind::ColonEq) => {
                let name = self.expect_ident("a variable name")?;
                self.advance_span(); // `:=`
                let value = self.parse_expr_checked(true)?;
                let value = self.parse_bind_else(value)?;
                let span = Span::new(name.span.start, value.span.end);
                Some(Stmt {
                    kind: StmtKind::LocalDecl {
                        mutable: false,
                        name,
                        value,
                    },
                    span,
                })
            }
            TokenKind::Ident(_) if matches!(self.peek_kind_at(1), TokenKind::Colon) => {
                self.parse_declare_later_stmt()
            }
            kind if is_reserved_keyword(kind)
                && !matches!(kind, TokenKind::Own if self.looks_like_own_closure()) =>
            {
                self.report_reserved_keyword_stmt();
                None
            }
            _ => self.parse_expr_or_assign_stmt(),
        }
    }

    #[inline(never)]
    fn parse_return_stmt(&mut self) -> Option<Stmt> {
        let kw = self.advance_span();
        if matches!(
            self.peek_kind(),
            TokenKind::Newline
                | TokenKind::RBrace
                | TokenKind::Case
                | TokenKind::Default
                | TokenKind::Eof
        ) {
            Some(Stmt {
                kind: StmtKind::Return(None),
                span: kw,
            })
        } else if matches!(self.peek_kind(), TokenKind::LParen)
            && matches!(self.peek_kind_at(1), TokenKind::RParen)
            && matches!(
                self.peek_kind_at(2),
                TokenKind::Newline
                    | TokenKind::RBrace
                    | TokenKind::Case
                    | TokenKind::Default
                    | TokenKind::Eof
            )
        {
            let lp = self.advance_span();
            let rp = self.advance_span();
            let unit_span = Span::new(lp.start, rp.end);
            let full_span = Span::new(kw.start, rp.end);
            self.push_error(
                SyntaxError::new("there is no `()` value; use bare `return`", unit_span)
                    .with_code_fix(full_span, "return"),
            );
            Some(Stmt {
                kind: StmtKind::Return(None),
                span: full_span,
            })
        } else {
            let expr = self.parse_expr_checked(true)?;
            let span = Span::new(kw.start, expr.span.end);
            Some(Stmt {
                kind: StmtKind::Return(Some(expr)),
                span,
            })
        }
    }

    #[inline(never)]
    fn parse_expr_or_assign_stmt(&mut self) -> Option<Stmt> {
        let lhs = self.parse_expr_checked(true)?;
        if let Some(op) = assign_op_from_token(self.peek_kind()) {
            let op_span = self.advance_span();
            let value_mut = op == AssignOp::Assign
                && self.at(&TokenKind::Mut)
                && !self.looks_like_mut_closure();
            if value_mut {
                self.advance_span();
            }
            let rhs = self.parse_expr_checked(true)?;
            let span = Span::new(lhs.span.start, rhs.span.end);
            Some(Stmt {
                kind: StmtKind::Assign {
                    target: lhs,
                    op,
                    op_span,
                    value_mut,
                    value: rhs,
                },
                span,
            })
        } else {
            let span = lhs.span;
            Some(Stmt {
                kind: StmtKind::Expr(lhs),
                span,
            })
        }
    }

    #[cold]
    #[inline(never)]
    fn report_dangling_else(&mut self) {
        let kw = self.advance_span();
        self.push_error(
            SyntaxError::new("`else` goes on the same line as `}`", kw)
                .with_fix("write `} else {` on one line"),
        );
        if self.at(&TokenKind::If) {
            let _ = self.parse_if_stmt_or_expr();
        } else if self.at(&TokenKind::LBrace) {
            self.skip_balanced_braces();
        }
    }

    #[cold]
    #[inline(never)]
    fn report_reserved_keyword_stmt(&mut self) {
        let kw = self.advance();
        let desc = describe_token(&kw.kind);
        if matches!(self.peek_kind(), TokenKind::ColonEq | TokenKind::Eq) {
            self.push_error(
                SyntaxError::new(
                    format!("{desc} is a reserved keyword and cannot be used as a variable name"),
                    kw.span,
                )
                .with_fix("choose a different variable name"),
            );
        } else {
            self.push_error(
                SyntaxError::new(
                    format!("{desc} is a reserved keyword and cannot be used here"),
                    kw.span,
                )
                .with_fix(format!("remove or replace {desc}")),
            );
        }
        self.sync_to_statement_end();
    }

    #[inline(never)]
    fn parse_mut_local_decl(&mut self) -> Option<Stmt> {
        let kw = self.advance_span();
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(1), TokenKind::Colon)
        {
            self.report_typed_local_decl(Some(kw), true);
            return None;
        }
        let name = self.expect_ident("a variable name after `mut`")?;
        if self.at(&TokenKind::Eq) {
            let eq_span = self.advance_span();
            let value = self.parse_expr_checked(true)?;
            let full_span = Span::new(kw.start, value.span.end);
            self.push_error(
                SyntaxError::new("use `:=` to declare a new variable", eq_span)
                    .with_code_fix(eq_span, ":="),
            );
            return Some(Stmt {
                kind: StmtKind::LocalDecl {
                    mutable: true,
                    name,
                    value,
                },
                span: full_span,
            });
        }
        self.expect(&TokenKind::ColonEq, "`:=`")?;
        let value = self.parse_expr_checked(true)?;
        let value = self.parse_bind_else(value)?;
        let span = Span::new(kw.start, value.span.end);
        Some(Stmt {
            kind: StmtKind::LocalDecl {
                mutable: true,
                name,
                value,
            },
            span,
        })
    }

    /// Binding `else` after a declaration's value: `else { ... }` or `else value`.
    #[inline(never)]
    fn parse_bind_else(&mut self, value: Expr) -> Option<Expr> {
        if self.eat_span(&TokenKind::Else).is_none() {
            return Some(value);
        }
        let fallback = if self.at(&TokenKind::LBrace) {
            OrFallback::Block {
                binding: None,
                body: self.parse_block()?,
            }
        } else {
            OrFallback::Default(Box::new(self.parse_expr_checked(true)?))
        };
        let end = match &fallback {
            OrFallback::Default(e) => e.span.end,
            OrFallback::Block { body, .. } => body.span.end,
        };
        let span = Span::new(value.span.start, end);
        Some(Expr {
            kind: ExprKind::BindElse {
                expr: Box::new(value),
                fallback: Box::new(fallback),
            },
            span,
        })
    }

    /// `name: T` alone on its line is a local that is set later. With a value after the type it is
    /// a mistake, reported by `report_typed_local_decl`.
    #[inline(never)]
    fn parse_declare_later_stmt(&mut self) -> Option<Stmt> {
        let start = self.pos;
        let errors = self.errors.len();
        let name = self.expect_ident("a variable name")?;
        self.expect(&TokenKind::Colon, "`:`")?;
        if let Some(ty) = self.parse_type()
            && self.errors.len() == errors
            && matches!(
                self.peek_kind(),
                TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
            )
        {
            let span = Span::new(name.span.start, ty.span.end);
            return Some(Stmt {
                kind: StmtKind::DeclareLater { name, ty },
                span,
            });
        }
        self.pos = start;
        self.errors.truncate(errors);
        self.report_typed_local_decl(None, false);
        None
    }

    #[cold]
    #[inline(never)]
    fn report_typed_local_decl(&mut self, mut_span: Option<Span>, is_mut: bool) {
        let name_span = self.advance_span();
        let name_text = self.slice(name_span).to_string();
        let start = mut_span.map_or(name_span.start, |s| s.start);
        let _ = self.eat_span(&TokenKind::Colon);
        let unit_ty_span = if matches!(self.peek_kind(), TokenKind::LParen)
            && matches!(self.peek_kind_at(1), TokenKind::RParen)
        {
            let lp = self.advance_span();
            let rp = self.advance_span();
            Some(Span::new(lp.start, rp.end))
        } else {
            None
        };
        let err_before = self.errors.len();
        let ty_end = if let Some(u) = unit_ty_span {
            u.end
        } else {
            self.parse_type().map_or(name_span.end, |t| t.span.end)
        };
        self.errors.truncate(err_before);
        let mut full_end = ty_end;
        let mut has_val = false;
        let mut val_is_call = false;
        let val_text = if self.eat_span(&TokenKind::Eq).is_some()
            || self.eat_span(&TokenKind::ColonEq).is_some()
        {
            let val_pos = self.pos;
            let val_start = self.current().span.start;
            let mut val_end = val_start;
            let mut paren = 0usize;
            let mut bracket = 0usize;
            let mut brace = 0usize;
            while !self.at_eof() {
                match self.peek_kind() {
                    TokenKind::LParen => paren += 1,
                    TokenKind::RParen => paren = paren.saturating_sub(1),
                    TokenKind::LBracket => bracket += 1,
                    TokenKind::RBracket => bracket = bracket.saturating_sub(1),
                    TokenKind::LBrace => brace += 1,
                    TokenKind::RBrace if brace == 0 && paren == 0 && bracket == 0 => break,
                    TokenKind::RBrace => brace = brace.saturating_sub(1),
                    TokenKind::Newline if brace == 0 && paren == 0 && bracket == 0 => break,
                    _ => {}
                }
                val_end = self.advance_span().end;
            }
            let end_pos = self.pos;
            full_end = val_end.max(ty_end);
            let s = self.slice(Span::new(val_start, val_end)).trim();
            if s.is_empty() {
                "value".to_string()
            } else {
                has_val = true;
                if unit_ty_span.is_some() && s != "()" {
                    val_is_call = self.slice_is_call_expr(val_pos, end_pos);
                }
                s.to_string()
            }
        } else {
            self.sync_to_statement_end();
            "value".to_string()
        };

        if let Some(unit_span) = unit_ty_span
            && (!has_val || val_text == "()" || val_is_call)
        {
            self.push_unit_var_decl_error(unit_span, Span::new(start, full_end), has_val, val_text);
            return;
        }

        if is_mut && !has_val {
            let ty_text = self.slice(Span::new(name_span.start, ty_end)).to_string();
            self.push_error(
                SyntaxError::new(
                    "a local declared without a value is set once, so it is never `mut`",
                    Span::new(start, full_end),
                )
                .with_fix(format!(
                    "write `{ty_text}` to set it once later, or `mut {name_text} := value` to change it"
                )),
            );
            return;
        }

        let fix = if is_mut {
            format!("write `mut {name_text} := {val_text}`")
        } else {
            format!("write `{name_text} := {val_text}`")
        };
        self.push_error(
            SyntaxError::new(
                "local variables do not take a type; the type comes from the value",
                Span::new(start, full_end),
            )
            .with_label("this declaration form does not exist")
            .with_fix(fix),
        );
    }

    #[inline(never)]
    fn parse_unsafe_stmt(&mut self) -> Option<Stmt> {
        let kw = self.advance_span();
        let block = self.parse_block()?;
        let span = Span::new(kw.start, block.span.end);
        Some(Stmt {
            kind: StmtKind::Expr(Expr {
                kind: ExprKind::Unsafe(Box::new(block)),
                span,
            }),
            span,
        })
    }

    #[inline(never)]
    fn parse_defer_stmt(&mut self) -> Option<Stmt> {
        let kw = self.expect(&TokenKind::Defer, "`defer`")?;
        if matches!(self.peek_kind(), TokenKind::ColonEq | TokenKind::Eq) {
            self.push_error(
                SyntaxError::new(
                    "`defer` is a keyword and cannot be used as a variable name",
                    kw,
                )
                .with_fix("choose a different variable name"),
            );
            self.sync_to_statement_end();
            return None;
        }
        if matches!(
            self.peek_kind(),
            TokenKind::Newline
                | TokenKind::RBrace
                | TokenKind::Case
                | TokenKind::Default
                | TokenKind::Eof
        ) {
            self.push_error(
                SyntaxError::new("expected a statement or `{ ... }` after `defer`", kw)
                    .with_fix("write `defer cleanup()` or `defer { ... }`"),
            );
            return None;
        }
        let body = if self.at(&TokenKind::LBrace) {
            self.parse_block()?
        } else {
            let stmt = self.parse_stmt_in_block()?;
            let stmt_span = stmt.span;
            Block {
                stmts: vec![stmt],
                span: stmt_span,
            }
        };
        let span = Span::new(kw.start, body.span.end);
        Some(Stmt {
            kind: StmtKind::Defer(Box::new(body)),
            span,
        })
    }

    #[inline(never)]
    fn parse_with_stmt(&mut self) -> Option<Stmt> {
        let kw = self.expect(&TokenKind::With, "`with`")?;
        if matches!(self.peek_kind(), TokenKind::ColonEq | TokenKind::Eq) {
            self.push_error(
                SyntaxError::new(
                    "`with` is a reserved keyword and cannot be used as a variable name",
                    kw,
                )
                .with_fix("choose a different variable name"),
            );
            self.sync_to_statement_end();
            return None;
        }
        // Context override: `with Kind = value { ... }`.
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(1), TokenKind::Eq)
        {
            return self.parse_with_context_stmt(kw);
        }
        // Deprecated context override: `with Alloc.none { ... }`.
        if matches!(self.peek_kind(), TokenKind::Ident(s) if s == "Alloc")
            && matches!(self.peek_kind_at(1), TokenKind::Dot)
            && matches!(self.peek_kind_at(2), TokenKind::Ident(s) if s == "none")
        {
            return self.parse_with_alloc_none_deprecated(kw);
        }
        // Deprecated context override: `with Kind(value) { ... }`.
        if self.looks_like_deprecated_with_cap_parens() {
            return self.parse_with_context_parens_deprecated(kw);
        }
        // Context override missing `=`: `with Alloc arena { ... }` (I2).
        if self.looks_like_with_cap_without_eq() {
            return self.parse_with_context_no_eq(kw);
        }
        // Bare `with expr { ... }` (e.g. `with arena {` or `with arena.alloc() {`, I1).
        if !matches!(self.peek_kind(), TokenKind::Mut)
            && !(matches!(self.peek_kind(), TokenKind::Ident(_))
                && matches!(self.peek_kind_at(1), TokenKind::ColonEq))
        {
            return self.parse_bare_with_stmt(kw);
        }
        let mutable = self.eat_span(&TokenKind::Mut).is_some();
        let name = self.expect_ident("a loan variable name in `with`")?;
        self.expect(&TokenKind::ColonEq, "`:=` in `with`")?;
        let allow_struct_lit = self.looks_like_with_struct_lit();
        let value = self.parse_expr_checked(allow_struct_lit)?;
        let body = self.parse_block()?;
        let span = Span::new(kw.start, body.span.end);
        Some(Stmt {
            kind: StmtKind::With(Box::new(WithStmt {
                mutable,
                name,
                value,
                body,
                span,
            })),
            span,
        })
    }

    fn is_cap_kind_token(&self) -> bool {
        matches!(
            self.peek_kind(),
            TokenKind::Ident(s)
                if matches!(
                    s.as_str(),
                    "Fs" | "Net" | "Proc" | "Vars" | "Clock" | "Random" | "Alloc"
                )
        )
    }

    fn looks_like_deprecated_with_cap_parens(&self) -> bool {
        self.is_cap_kind_token() && matches!(self.peek_kind_at(1), TokenKind::LParen)
    }

    fn looks_like_with_cap_without_eq(&self) -> bool {
        self.is_cap_kind_token()
            && !matches!(
                self.peek_kind_at(1),
                TokenKind::Eq
                    | TokenKind::ColonEq
                    | TokenKind::Dot
                    | TokenKind::LParen
                    | TokenKind::LBrace
                    | TokenKind::Newline
                    | TokenKind::Eof
            )
    }

    #[inline(never)]
    fn parse_with_context_no_eq(&mut self, kw: Span) -> Option<Stmt> {
        let kind = self.expect_ident("a capability kind name after `with`")?;
        let value = self.parse_expr_checked(false)?;
        let header_span = Span::new(kw.start, value.span.end);
        let val_src = self.slice(value.span).trim();
        self.push_error(
            SyntaxError::new(
                format!("expected `=` after `{}` in `with`", kind.name),
                value.span,
            )
            .with_safe_fix(
                header_span,
                format!("with {} = {val_src}", kind.name),
                "add `=` in `with` capability override",
            ),
        );
        let body = self.parse_block()?;
        let span = Span::new(kw.start, body.span.end);
        Some(Stmt {
            kind: StmtKind::WithContext(Box::new(WithContextStmt {
                kind,
                value: Some(value),
                body,
                span,
            })),
            span,
        })
    }

    #[inline(never)]
    fn parse_bare_with_stmt(&mut self, kw: Span) -> Option<Stmt> {
        // Parse as `WithContext` with an empty kind so sema can inspect the expression type.
        let value = self.parse_expr_checked(false)?;
        if matches!(self.peek_kind(), TokenKind::LBrace) {
            let body = self.parse_block()?;
            let span = Span::new(kw.start, body.span.end);
            return Some(Stmt {
                kind: StmtKind::WithContext(Box::new(WithContextStmt {
                    kind: crate::ast::Ident {
                        name: String::new(),
                        span: kw,
                    },
                    value: Some(value),
                    body,
                    span,
                })),
                span,
            });
        }
        self.expect(&TokenKind::ColonEq, "`:=` in `with`")?;
        None
    }

    #[inline(never)]
    fn parse_with_context_stmt(&mut self, kw: Span) -> Option<Stmt> {
        let kind = self.expect_ident("a capability kind name after `with`")?;
        self.expect(&TokenKind::Eq, "`=` after capability kind")?;
        let allow_struct_lit = self.looks_like_with_struct_lit();
        let value = self.parse_expr_checked(allow_struct_lit)?;
        let body = self.parse_block()?;
        let span = Span::new(kw.start, body.span.end);
        Some(Stmt {
            kind: StmtKind::WithContext(Box::new(WithContextStmt {
                kind,
                value: Some(value),
                body,
                span,
            })),
            span,
        })
    }

    #[inline(never)]
    fn parse_with_context_parens_deprecated(&mut self, kw: Span) -> Option<Stmt> {
        let kind = self.expect_ident("a capability kind name after `with`")?;
        let lparen = self.expect(&TokenKind::LParen, "`(` after capability kind")?;
        let value = self.parse_expr_checked(true)?;
        let rparen = self.expect_closing(
            &TokenKind::RParen,
            "`(`",
            "`)`",
            lparen,
            "context value opened here",
        )?;
        let header_span = Span::new(kw.start, rparen.end);
        let val_src = self.slice(value.span).trim();
        self.push_error(
            SyntaxError::new(
                "a capability block is written `with Kind = value`",
                header_span,
            )
            .with_safe_fix(
                header_span,
                format!("with {} = {val_src}", kind.name),
                "use `=` in `with` capability override",
            ),
        );
        let body = self.parse_block()?;
        let span = Span::new(kw.start, body.span.end);
        Some(Stmt {
            kind: StmtKind::WithContext(Box::new(WithContextStmt {
                kind,
                value: Some(value),
                body,
                span,
            })),
            span,
        })
    }

    #[inline(never)]
    fn parse_with_alloc_none_deprecated(&mut self, kw: Span) -> Option<Stmt> {
        let kind = self.expect_ident("`Alloc`")?;
        self.advance_span(); // `.`
        let none_sp = self.advance_span(); // `none`
        let header_span = Span::new(kw.start, none_sp.end);
        self.push_error(
            SyntaxError::new(
                "`with Alloc.none` has been replaced by `with Alloc = mem.none`",
                header_span,
            )
            .with_safe_fix(
                header_span,
                "with Alloc = mem.none",
                "replace `with Alloc.none` with `with Alloc = mem.none`",
            ),
        );
        let body = self.parse_block()?;
        let span = Span::new(kw.start, body.span.end);
        Some(Stmt {
            kind: StmtKind::WithContext(Box::new(WithContextStmt {
                kind,
                value: None,
                body,
                span,
            })),
            span,
        })
    }

    fn looks_like_with_struct_lit(&self) -> bool {
        if !matches!(self.peek_kind(), TokenKind::Ident(_)) {
            return false;
        }
        let mut idx = 1;
        // Skip optional generic args `[...]`
        if matches!(self.peek_kind_at(idx), TokenKind::LBracket) {
            let mut bdepth = 0usize;
            while let Some(tok) = self.tokens.get(self.pos + idx) {
                match tok.kind {
                    TokenKind::LBracket => bdepth += 1,
                    TokenKind::RBracket => {
                        bdepth -= 1;
                        idx += 1;
                        if bdepth == 0 {
                            break;
                        }
                        continue;
                    }
                    TokenKind::Newline | TokenKind::Eof => return false,
                    _ => {}
                }
                idx += 1;
            }
        }
        if !matches!(self.peek_kind_at(idx), TokenKind::LBrace) {
            return false;
        }
        let mut inner = idx + 1;
        while matches!(self.peek_kind_at(inner), TokenKind::Newline) {
            inner += 1;
        }
        if matches!(self.peek_kind_at(inner), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(inner + 1), TokenKind::Colon)
        {
            return true;
        }
        // Check if matching `{ ... }` is followed by `{` (the `with` block body).
        let mut depth = 0usize;
        while let Some(tok) = self.tokens.get(self.pos + idx) {
            match tok.kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace => {
                    depth -= 1;
                    if depth == 0 {
                        return matches!(self.peek_kind_at(idx + 1), TokenKind::LBrace);
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
            idx += 1;
        }
        false
    }

    #[inline(never)]
    fn parse_assert_stmt(&mut self, is_test: bool) -> Option<Stmt> {
        let start = self.advance_span().start;
        if is_test {
            // consume `assert` after `test`
            self.advance_span();
        }
        let lparen = self.expect(&TokenKind::LParen, "`(` after `assert`")?;
        let cond = self.parse_expr_checked(true)?;
        let rparen = self.expect_closing(
            &TokenKind::RParen,
            "`(`",
            "`)`",
            lparen,
            "`assert` opened here",
        )?;
        Some(Stmt {
            kind: StmtKind::Assert {
                is_test,
                cond: Box::new(cond),
            },
            span: Span::new(start, rparen.end),
        })
    }

    #[cold]
    #[inline(never)]
    fn report_foreign_var_decl(&mut self) {
        let kw_span = self.advance_span();
        let kw = self.slice(kw_span).to_string();
        let mut stmt_end = kw_span.end;
        let is_mut = self.eat_span(&TokenKind::Mut).is_some();
        let name_text = match self.peek_kind() {
            TokenKind::Ident(_) => {
                let s = self.advance_span();
                stmt_end = s.end;
                self.slice(s).to_string()
            }
            _ => "x".to_string(),
        };

        let mut unit_ty_span = None;
        if self.eat_span(&TokenKind::Colon).is_some() {
            if matches!(self.peek_kind(), TokenKind::LParen)
                && matches!(self.peek_kind_at(1), TokenKind::RParen)
            {
                let lp = self.advance_span();
                let rp = self.advance_span();
                stmt_end = rp.end;
                unit_ty_span = Some(Span::new(lp.start, rp.end));
            } else if let Some(ty) = self.parse_type() {
                stmt_end = ty.span.end;
            }
        }

        let mut has_val = false;
        let mut val_span = None;
        let mut val_is_call = false;
        let val_text = if self.eat_span(&TokenKind::Eq).is_some()
            || self.eat_span(&TokenKind::ColonEq).is_some()
        {
            let val_pos = self.pos;
            let val_start = self.current().span.start;
            let mut val_end = val_start;
            while !matches!(
                self.peek_kind(),
                TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
            ) {
                val_end = self.advance_span().end;
            }
            let end_pos = self.pos;
            let s = self.slice(Span::new(val_start, val_end)).trim();
            if s.is_empty() {
                "value".to_string()
            } else {
                has_val = true;
                stmt_end = val_end;
                val_span = Some(Span::new(val_start, val_end));
                if unit_ty_span.is_some() && s != "()" {
                    val_is_call = self.slice_is_call_expr(val_pos, end_pos);
                }
                s.to_string()
            }
        } else {
            self.sync_to_statement_end();
            "value".to_string()
        };

        if let Some(unit_span) = unit_ty_span
            && (!has_val || val_text == "()" || val_is_call)
        {
            self.push_unit_var_decl_error(
                unit_span,
                Span::new(kw_span.start, stmt_end),
                has_val,
                val_text,
            );
            return;
        }
        if has_val && val_text == "()" {
            let span = val_span.unwrap_or(kw_span);
            self.push_unit_var_decl_error(
                span,
                Span::new(kw_span.start, stmt_end),
                false,
                val_text,
            );
            return;
        }

        let code = if is_mut {
            format!("mut {name_text} := {val_text}")
        } else {
            format!("{name_text} := {val_text}")
        };

        let mut err = SyntaxError::new(format!("`{kw}` is not a keyword"), kw_span);
        if has_val && !code.contains('\n') {
            err = err.with_code_fix(Span::new(kw_span.start, stmt_end), code);
        } else {
            err = err.with_hint(format!("write `{code}`"));
        }
        self.push_error(err);
    }

    #[cold]
    #[inline(never)]
    fn push_unit_var_decl_error(
        &mut self,
        unit_span: Span,
        stmt_span: Span,
        has_val: bool,
        val_text: String,
    ) {
        let mut err = SyntaxError::new(
            "there is no `()` type; `void` cannot be stored in a variable",
            unit_span,
        );
        if has_val && val_text != "()" && !val_text.contains('\n') {
            err = err.with_code_fix(stmt_span, val_text);
        } else {
            err = err.with_hint("remove this binding");
        }
        self.push_error(err);
    }

    fn slice_is_call_expr(&mut self, val_pos: usize, end_pos: usize) -> bool {
        let saved = (
            self.pos,
            self.errors.len(),
            self.depth,
            self.depth_exceeded,
            self.aborted_by_unclosed,
        );
        self.pos = val_pos;
        let is_call = self.parse_expr_bp(0, true).is_some_and(|e| {
            self.pos == end_pos && self.errors.len() == saved.1 && expr_is_void_call(&e)
        });
        self.pos = saved.0;
        self.errors.truncate(saved.1);
        self.depth = saved.2;
        self.depth_exceeded = saved.3;
        self.aborted_by_unclosed = saved.4;
        is_call
    }

    fn looks_like_while_loop(&self) -> bool {
        if matches!(
            self.peek_kind_at(1),
            TokenKind::ColonEq
                | TokenKind::Eq
                | TokenKind::PlusEq
                | TokenKind::MinusEq
                | TokenKind::Dot
                | TokenKind::LBracket
                | TokenKind::Newline
                | TokenKind::RBrace
                | TokenKind::Eof
        ) {
            return false;
        }
        let mut i = 1;
        while let Some(tok) = self.tokens.get(self.pos + i) {
            match tok.kind {
                TokenKind::LBrace => return true,
                TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof => return false,
                _ => i += 1,
            }
        }
        false
    }

    #[cold]
    #[inline(never)]
    fn report_while_loop(&mut self) {
        let kw_span = self.advance_span();
        while !matches!(
            self.peek_kind(),
            TokenKind::LBrace | TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
        ) {
            self.advance_span();
        }
        self.push_error(
            SyntaxError::new("`while` is not a keyword", kw_span).with_code_fix(kw_span, "for"),
        );
        if self.at(&TokenKind::LBrace) {
            self.skip_balanced_braces();
        }
    }

    /// Parses `if ... { ... } else if ... { ... } else { ... }` iteratively in a loop
    /// so thousands of chained `else if` branches never overflow the call stack.
    /// If `if <cond>` is followed by `then`, parses it as a value `if ... then ... else ...`
    /// expression statement so sema can report the missing `return` cleanly.
    pub(super) fn try_parse_opt_bind(&mut self) -> Option<IfBind> {
        if self.at(&TokenKind::Mut)
            && matches!(self.peek_kind_at(1), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(2), TokenKind::ColonEq)
        {
            self.advance_span(); // `mut`
            let name = self.expect_ident("a variable name")?;
            self.advance_span(); // `:=`
            return Some(IfBind {
                mutable: true,
                name,
            });
        }
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(1), TokenKind::ColonEq)
        {
            let name = self.expect_ident("a variable name")?;
            self.advance_span(); // `:=`
            return Some(IfBind {
                mutable: false,
                name,
            });
        }
        None
    }

    fn parse_if_stmt_or_expr(&mut self) -> Option<Stmt> {
        let first_kw = self.expect(&TokenKind::If, "`if`")?;
        let first_bind = self.try_parse_opt_bind();
        let cond = self.parse_expr_bp(0, false)?;
        if self.at(&TokenKind::Then) {
            if !self.enter_nesting(first_kw) {
                return None;
            }
            let expr = self.parse_if_expr_after_cond(first_kw, first_bind, cond, true);
            self.leave_nesting();
            let expr = expr?;
            self.check_bitwise_parens(&expr);
            let span = expr.span;
            return Some(Stmt {
                kind: StmtKind::Expr(expr),
                span,
            });
        }
        self.check_bitwise_parens(&cond);
        let body = self.parse_block()?;
        let first_span = Span::new(first_kw.start, body.span.end);
        let mut end = body.span.end;

        let mut branches = vec![IfBranch {
            bind: first_bind,
            cond,
            body,
            span: first_span,
        }];
        let mut else_block = None;

        while self.eat_span(&TokenKind::Else).is_some() {
            if let Some(if_kw) = self.eat_span(&TokenKind::If) {
                let branch_bind = self.try_parse_opt_bind();
                let branch_cond = self.parse_expr_checked(false)?;
                let branch_body = self.parse_block()?;
                end = branch_body.span.end;
                branches.push(IfBranch {
                    bind: branch_bind,
                    cond: branch_cond,
                    body: branch_body,
                    span: Span::new(if_kw.start, end),
                });
            } else {
                let blk = self.parse_block()?;
                end = blk.span.end;
                else_block = Some(blk);
                break;
            }
        }

        let span = Span::new(first_kw.start, end);
        Some(Stmt {
            kind: StmtKind::If(IfStmt {
                branches,
                else_block,
                span,
            }),
            span,
        })
    }

    fn parse_for_stmt(&mut self) -> Option<ForStmt> {
        let kw = self.expect(&TokenKind::For, "`for`")?;
        let kind = if self.at(&TokenKind::LBrace) {
            ForKind::Infinite
        } else if let Some(b) = self.try_parse_opt_bind() {
            let expr = self.parse_expr_checked(false)?;
            ForKind::ForOpt {
                mutable: b.mutable,
                binding: b.name,
                expr,
            }
        } else if self.at(&TokenKind::Mut) {
            self.advance_span();
            let binding = self.expect_ident("a loop variable name after `mut`")?;
            let value_binding = if self.eat_span(&TokenKind::Comma).is_some() {
                let _ = self.eat_span(&TokenKind::Mut);
                Some(self.expect_ident("a value variable name after `,`")?)
            } else {
                None
            };
            self.expect(&TokenKind::In, "`in`")?;
            let iter = self.parse_expr_checked(false)?;
            ForKind::ForIn {
                mutable: true,
                binding,
                value_binding,
                iter,
            }
        } else if matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(1), TokenKind::Comma)
            && ((matches!(self.peek_kind_at(2), TokenKind::Ident(_))
                && matches!(self.peek_kind_at(3), TokenKind::In))
                || (matches!(self.peek_kind_at(2), TokenKind::Mut)
                    && matches!(self.peek_kind_at(3), TokenKind::Ident(_))
                    && matches!(self.peek_kind_at(4), TokenKind::In)))
        {
            let binding = self.expect_ident("a key variable name")?;
            self.advance_span(); // `,`
            let mutable = self.eat_span(&TokenKind::Mut).is_some();
            let value_binding = self.expect_ident("a value variable name after `,`")?;
            self.advance_span(); // `in`
            let iter = self.parse_expr_checked(false)?;
            ForKind::ForIn {
                mutable,
                binding,
                value_binding: Some(value_binding),
                iter,
            }
        } else if matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_kind_at(1), TokenKind::In)
        {
            let binding = self.expect_ident("a loop variable name")?;
            self.advance_span(); // `in`
            let iter = self.parse_expr_checked(false)?;
            ForKind::ForIn {
                mutable: false,
                binding,
                value_binding: None,
                iter,
            }
        } else {
            let cond = self.parse_expr_checked(false)?;
            ForKind::While(cond)
        };

        let body = self.parse_block()?;
        let span = Span::new(kw.start, body.span.end);
        Some(ForStmt { kind, body, span })
    }
}

fn expr_is_void_call(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Call { .. } | ExprKind::MethodCall { .. } => true,
        ExprKind::Try(inner) => expr_is_void_call(inner),
        _ => false,
    }
}

pub(super) fn assign_op_from_token(kind: &TokenKind) -> Option<AssignOp> {
    match kind {
        TokenKind::Eq => Some(AssignOp::Assign),
        TokenKind::PlusEq => Some(AssignOp::AddAssign),
        TokenKind::MinusEq => Some(AssignOp::SubAssign),
        TokenKind::StarEq => Some(AssignOp::MulAssign),
        TokenKind::SlashEq => Some(AssignOp::DivAssign),
        TokenKind::PercentEq => Some(AssignOp::RemAssign),
        TokenKind::AmpEq => Some(AssignOp::BitAndAssign),
        TokenKind::PipeEq => Some(AssignOp::BitOrAssign),
        TokenKind::CaretEq => Some(AssignOp::BitXorAssign),
        TokenKind::ShlEq => Some(AssignOp::ShlAssign),
        TokenKind::ShrEq => Some(AssignOp::ShrAssign),
        _ => None,
    }
}
