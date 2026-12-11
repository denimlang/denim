//! `switch` (statement and value expression) and `if ... then ... else` expression parsing.

use crate::ast::{
    Block, Expr, ExprKind, IfBind, IfExpr, IfExprBranch, Pattern, PatternKind, Stmt, StmtKind,
    SwitchCase, SwitchCaseBody, SwitchCaseHeader, SwitchExpr,
};
use crate::span::{Span, SyntaxError};
use crate::token::TokenKind;

use super::{Parser, describe_token};

impl Parser<'_> {
    pub(super) fn looks_like_match(&self) -> bool {
        if matches!(
            self.peek_kind_at(1),
            TokenKind::ColonEq
                | TokenKind::Eq
                | TokenKind::PlusEq
                | TokenKind::MinusEq
                | TokenKind::Dot
                | TokenKind::LBracket
                | TokenKind::Comma
                | TokenKind::RParen
                | TokenKind::RBracket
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
    pub(super) fn report_match_replaced(&mut self) {
        let kw_span = self.advance_span();
        let scrut_start = self.current().span.start;
        let mut scrut_end = scrut_start;
        while !matches!(
            self.peek_kind(),
            TokenKind::LBrace | TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
        ) {
            scrut_end = self.advance_span().end;
        }
        let scrut_text = self.slice(Span::new(scrut_start, scrut_end)).trim();
        let fix = if scrut_text.is_empty() {
            "write `switch` with `case ...:` and `default:`".to_string()
        } else {
            format!("write `switch {scrut_text} {{ case ...: ... }}`")
        };
        self.push_error(
            SyntaxError::new("`match` was replaced by `switch`", kw_span).with_fix(fix),
        );
        if self.at(&TokenKind::LBrace) {
            self.skip_balanced_braces();
        }
    }

    #[inline(never)]
    pub(super) fn parse_switch_stmt(&mut self) -> Option<Stmt> {
        let sw = self.parse_switch(false)?;
        let span = sw.span;
        Some(Stmt {
            kind: StmtKind::Switch(Box::new(sw)),
            span,
        })
    }

    #[inline(never)]
    pub(super) fn parse_switch(&mut self, as_expr: bool) -> Option<SwitchExpr> {
        let kw = self.expect(&TokenKind::Switch, "`switch`")?;
        let scrutinee = if as_expr {
            self.parse_expr_bp(0, false)?
        } else {
            self.parse_expr_checked(false)?
        };
        let lbrace = self.expect(&TokenKind::LBrace, "`{` to start `switch` body")?;
        if !self.enter_nesting(lbrace) {
            return None;
        }
        self.skip_newlines();

        let mut cases = Vec::new();
        while !self.at(&TokenKind::RBrace)
            && !self.at_eof()
            && !self.at_item_start()
            && !self.depth_exceeded
        {
            let before = self.pos;
            if let Some(case) = self.parse_switch_case(as_expr) {
                cases.push(case);
            } else {
                if self.aborted_by_unclosed {
                    break;
                }
                if self.pos == before {
                    self.advance_span();
                }
                self.sync_to_switch_case();
                self.skip_newlines();
            }
        }
        self.leave_nesting();

        if self.depth_exceeded || (self.aborted_by_unclosed && !self.at(&TokenKind::RBrace)) {
            return None;
        }
        let rbrace = self.expect_closing(
            &TokenKind::RBrace,
            "`{`",
            "`}`",
            lbrace,
            "switch opened here",
        )?;
        Some(SwitchExpr {
            scrutinee: Box::new(scrutinee),
            cases,
            span: Span::new(kw.start, rbrace.end),
        })
    }

    #[inline(never)]
    fn parse_switch_case(&mut self, as_expr: bool) -> Option<SwitchCase> {
        let (case_start, header, colon_span) = self.parse_switch_case_header()?;
        self.skip_newlines();
        if as_expr {
            self.parse_switch_case_expr_body(case_start, header)
        } else {
            self.parse_switch_case_stmt_body(case_start, header, colon_span)
        }
    }

    #[inline(never)]
    fn parse_switch_case_header(&mut self) -> Option<(usize, SwitchCaseHeader, Span)> {
        match self.peek_kind() {
            TokenKind::Case => {
                let case_kw = self.advance_span();
                let pats = self.parse_case_patterns(case_kw)?;
                let colon = if self.at(&TokenKind::LBrace) {
                    let lb = self.current().span;
                    self.push_error(
                        SyntaxError::new(
                            "expected `:` after `case` pattern (cases do not use `{ ... }`)",
                            lb,
                        )
                        .with_fix("replace `{ ... }` with `:`"),
                    );
                    self.skip_balanced_braces();
                    self.skip_newlines();
                    return None;
                } else {
                    self.expect(&TokenKind::Colon, "`:` after `case` pattern")?
                };
                Some((case_kw.start, SwitchCaseHeader::Patterns(pats), colon))
            }
            TokenKind::Default => {
                let def_kw = self.advance_span();
                let colon = if self.at(&TokenKind::LBrace) {
                    let lb = self.current().span;
                    self.push_error(
                        SyntaxError::new(
                            "expected `:` after `default` (cases do not use `{ ... }`)",
                            lb,
                        )
                        .with_fix("replace `{ ... }` with `:`"),
                    );
                    self.skip_balanced_braces();
                    self.skip_newlines();
                    return None;
                } else {
                    self.expect(&TokenKind::Colon, "`:` after `default`")?
                };
                Some((def_kw.start, SwitchCaseHeader::Default(def_kw), colon))
            }
            _ => {
                let cur = self.current().clone();
                self.push_error(
                    SyntaxError::new(
                        format!(
                            "expected `case` or `default` inside `switch`, found {}",
                            describe_token(&cur.kind)
                        ),
                        cur.span,
                    )
                    .with_fix("start each branch with `case ...:` or `default:`"),
                );
                None
            }
        }
    }

    #[inline(never)]
    fn parse_case_patterns(&mut self, case_kw: Span) -> Option<Vec<Pattern>> {
        let mut pats = Vec::new();
        loop {
            let pat = self.parse_pattern()?;
            if matches!(pat.kind, PatternKind::Wildcard) {
                self.push_error(
                    SyntaxError::new(
                        "`_` is only allowed inside a pattern; use `default:` for the catch-all",
                        Span::new(case_kw.start, pat.span.end),
                    )
                    .with_fix("write `default:`"),
                );
            }
            pats.push(pat);
            if self.at(&TokenKind::Pipe) {
                let pipe_span = self.advance_span();
                self.push_error(
                    SyntaxError::new(
                        "use `,` to list multiple values in `case`, not `|`",
                        pipe_span,
                    )
                    .with_fix("replace `|` with `,`"),
                );
                continue;
            }
            if self.eat_span(&TokenKind::Comma).is_none() {
                break;
            }
            if matches!(
                self.peek_kind(),
                TokenKind::Colon
                    | TokenKind::LBrace
                    | TokenKind::Newline
                    | TokenKind::RBrace
                    | TokenKind::Eof
            ) {
                break;
            }
        }
        Some(pats)
    }

    #[inline(never)]
    fn parse_switch_case_expr_body(
        &mut self,
        case_start: usize,
        header: SwitchCaseHeader,
    ) -> Option<SwitchCase> {
        if matches!(
            self.peek_kind(),
            TokenKind::Return
                | TokenKind::Break
                | TokenKind::Continue
                | TokenKind::For
                | TokenKind::Mut
                | TokenKind::Defer
        ) {
            let cur = self.current().clone();
            self.push_error(
                SyntaxError::new(
                    "a value `switch` case must be a single expression",
                    cur.span,
                )
                .with_fix("use a statement `switch` for statements like `return` or `break`"),
            );
            return None;
        }
        let expr = self.parse_expr_bp(0, true)?;
        let end = expr.span.end;
        self.skip_newlines();
        if !matches!(
            self.peek_kind(),
            TokenKind::Case | TokenKind::Default | TokenKind::RBrace | TokenKind::Eof
        ) && !self.at_item_start()
        {
            let cur = self.current().clone();
            self.push_error(
                SyntaxError::new(
                    "a value `switch` case can only have one expression",
                    cur.span,
                )
                .with_fix("use a statement `switch` for multiple statements, or start the next branch with `case` or `default`"),
            );
            self.sync_to_switch_case();
            self.skip_newlines();
        }
        Some(SwitchCase {
            header,
            body: SwitchCaseBody::Expr(Box::new(expr)),
            span: Span::new(case_start, end),
        })
    }

    #[inline(never)]
    fn parse_switch_case_stmt_body(
        &mut self,
        case_start: usize,
        header: SwitchCaseHeader,
        colon_span: Span,
    ) -> Option<SwitchCase> {
        let mut stmts = Vec::new();
        let mut body_end = colon_span.end;
        while !matches!(
            self.peek_kind(),
            TokenKind::Case | TokenKind::Default | TokenKind::RBrace | TokenKind::Eof
        ) && !self.at_item_start()
            && !self.depth_exceeded
        {
            let before = self.pos;
            if let Some(stmt) = self.parse_stmt_in_block() {
                body_end = stmt.span.end;
                stmts.push(stmt);
                if !self.depth_exceeded {
                    self.expect_stmt_end(true);
                }
            } else {
                if self.pos == before {
                    self.advance_span();
                }
                self.sync_to_statement_end();
                self.skip_newlines();
            }
        }
        let blk_start = stmts.first().map_or(colon_span.end, |s| s.span.start);
        Some(SwitchCase {
            header,
            body: SwitchCaseBody::Stmts(Block {
                stmts,
                span: Span::new(blk_start, body_end),
            }),
            span: Span::new(case_start, body_end),
        })
    }

    #[inline(never)]
    pub(super) fn parse_if_expr(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        let first_kw = self.expect(&TokenKind::If, "`if`")?;
        if !self.enter_nesting(first_kw) {
            return None;
        }
        let first_bind = self.try_parse_opt_bind();
        let res = match self.parse_expr_bp(0, false) {
            Some(cond) => {
                self.parse_if_expr_after_cond(first_kw, first_bind, cond, allow_struct_lit)
            }
            None => None,
        };
        self.leave_nesting();
        res
    }

    pub(super) fn parse_if_expr_after_cond(
        &mut self,
        first_kw: Span,
        first_bind: Option<IfBind>,
        first_cond: Expr,
        allow_struct_lit: bool,
    ) -> Option<Expr> {
        let mut branches = Vec::new();
        let mut cur_kw = first_kw;
        let mut next_cond = Some((first_bind, first_cond));

        loop {
            let (bind, cond) = match next_cond.take() {
                Some(pair) => pair,
                None => {
                    let b = self.try_parse_opt_bind();
                    let c = self.parse_expr_bp(0, false)?;
                    (b, c)
                }
            };
            if self.at(&TokenKind::LBrace) {
                self.report_braced_if_as_value(cur_kw, &cond);
                return None;
            }
            if self.eat_span(&TokenKind::Then).is_none() {
                let cond_s = self.slice(cond.span).to_string();
                let cur = self.current().clone();
                self.push_error(
                    SyntaxError::new(
                        format!(
                            "expected `then` after `if` condition, found {}",
                            describe_token(&cur.kind)
                        ),
                        cur.span,
                    )
                    .with_fix(format!("write `if {cond_s} then a else b`")),
                );
                return None;
            }
            if self.at(&TokenKind::LBrace) {
                let lb = self.current().span;
                self.push_error(
                    SyntaxError::new("`if ... then` branches cannot use `{ ... }`", lb)
                        .with_fix("remove `{` and `}` around the branch value"),
                );
                self.skip_balanced_braces();
                return None;
            }
            let val = self.parse_expr_bp(0, true)?;
            let br_span = Span::new(cur_kw.start, val.span.end);
            branches.push(IfExprBranch {
                bind,
                cond,
                value: val,
                span: br_span,
            });

            if self.eat_span(&TokenKind::Else).is_none() {
                self.push_error(
                    SyntaxError::new(
                        "`if ... then` expression requires an `else` branch",
                        br_span,
                    )
                    .with_fix("add `else <value>`"),
                );
                return None;
            }

            if let Some(next_if) = self.eat_span(&TokenKind::If) {
                cur_kw = next_if;
                continue;
            }

            if self.at(&TokenKind::LBrace) {
                let lb = self.current().span;
                self.push_error(
                    SyntaxError::new("`if ... then` branches cannot use `{ ... }`", lb)
                        .with_fix("write `else <value>` without braces"),
                );
                self.skip_balanced_braces();
                return None;
            }
            let else_expr = self.parse_expr_bp(0, allow_struct_lit)?;
            let full_span = Span::new(first_kw.start, else_expr.span.end);
            return Some(Expr {
                kind: ExprKind::If(Box::new(IfExpr {
                    branches,
                    else_expr: Box::new(else_expr),
                    span: full_span,
                })),
                span: full_span,
            });
        }
    }

    #[cold]
    #[inline(never)]
    fn report_braced_if_as_value(&mut self, if_kw: Span, cond: &Expr) {
        let cond_s = self.slice(cond.span).to_string();
        let err_before = self.errors.len();
        let then_blk = self.parse_block();
        let mut end = then_blk.as_ref().map_or(cond.span.end, |b| b.span.end);
        let then_s = then_blk
            .as_ref()
            .and_then(|b| {
                if b.stmts.len() == 1
                    && let StmtKind::Expr(e) = &b.stmts[0].kind
                {
                    Some(self.slice(e.span).to_string())
                } else {
                    None
                }
            })
            .unwrap_or_else(|| "a".to_string());

        let mut else_s = "b".to_string();
        let mut saw_else_if = false;
        while self.eat_span(&TokenKind::Else).is_some() {
            if self.eat_span(&TokenKind::If).is_some() {
                saw_else_if = true;
                let _ = self.parse_expr_bp(0, false);
                if let Some(blk) = self.parse_block() {
                    end = blk.span.end;
                }
            } else if let Some(blk) = self.parse_block() {
                end = blk.span.end;
                if !saw_else_if
                    && blk.stmts.len() == 1
                    && let StmtKind::Expr(e) = &blk.stmts[0].kind
                {
                    else_s = self.slice(e.span).to_string();
                }
                break;
            } else {
                break;
            }
        }
        // Keep one clean error for the braced `if` rather than secondary noise from its body.
        self.errors.truncate(err_before);
        self.aborted_by_unclosed = false;

        self.push_error(
            SyntaxError::new(
                "`if` with `{ ... }` cannot be used as a value",
                Span::new(if_kw.start, end),
            )
            .with_fix(format!("write `if {cond_s} then {then_s} else {else_s}`")),
        );
    }
}
