//! Hand-written recursive-descent and Pratt parser for M1 syntax.

use std::borrow::Cow;

use crate::ast::{
    AssignOp, BinaryOp, Block, CallArg, ClosureBody, ClosureExpr, ClosureParam, ConstDecl,
    EnumDecl, EnumVariant, EnumVariantField, Expr, ExprKind, FieldInit, FnDecl, FnType,
    FnTypeParam, ForKind, ForStmt, GenericType, GlobalDecl, Ident, IfBranch, IfExpr, IfExprBranch,
    IfStmt, ImplBlock, Item, OrFallback, Param, ParamMode, Pattern, PatternKind, Receiver,
    SourceFile, Stmt, StmtKind, StringPart, StructDecl, StructField, SwitchCase, SwitchCaseBody,
    SwitchCaseHeader, SwitchExpr, TypeExpr, TypeKind, UnaryOp, Visibility, WithStmt,
};
use crate::lexer::lex;
use crate::span::{Span, SyntaxError};
use crate::token::{Token, TokenKind};

/// Maximum nesting depth for expressions, types, and blocks to prevent stack overflow.
/// C requires at least 127 nested blocks; 256 leaves ample headroom while staying safe in debug builds.
pub const MAX_NESTING_DEPTH: usize = 256;

/// Output of parsing a source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParseResult {
    pub file: SourceFile,
    pub errors: Vec<SyntaxError>,
}

/// Lexes and parses `source` into an AST, returning all errors sorted by source position.
#[must_use]
pub fn parse(source: &str) -> ParseResult {
    let lexed = lex(source);
    let mut parser = Parser::new(source, lexed.tokens, lexed.errors);
    let file = parser.parse_source_file();
    parser.errors.sort_by_key(|e| (e.span.start, e.span.end));
    ParseResult {
        file,
        errors: parser.errors,
    }
}

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<Token>,
    pos: usize,
    errors: Vec<SyntaxError>,
    depth: usize,
    depth_exceeded: bool,
    aborted_by_unclosed: bool,
}

impl<'a> Parser<'a> {
    fn new(source: &'a str, tokens: Vec<Token>, errors: Vec<SyntaxError>) -> Self {
        Self {
            source,
            tokens,
            pos: 0,
            errors,
            depth: 0,
            depth_exceeded: false,
            aborted_by_unclosed: false,
        }
    }

    fn slice(&self, span: Span) -> &'a str {
        self.source.get(span.start..span.end).unwrap_or("")
    }

    fn has_newline_between(&self, prev_end: usize, next_start: usize) -> bool {
        if prev_end > next_start || next_start > self.source.len() {
            return false;
        }
        self.source[prev_end..next_start].contains(['\n', '\r'])
    }

    fn current(&self) -> &Token {
        self.tokens
            .get(self.pos)
            .unwrap_or_else(|| self.tokens.last().expect("token stream always ends in Eof"))
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.current().kind
    }

    fn peek_kind_at(&self, offset: usize) -> &TokenKind {
        self.tokens
            .get(self.pos + offset)
            .map_or(&TokenKind::Eof, |t| &t.kind)
    }

    fn at(&self, kind: &TokenKind) -> bool {
        self.peek_kind() == kind
    }

    fn at_eof(&self) -> bool {
        matches!(self.peek_kind(), TokenKind::Eof)
    }

    fn at_item_start(&self) -> bool {
        matches!(
            self.peek_kind(),
            TokenKind::Pub
                | TokenKind::Fn
                | TokenKind::Struct
                | TokenKind::Enum
                | TokenKind::Impl
                | TokenKind::Const
        ) && !matches!(self.peek_kind_at(1), TokenKind::ColonEq | TokenKind::Eq)
    }

    fn advance(&mut self) -> Token {
        let tok = self.current().clone();
        if !matches!(tok.kind, TokenKind::Eof) {
            self.pos += 1;
        }
        tok
    }

    fn advance_span(&mut self) -> Span {
        let span = self.current().span;
        if !self.at_eof() {
            self.pos += 1;
        }
        span
    }

    fn eat_span(&mut self, kind: &TokenKind) -> Option<Span> {
        if self.at(kind) {
            Some(self.advance_span())
        } else {
            None
        }
    }

    fn push_error(&mut self, err: SyntaxError) {
        if !self.depth_exceeded {
            self.errors.push(err);
        }
    }

    fn enter_nesting(&mut self, span: Span) -> bool {
        if self.depth_exceeded {
            return false;
        }
        if self.depth >= MAX_NESTING_DEPTH {
            self.err_nesting_too_deep(span);
            return false;
        }
        self.depth += 1;
        true
    }

    fn leave_nesting(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    // ---- Cold error helpers (outlined to keep recursive debug frames small)

    #[cold]
    #[inline(never)]
    fn err_nesting_too_deep(&mut self, span: Span) {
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
    fn err_expected(&mut self, expected_desc: &str) {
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
    fn err_unclosed(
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
    fn err_reserved_ident(&mut self, context: &str) {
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
    fn err_stmt_end(&mut self) {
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
    fn err_plus_plus(&mut self, target_span: Span, full_span: Span) {
        let target = self.slice(target_span).to_string();
        self.push_error(
            SyntaxError::new("there is no `++` operator", full_span)
                .with_fix(format!("write `{target} += 1`")),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_ternary(&mut self, full_span: Span) {
        self.push_error(
            SyntaxError::new("there is no ternary `? :` operator", full_span)
                .with_fix("write `if cond then a else b`"),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_chained_range(&mut self, span: Span) {
        self.push_error(
            SyntaxError::new("ranges cannot be chained", span)
                .with_fix("use a single range like `a..b` or `a..=b`"),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_open_inclusive_range(&mut self, span: Span) {
        self.push_error(
            SyntaxError::new("inclusive range `..=` needs an end value", span)
                .with_fix("write an end value like `0..=n`, or use `..` for an open end"),
        );
    }

    #[cold]
    #[inline(never)]
    fn err_struct_lit_in_cond(&mut self, lit_span: Span) {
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

    fn expect(&mut self, kind: &TokenKind, expected_desc: &str) -> Option<Span> {
        if self.at(kind) {
            Some(self.advance_span())
        } else {
            self.err_expected(expected_desc);
            None
        }
    }

    fn expect_closing(
        &mut self,
        kind: &TokenKind,
        opener_desc: &str,
        closer_desc: &str,
        open_span: Span,
        open_label: &str,
    ) -> Option<Span> {
        if self.at(kind) {
            Some(self.advance_span())
        } else {
            self.err_unclosed(opener_desc, closer_desc, open_span, open_label);
            None
        }
    }

    fn expect_ident(&mut self, context: &str) -> Option<Ident> {
        match self.peek_kind() {
            TokenKind::Ident(_) => {
                let tok = self.advance();
                if let TokenKind::Ident(name) = tok.kind {
                    Some(Ident::new(name, tok.span))
                } else {
                    unreachable!()
                }
            }
            kind if is_reserved_keyword(kind) => {
                self.err_reserved_ident(context);
                None
            }
            _ => {
                self.err_expected(context);
                None
            }
        }
    }

    fn skip_newlines(&mut self) {
        while self.at(&TokenKind::Newline) {
            self.pos += 1;
        }
    }

    fn sync_to_statement_end(&mut self) {
        let mut brace_depth = 0usize;
        while !self.at_eof() {
            match self.peek_kind() {
                TokenKind::LBrace => {
                    brace_depth += 1;
                    self.pos += 1;
                }
                TokenKind::RBrace => {
                    if brace_depth == 0 {
                        break;
                    }
                    brace_depth -= 1;
                    self.pos += 1;
                    if brace_depth == 0 {
                        break;
                    }
                }
                TokenKind::Newline if brace_depth == 0 => break,
                TokenKind::Pub
                | TokenKind::Fn
                | TokenKind::Struct
                | TokenKind::Enum
                | TokenKind::Impl
                | TokenKind::Const
                    if brace_depth == 0 =>
                {
                    break;
                }
                _ => self.pos += 1,
            }
        }
    }

    fn sync_to_switch_case(&mut self) {
        let mut brace_depth = 0usize;
        while !self.at_eof() {
            match self.peek_kind() {
                TokenKind::LBrace => {
                    brace_depth += 1;
                    self.pos += 1;
                }
                TokenKind::RBrace => {
                    if brace_depth == 0 {
                        break;
                    }
                    brace_depth -= 1;
                    self.pos += 1;
                }
                TokenKind::Case | TokenKind::Default if brace_depth == 0 => break,
                _ if brace_depth == 0 && self.at_item_start() => break,
                _ => self.pos += 1,
            }
        }
    }

    fn sync_to_item(&mut self) {
        while !self.at_item_start() && !self.at_eof() {
            self.pos += 1;
        }
    }

    fn skip_balanced_braces(&mut self) {
        if !self.at(&TokenKind::LBrace) {
            return;
        }
        let mut depth = 0usize;
        while !self.at_eof() {
            match self.peek_kind() {
                TokenKind::LBrace => {
                    depth += 1;
                    self.pos += 1;
                }
                TokenKind::RBrace => {
                    self.pos += 1;
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        break;
                    }
                }
                _ => {
                    self.pos += 1;
                }
            }
        }
    }

    // ---- Top-level items --------------------------------------------------

    fn parse_source_file(&mut self) -> SourceFile {
        let start = self.current().span.start;
        let mut items = Vec::new();
        self.skip_newlines();

        while !self.at_eof() && !self.depth_exceeded {
            self.aborted_by_unclosed = false;
            let before = self.pos;
            if let Some(item) = self.parse_item() {
                items.push(item);
                if !self.depth_exceeded {
                    self.expect_item_end();
                }
            } else {
                if self.pos == before {
                    self.advance_span();
                }
                self.sync_to_item();
            }
            self.skip_newlines();
        }

        let end = self.current().span.end;
        SourceFile {
            items,
            span: Span::new(start, end),
        }
    }

    fn expect_item_end(&mut self) {
        if self.at(&TokenKind::Newline) || self.at_eof() {
            self.skip_newlines();
        } else {
            let cur = self.current().clone();
            self.push_error(
                SyntaxError::new(
                    format!(
                        "expected end of line after declaration, found {}",
                        describe_token(&cur.kind)
                    ),
                    cur.span,
                )
                .with_fix("put each declaration on its own line"),
            );
            self.sync_to_statement_end();
            self.skip_newlines();
        }
    }

    fn parse_item(&mut self) -> Option<Item> {
        let vis_span = self.eat_span(&TokenKind::Pub);
        let vis = if vis_span.is_some() {
            Visibility::Pub
        } else {
            Visibility::Private
        };

        match self.peek_kind() {
            TokenKind::Fn => self.parse_fn_decl(vis, vis_span, false).map(Item::Fn),
            TokenKind::Struct => self.parse_struct_decl(vis, vis_span).map(Item::Struct),
            TokenKind::Enum => self.parse_enum_decl(vis, vis_span).map(Item::Enum),
            TokenKind::Impl => {
                if let Some(ps) = vis_span {
                    self.push_error(
                        SyntaxError::new("`impl` blocks cannot be marked `pub`", ps)
                            .with_fix("remove `pub` from `impl` and mark individual methods `pub`"),
                    );
                }
                self.parse_impl_block().map(Item::Impl)
            }
            TokenKind::Const => self.parse_const_decl(vis, vis_span).map(Item::Const),
            TokenKind::Mut => self.parse_global_decl(vis, vis_span).map(Item::Global),
            _ => {
                self.err_expected(
                    "a top-level declaration (`fn`, `struct`, `enum`, `impl`, `const`, or `mut`)",
                );
                None
            }
        }
    }

    fn parse_fn_decl(
        &mut self,
        vis: Visibility,
        vis_span: Option<Span>,
        allow_receiver: bool,
    ) -> Option<FnDecl> {
        let fn_span = self.expect(&TokenKind::Fn, "`fn`")?;
        let start = vis_span.map_or(fn_span.start, |s| s.start);
        let name = self.expect_ident("a function name")?;

        let lparen = self.expect(&TokenKind::LParen, "`(` after function name")?;
        let (receiver, params, param_err) = self.parse_param_list(allow_receiver);
        if param_err && !self.at(&TokenKind::RParen) {
            return None;
        }
        self.expect_closing(
            &TokenKind::RParen,
            "`(`",
            "`)`",
            lparen,
            "parameter list opened here",
        )?;

        let return_type = if self.eat_span(&TokenKind::Arrow).is_some() {
            Some(self.parse_type()?)
        } else if !self.at(&TokenKind::LBrace)
            && matches!(
                self.peek_kind(),
                TokenKind::Ident(_) | TokenKind::LBracket | TokenKind::Fn
            )
        {
            let ret_ty = self.parse_type()?;
            let ty_text = self.slice(ret_ty.span).to_string();
            self.push_error(
                SyntaxError::new("missing `->` before return type", ret_ty.span)
                    .with_fix(format!("write `-> {ty_text}`")),
            );
            Some(ret_ty)
        } else {
            None
        };

        let body = self.parse_block()?;
        let span = Span::new(start, body.span.end);
        Some(FnDecl {
            vis,
            name,
            receiver,
            params,
            return_type,
            body,
            span,
        })
    }

    fn parse_param_list(&mut self, allow_receiver: bool) -> (Option<Receiver>, Vec<Param>, bool) {
        let mut receiver = None;
        let mut params = Vec::new();
        let mut first = true;
        let mut had_error = false;

        while !self.at(&TokenKind::RParen) && !self.at_eof() && !self.at_item_start() {
            let is_mut_self =
                self.at(&TokenKind::Mut) && matches!(self.peek_kind_at(1), TokenKind::SelfKw);
            let is_own_self =
                self.at(&TokenKind::Own) && matches!(self.peek_kind_at(1), TokenKind::SelfKw);
            let is_self = self.at(&TokenKind::SelfKw);

            let item_end = if is_self || is_mut_self || is_own_self {
                let start = self.current().span.start;
                let mode = if self.eat_span(&TokenKind::Mut).is_some() {
                    ParamMode::Mut
                } else if self.eat_span(&TokenKind::Own).is_some() {
                    ParamMode::Own
                } else {
                    ParamMode::Read
                };
                let self_span = self.advance_span();
                let recv_span = Span::new(start, self_span.end);
                if !allow_receiver {
                    self.push_error(
                        SyntaxError::new(
                            "`self` is only allowed in methods inside an `impl` block",
                            recv_span,
                        )
                        .with_fix("move this function into an `impl` block or give the parameter a name"),
                    );
                } else if !first {
                    self.push_error(
                        SyntaxError::new("`self` must be the first parameter", recv_span)
                            .with_fix("move `self` to the start of the parameter list"),
                    );
                } else {
                    receiver = Some(Receiver {
                        mutable: mode.is_mut(),
                        mode,
                        span: recv_span,
                    });
                }
                recv_span.end
            } else {
                let start = self.current().span.start;
                let mode = if self.eat_span(&TokenKind::Mut).is_some() {
                    ParamMode::Mut
                } else if self.eat_span(&TokenKind::Own).is_some() {
                    ParamMode::Own
                } else {
                    ParamMode::Read
                };
                let Some(name) = self.expect_ident("a parameter name") else {
                    had_error = true;
                    break;
                };
                if self.expect(&TokenKind::Colon, "`:` before parameter type").is_none() {
                    had_error = true;
                    break;
                }
                let Some(ty) = self.parse_type() else {
                    had_error = true;
                    break;
                };
                let span = Span::new(start, ty.span.end);
                params.push(Param {
                    mutable: mode.is_mut(),
                    mode,
                    name,
                    ty,
                    span,
                });
                span.end
            };

            first = false;
            if self.eat_span(&TokenKind::Comma).is_some() {
                continue;
            }
            if !self.at(&TokenKind::RParen)
                && self.has_newline_between(item_end, self.current().span.start)
            {
                continue;
            }
            break;
        }

        if had_error {
            while !matches!(
                self.peek_kind(),
                TokenKind::RParen | TokenKind::LBrace | TokenKind::Newline | TokenKind::Eof
            ) && !self.at_item_start()
            {
                self.pos += 1;
            }
        }

        (receiver, params, had_error)
    }

    fn parse_struct_decl(
        &mut self,
        vis: Visibility,
        vis_span: Option<Span>,
    ) -> Option<StructDecl> {
        let kw = self.expect(&TokenKind::Struct, "`struct`")?;
        let start = vis_span.map_or(kw.start, |s| s.start);
        let name = self.expect_ident("a struct name")?;
        let lbrace = self.expect(&TokenKind::LBrace, "`{` to start struct body")?;
        self.skip_newlines();

        let mut fields = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() && !self.depth_exceeded {
            if matches!(
                self.peek_kind(),
                TokenKind::Fn
                    | TokenKind::Struct
                    | TokenKind::Enum
                    | TokenKind::Impl
                    | TokenKind::Const
            ) {
                break;
            }
            let field_start = self.current().span.start;
            let field_vis = if self.eat_span(&TokenKind::Pub).is_some() {
                Visibility::Pub
            } else {
                Visibility::Private
            };
            let Some(field_name) = self.expect_ident("a field name") else {
                self.sync_to_statement_end();
                self.skip_newlines();
                continue;
            };
            if self.expect(&TokenKind::Colon, "`:` before field type").is_none() {
                self.sync_to_statement_end();
                self.skip_newlines();
                continue;
            }
            let Some(field_ty) = self.parse_type() else {
                self.sync_to_statement_end();
                self.skip_newlines();
                continue;
            };
            let span = Span::new(field_start, field_ty.span.end);
            fields.push(StructField {
                vis: field_vis,
                name: field_name,
                ty: field_ty,
                span,
            });

            if self.eat_span(&TokenKind::Comma).is_some() || self.at(&TokenKind::Newline) {
                self.skip_newlines();
            } else if !self.at(&TokenKind::RBrace) {
                let cur = self.current().clone();
                self.push_error(
                    SyntaxError::new(
                        format!(
                            "expected `,`, newline, or `}}` after struct field, found {}",
                            describe_token(&cur.kind)
                        ),
                        cur.span,
                    )
                    .with_fix("separate fields with a newline or `,`"),
                );
                self.sync_to_statement_end();
                self.skip_newlines();
            }
        }

        let rbrace = self.expect_closing(
            &TokenKind::RBrace,
            "`{`",
            "`}`",
            lbrace,
            "struct opened here",
        )?;
        Some(StructDecl {
            vis,
            name,
            fields,
            span: Span::new(start, rbrace.end),
        })
    }

    fn parse_enum_decl(
        &mut self,
        vis: Visibility,
        vis_span: Option<Span>,
    ) -> Option<EnumDecl> {
        let kw = self.expect(&TokenKind::Enum, "`enum`")?;
        let start = vis_span.map_or(kw.start, |s| s.start);
        let name = self.expect_ident("an enum name")?;
        let lbrace = self.expect(&TokenKind::LBrace, "`{` to start enum body")?;
        self.skip_newlines();

        let mut variants = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() && !self.depth_exceeded {
            if matches!(
                self.peek_kind(),
                TokenKind::Fn
                    | TokenKind::Struct
                    | TokenKind::Enum
                    | TokenKind::Impl
                    | TokenKind::Const
            ) {
                break;
            }
            let Some(vname) = self.expect_ident("a variant name") else {
                self.sync_to_statement_end();
                self.skip_newlines();
                continue;
            };
            let vstart = vname.span.start;
            let mut vend = vname.span.end;
            let mut fields = Vec::new();
            if let Some(lparen) = self.eat_span(&TokenKind::LParen) {
                let mut payload_err = false;
                while !self.at(&TokenKind::RParen)
                    && !self.at_eof()
                    && !self.at_item_start()
                    && !self.depth_exceeded
                {
                    let Some(fname) = self.expect_ident("a field name") else {
                        payload_err = true;
                        break;
                    };
                    if self.expect(&TokenKind::Colon, "`:` before field type").is_none() {
                        payload_err = true;
                        break;
                    }
                    let Some(fty) = self.parse_type() else {
                        payload_err = true;
                        break;
                    };
                    let fspan = Span::new(fname.span.start, fty.span.end);
                    fields.push(EnumVariantField {
                        name: fname,
                        ty: fty,
                        span: fspan,
                    });
                    if self.eat_span(&TokenKind::Comma).is_some() {
                        continue;
                    }
                    if !self.at(&TokenKind::RParen)
                        && self.has_newline_between(fspan.end, self.current().span.start)
                    {
                        continue;
                    }
                    break;
                }
                if payload_err {
                    while !matches!(
                        self.peek_kind(),
                        TokenKind::RParen | TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
                    ) && !self.at_item_start()
                    {
                        self.pos += 1;
                    }
                    let _ = self.eat_span(&TokenKind::RParen);
                    self.skip_newlines();
                    continue;
                }
                let Some(rparen) = self.expect_closing(
                    &TokenKind::RParen,
                    "`(`",
                    "`)`",
                    lparen,
                    "enum variant payload opened here",
                ) else {
                    break;
                };
                vend = rparen.end;
            }

            variants.push(EnumVariant {
                name: vname,
                fields,
                span: Span::new(vstart, vend),
            });

            if self.eat_span(&TokenKind::Comma).is_some() || self.at(&TokenKind::Newline) {
                self.skip_newlines();
            } else if !self.at(&TokenKind::RBrace) {
                let cur = self.current().clone();
                self.push_error(
                    SyntaxError::new(
                        format!(
                            "expected `,`, newline, or `}}` after enum variant, found {}",
                            describe_token(&cur.kind)
                        ),
                        cur.span,
                    )
                    .with_fix("separate variants with a newline or `,`"),
                );
                self.sync_to_statement_end();
                self.skip_newlines();
            }
        }

        if self.aborted_by_unclosed && !self.at(&TokenKind::RBrace) {
            return None;
        }
        let rbrace = self.expect_closing(
            &TokenKind::RBrace,
            "`{`",
            "`}`",
            lbrace,
            "enum opened here",
        )?;
        Some(EnumDecl {
            vis,
            name,
            variants,
            span: Span::new(start, rbrace.end),
        })
    }

    fn parse_impl_block(&mut self) -> Option<ImplBlock> {
        let kw = self.expect(&TokenKind::Impl, "`impl`")?;
        let target = self.expect_ident("a type name after `impl`")?;
        let lbrace = self.expect(&TokenKind::LBrace, "`{` to start `impl` block")?;
        self.skip_newlines();

        let mut methods = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() && !self.depth_exceeded {
            if matches!(
                self.peek_kind(),
                TokenKind::Struct | TokenKind::Enum | TokenKind::Impl | TokenKind::Const
            ) {
                break;
            }
            let vis_span = self.eat_span(&TokenKind::Pub);
            let vis = if vis_span.is_some() {
                Visibility::Pub
            } else {
                Visibility::Private
            };

            if let Some(method) = self.parse_fn_decl(vis, vis_span, true) {
                methods.push(method);
                if self.at(&TokenKind::Newline) {
                    self.skip_newlines();
                } else if !self.at(&TokenKind::RBrace) && !self.at_eof() {
                    let cur = self.current().clone();
                    self.push_error(
                        SyntaxError::new(
                            format!(
                                "expected end of line or `}}` after method, found {}",
                                describe_token(&cur.kind)
                            ),
                            cur.span,
                        )
                        .with_fix("put each method on its own line"),
                    );
                    self.sync_to_statement_end();
                    self.skip_newlines();
                }
            } else {
                if self.aborted_by_unclosed {
                    break;
                }
                self.sync_to_statement_end();
                self.skip_newlines();
            }
        }

        if self.aborted_by_unclosed && !self.at(&TokenKind::RBrace) {
            return None;
        }
        let rbrace = self.expect_closing(
            &TokenKind::RBrace,
            "`{`",
            "`}`",
            lbrace,
            "impl block opened here",
        )?;
        Some(ImplBlock {
            target,
            methods,
            span: Span::new(kw.start, rbrace.end),
        })
    }

    fn parse_const_decl(
        &mut self,
        vis: Visibility,
        vis_span: Option<Span>,
    ) -> Option<ConstDecl> {
        let kw = self.expect(&TokenKind::Const, "`const`")?;
        let start = vis_span.map_or(kw.start, |s| s.start);
        let name = self.expect_ident("a constant name")?;

        let ty = if self.eat_span(&TokenKind::Colon).is_some() {
            Some(self.parse_type()?)
        } else {
            None
        };

        self.expect(&TokenKind::Eq, "`=` before constant value")?;
        let value = self.parse_expr_checked(true)?;
        let span = Span::new(start, value.span.end);
        Some(ConstDecl {
            vis,
            name,
            ty,
            value,
            span,
        })
    }

    fn parse_global_decl(
        &mut self,
        vis: Visibility,
        vis_span: Option<Span>,
    ) -> Option<GlobalDecl> {
        let kw = self.expect(&TokenKind::Mut, "`mut`")?;
        let start = vis_span.map_or(kw.start, |s| s.start);
        let name = self.expect_ident("a global name")?;

        let ty = if self.eat_span(&TokenKind::Colon).is_some() {
            Some(self.parse_type()?)
        } else {
            None
        };

        if self.eat_span(&TokenKind::Eq).is_none() && self.eat_span(&TokenKind::ColonEq).is_none() {
            self.err_expected("`=` before global initializer");
            return None;
        }
        let value = self.parse_expr_checked(true)?;
        let span = Span::new(start, value.span.end);
        Some(GlobalDecl {
            vis,
            name,
            ty,
            value,
            span,
        })
    }

    // ---- Types ------------------------------------------------------------

    fn parse_type(&mut self) -> Option<TypeExpr> {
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
            TokenKind::Ident(_)
                if !matches!(self.peek_kind(), TokenKind::Ident(s) if (s == "ref" || s == "weak") && can_start_type(self.peek_kind_at(1))) =>
            {
                self.parse_named_or_generic_type()
            }
            _ => self.parse_special_type(),
        };

        self.leave_nesting();
        result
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
        let (return_type, end) = if self.eat_span(&TokenKind::Arrow).is_some() {
            let ret = self.parse_type()?;
            let e = ret.span.end;
            (Some(ret), e)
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
    fn parse_named_or_generic_type(&mut self) -> Option<TypeExpr> {
        let ident = self.expect_ident("a type name")?;
        if let Some(lbracket) = self.eat_span(&TokenKind::LBracket) {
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

    // ---- Blocks and statements --------------------------------------------

    fn parse_block(&mut self) -> Option<Block> {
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

    fn parse_stmt_in_block(&mut self) -> Option<Stmt> {
        match self.peek_kind() {
            TokenKind::If => self.parse_if_stmt().map(|if_stmt| {
                let span = if_stmt.span;
                Stmt {
                    kind: StmtKind::If(if_stmt),
                    span,
                }
            }),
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

    fn expect_stmt_end(&mut self, in_switch_case: bool) {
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
            TokenKind::Return => {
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
                } else {
                    let expr = self.parse_expr_checked(true)?;
                    let span = Span::new(kw.start, expr.span.end);
                    Some(Stmt {
                        kind: StmtKind::Return(Some(expr)),
                        span,
                    })
                }
            }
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
                self.report_typed_local_decl(None, false);
                None
            }
            kind if is_reserved_keyword(kind)
                && !matches!(kind, TokenKind::Own if self.looks_like_own_closure()) =>
            {
                self.report_reserved_keyword_stmt();
                None
            }
            _ => {
                let lhs = self.parse_expr_checked(true)?;
                if let Some(op) = assign_op_from_token(self.peek_kind()) {
                    self.advance_span();
                    let rhs = self.parse_expr_checked(true)?;
                    let span = Span::new(lhs.span.start, rhs.span.end);
                    Some(Stmt {
                        kind: StmtKind::Assign {
                            target: lhs,
                            op,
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
            let _ = self.parse_if_stmt();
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
            let val_text = self.slice(value.span).to_string();
            let full_span = Span::new(kw.start, value.span.end);
            self.push_error(
                SyntaxError::new("use `:=` to declare a new variable", eq_span)
                    .with_fix(format!("write `mut {} := {val_text}`", name.name)),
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

    #[cold]
    #[inline(never)]
    fn report_typed_local_decl(&mut self, mut_span: Option<Span>, is_mut: bool) {
        let name_span = self.advance_span();
        let name_text = self.slice(name_span).to_string();
        let start = mut_span.map_or(name_span.start, |s| s.start);
        let _ = self.eat_span(&TokenKind::Colon);
        let err_before = self.errors.len();
        let ty_end = self.parse_type().map_or(name_span.end, |t| t.span.end);
        self.errors.truncate(err_before);
        let mut full_end = ty_end;
        let val_text = if self.eat_span(&TokenKind::Eq).is_some()
            || self.eat_span(&TokenKind::ColonEq).is_some()
        {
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
            full_end = val_end.max(ty_end);
            let s = self.slice(Span::new(val_start, val_end)).trim();
            if s.is_empty() {
                "value".to_string()
            } else {
                s.to_string()
            }
        } else {
            self.sync_to_statement_end();
            "value".to_string()
        };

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
        let is_mut = self.eat_span(&TokenKind::Mut).is_some();
        let name_text = match self.peek_kind() {
            TokenKind::Ident(_) => {
                let s = self.advance_span();
                self.slice(s).to_string()
            }
            _ => "x".to_string(),
        };

        if self.eat_span(&TokenKind::Colon).is_some() {
            let _ = self.parse_type();
        }

        let val_text = if self.eat_span(&TokenKind::Eq).is_some()
            || self.eat_span(&TokenKind::ColonEq).is_some()
        {
            let val_start = self.current().span.start;
            let mut val_end = val_start;
            while !matches!(
                self.peek_kind(),
                TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
            ) {
                val_end = self.advance_span().end;
            }
            let s = self.slice(Span::new(val_start, val_end)).trim();
            if s.is_empty() {
                "value".to_string()
            } else {
                s.to_string()
            }
        } else {
            self.sync_to_statement_end();
            "value".to_string()
        };

        let fix = if is_mut {
            format!("write `mut {name_text} := {val_text}`")
        } else {
            format!("write `{name_text} := {val_text}`")
        };

        self.push_error(
            SyntaxError::new(format!("`{kw}` is not a keyword"), kw_span).with_fix(fix),
        );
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
        let cond_start = self.current().span.start;
        let mut cond_end = cond_start;
        while !matches!(
            self.peek_kind(),
            TokenKind::LBrace | TokenKind::Newline | TokenKind::RBrace | TokenKind::Eof
        ) {
            cond_end = self.advance_span().end;
        }
        let cond_text = self.slice(Span::new(cond_start, cond_end)).trim();
        let fix = if cond_text.is_empty() {
            "write `for cond { ... }`".to_string()
        } else {
            format!("write `for {cond_text} {{ ... }}`")
        };
        self.push_error(SyntaxError::new("`while` is not a keyword", kw_span).with_fix(fix));
        if self.at(&TokenKind::LBrace) {
            self.skip_balanced_braces();
        }
    }

    /// Parses `if ... { ... } else if ... { ... } else { ... }` iteratively in a loop
    /// so thousands of chained `else if` branches never overflow the call stack.
    fn parse_if_stmt(&mut self) -> Option<IfStmt> {
        let first_kw = self.expect(&TokenKind::If, "`if`")?;
        let cond = self.parse_expr_checked(false)?;
        let body = self.parse_block()?;
        let first_span = Span::new(first_kw.start, body.span.end);
        let mut end = body.span.end;

        let mut branches = vec![IfBranch {
            cond,
            body,
            span: first_span,
        }];
        let mut else_block = None;

        while self.eat_span(&TokenKind::Else).is_some() {
            if let Some(if_kw) = self.eat_span(&TokenKind::If) {
                let branch_cond = self.parse_expr_checked(false)?;
                let branch_body = self.parse_block()?;
                end = branch_body.span.end;
                branches.push(IfBranch {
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

        Some(IfStmt {
            branches,
            else_block,
            span: Span::new(first_kw.start, end),
        })
    }

    fn parse_for_stmt(&mut self) -> Option<ForStmt> {
        let kw = self.expect(&TokenKind::For, "`for`")?;
        let kind = if self.at(&TokenKind::LBrace) {
            ForKind::Infinite
        } else if self.at(&TokenKind::Mut) {
            self.advance_span();
            let binding = self.expect_ident("a loop variable name after `mut`")?;
            self.expect(&TokenKind::In, "`in`")?;
            let iter = self.parse_expr_checked(false)?;
            ForKind::ForIn {
                mutable: true,
                binding,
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

    fn looks_like_match(&self) -> bool {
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
    fn report_match_replaced(&mut self) {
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
        self.push_error(SyntaxError::new("`match` was replaced by `switch`", kw_span).with_fix(fix));
        if self.at(&TokenKind::LBrace) {
            self.skip_balanced_braces();
        }
    }

    #[inline(never)]
    fn parse_switch_stmt(&mut self) -> Option<Stmt> {
        let sw = self.parse_switch(false)?;
        let span = sw.span;
        Some(Stmt {
            kind: StmtKind::Switch(Box::new(sw)),
            span,
        })
    }

    #[inline(never)]
    fn parse_switch(&mut self, as_expr: bool) -> Option<SwitchExpr> {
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
        let (case_start, header, colon_span) = match self.peek_kind() {
            TokenKind::Case => {
                let case_kw = self.advance_span();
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
                (case_kw.start, SwitchCaseHeader::Patterns(pats), colon)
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
                (def_kw.start, SwitchCaseHeader::Default(def_kw), colon)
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
                return None;
            }
        };

        self.skip_newlines();

        if as_expr {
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
        } else {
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
    }

    #[inline(never)]
    fn parse_if_expr(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        let first_kw = self.expect(&TokenKind::If, "`if`")?;
        if !self.enter_nesting(first_kw) {
            return None;
        }
        let res = self.parse_if_expr_inner(first_kw, allow_struct_lit);
        self.leave_nesting();
        res
    }

    fn parse_if_expr_inner(&mut self, first_kw: Span, allow_struct_lit: bool) -> Option<Expr> {
        let mut branches = Vec::new();
        let mut cur_kw = first_kw;

        loop {
            let cond = self.parse_expr_bp(0, false)?;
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

    fn parse_pattern(&mut self) -> Option<Pattern> {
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
            TokenKind::Minus => {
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
            TokenKind::Ident(_) => {
                let first = self.expect_ident("a pattern")?;
                let start = first.span.start;
                let (qualifier, name) = if self.eat_span(&TokenKind::Dot).is_some() {
                    let variant = self.expect_ident("a variant name after `.`")?;
                    (Some(first), variant)
                } else {
                    (None, first)
                };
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
                        qualifier,
                        name,
                        args,
                    },
                    span: Span::new(start, end),
                })
            }
            _ => {
                self.err_expected("a pattern");
                None
            }
        }
    }

    // ---- Expressions (Pratt parser with C precedence) ---------------------

    /// Parses an expression and enforces the parenthesization rule for mixed bit operators.
    fn parse_expr_checked(&mut self, allow_struct_lit: bool) -> Option<Expr> {
        let expr = self.parse_expr_bp(0, allow_struct_lit)?;
        self.check_bitwise_parens(&expr);
        Some(expr)
    }

    /// Pratt expression parser. Handles `(` grouping and unary prefix operators directly
    /// so deep paren/unary nesting uses one small stack frame per level.
    fn parse_expr_bp(&mut self, min_bp: u8, allow_struct_lit: bool) -> Option<Expr> {
        const PREFIX_BP: u8 = 24;
        const RANGE_LEFT_BP: u8 = 2;
        const RANGE_RIGHT_BP: u8 = 3;
        const OR_LEFT_BP: u8 = 1;

        let mut lhs = match self.peek_kind() {
            TokenKind::LParen if !self.looks_like_paren_closure(0) => {
                let lparen = self.advance_span();
                if !self.enter_nesting(lparen) {
                    return None;
                }
                let inner = self.parse_expr_bp(0, true);
                if self.at(&TokenKind::Comma) {
                    return self.parse_tuple_error(lparen, inner);
                }
                self.leave_nesting();
                let inner = inner?;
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
            TokenKind::Minus | TokenKind::Bang | TokenKind::Tilde => {
                let op = match self.peek_kind() {
                    TokenKind::Minus => UnaryOp::Neg,
                    TokenKind::Bang => UnaryOp::Not,
                    TokenKind::Tilde => UnaryOp::BitNot,
                    _ => unreachable!(),
                };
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
            TokenKind::PlusPlus => {
                let tok = self.advance_span();
                let operand = self.parse_expr_bp(PREFIX_BP, allow_struct_lit)?;
                self.err_plus_plus(operand.span, Span::new(tok.start, operand.span.end));
                operand
            }
            TokenKind::DotDot | TokenKind::DotDotEq => {
                let inclusive = matches!(self.peek_kind(), TokenKind::DotDotEq);
                let op_span = self.advance_span();
                if can_start_expr(self.peek_kind()) {
                    let rhs = self.parse_expr_bp(RANGE_RIGHT_BP, allow_struct_lit)?;
                    let span = Span::new(op_span.start, rhs.span.end);
                    Expr {
                        kind: ExprKind::Range {
                            start: None,
                            end: Some(Box::new(rhs)),
                            inclusive,
                        },
                        span,
                    }
                } else {
                    if inclusive {
                        self.err_open_inclusive_range(op_span);
                    }
                    Expr {
                        kind: ExprKind::Range {
                            start: None,
                            end: None,
                            inclusive,
                        },
                        span: op_span,
                    }
                }
            }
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

            if self.at(&TokenKind::Or) {
                if OR_LEFT_BP < min_bp {
                    break;
                }
                if self.depth + chain_depth >= MAX_NESTING_DEPTH {
                    let span = self.current().span;
                    self.err_nesting_too_deep(span);
                    return None;
                }
                chain_depth += 1;
                lhs = self.parse_or_rhs(lhs, OR_LEFT_BP, allow_struct_lit)?;
                continue;
            }

            if self.at(&TokenKind::Question) {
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
                return Some(lhs);
            }

            if matches!(self.peek_kind(), TokenKind::DotDot | TokenKind::DotDotEq) {
                if RANGE_LEFT_BP < min_bp {
                    break;
                }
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
                lhs = Expr {
                    kind: ExprKind::Range {
                        start: Some(Box::new(lhs)),
                        end,
                        inclusive,
                    },
                    span,
                };
                continue;
            }

            let Some((op, left_bp, right_bp)) = infix_binding_power(self.peek_kind()) else {
                break;
            };
            if left_bp < min_bp {
                break;
            }
            let op_span = self.advance_span();
            if self.depth + chain_depth >= MAX_NESTING_DEPTH {
                self.err_nesting_too_deep(op_span);
                return None;
            }
            chain_depth += 1;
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
                if self.depth + chain_depth >= MAX_NESTING_DEPTH {
                    let span = self.current().span;
                    self.err_nesting_too_deep(span);
                    return None;
                }
                chain_depth += 1;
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
                TokenKind::Dot => {
                    self.advance_span();
                    let field = self.expect_ident("a field or method name after `.`")?;
                    if self.at(&TokenKind::LParen) {
                        let (args, end) = self.parse_call_args()?;
                        let span = Span::new(expr.span.start, end);
                        expr = Expr {
                            kind: ExprKind::MethodCall {
                                receiver: Box::new(expr),
                                method: field,
                                args,
                            },
                            span,
                        };
                    } else {
                        let span = Span::new(expr.span.start, field.span.end);
                        expr = Expr {
                            kind: ExprKind::Field {
                                object: Box::new(expr),
                                field,
                            },
                            span,
                        };
                    }
                }
                TokenKind::LParen => {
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
                TokenKind::LBracket => {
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
                    expr = Expr {
                        kind: ExprKind::Index {
                            object: Box::new(expr),
                            index: Box::new(index),
                        },
                        span,
                    };
                }
                _ => break,
            }
        }

        Some(expr)
    }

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

    fn parse_call_args(&mut self) -> Option<(Vec<CallArg>, usize)> {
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
                    let arg_text = self.slice(span).to_string();
                    self.push_error(
                        SyntaxError::new(
                            "missing `,` between call arguments",
                            cur.span,
                        )
                        .with_label("expected `,` before this argument")
                        .with_fix(format!("add `,` after `{arg_text}`"))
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
        let rparen = self.expect_closing(
            &TokenKind::RParen,
            "`(`",
            "`)`",
            lparen,
            "call opened here",
        )?;
        Some((args, rparen.end))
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
            TokenKind::LParen if self.looks_like_paren_closure(0) => {
                self.parse_closure_expr(false, false, allow_struct_lit)
            }
            TokenKind::Ident(_) if matches!(self.peek_kind_at(1), TokenKind::FatArrow) => {
                self.parse_closure_expr(false, false, allow_struct_lit)
            }
            TokenKind::Ident(s)
                if (s == "ref" || s == "weak") && can_start_expr(self.peek_kind_at(1)) =>
            {
                self.parse_ref_or_weak_expr(24, allow_struct_lit)
            }
            TokenKind::Ident(s) if s == "match" && self.looks_like_match() => {
                self.report_match_replaced();
                None
            }
            TokenKind::Ident(_) => {
                let saved_pos = self.pos;
                let saved_err_len = self.errors.len();
                let saved_depth_exceeded = self.depth_exceeded;
                let saved_aborted = self.aborted_by_unclosed;
                if allow_struct_lit
                    && matches!(self.peek_kind_at(1), TokenKind::LBracket)
                    && let Some(gen_ty) = self.parse_named_or_generic_type()
                    && self.at(&TokenKind::LBrace)
                {
                    return self.parse_struct_lit_body(gen_ty);
                }
                self.pos = saved_pos;
                self.errors.truncate(saved_err_len);
                self.depth_exceeded = saved_depth_exceeded;
                self.aborted_by_unclosed = saved_aborted;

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
            TokenKind::LBracket => self.parse_array_or_zero_lit(),
            TokenKind::If => self.parse_if_expr(allow_struct_lit),
            TokenKind::Switch => self.parse_switch(true).map(|sw| {
                let span = sw.span;
                Expr {
                    kind: ExprKind::Switch(Box::new(sw)),
                    span,
                }
            }),
            _ => {
                self.err_expected("an expression");
                None
            }
        }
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

    fn parse_string_interp(&mut self) -> Option<Expr> {
        let start_tok = self.advance();
        if !self.enter_nesting(start_tok.span) {
            return None;
        }
        let start = start_tok.span.start;
        let mut open_brace_span = Span::new(
            start_tok.span.end.saturating_sub(1),
            start_tok.span.end,
        );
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
                    SyntaxError::new("empty `{}` in string interpolation", span)
                        .with_fix("put a value inside `{value}`, or write `\\{\\}` for literal braces"),
                );
            } else {
                let Some(expr) = self.parse_expr_bp(0, true) else {
                    self.leave_nesting();
                    return None;
                };
                parts.push(StringPart::Expr(expr));
            }

            match self.peek_kind() {
                TokenKind::InterpMid(_) => {
                    let tok = self.advance();
                    open_brace_span =
                        Span::new(tok.span.end.saturating_sub(1), tok.span.end);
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

    fn looks_like_closure_at(&self, offset: usize) -> bool {
        match self.peek_kind_at(offset) {
            TokenKind::LParen => self.looks_like_paren_closure(offset),
            TokenKind::Ident(_) => matches!(self.peek_kind_at(offset + 1), TokenKind::FatArrow),
            _ => false,
        }
    }

    fn looks_like_mut_closure(&self) -> bool {
        if !self.at(&TokenKind::Mut) {
            return false;
        }
        if matches!(self.peek_kind_at(1), TokenKind::Own) {
            return self.looks_like_closure_at(2);
        }
        self.looks_like_closure_at(1)
    }

    fn looks_like_own_closure(&self) -> bool {
        if !self.at(&TokenKind::Own) {
            return false;
        }
        if matches!(self.peek_kind_at(1), TokenKind::Mut) {
            return self.looks_like_closure_at(2);
        }
        self.looks_like_closure_at(1)
    }

    fn looks_like_paren_closure(&self, offset: usize) -> bool {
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
    fn parse_closure_expr(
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
                    SyntaxError::new("write `mut own`, not `own mut`", pair)
                        .with_fix("write `mut own (...) => ...`")
                        .with_safe_fix(pair, "mut own", "reordered `own mut` to `mut own`"),
                );
            }
        }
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

        let return_type = if self.eat_span(&TokenKind::Arrow).is_some() {
            Some(self.parse_type()?)
        } else {
            None
        };

        self.expect(&TokenKind::FatArrow, "`=>` in closure")?;
        let (body, end) = if self.at(&TokenKind::LBrace) {
            let blk = self.parse_block()?;
            let e = blk.span.end;
            (ClosureBody::Block(blk), e)
        } else {
            let expr = self.parse_expr_bp(0, allow_struct_lit)?;
            let e = expr.span.end;
            (ClosureBody::Expr(Box::new(expr)), e)
        };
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

    fn parse_array_or_zero_lit(&mut self) -> Option<Expr> {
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
            // Catch `[]T{}` (view type used as a list literal) with a single clear error.
            if can_start_type(self.peek_kind()) {
                let saved_pos = self.pos;
                let saved_err_len = self.errors.len();
                let saved_depth_exceeded = self.depth_exceeded;
                let saved_aborted = self.aborted_by_unclosed;
                if let Some(elem_ty) = self.parse_type()
                    && self.at(&TokenKind::LBrace)
                {
                    let elem_text = self.slice(elem_ty.span).to_string();
                    let ty_span = Span::new(lbracket.start, elem_ty.span.end);
                    let list_ty = TypeExpr {
                        kind: TypeKind::List {
                            elem: Box::new(elem_ty),
                        },
                        span: ty_span,
                    };
                    let body = self.parse_struct_lit_body(list_ty);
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
                    self.push_error(
                        SyntaxError::new(
                            format!("`[]{elem_text}` is a view and can't hold its own {what}"),
                            err_span,
                        )
                        .with_fix(format!("use `[..]{elem_text}{{}}`")),
                    );
                    return body;
                }
                self.pos = saved_pos;
                self.errors.truncate(saved_err_len);
                self.depth_exceeded = saved_depth_exceeded;
                self.aborted_by_unclosed = saved_aborted;
            }
            return Some(Expr {
                kind: ExprKind::ArrayLit(Vec::new()),
                span: Span::new(lbracket.start, rbracket.end),
            });
        }

        // `[..]T{}` growable list zero-literal (`TYP-10`).
        if self.at(&TokenKind::DotDot) && matches!(self.peek_kind_at(1), TokenKind::RBracket) {
            self.advance_span(); // `..`
            self.advance_span(); // `]`
            let elem_ty = self.parse_type()?;
            let ty_span = Span::new(lbracket.start, elem_ty.span.end);
            let list_ty = TypeExpr {
                kind: TypeKind::List {
                    elem: Box::new(elem_ty),
                },
                span: ty_span,
            };
            return self.parse_struct_lit_body(list_ty);
        }

        let first = self.parse_expr_bp(0, true)?;
        let missing_first_comma = !self.at(&TokenKind::Comma)
            && !self.at(&TokenKind::RBracket)
            && !self.at_eof()
            && !self.at_item_start()
            && can_start_expr(self.peek_kind());
        if self.eat_span(&TokenKind::Comma).is_some() || missing_first_comma {
            if missing_first_comma {
                let cur = self.current().clone();
                let prev_text = self.slice(first.span).to_string();
                self.push_error(
                    SyntaxError::new("missing `,` between array elements", cur.span)
                        .with_label("expected `,` before this element")
                        .with_fix(format!("add `,` after `{prev_text}`"))
                        .with_safe_fix(
                            Span::new(first.span.end, first.span.end),
                            ",",
                            "added \",\"",
                        ),
                );
            }
            let mut elems = vec![first];
            while !self.at(&TokenKind::RBracket)
                && !self.at_eof()
                && !self.at_item_start()
                && !self.depth_exceeded
            {
                let elem = self.parse_expr_bp(0, true)?;
                let elem_span = elem.span;
                elems.push(elem);
                if self.eat_span(&TokenKind::Comma).is_none() {
                    if !self.at(&TokenKind::RBracket)
                        && !self.at_eof()
                        && !self.at_item_start()
                        && can_start_expr(self.peek_kind())
                    {
                        let cur = self.current().clone();
                        let prev_text = self.slice(elem_span).to_string();
                        self.push_error(
                            SyntaxError::new("missing `,` between array elements", cur.span)
                                .with_label("expected `,` before this element")
                                .with_fix(format!("add `,` after `{prev_text}`"))
                                .with_safe_fix(
                                    Span::new(elem_span.end, elem_span.end),
                                    ",",
                                    "added \",\"",
                                ),
                        );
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
            return Some(Expr {
                kind: ExprKind::ArrayLit(elems),
                span: Span::new(lbracket.start, rbracket.end),
            });
        }

        let rbracket = self.expect_closing(
            &TokenKind::RBracket,
            "`[`",
            "`]`",
            lbracket,
            "array literal opened here",
        )?;

        if matches!(self.peek_kind(), TokenKind::Ident(_) | TokenKind::LBracket) {
            let saved_pos = self.pos;
            let saved_err_len = self.errors.len();
            let saved_depth_exceeded = self.depth_exceeded;
            let saved_aborted = self.aborted_by_unclosed;
            if let Some(elem_ty) = self.parse_type()
                && self.at(&TokenKind::LBrace)
            {
                let ty_span = Span::new(lbracket.start, elem_ty.span.end);
                let arr_ty = TypeExpr {
                    kind: TypeKind::Array {
                        len: Box::new(first),
                        elem: Box::new(elem_ty),
                    },
                    span: ty_span,
                };
                return self.parse_struct_lit_body(arr_ty);
            }
            self.pos = saved_pos;
            self.errors.truncate(saved_err_len);
            self.depth_exceeded = saved_depth_exceeded;
            self.aborted_by_unclosed = saved_aborted;
        }

        Some(Expr {
            kind: ExprKind::ArrayLit(vec![first]),
            span: Span::new(lbracket.start, rbracket.end),
        })
    }

    fn parse_struct_lit_body(&mut self, ty: TypeExpr) -> Option<Expr> {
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
            let value = self.parse_expr_bp(0, true)?;
            let field_span = Span::new(field_name.span.start, value.span.end);
            fields.push(FieldInit {
                name: field_name,
                value,
                span: field_span,
            });

            if self.eat_span(&TokenKind::Comma).is_some() {
                self.skip_newlines();
            } else {
                self.skip_newlines();
                if !self.at(&TokenKind::RBrace) && !self.at_eof() && !self.at_item_start() {
                    let cur = self.current().clone();
                    let field_text = self.slice(field_span).to_string();
                    self.push_error(
                        SyntaxError::new(
                            "struct literal fields must be separated by `,`",
                            cur.span,
                        )
                        .with_label("expected `,` before this field")
                        .with_fix(format!("add `,` after `{field_text}`"))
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

    // ---- Bitwise parenthesization validation ------------------------------

    fn check_bitwise_parens(&mut self, root: &Expr) {
        let mut stack = vec![root];
        while let Some(expr) = stack.pop() {
            match &expr.kind {
                ExprKind::Binary { op, lhs, rhs } => {
                    if self.report_binary_bit_mix(expr.span, *op, lhs, rhs) {
                        continue;
                    }
                    stack.push(rhs);
                    stack.push(lhs);
                }
                ExprKind::Unary { expr: inner, .. }
                | ExprKind::Group(inner)
                | ExprKind::Try(inner)
                | ExprKind::Ref(inner)
                | ExprKind::Weak(inner) => {
                    stack.push(inner);
                }
                ExprKind::Closure(c) => {
                    if let ClosureBody::Expr(e) = &c.body {
                        stack.push(e);
                    }
                }
                ExprKind::Or { expr: inner, fallback } => {
                    if let OrFallback::Default(def) = fallback.as_ref() {
                        stack.push(def);
                    }
                    stack.push(inner);
                }
                ExprKind::If(ie) => {
                    stack.push(&ie.else_expr);
                    for br in ie.branches.iter().rev() {
                        stack.push(&br.value);
                        stack.push(&br.cond);
                    }
                }
                ExprKind::Switch(sw) => {
                    for case in sw.cases.iter().rev() {
                        if let SwitchCaseBody::Expr(e) = &case.body {
                            stack.push(e);
                        }
                    }
                    stack.push(&sw.scrutinee);
                }
                ExprKind::Range { start, end, .. } => {
                    if let Some(e) = end {
                        stack.push(e);
                    }
                    if let Some(s) = start {
                        stack.push(s);
                    }
                }
                ExprKind::Call { callee, args } => {
                    for arg in args.iter().rev() {
                        stack.push(&arg.value);
                    }
                    stack.push(callee);
                }
                ExprKind::MethodCall { receiver, args, .. } => {
                    for arg in args.iter().rev() {
                        stack.push(&arg.value);
                    }
                    stack.push(receiver);
                }
                ExprKind::Field { object, .. } => stack.push(object),
                ExprKind::Index { object, index } => {
                    stack.push(index);
                    stack.push(object);
                }
                ExprKind::ArrayLit(elems) => {
                    for elem in elems.iter().rev() {
                        stack.push(elem);
                    }
                }
                ExprKind::StructLit { fields, .. } => {
                    for f in fields.iter().rev() {
                        stack.push(&f.value);
                    }
                }
                ExprKind::StringInterp(parts) => {
                    for part in parts.iter().rev() {
                        if let StringPart::Expr(e) = part {
                            stack.push(e);
                        }
                    }
                }
                ExprKind::IntLit(_)
                | ExprKind::BoolLit(_)
                | ExprKind::StringLit(_)
                | ExprKind::Ident(_)
                | ExprKind::SelfExpr => {}
            }
        }
    }

    #[inline(never)]
    fn report_binary_bit_mix(
        &mut self,
        full_span: Span,
        parent_op: BinaryOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> bool {
        if let ExprKind::Binary {
            op: child_op,
            lhs: b,
            rhs: c,
        } = &rhs.kind
            && *child_op != parent_op
            && (parent_op.is_bitwise() || child_op.is_bitwise())
        {
            let a_s = self.slice(lhs.span);
            let b_s = self.slice(b.span);
            let c_s = self.slice(c.span);
            let p = parent_op.as_str();
            let ch = child_op.as_str();
            let c_reads = format!("{a_s} {p} ({b_s} {ch} {c_s})");
            let alt = format!("({a_s} {p} {b_s}) {ch} {c_s}");
            let fix = if parent_op.is_bitwise() && !child_op.is_bitwise() {
                format!("write `{alt}`")
            } else {
                format!("write `{c_reads}` or `{alt}`")
            };
            self.push_error(
                SyntaxError::new(
                    format!("parentheses required when combining `{p}` and `{ch}`"),
                    full_span,
                )
                .with_note(format!("C reads this as `{c_reads}`"))
                .with_fix(fix),
            );
            return true;
        }

        if let ExprKind::Binary {
            op: child_op,
            lhs: a,
            rhs: b,
        } = &lhs.kind
            && *child_op != parent_op
            && (parent_op.is_bitwise() || child_op.is_bitwise())
        {
            let a_s = self.slice(a.span);
            let b_s = self.slice(b.span);
            let c_s = self.slice(rhs.span);
            let ch = child_op.as_str();
            let p = parent_op.as_str();
            let c_reads = format!("({a_s} {ch} {b_s}) {p} {c_s}");
            let alt = format!("{a_s} {ch} ({b_s} {p} {c_s})");
            let fix = if parent_op.is_bitwise() && !child_op.is_bitwise() {
                format!("write `{alt}`")
            } else if !parent_op.is_bitwise() && child_op.is_bitwise() {
                format!("write `{c_reads}`")
            } else {
                format!("write `{c_reads}` or `{alt}`")
            };
            self.push_error(
                SyntaxError::new(
                    format!("parentheses required when combining `{ch}` and `{p}`"),
                    full_span,
                )
                .with_note(format!("C reads this as `{c_reads}`"))
                .with_fix(fix),
            );
            return true;
        }

        false
    }
}

/// C's operator precedence table expressed as Pratt `(op, left_bp, right_bp)`.
fn infix_binding_power(kind: &TokenKind) -> Option<(BinaryOp, u8, u8)> {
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

fn assign_op_from_token(kind: &TokenKind) -> Option<AssignOp> {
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

const fn is_reserved_keyword(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Or
            | TokenKind::Own
            | TokenKind::Use
            | TokenKind::With
            | TokenKind::Unsafe
            | TokenKind::Enum
            | TokenKind::Type
    )
}

const fn can_start_type(kind: &TokenKind) -> bool {
    matches!(kind, TokenKind::Ident(_) | TokenKind::LBracket | TokenKind::Fn)
}

const fn can_start_expr(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::IntLit(_)
            | TokenKind::CharLit(_)
            | TokenKind::True
            | TokenKind::False
            | TokenKind::StringLit(_)
            | TokenKind::InterpStart(_)
            | TokenKind::Ident(_)
            | TokenKind::SelfKw
            | TokenKind::LParen
            | TokenKind::LBracket
            | TokenKind::Minus
            | TokenKind::Bang
            | TokenKind::Tilde
            | TokenKind::PlusPlus
            | TokenKind::DotDot
            | TokenKind::DotDotEq
            | TokenKind::If
            | TokenKind::Switch
            | TokenKind::Own
    )
}

fn describe_token(kind: &TokenKind) -> Cow<'static, str> {
    match kind {
        TokenKind::Fn => Cow::Borrowed("`fn`"),
        TokenKind::Struct => Cow::Borrowed("`struct`"),
        TokenKind::Impl => Cow::Borrowed("`impl`"),
        TokenKind::Const => Cow::Borrowed("`const`"),
        TokenKind::Pub => Cow::Borrowed("`pub`"),
        TokenKind::Mut => Cow::Borrowed("`mut`"),
        TokenKind::If => Cow::Borrowed("`if`"),
        TokenKind::Then => Cow::Borrowed("`then`"),
        TokenKind::Else => Cow::Borrowed("`else`"),
        TokenKind::For => Cow::Borrowed("`for`"),
        TokenKind::In => Cow::Borrowed("`in`"),
        TokenKind::Return => Cow::Borrowed("`return`"),
        TokenKind::Break => Cow::Borrowed("`break`"),
        TokenKind::Continue => Cow::Borrowed("`continue`"),
        TokenKind::True => Cow::Borrowed("`true`"),
        TokenKind::False => Cow::Borrowed("`false`"),
        TokenKind::SelfKw => Cow::Borrowed("`self`"),
        TokenKind::Switch => Cow::Borrowed("`switch`"),
        TokenKind::Case => Cow::Borrowed("`case`"),
        TokenKind::Default => Cow::Borrowed("`default`"),
        TokenKind::Or => Cow::Borrowed("`or`"),
        TokenKind::Own => Cow::Borrowed("`own`"),
        TokenKind::Use => Cow::Borrowed("`use`"),
        TokenKind::With => Cow::Borrowed("`with`"),
        TokenKind::Defer => Cow::Borrowed("`defer`"),
        TokenKind::Unsafe => Cow::Borrowed("`unsafe`"),
        TokenKind::Enum => Cow::Borrowed("`enum`"),
        TokenKind::Type => Cow::Borrowed("`type`"),
        TokenKind::Ident(name) => Cow::Owned(format!("`{name}`")),
        TokenKind::IntLit(v) => Cow::Owned(format!("`{v}`")),
        TokenKind::CharLit(b) => Cow::Owned(format!("character literal ({b})")),
        TokenKind::StringLit(_) | TokenKind::InterpStart(_) => Cow::Borrowed("a string"),
        TokenKind::InterpMid(_) | TokenKind::InterpEnd(_) => Cow::Borrowed("`}`"),
        TokenKind::Plus => Cow::Borrowed("`+`"),
        TokenKind::Minus => Cow::Borrowed("`-`"),
        TokenKind::Star => Cow::Borrowed("`*`"),
        TokenKind::Slash => Cow::Borrowed("`/`"),
        TokenKind::Percent => Cow::Borrowed("`%`"),
        TokenKind::PlusPlus => Cow::Borrowed("`++`"),
        TokenKind::Amp => Cow::Borrowed("`&`"),
        TokenKind::Pipe => Cow::Borrowed("`|`"),
        TokenKind::Caret => Cow::Borrowed("`^`"),
        TokenKind::Tilde => Cow::Borrowed("`~`"),
        TokenKind::Shl => Cow::Borrowed("`<<`"),
        TokenKind::Shr => Cow::Borrowed("`>>`"),
        TokenKind::AmpAmp => Cow::Borrowed("`&&`"),
        TokenKind::PipePipe => Cow::Borrowed("`||`"),
        TokenKind::Bang => Cow::Borrowed("`!`"),
        TokenKind::EqEq => Cow::Borrowed("`==`"),
        TokenKind::BangEq => Cow::Borrowed("`!=`"),
        TokenKind::Lt => Cow::Borrowed("`<`"),
        TokenKind::LtEq => Cow::Borrowed("`<=`"),
        TokenKind::Gt => Cow::Borrowed("`>`"),
        TokenKind::GtEq => Cow::Borrowed("`>=`"),
        TokenKind::ColonEq => Cow::Borrowed("`:=`"),
        TokenKind::Eq => Cow::Borrowed("`=`"),
        TokenKind::PlusEq => Cow::Borrowed("`+=`"),
        TokenKind::MinusEq => Cow::Borrowed("`-=`"),
        TokenKind::StarEq => Cow::Borrowed("`*=`"),
        TokenKind::SlashEq => Cow::Borrowed("`/=`"),
        TokenKind::PercentEq => Cow::Borrowed("`%=`"),
        TokenKind::AmpEq => Cow::Borrowed("`&=`"),
        TokenKind::PipeEq => Cow::Borrowed("`|=`"),
        TokenKind::CaretEq => Cow::Borrowed("`^=`"),
        TokenKind::ShlEq => Cow::Borrowed("`<<=`"),
        TokenKind::ShrEq => Cow::Borrowed("`>>=`"),
        TokenKind::DotDot => Cow::Borrowed("`..`"),
        TokenKind::DotDotEq => Cow::Borrowed("`..=`"),
        TokenKind::Arrow => Cow::Borrowed("`->`"),
        TokenKind::FatArrow => Cow::Borrowed("`=>`"),
        TokenKind::Dot => Cow::Borrowed("`.`"),
        TokenKind::Comma => Cow::Borrowed("`,`"),
        TokenKind::Colon => Cow::Borrowed("`:`"),
        TokenKind::Question => Cow::Borrowed("`?`"),
        TokenKind::LParen => Cow::Borrowed("`(`"),
        TokenKind::RParen => Cow::Borrowed("`)`"),
        TokenKind::LBracket => Cow::Borrowed("`[`"),
        TokenKind::RBracket => Cow::Borrowed("`]`"),
        TokenKind::LBrace => Cow::Borrowed("`{`"),
        TokenKind::RBrace => Cow::Borrowed("`}`"),
        TokenKind::Newline => Cow::Borrowed("end of line"),
        TokenKind::Eof => Cow::Borrowed("end of file"),
    }
}
