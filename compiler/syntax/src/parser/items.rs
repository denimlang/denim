//! Top-level item parsing (`fn`, `struct`, `enum`, `const`, `mut` globals) and the methods inside types.

use crate::ast::{
    BuiltinDecl, Claim, ConceptDecl, ConceptMethod, ConstDecl, EnumDecl, EnumVariant,
    EnumVariantField, FnDecl, GlobalDecl, Ident, Item, Param, ParamMode, Receiver, SourceFile,
    StructDecl, StructField, StructRule, TestDecl, TypeDecl, TypeParam, UseDecl, Visibility,
};
use crate::span::{Span, SyntaxError};
use crate::token::TokenKind;

use super::{Parser, describe_token};

enum VariantPayload {
    Fields(Vec<EnumVariantField>, usize),
    SkipVariant,
    AbortEnum,
}

impl Parser<'_> {
    pub(super) fn parse_source_file(&mut self) -> SourceFile {
        let start = self.current().span.start;
        let mut items = Vec::new();
        self.skip_newlines();

        while !self.at_eof() && !self.depth_exceeded {
            self.aborted_by_unclosed = false;
            let before = self.pos;
            if let Some(item) = self.parse_item() {
                items.push(item);
                if !self.depth_exceeded {
                    let global_is_const = match items.last() {
                        Some(Item::Const(_)) => Some(true),
                        Some(Item::Global(_)) => Some(false),
                        _ => None,
                    };
                    self.expect_item_end(global_is_const);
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

    fn expect_item_end(&mut self, global_is_const: Option<bool>) {
        if self.at(&TokenKind::Newline) || self.at_eof() {
            self.skip_newlines();
        } else {
            if !self.report_brace_after_type(global_is_const) {
                let cur = self.current().clone();
                let mut err = SyntaxError::new(
                    format!(
                        "expected end of line after declaration, found {}",
                        describe_token(&cur.kind)
                    ),
                    cur.span,
                );
                // Only say so when a second declaration could begin here.
                if self.at_item_start() || matches!(cur.kind, TokenKind::Mut | TokenKind::Ident(_))
                {
                    err = err.with_fix("put each declaration on its own line");
                }
                self.push_error(err);
            }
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
            TokenKind::Use => {
                if let Some(ps) = vis_span {
                    self.push_error(
                        SyntaxError::new("`use` imports cannot be marked `pub`", ps)
                            .with_fix("remove `pub` from `use`"),
                    );
                }
                self.parse_use_decl().map(Item::Use)
            }
            TokenKind::Fn => self
                .parse_fn_decl(vis, vis_span, false, None, false)
                .map(Item::Fn),
            TokenKind::Unsafe => {
                let unsafe_span = self.advance_span();
                if self.at(&TokenKind::Fn) {
                    self.parse_fn_decl(vis, vis_span, true, Some(unsafe_span), false)
                        .map(Item::Fn)
                } else {
                    self.push_error(
                        SyntaxError::new("expected `fn` after `unsafe`", unsafe_span)
                            .with_fix("write `unsafe fn name(...) { ... }`"),
                    );
                    None
                }
            }
            TokenKind::Struct => self.parse_struct_decl(vis, vis_span).map(Item::Struct),
            TokenKind::Enum => self.parse_enum_decl(vis, vis_span).map(Item::Enum),
            TokenKind::Ident(s) if s == "concept" => {
                self.parse_concept_decl(vis, vis_span).map(Item::Concept)
            }
            TokenKind::Ident(_) if self.at_item_word("builtin") => {
                self.parse_builtin_decl().map(Item::Builtin)
            }
            TokenKind::Ident(_) if self.at_item_word("impl") => {
                self.reject_impl_block();
                None
            }
            TokenKind::Const => self.parse_const_decl(vis, vis_span).map(Item::Const),
            TokenKind::Mut => self.parse_global_decl(vis, vis_span).map(Item::Global),
            TokenKind::Type => self.parse_type_decl(vis, vis_span).map(Item::Type),
            TokenKind::Ident(s) if s == "test" => {
                if let Some(ps) = vis_span {
                    self.push_error(
                        SyntaxError::new("`test` blocks cannot be marked `pub`", ps)
                            .with_fix("remove `pub` from `test`"),
                    );
                }
                self.parse_test_decl().map(Item::Test)
            }
            _ => {
                self.err_expected(
                    "a top-level declaration (`fn`, `struct`, `enum`, `type`, `const`, or `mut`)",
                );
                None
            }
        }
    }

    fn parse_type_decl(&mut self, vis: Visibility, vis_span: Option<Span>) -> Option<TypeDecl> {
        let kw = self.expect(&TokenKind::Type, "`type`")?;
        let start = vis_span.map_or(kw.start, |s| s.start);
        let name = self.expect_ident("a type name after `type`")?;
        let mut claims = self.parse_claims();
        self.expect(&TokenKind::Eq, "`=` after type name")?;
        // Contextual `distinct` right after `type Name =`.
        let is_distinct = matches!(self.peek_kind(), TokenKind::Ident(s) if s == "distinct")
            && !matches!(self.peek_kind_at(1), TokenKind::Dot);
        if is_distinct {
            self.advance();
        }
        if !is_distinct && let Some(first) = claims.first() {
            self.push_error(
                SyntaxError::new(
                    format!("`{}` is an alias, so it cannot claim concepts", name.name),
                    first.span,
                )
                .with_fix("claim them where the type it names is declared"),
            );
            claims.clear();
        }
        let ty = self.parse_type()?;
        let mut end = ty.span.end;
        let mut methods = Vec::new();
        if self.at(&TokenKind::LBrace) {
            let body_start = self.current().span;
            let (parsed, rbrace) = self.parse_methods_body("type body opened here")?;
            if is_distinct {
                methods = parsed;
            } else {
                self.push_error(
                    SyntaxError::new(
                        format!("`{}` is an alias, so it cannot have methods", name.name),
                        body_start,
                    )
                    .with_fix(format!(
                        "write `type {} = distinct ...`, or put them in the type it names",
                        name.name
                    )),
                );
            }
            end = rbrace.end;
        }
        let span = Span::new(start, end);
        Some(TypeDecl {
            vis,
            name,
            claims,
            is_distinct,
            ty,
            methods,
            span,
        })
    }

    fn parse_test_decl(&mut self) -> Option<TestDecl> {
        let kw = self.advance_span();
        let (name, name_span) = match self.peek_kind().clone() {
            TokenKind::StringLit(s) => {
                let sp = self.advance_span();
                (s, sp)
            }
            _ => {
                let cur = self.current().clone();
                self.push_error(
                    SyntaxError::new(
                        format!(
                            "expected test name string after `test`, found {}",
                            describe_token(&cur.kind)
                        ),
                        cur.span,
                    )
                    .with_fix("write `test \"my test\" { ... }`"),
                );
                return None;
            }
        };
        let body = self.parse_block()?;
        let span = Span::new(kw.start, body.span.end);
        Some(TestDecl {
            name,
            name_span,
            body,
            span,
        })
    }

    fn parse_use_decl(&mut self) -> Option<UseDecl> {
        let kw = self.expect(&TokenKind::Use, "`use`")?;
        if matches!(self.peek_kind(), TokenKind::ColonEq | TokenKind::Eq) {
            self.push_error(
                SyntaxError::new(
                    "`use` is a reserved keyword and cannot be used as a variable name",
                    kw,
                )
                .with_fix("choose a different variable name"),
            );
            return None;
        }
        let first = self.expect_ident("a package name after `use`")?;
        let mut end = first.span.end;
        let mut path = vec![first];
        while self.eat_span(&TokenKind::Dot).is_some() {
            let seg = self.expect_ident("a package name after `.`")?;
            end = seg.span.end;
            path.push(seg);
        }
        Some(UseDecl {
            path,
            span: Span::new(kw.start, end),
        })
    }

    fn parse_fn_decl(
        &mut self,
        vis: Visibility,
        vis_span: Option<Span>,
        is_unsafe: bool,
        unsafe_span: Option<Span>,
        allow_receiver: bool,
    ) -> Option<FnDecl> {
        let fn_span = self.expect(&TokenKind::Fn, "`fn`")?;
        let start = vis_span.or(unsafe_span).map_or(fn_span.start, |s| s.start);
        let name = self.expect_ident("a function name")?;
        let type_params = self.parse_type_params();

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

        let ret_err_start = self.errors.len();
        let return_type = if let Some(arrow) = self.eat_span(&TokenKind::Arrow) {
            if self.try_eat_unit_return_type(arrow).is_some() {
                None
            } else {
                Some(self.parse_type()?)
            }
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

        let body_tok_start = self.pos;
        let body = self.parse_block()?;
        self.downgrade_option_unit_fix_if_body_uses_option(ret_err_start, body_tok_start, self.pos);
        let span = Span::new(start, body.span.end);
        Some(FnDecl {
            vis,
            is_unsafe,
            name,
            type_params,
            receiver,
            params,
            return_type,
            body,
            span,
            c_extern: None,
        })
    }

    pub(super) fn parse_param_list(
        &mut self,
        allow_receiver: bool,
    ) -> (Option<Receiver>, Vec<Param>, bool) {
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
                let (recv, end) = self.parse_receiver_param(allow_receiver, first);
                if recv.is_some() {
                    receiver = recv;
                }
                end
            } else if let Some(param) = self.parse_regular_param() {
                let end = param.span.end;
                params.push(param);
                end
            } else {
                had_error = true;
                break;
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

    fn parse_receiver_param(
        &mut self,
        allow_receiver: bool,
        first: bool,
    ) -> (Option<Receiver>, usize) {
        let start = self.current().span.start;
        let mode = self.eat_param_mode();
        let self_span = self.advance_span();
        let recv_span = Span::new(start, self_span.end);
        let receiver = if !allow_receiver {
            self.push_error(
                SyntaxError::new("`self` is only allowed in methods inside a type", recv_span)
                    .with_fix(
                        "move this function into the type's body or give the parameter a name",
                    ),
            );
            None
        } else if !first {
            self.push_error(
                SyntaxError::new("`self` must be the first parameter", recv_span)
                    .with_fix("move `self` to the start of the parameter list"),
            );
            None
        } else {
            Some(Receiver {
                mutable: mode.is_mut(),
                mode,
                span: recv_span,
            })
        };
        (receiver, recv_span.end)
    }

    fn parse_regular_param(&mut self) -> Option<Param> {
        let start = self.current().span.start;
        let mode = self.eat_param_mode();
        let name = self.expect_ident("a parameter name")?;
        self.expect(&TokenKind::Colon, "`:` before parameter type")?;
        let ty = self.parse_type()?;
        let span = Span::new(start, ty.span.end);
        Some(Param {
            mutable: mode.is_mut(),
            mode,
            name,
            ty,
            span,
        })
    }

    fn eat_param_mode(&mut self) -> ParamMode {
        if self.eat_span(&TokenKind::Mut).is_some() {
            ParamMode::Mut
        } else if self.eat_span(&TokenKind::Own).is_some() {
            ParamMode::Own
        } else {
            ParamMode::Read
        }
    }

    fn parse_struct_decl(&mut self, vis: Visibility, vis_span: Option<Span>) -> Option<StructDecl> {
        let kw = self.expect(&TokenKind::Struct, "`struct`")?;
        let start = vis_span.map_or(kw.start, |s| s.start);
        let name = self.expect_ident("a struct name")?;
        let type_params = self.parse_type_params();
        let claims = self.parse_claims();
        let lbrace = self.expect(&TokenKind::LBrace, "`{` to start struct body")?;
        self.skip_newlines();

        let mut fields = Vec::new();
        let mut rules = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() && !self.depth_exceeded {
            if matches!(
                self.peek_kind(),
                TokenKind::Struct | TokenKind::Enum | TokenKind::Const
            ) || self.at_method_start()
            {
                break;
            }
            if let Some(rule) = self.try_parse_struct_rule() {
                rules.push(rule);
                continue;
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
            if self
                .expect(&TokenKind::Colon, "`:` before field type")
                .is_none()
            {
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

        let methods = self.parse_type_methods("fields");
        if self.aborted_by_unclosed && !self.at(&TokenKind::RBrace) {
            return None;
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
            type_params,
            claims,
            fields,
            rules,
            methods,
            span: Span::new(start, rbrace.end),
        })
    }

    fn try_parse_struct_rule(&mut self) -> Option<StructRule> {
        let is_test_assert = matches!(self.peek_kind(), TokenKind::Ident(s) if s == "test")
            && matches!(self.peek_kind_at(1), TokenKind::Ident(s) if s == "assert")
            && matches!(self.peek_kind_at(2), TokenKind::LParen);
        let is_plain_assert = matches!(self.peek_kind(), TokenKind::Ident(s) if s == "assert")
            && matches!(self.peek_kind_at(1), TokenKind::LParen);
        if !is_test_assert && !is_plain_assert {
            return None;
        }
        let rule_start = self.current().span.start;
        self.pos += if is_test_assert { 2 } else { 1 };
        let lparen = self.expect(&TokenKind::LParen, "`(` after `assert`")?;
        let cond = self.parse_expr_bp(0, true);
        let rparen = self.expect_closing(
            &TokenKind::RParen,
            "`(`",
            "`)`",
            lparen,
            "`assert(` opened here",
        );
        if self.eat_span(&TokenKind::Comma).is_some() || self.at(&TokenKind::Newline) {
            self.skip_newlines();
        }
        let cond = cond?;
        let rule_end = rparen.map_or(cond.span.end, |r| r.end);
        Some(StructRule {
            is_test: is_test_assert,
            cond,
            span: Span::new(rule_start, rule_end),
        })
    }

    fn parse_enum_decl(&mut self, vis: Visibility, vis_span: Option<Span>) -> Option<EnumDecl> {
        let kw = self.expect(&TokenKind::Enum, "`enum`")?;
        let start = vis_span.map_or(kw.start, |s| s.start);
        let name = self.expect_ident("an enum name")?;
        let type_params = self.parse_type_params();
        let claims = self.parse_claims();
        let lbrace = self.expect(&TokenKind::LBrace, "`{` to start enum body")?;
        self.skip_newlines();

        let mut variants = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() && !self.depth_exceeded {
            if matches!(
                self.peek_kind(),
                TokenKind::Struct | TokenKind::Enum | TokenKind::Const
            ) || self.at_method_start()
            {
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
                match self.parse_enum_variant_payload(lparen) {
                    VariantPayload::Fields(parsed_fields, end) => {
                        fields = parsed_fields;
                        vend = end;
                    }
                    VariantPayload::SkipVariant => continue,
                    VariantPayload::AbortEnum => break,
                }
            }

            variants.push(EnumVariant {
                name: vname,
                fields,
                span: Span::new(vstart, vend),
            });
            self.expect_enum_variant_separator();
        }

        let methods = if self.aborted_by_unclosed {
            Vec::new()
        } else {
            self.parse_type_methods("variants")
        };
        if self.aborted_by_unclosed && !self.at(&TokenKind::RBrace) {
            return None;
        }
        let rbrace =
            self.expect_closing(&TokenKind::RBrace, "`{`", "`}`", lbrace, "enum opened here")?;
        Some(EnumDecl {
            vis,
            name,
            type_params,
            claims,
            variants,
            methods,
            span: Span::new(start, rbrace.end),
        })
    }

    fn parse_enum_variant_payload(&mut self, lparen: Span) -> VariantPayload {
        let mut fields = Vec::new();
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
            if self.at(&TokenKind::RParen) || self.at(&TokenKind::Comma) {
                let mut err = SyntaxError::new(
                    format!(
                        "`{}` is a type, but variant payload fields have names",
                        fname.name
                    ),
                    fname.span,
                );
                err = if fields.is_empty() && self.at(&TokenKind::RParen) {
                    err.with_code_fix(fname.span, format!("value: {}", fname.name))
                } else {
                    err.with_fix("write every payload field as `name: Type`")
                };
                self.push_error(err);
                payload_err = true;
                break;
            }
            if self
                .expect(&TokenKind::Colon, "`:` before field type")
                .is_none()
            {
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
            return VariantPayload::SkipVariant;
        }
        let Some(rparen) = self.expect_closing(
            &TokenKind::RParen,
            "`(`",
            "`)`",
            lparen,
            "enum variant payload opened here",
        ) else {
            return VariantPayload::AbortEnum;
        };
        VariantPayload::Fields(fields, rparen.end)
    }

    fn expect_enum_variant_separator(&mut self) {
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

    fn at_method_start(&self) -> bool {
        let mut ahead = 0;
        if self.at(&TokenKind::Pub) {
            ahead += 1;
        }
        if matches!(self.peek_kind_at(ahead), TokenKind::Unsafe) {
            ahead += 1;
        }
        matches!(self.peek_kind_at(ahead), TokenKind::Fn)
    }

    /// Parses the methods that end a type's body, stopping at its `}`.
    /// `members` names what must come before them: "fields" or "variants".
    #[inline(never)]
    fn parse_type_methods(&mut self, members: &str) -> Vec<FnDecl> {
        let mut methods = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() && !self.depth_exceeded {
            if matches!(
                self.peek_kind(),
                TokenKind::Struct | TokenKind::Enum | TokenKind::Const | TokenKind::Type
            ) {
                break;
            }
            if !self.at_method_start() {
                let span = self.advance_span();
                self.push_error(
                    SyntaxError::new(format!("{members} go before methods"), span)
                        .with_fix("move this line above the first method"),
                );
                self.sync_to_statement_end();
                self.skip_newlines();
                continue;
            }
            let vis_span = self.eat_span(&TokenKind::Pub);
            let vis = if vis_span.is_some() {
                Visibility::Pub
            } else {
                Visibility::Private
            };
            let unsafe_span = self.eat_span(&TokenKind::Unsafe);
            let is_unsafe = unsafe_span.is_some();
            if let Some(method) = self.parse_fn_decl(vis, vis_span, is_unsafe, unsafe_span, true) {
                methods.push(method);
                self.expect_method_end();
            } else {
                if self.aborted_by_unclosed {
                    break;
                }
                self.sync_to_statement_end();
                self.skip_newlines();
            }
        }
        methods
    }

    fn expect_method_end(&mut self) {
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
    }

    /// Parses `{ fn ... }`: a type body that holds only methods.
    fn parse_methods_body(&mut self, opened: &str) -> Option<(Vec<FnDecl>, Span)> {
        let lbrace = self.expect(&TokenKind::LBrace, "`{`")?;
        self.skip_newlines();
        let methods = self.parse_type_methods("fields");
        if self.aborted_by_unclosed && !self.at(&TokenKind::RBrace) {
            return None;
        }
        let rbrace = self.expect_closing(&TokenKind::RBrace, "`{`", "`}`", lbrace, opened)?;
        Some((methods, rbrace))
    }

    /// `builtin string { ... }`; sema allows it only in std.core.
    fn parse_builtin_decl(&mut self) -> Option<BuiltinDecl> {
        let kw = self.advance_span();
        let name = if let Some(lb) = self.eat_span(&TokenKind::LBracket) {
            self.expect(&TokenKind::RBracket, "`]` in `builtin []u8`")?;
            let elem = self.expect_ident("an element type after `[]`")?;
            Ident {
                name: format!("[]{}", elem.name),
                span: Span::new(lb.start, elem.span.end),
            }
        } else {
            self.expect_ident("a built-in type name after `builtin`")?
        };
        let (methods, rbrace) = self.parse_methods_body("built-in type opened here")?;
        Some(BuiltinDecl {
            name,
            methods,
            span: Span::new(kw.start, rbrace.end),
        })
    }

    fn at_item_word(&self, word: &str) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(s) if s == word)
            && matches!(
                self.peek_kind_at(1),
                TokenKind::Ident(_) | TokenKind::LBracket
            )
    }

    /// `impl Type { ... }` is gone: reports where its methods go, then skips the block.
    fn reject_impl_block(&mut self) {
        let start = self.advance_span().start;
        let head = self.current().span.start;
        let mut end = self.current().span.end;
        while !matches!(
            self.peek_kind(),
            TokenKind::LBrace | TokenKind::Newline | TokenKind::Eof
        ) {
            end = self.advance_span().end;
        }
        let name = self.source.get(head..end).unwrap_or("the type").to_string();
        self.push_error(
            SyntaxError::new(
                "`impl` is gone: methods are written inside their type",
                Span::new(start, end),
            )
            .with_fix(format!(
                "move these methods into the body of `{name}`, or run `denim fix`"
            )),
        );
        self.sync_to_statement_end();
    }

    fn parse_concept_name(&mut self, what: &str) -> Option<Claim> {
        let first = self.expect_ident(what)?;
        let start = first.span.start;
        let (pkg, name) = if self.eat_span(&TokenKind::Dot).is_some() {
            (Some(first), self.expect_ident("a concept name after `.`")?)
        } else {
            (None, first)
        };
        let span = Span::new(start, name.span.end);
        Some(Claim { pkg, name, span })
    }

    /// `: Show, dep.Load` on a type's first line.
    fn parse_claims(&mut self) -> Vec<Claim> {
        let mut claims = Vec::new();
        if self.eat_span(&TokenKind::Colon).is_none() {
            return claims;
        }
        while let Some(claim) = self.parse_concept_name("a concept name after `:`") {
            claims.push(claim);
            if let Some(plus) = self.eat_span(&TokenKind::Plus) {
                self.push_error(
                    SyntaxError::new("claims are separated with `,`, not `+`", plus)
                        .with_fix("write `,`"),
                );
            } else if self.eat_span(&TokenKind::Comma).is_none() {
                break;
            }
        }
        claims
    }

    #[inline(never)]
    fn parse_type_params(&mut self) -> Vec<TypeParam> {
        let Some(lbracket) = self.eat_span(&TokenKind::LBracket) else {
            return Vec::new();
        };
        let mut params = Vec::new();
        while !self.at(&TokenKind::RBracket) && !self.at_eof() && !self.at_item_start() {
            let Some(name) = self.expect_ident("a type parameter name") else {
                while !matches!(
                    self.peek_kind(),
                    TokenKind::RBracket | TokenKind::LBrace | TokenKind::LParen | TokenKind::Eof
                ) && !self.at_item_start()
                {
                    self.pos += 1;
                }
                break;
            };
            let pstart = name.span.start;
            let mut pend = name.span.end;
            let mut bound_pkg = None;
            let mut bound = None;
            if self.eat_span(&TokenKind::Colon).is_some()
                && let Some(concept) = self.parse_concept_name("a concept name after `:`")
            {
                pend = concept.span.end;
                if self.eat_span(&TokenKind::Plus).is_some() {
                    let extra_start = self.current().span.start;
                    let extra_end = self
                        .expect_ident("a concept name")
                        .map_or(extra_start, |id| id.span.end);
                    self.push_error(
                        SyntaxError::new(
                            "a type parameter may have at most one concept bound",
                            Span::new(extra_start, extra_end),
                        )
                        .with_fix("combine the required methods into one `concept`"),
                    );
                }
                bound_pkg = concept.pkg;
                bound = Some(concept.name);
            }
            params.push(TypeParam {
                name,
                bound_pkg,
                bound,
                span: Span::new(pstart, pend),
            });
            if self.eat_span(&TokenKind::Comma).is_none() {
                break;
            }
        }
        if params.is_empty() {
            self.push_error(
                SyntaxError::new("empty type parameter list `[]`", lbracket)
                    .with_fix("add a type parameter like `[T]` or remove `[]`"),
            );
        }
        let _ = self.expect_closing(
            &TokenKind::RBracket,
            "`[`",
            "`]`",
            lbracket,
            "type parameter list opened here",
        );
        params
    }

    #[inline(never)]
    fn parse_concept_decl(
        &mut self,
        vis: Visibility,
        vis_span: Option<Span>,
    ) -> Option<ConceptDecl> {
        let kw = self.advance_span(); // `concept`
        let start = vis_span.map_or(kw.start, |s| s.start);
        let name = self.expect_ident("a concept name")?;
        let lbrace = self.expect(&TokenKind::LBrace, "`{` to start `concept` body")?;
        self.skip_newlines();

        let mut methods = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() && !self.depth_exceeded {
            if matches!(
                self.peek_kind(),
                TokenKind::Struct | TokenKind::Enum | TokenKind::Const
            ) {
                break;
            }
            if let Some(m) = self.parse_concept_method() {
                methods.push(m);
            } else {
                if self.aborted_by_unclosed {
                    break;
                }
                self.sync_to_statement_end();
            }
            self.skip_newlines();
        }
        if self.aborted_by_unclosed && !self.at(&TokenKind::RBrace) {
            return None;
        }
        let rbrace = self.expect_closing(
            &TokenKind::RBrace,
            "`{`",
            "`}`",
            lbrace,
            "concept opened here",
        )?;
        Some(ConceptDecl {
            vis,
            name,
            methods,
            span: Span::new(start, rbrace.end),
        })
    }

    fn parse_concept_method(&mut self) -> Option<ConceptMethod> {
        let unsafe_span = self.eat_span(&TokenKind::Unsafe);
        let fn_span = self.expect(&TokenKind::Fn, "`fn`")?;
        let name = self.expect_ident("a method name")?;
        let lparen = self.expect(&TokenKind::LParen, "`(` after method name")?;
        let (receiver, params, param_err) = self.parse_param_list(true);
        if param_err && !self.at(&TokenKind::RParen) {
            return None;
        }
        let rparen = self.expect_closing(
            &TokenKind::RParen,
            "`(`",
            "`)`",
            lparen,
            "parameter list opened here",
        )?;
        let mut end = rparen.end;
        let return_type = if let Some(arrow) = self.eat_span(&TokenKind::Arrow) {
            if self.try_eat_unit_return_type(arrow).is_some() {
                None
            } else {
                let ty = self.parse_type()?;
                end = ty.span.end;
                Some(ty)
            }
        } else {
            None
        };
        if self.at(&TokenKind::LBrace) {
            let lb = self.current().span;
            self.push_error(
                SyntaxError::new("concept methods cannot have a body", lb)
                    .with_fix("remove `{ ... }`; a concept lists signatures only"),
            );
            let _ = self.parse_block();
        }
        Some(ConceptMethod {
            name,
            is_unsafe: unsafe_span.is_some(),
            receiver,
            params,
            return_type,
            span: Span::new(unsafe_span.unwrap_or(fn_span).start, end),
        })
    }

    fn parse_const_decl(&mut self, vis: Visibility, vis_span: Option<Span>) -> Option<ConstDecl> {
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

    fn parse_global_decl(&mut self, vis: Visibility, vis_span: Option<Span>) -> Option<GlobalDecl> {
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
}
