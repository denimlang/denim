//! Facts files (`facts/*.facts`): `extern fn` lines that declare C functions
//! (spec/c-interop.md).
//!
//! Each line becomes two declarations, so the rest of the compiler sees ordinary code:
//! the C function itself, which has no body, and a public `unsafe fn` of the same name
//! holding the `assert` lines and the call.

use crate::ast::{
    Block, CExtern, CallArg, Expr, ExprKind, FnDecl, Ident, Item, Param, ParamMode, SourceFile,
    Stmt, StmtKind, TypeExpr, TypeKind, Visibility,
};
use crate::span::{Span, SyntaxError};
use crate::token::TokenKind;

use super::Parser;

/// Ends the name of the declaration that stands for the C function. Source code
/// cannot write it.
const C_SUFFIX: &str = "#c";

/// Words C keeps for itself, which cannot name a C function.
const C_KEYWORDS: &[&str] = &[
    "_Alignas",
    "_Alignof",
    "_Atomic",
    "_Bool",
    "_Complex",
    "_Generic",
    "_Imaginary",
    "_Noreturn",
    "_Static_assert",
    "_Thread_local",
    "auto",
    "break",
    "case",
    "char",
    "const",
    "continue",
    "default",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "float",
    "for",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "typedef",
    "union",
    "unsigned",
    "void",
    "volatile",
    "while",
];

impl Parser<'_> {
    pub(super) fn parse_facts_file(&mut self) -> SourceFile {
        let start = self.current().span.start;
        let mut items = Vec::new();
        self.skip_newlines();
        while !self.at_eof() && !self.depth_exceeded {
            let before = self.pos;
            if let Some((wrapper, function)) = self.parse_extern_fn() {
                items.push(Item::Fn(wrapper));
                items.push(Item::Fn(function));
            } else {
                // Skip to the next `extern`, so one bad line gives one error.
                if self.pos == before {
                    self.advance_span();
                }
                while !self.at_eof() && !self.at_word("extern") {
                    self.advance_span();
                }
            }
            self.skip_newlines();
        }
        let end = self.current().span.end;
        SourceFile {
            items,
            span: Span::new(start, end),
        }
    }

    fn at_word(&self, word: &str) -> bool {
        matches!(self.peek_kind(), TokenKind::Ident(s) if s == word)
    }

    fn not_built(&mut self, what: &str) {
        let span = self.current().span;
        self.push_error(
            SyntaxError::new(format!("`{what}` is not built yet"), span)
                .with_fix("remove it, or wrap the C function in the package's `c/` folder"),
        );
    }

    /// `extern fn name(params) -> T { ... }`, as the wrapper and the C function.
    fn parse_extern_fn(&mut self) -> Option<(FnDecl, FnDecl)> {
        if self.at_word("release") {
            self.not_built("release fn");
            return None;
        }
        if !self.at_word("extern") {
            let span = self.current().span;
            self.push_error(
                SyntaxError::new("a facts file holds only `extern fn` declarations", span)
                    .with_fix("write `extern fn name(a: c_int) -> c_int`"),
            );
            return None;
        }
        let start = self.advance_span().start;
        self.expect(&TokenKind::Fn, "`fn` after `extern`")?;
        let name = self.expect_ident("the name of the C function")?;
        if C_KEYWORDS.contains(&name.name.as_str()) || name.name.starts_with("denim_") {
            self.push_error(SyntaxError::new(
                format!("`{}` cannot name a C function", name.name),
                name.span,
            ));
            return None;
        }
        let lparen = self.expect(&TokenKind::LParen, "`(` after the function name")?;
        let (receiver, params, _) = self.parse_param_list(false);
        let rparen = self.expect_closing(
            &TokenKind::RParen,
            "`(`",
            "`)`",
            lparen,
            "parameter list opened here",
        )?;
        if receiver.is_some() || params.iter().any(|p| p.mode != ParamMode::Read) {
            self.push_error(
                SyntaxError::new("a C function takes no `mut`, `own` or `self`", name.span)
                    .with_fix("pass a `RawMutPtr[T]` for a value that C writes"),
            );
            return None;
        }
        let mut end = rparen.end;
        let mut return_type = None;
        if self.eat_span(&TokenKind::Arrow).is_some() {
            let ty = self.parse_type()?;
            end = ty.span.end;
            if !matches!(&ty.kind, TypeKind::Named(n) if n.name == "void") {
                return_type = Some(ty);
            }
        }
        let mut caps = None;
        let mut stmts = Vec::new();
        if self.at(&TokenKind::LBrace) {
            end = self.parse_facts_body(&mut caps, &mut stmts)?;
        }
        if !self.at(&TokenKind::Newline) && !self.at_eof() {
            self.err_expected("end of line after the declaration");
            return None;
        }
        let span = Span::new(start, end);
        Some(extern_pair(name, params, return_type, caps, stmts, span))
    }

    /// The `{ ... }` of an `extern fn`: `caps [..]`, `assert` and `defer assert` lines.
    /// Returns where it ends.
    fn parse_facts_body(
        &mut self,
        caps: &mut Option<Vec<Ident>>,
        stmts: &mut Vec<Stmt>,
    ) -> Option<usize> {
        let lbrace = self.advance_span();
        self.skip_newlines();
        while !self.at(&TokenKind::RBrace) && !self.at_eof() {
            if self.at_word("release") {
                self.not_built("release fn");
                return None;
            }
            if self.at_word("caps") {
                let span = self.advance_span();
                if caps.is_some() {
                    self.push_error(SyntaxError::new("`caps` is written twice", span));
                    return None;
                }
                *caps = Some(self.parse_caps_list()?);
            } else {
                let stmt = self.parse_stmt_in_block()?;
                if !is_promise_or_requirement(&stmt) {
                    self.push_error(
                        SyntaxError::new(
                            "an `extern fn` body holds only `caps`, `assert` and `defer assert`",
                            stmt.span,
                        )
                        .with_fix("write code around the C call in a `.den` file"),
                    );
                    return None;
                }
                stmts.push(stmt);
            }
            if !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Newline) {
                self.err_expected("end of line");
                return None;
            }
            self.skip_newlines();
        }
        let rbrace = self.expect_closing(
            &TokenKind::RBrace,
            "`{`",
            "`}`",
            lbrace,
            "block opened here",
        )?;
        Some(rbrace.end)
    }

    fn parse_caps_list(&mut self) -> Option<Vec<Ident>> {
        let open = self.expect(&TokenKind::LBracket, "`[` after `caps`")?;
        let mut caps = Vec::new();
        while !self.at(&TokenKind::RBracket) {
            caps.push(self.expect_ident("a capability: `fs`, `net`, `proc`, `vars` or `random`")?);
            if self.eat_span(&TokenKind::Comma).is_none() {
                break;
            }
        }
        self.expect_closing(&TokenKind::RBracket, "`[`", "`]`", open, "list opened here")?;
        Some(caps)
    }
}

fn is_promise_or_requirement(stmt: &Stmt) -> bool {
    match &stmt.kind {
        StmtKind::Assert { is_test, .. } => !is_test,
        StmtKind::Defer(block) => block
            .stmts
            .iter()
            .all(|s| matches!(s.kind, StmtKind::Assert { is_test: false, .. })),
        _ => false,
    }
}

/// The type without its `in lo..hi` rule. The C function promises nothing by itself:
/// rules are checked in the wrapper.
fn without_rule(ty: &TypeExpr) -> TypeExpr {
    match &ty.kind {
        TypeKind::Ruled { base, .. } => (**base).clone(),
        _ => ty.clone(),
    }
}

fn extern_pair(
    name: Ident,
    params: Vec<Param>,
    return_type: Option<TypeExpr>,
    caps: Option<Vec<Ident>>,
    mut stmts: Vec<Stmt>,
    span: Span,
) -> (FnDecl, FnDecl) {
    let c_name = name.name.clone();
    let c_decl_name = Ident::new(format!("{c_name}{C_SUFFIX}"), name.span);
    let args = params
        .iter()
        .map(|p| CallArg {
            mutable: false,
            mode: ParamMode::Read,
            value: Expr {
                kind: ExprKind::Ident(p.name.clone()),
                span,
            },
            span,
        })
        .collect();
    let call = Expr {
        kind: ExprKind::Call {
            callee: Box::new(Expr {
                kind: ExprKind::Ident(c_decl_name.clone()),
                span,
            }),
            args,
        },
        span,
    };
    let kind = if return_type.is_some() {
        StmtKind::Return(Some(call))
    } else {
        StmtKind::Expr(call)
    };
    stmts.push(Stmt { kind, span });

    let function = FnDecl {
        vis: Visibility::Private,
        is_unsafe: true,
        name: c_decl_name,
        type_params: Vec::new(),
        receiver: None,
        params: params
            .iter()
            .map(|p| Param {
                ty: without_rule(&p.ty),
                ..p.clone()
            })
            .collect(),
        return_type: return_type.as_ref().map(without_rule),
        body: Block {
            stmts: Vec::new(),
            span,
        },
        span,
        c_extern: Some(Box::new(CExtern::Function { c_name, caps })),
    };
    let wrapper = FnDecl {
        vis: Visibility::Pub,
        is_unsafe: true,
        name,
        type_params: Vec::new(),
        receiver: None,
        params,
        return_type,
        body: Block { stmts, span },
        span,
        c_extern: Some(Box::new(CExtern::Wrapper)),
    };
    (wrapper, function)
}
