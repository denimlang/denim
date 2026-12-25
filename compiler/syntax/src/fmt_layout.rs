//! Indentation and token spacing pass for `denim fmt`.

use std::collections::HashSet;

use crate::ast::{
    Block, ClosureBody, Expr, ExprKind, FnDecl, Item, OrFallback, SourceFile, Stmt, StmtKind,
    StringPart, SwitchCaseBody,
};
use crate::lexer::lex;
use crate::token::{Token, TokenKind};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FrameKind {
    Brace,
    SwitchBrace,
    CaseBody,
    Paren,
    Bracket,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Frame {
    kind: FrameKind,
    indented: bool,
}

#[derive(Default)]
struct BraceInfo {
    tight_lbraces: HashSet<usize>,
    no_inner_space_lbraces: HashSet<usize>,
    no_inner_space_rbraces: HashSet<usize>,
    spaced_lbrackets: HashSet<usize>,
    switch_lbraces: HashSet<usize>,
}

/// Applies canonical 4-space indentation and single-line token spacing to `source`,
/// preserving comments, blank lines, and multiline raw strings verbatim.
pub(crate) fn format_layout(source: &str, file: &SourceFile) -> String {
    if source.is_empty() {
        return String::new();
    }
    let mut info = BraceInfo::default();
    for item in &file.items {
        collect_item_braces(source, item, &mut info);
    }
    let tokens: Vec<Token> = lex(source)
        .tokens
        .into_iter()
        .filter(|t| !matches!(t.kind, TokenKind::Newline | TokenKind::Eof))
        .collect();

    let mut out = String::with_capacity(source.len());
    let mut frames: Vec<Frame> = Vec::new();
    let mut tok_idx = 0usize;
    let mut pos = 0usize;
    let bytes = source.as_bytes();

    while pos < bytes.len() {
        let line_end = find_line_end(bytes, pos);
        let next_pos = advance_past_eol(bytes, line_end);

        if tok_idx < tokens.len() && tokens[tok_idx].span.start < line_end {
            let start_tok = tok_idx;
            let mut end_byte = line_end;
            while tok_idx < tokens.len() && tokens[tok_idx].span.start < end_byte {
                if tokens[tok_idx].span.end > end_byte {
                    end_byte = find_line_end(bytes, tokens[tok_idx].span.end);
                }
                tok_idx += 1;
            }
            let line_tokens = &tokens[start_tok..tok_idx];
            format_token_line(source, line_tokens, end_byte, &info, &mut frames, &mut out);
            pos = advance_past_eol(bytes, end_byte);
        } else {
            let trimmed = source[pos..line_end].trim();
            if trimmed.starts_with("//") {
                push_indent(&mut out, indent_depth(&frames));
                out.push_str(trimmed);
            }
            out.push('\n');
            pos = next_pos;
        }
    }
    out
}

fn find_line_end(bytes: &[u8], start: usize) -> usize {
    let mut i = start;
    while i < bytes.len() && bytes[i] != b'\n' {
        i += 1;
    }
    if i > start && bytes[i - 1] == b'\r' {
        i - 1
    } else {
        i
    }
}

fn advance_past_eol(bytes: &[u8], line_end: usize) -> usize {
    let mut i = line_end;
    if i < bytes.len() && bytes[i] == b'\r' {
        i += 1;
    }
    if i < bytes.len() && bytes[i] == b'\n' {
        i += 1;
    }
    i
}

fn indent_depth(frames: &[Frame]) -> usize {
    frames.iter().filter(|f| f.indented).count()
}

fn push_indent(out: &mut String, depth: usize) {
    for _ in 0..depth {
        out.push_str("    ");
    }
}

fn format_token_line(
    source: &str,
    tokens: &[Token],
    line_end: usize,
    info: &BraceInfo,
    frames: &mut Vec<Frame>,
    out: &mut String,
) {
    let leading_closed = pop_leading_closers(tokens, frames);
    let indent = indent_depth(frames);
    push_indent(out, indent);

    let mut prev: Option<&Token> = None;
    let mut prev_prev: Option<&Token> = None;
    for (idx, tok) in tokens.iter().enumerate() {
        if let Some(p) = prev {
            let next = tokens.get(idx + 1);
            if needs_space_between(p, tok, prev_prev, next, info) {
                out.push(' ');
            }
        }
        out.push_str(&source[tok.span.start..tok.span.end]);
        prev_prev = prev;
        prev = Some(tok);
    }

    if let Some(last) = tokens.last() {
        let tail = source[last.span.end..line_end].trim();
        if tail.starts_with("//") {
            out.push(' ');
            out.push_str(tail);
        }
    }
    out.push('\n');
    update_frames_after_line(tokens, leading_closed, info, frames);
}

fn pop_leading_closers(tokens: &[Token], frames: &mut Vec<Frame>) -> usize {
    if matches!(
        tokens.first().map(|t| &t.kind),
        Some(TokenKind::Case | TokenKind::Default)
    ) && matches!(frames.last().map(|f| f.kind), Some(FrameKind::CaseBody))
    {
        frames.pop();
    }
    let mut popped = 0usize;
    for tok in tokens {
        match tok.kind {
            TokenKind::RBrace => {
                if matches!(frames.last().map(|f| f.kind), Some(FrameKind::CaseBody)) {
                    frames.pop();
                }
                if matches!(
                    frames.last().map(|f| f.kind),
                    Some(FrameKind::Brace | FrameKind::SwitchBrace)
                ) {
                    frames.pop();
                }
                popped += 1;
            }
            TokenKind::RParen => {
                if matches!(frames.last().map(|f| f.kind), Some(FrameKind::Paren)) {
                    frames.pop();
                }
                popped += 1;
            }
            TokenKind::RBracket => {
                if matches!(frames.last().map(|f| f.kind), Some(FrameKind::Bracket)) {
                    frames.pop();
                }
                popped += 1;
            }
            _ => break,
        }
    }
    popped
}

fn update_frames_after_line(
    tokens: &[Token],
    leading_closed: usize,
    info: &BraceInfo,
    frames: &mut Vec<Frame>,
) {
    let mut min_depth = frames.len();
    for tok in &tokens[leading_closed..] {
        match tok.kind {
            TokenKind::LBrace => {
                let kind = if info.switch_lbraces.contains(&tok.span.start) {
                    FrameKind::SwitchBrace
                } else {
                    FrameKind::Brace
                };
                frames.push(Frame {
                    kind,
                    indented: false,
                });
            }
            TokenKind::LParen => frames.push(Frame {
                kind: FrameKind::Paren,
                indented: false,
            }),
            TokenKind::LBracket => frames.push(Frame {
                kind: FrameKind::Bracket,
                indented: false,
            }),
            TokenKind::RBrace => {
                if matches!(frames.last().map(|f| f.kind), Some(FrameKind::CaseBody)) {
                    frames.pop();
                }
                if matches!(
                    frames.last().map(|f| f.kind),
                    Some(FrameKind::Brace | FrameKind::SwitchBrace)
                ) {
                    frames.pop();
                }
                min_depth = min_depth.min(frames.len());
            }
            TokenKind::RParen => {
                if matches!(frames.last().map(|f| f.kind), Some(FrameKind::Paren)) {
                    frames.pop();
                }
                min_depth = min_depth.min(frames.len());
            }
            TokenKind::RBracket => {
                if matches!(frames.last().map(|f| f.kind), Some(FrameKind::Bracket)) {
                    frames.pop();
                }
                min_depth = min_depth.min(frames.len());
            }
            _ => {}
        }
    }
    if frames.len() > min_depth {
        frames[min_depth].indented = true;
    }
    if matches!(
        tokens.first().map(|t| &t.kind),
        Some(TokenKind::Case | TokenKind::Default)
    ) && matches!(tokens.last().map(|t| &t.kind), Some(TokenKind::Colon))
        && matches!(frames.last().map(|f| f.kind), Some(FrameKind::SwitchBrace))
    {
        frames.push(Frame {
            kind: FrameKind::CaseBody,
            indented: true,
        });
    }
}

fn needs_space_between(
    prev: &Token,
    cur: &Token,
    prev_prev: Option<&Token>,
    next: Option<&Token>,
    info: &BraceInfo,
) -> bool {
    // Debug interpolation `{expr=}` keeps `=` attached to expr and closing `}` / spec.
    if cur.kind == TokenKind::Eq
        && matches!(
            next.map(|t| &t.kind),
            Some(TokenKind::InterpMid(_) | TokenKind::InterpEnd(_) | TokenKind::FmtSpec(_))
        )
    {
        return false;
    }
    if matches!(
        cur.kind,
        TokenKind::InterpMid(_) | TokenKind::InterpEnd(_) | TokenKind::FmtSpec(_)
    ) || matches!(
        prev.kind,
        TokenKind::InterpStart(_) | TokenKind::InterpMid(_) | TokenKind::FmtSpec(_)
    ) {
        return false;
    }
    if cur.kind == TokenKind::LBrace && prev.kind != TokenKind::LBrace {
        return !info.tight_lbraces.contains(&cur.span.start)
            && !matches!(prev.kind, TokenKind::LParen | TokenKind::LBracket);
    }
    if prev.kind == TokenKind::LBrace {
        return cur.kind != TokenKind::RBrace
            && !info.no_inner_space_lbraces.contains(&prev.span.start);
    }
    if cur.kind == TokenKind::RBrace {
        return prev.kind != TokenKind::LBrace
            && !info.no_inner_space_rbraces.contains(&cur.span.start);
    }
    if no_space_after(&prev.kind, prev_prev.map(|t| &t.kind)) || no_space_before(&cur.kind) {
        return false;
    }
    if cur.kind == TokenKind::Dot {
        // `ref .Num(2)` counts a variant, while `ref.same(a, b)` calls a function.
        if matches!(&prev.kind, TokenKind::Ident(name) if name == "ref" || name == "weak") {
            return prev.span.end < cur.span.start;
        }
        return !matches!(
            prev.kind,
            TokenKind::Ident(_)
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::RBrace
                | TokenKind::SelfKw
                | TokenKind::Question
                | TokenKind::StringLit(_)
                | TokenKind::InterpEnd(_)
                | TokenKind::CharLit(_)
                | TokenKind::IntLit(_)
                | TokenKind::FloatLit(_)
        );
    }
    if cur.kind == TokenKind::LParen {
        return space_before_lparen(&prev.kind);
    }
    if cur.kind == TokenKind::LBracket {
        return info.spaced_lbrackets.contains(&cur.span.start)
            || space_before_lbracket(&prev.kind);
    }
    if prev.kind == TokenKind::RBracket {
        return space_after_rbracket(&cur.kind);
    }
    true
}

fn no_space_after(prev: &TokenKind, prev_prev: Option<&TokenKind>) -> bool {
    match prev {
        TokenKind::LParen
        | TokenKind::LBracket
        | TokenKind::Dot
        | TokenKind::DotDot
        | TokenKind::DotDotEq
        | TokenKind::Bang
        | TokenKind::Tilde => true,
        TokenKind::Minus | TokenKind::Star => is_unary_minus_ctx(prev_prev),
        _ => false,
    }
}

fn is_unary_minus_ctx(before_minus: Option<&TokenKind>) -> bool {
    match before_minus {
        None => true,
        Some(k) => matches!(
            k,
            TokenKind::LParen
                | TokenKind::LBracket
                | TokenKind::LBrace
                | TokenKind::Comma
                | TokenKind::Colon
                | TokenKind::ColonEq
                | TokenKind::Eq
                | TokenKind::PlusEq
                | TokenKind::MinusEq
                | TokenKind::StarEq
                | TokenKind::SlashEq
                | TokenKind::PercentEq
                | TokenKind::AmpEq
                | TokenKind::PipeEq
                | TokenKind::CaretEq
                | TokenKind::ShlEq
                | TokenKind::ShrEq
                | TokenKind::Arrow
                | TokenKind::FatArrow
                | TokenKind::EqEq
                | TokenKind::BangEq
                | TokenKind::Lt
                | TokenKind::LtEq
                | TokenKind::Gt
                | TokenKind::GtEq
                | TokenKind::AmpAmp
                | TokenKind::PipePipe
                | TokenKind::Plus
                | TokenKind::Minus
                | TokenKind::Star
                | TokenKind::Slash
                | TokenKind::Percent
                | TokenKind::Amp
                | TokenKind::Pipe
                | TokenKind::Caret
                | TokenKind::Shl
                | TokenKind::Shr
                | TokenKind::DotDot
                | TokenKind::DotDotEq
                | TokenKind::Return
                | TokenKind::If
                | TokenKind::Then
                | TokenKind::Else
                | TokenKind::In
                | TokenKind::Case
                | TokenKind::Or
                | TokenKind::InterpStart(_)
                | TokenKind::InterpMid(_)
        ),
    }
}

fn no_space_before(cur: &TokenKind) -> bool {
    matches!(
        cur,
        TokenKind::RParen
            | TokenKind::RBracket
            | TokenKind::Comma
            | TokenKind::Colon
            | TokenKind::DotDot
            | TokenKind::DotDotEq
            | TokenKind::Question
    )
}

fn space_before_lparen(prev: &TokenKind) -> bool {
    !matches!(
        prev,
        TokenKind::Ident(_)
            | TokenKind::Fn
            | TokenKind::RParen
            | TokenKind::RBracket
            | TokenKind::SelfKw
    )
}

fn space_before_lbracket(prev: &TokenKind) -> bool {
    !matches!(
        prev,
        TokenKind::Ident(_) | TokenKind::RParen | TokenKind::RBracket | TokenKind::SelfKw
    )
}

fn space_after_rbracket(cur: &TokenKind) -> bool {
    !matches!(
        cur,
        TokenKind::Ident(_) | TokenKind::Fn | TokenKind::Mut | TokenKind::Own
    )
}

fn find_first_lbrace(source: &str, start: usize, end: usize) -> Option<usize> {
    let slice = source.get(start..end)?;
    slice.find('{').map(|off| start + off)
}

fn find_last_rbrace(source: &str, start: usize, end: usize) -> Option<usize> {
    let slice = source.get(start..end)?;
    slice.rfind('}').map(|off| start + off)
}

fn collect_item_braces(source: &str, item: &Item, info: &mut BraceInfo) {
    for m in item.type_methods().map_or(&[][..], |(_, ms)| ms) {
        collect_fn_braces(source, m, info);
    }
    match item {
        Item::Fn(f) => collect_fn_braces(source, f, info),
        Item::Struct(s) => {
            for r in &s.rules {
                collect_expr_braces(source, &r.cond, info);
            }
        }
        Item::Type(td) => {
            if td.is_distinct && source.as_bytes().get(td.ty.span.start) == Some(&b'[') {
                info.spaced_lbrackets.insert(td.ty.span.start);
            }
        }
        Item::Const(c) => collect_expr_braces(source, &c.value, info),
        Item::Global(g) => collect_expr_braces(source, &g.value, info),
        Item::Test(t) => collect_block_braces(source, &t.body, info),
        Item::Builtin(b) => {
            // `builtin []u8`
            info.spaced_lbrackets.insert(b.name.span.start);
        }
        Item::Use(_) | Item::Enum(_) | Item::Concept(_) => {}
    }
}

fn collect_fn_braces(source: &str, f: &FnDecl, info: &mut BraceInfo) {
    collect_block_braces(source, &f.body, info);
}

fn collect_block_braces(source: &str, block: &Block, info: &mut BraceInfo) {
    for stmt in &block.stmts {
        collect_stmt_braces(source, stmt, info);
    }
}

fn collect_stmt_braces(source: &str, stmt: &Stmt, info: &mut BraceInfo) {
    match &stmt.kind {
        StmtKind::LocalDecl { value, .. } => collect_expr_braces(source, value, info),
        StmtKind::Assign { target, value, .. } => {
            collect_expr_braces(source, target, info);
            collect_expr_braces(source, value, info);
        }
        StmtKind::If(if_stmt) => {
            for br in &if_stmt.branches {
                collect_expr_braces(source, &br.cond, info);
                collect_block_braces(source, &br.body, info);
            }
            if let Some(eb) = &if_stmt.else_block {
                collect_block_braces(source, eb, info);
            }
        }
        StmtKind::For(for_stmt) => {
            match &for_stmt.kind {
                crate::ast::ForKind::Infinite => {}
                crate::ast::ForKind::While(c) => collect_expr_braces(source, c, info),
                crate::ast::ForKind::ForIn { iter, .. } => collect_expr_braces(source, iter, info),
                crate::ast::ForKind::ForOpt { expr, .. } => collect_expr_braces(source, expr, info),
            }
            collect_block_braces(source, &for_stmt.body, info);
        }
        StmtKind::Switch(sw) => {
            collect_expr_braces(source, &sw.scrutinee, info);
            if let Some(lb) = find_first_lbrace(source, sw.scrutinee.span.end, sw.span.end) {
                info.switch_lbraces.insert(lb);
            }
            for case in &sw.cases {
                match &case.body {
                    SwitchCaseBody::Stmts(blk) => collect_block_braces(source, blk, info),
                    SwitchCaseBody::Expr(e) => collect_expr_braces(source, e, info),
                }
            }
        }
        StmtKind::Defer(blk) => collect_block_braces(source, blk, info),
        StmtKind::With(w) => {
            collect_expr_braces(source, &w.value, info);
            collect_block_braces(source, &w.body, info);
        }
        StmtKind::WithContext(w) => {
            if let Some(v) = &w.value {
                collect_expr_braces(source, v, info);
            }
            collect_block_braces(source, &w.body, info);
        }
        StmtKind::Assert { cond, .. } => collect_expr_braces(source, cond, info),
        StmtKind::Return(Some(e)) | StmtKind::Expr(e) => collect_expr_braces(source, e, info),
        StmtKind::Return(None)
        | StmtKind::DeclareLater { .. }
        | StmtKind::Break
        | StmtKind::Continue => {}
    }
}

fn collect_expr_braces(source: &str, expr: &Expr, info: &mut BraceInfo) {
    match &expr.kind {
        ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StringLit(_)
        | ExprKind::Ident(_)
        | ExprKind::SelfExpr => {}
        ExprKind::StringInterp(parts) => {
            for part in parts {
                if let StringPart::Expr { expr: e, .. } | StringPart::DebugExpr { expr: e, .. } =
                    part
                {
                    collect_expr_braces(source, e, info);
                }
            }
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Group(inner)
        | ExprKind::Try(inner)
        | ExprKind::Ref(inner)
        | ExprKind::Weak(inner)
        | ExprKind::Own(inner)
        | ExprKind::Field { object: inner, .. } => collect_expr_braces(source, inner, info),
        ExprKind::Closure(cl) => match &cl.body {
            ClosureBody::Expr(e) => collect_expr_braces(source, e, info),
            ClosureBody::Block(b) => collect_block_braces(source, b, info),
        },
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_braces(source, lhs, info);
            collect_expr_braces(source, rhs, info);
        }
        ExprKind::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_expr_braces(source, s, info);
            }
            if let Some(e) = end {
                collect_expr_braces(source, e, info);
            }
        }
        ExprKind::Index { object, index } => {
            collect_expr_braces(source, object, info);
            collect_expr_braces(source, index, info);
        }
        ExprKind::Call { callee, args } => {
            collect_expr_braces(source, callee, info);
            for a in args {
                collect_expr_braces(source, &a.value, info);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_expr_braces(source, receiver, info);
            for a in args {
                collect_expr_braces(source, &a.value, info);
            }
        }
        ExprKind::ArrayLit(elems) => {
            for e in elems {
                collect_expr_braces(source, e, info);
            }
        }
        ExprKind::TypeConv(tc) => {
            for a in &tc.args {
                collect_expr_braces(source, &a.value, info);
            }
        }
        ExprKind::GenericCall(gc) => {
            for a in &gc.args {
                collect_expr_braces(source, &a.value, info);
            }
        }
        ExprKind::ContextVariant { args, .. } => {
            if let Some(args) = args {
                for a in args {
                    collect_expr_braces(source, &a.value, info);
                }
            }
        }
        _ => collect_compound_expr_braces(source, expr, info),
    }
}

fn collect_compound_expr_braces(source: &str, expr: &Expr, info: &mut BraceInfo) {
    match &expr.kind {
        ExprKind::ListLit(lit) => {
            let search_start = lit.ty.as_ref().map_or(expr.span.start, |t| t.span.end);
            if let Some(lb) = find_first_lbrace(source, search_start, expr.span.end) {
                if !lit.is_row {
                    info.tight_lbraces.insert(lb);
                }
                // `{ {1}, {2} }`: a space keeps two opening braces apart.
                let starts_with_row = lit
                    .elems
                    .first()
                    .is_some_and(|e| matches!(&e.kind, ExprKind::ListLit(first) if first.is_row));
                if !starts_with_row {
                    info.no_inner_space_lbraces.insert(lb);
                    if let Some(rb) = find_last_rbrace(source, lb, expr.span.end) {
                        info.no_inner_space_rbraces.insert(rb);
                    }
                }
            }
            for elem in &lit.elems {
                collect_expr_braces(source, elem, info);
            }
        }
        ExprKind::StructLit { ty, fields } => {
            if let Some(lb) = find_first_lbrace(source, ty.span.end, expr.span.end) {
                info.tight_lbraces.insert(lb);
                info.no_inner_space_lbraces.insert(lb);
                if let Some(rb) = find_last_rbrace(source, lb, expr.span.end) {
                    info.no_inner_space_rbraces.insert(rb);
                }
            }
            for f in fields {
                collect_expr_braces(source, &f.value, info);
            }
        }
        ExprKind::PrefixBracket(pb) => {
            if let Some(lb) = find_first_lbrace(source, pb.name.span.end, expr.span.end) {
                info.tight_lbraces.insert(lb);
            }
            if let crate::ast::PrefixBracketKind::Array(len) = &pb.kind {
                collect_expr_braces(source, len, info);
            }
        }
        ExprKind::If(ie) => {
            for br in &ie.branches {
                collect_expr_braces(source, &br.cond, info);
                collect_expr_braces(source, &br.value, info);
            }
            collect_expr_braces(source, &ie.else_expr, info);
        }
        ExprKind::Switch(sw) => {
            collect_expr_braces(source, &sw.scrutinee, info);
            if let Some(lb) = find_first_lbrace(source, sw.scrutinee.span.end, sw.span.end) {
                info.switch_lbraces.insert(lb);
            }
            for case in &sw.cases {
                match &case.body {
                    SwitchCaseBody::Stmts(blk) => collect_block_braces(source, blk, info),
                    SwitchCaseBody::Expr(e) => collect_expr_braces(source, e, info),
                }
            }
        }
        ExprKind::Unsafe(blk) => collect_block_braces(source, blk, info),
        ExprKind::Or {
            expr: inner,
            fallback,
        }
        | ExprKind::BindElse {
            expr: inner,
            fallback,
        } => {
            collect_expr_braces(source, inner, info);
            match fallback.as_ref() {
                OrFallback::Default(d) => collect_expr_braces(source, d, info),
                OrFallback::Block { body, .. } => collect_block_braces(source, body, info),
            }
        }
        _ => {}
    }
}
