//! `denim fix` for the old `impl Type { ... }` blocks: moves their methods into the type.
//!
//! Works on tokens, since such a file no longer parses, and over all files of a package at
//! once, since a block could stand in another file than its type.

use crate::lexer::lex;
use crate::token::{Token, TokenKind};

/// An `impl` block found in a file.
struct OldBlock {
    file: usize,
    type_name: String,
    /// `Show`, `dep.Load` in `impl T: Show, dep.Load {`.
    claims: Vec<String>,
    /// The `//` lines directly above the block.
    comment: String,
    /// Everything between the braces.
    body: String,
    /// What to delete: the comment, the block and one blank line after it.
    start: usize,
    end: usize,
    line: u32,
}

/// Where a type's methods go.
struct TypeBody {
    file: usize,
    name: String,
    /// Offsets of `{` and `}`; `None` for `type X = distinct T`, which has no body yet.
    braces: Option<(usize, usize)>,
    /// End of the declaration.
    end: usize,
    /// Claims already on the first line, and where new ones go.
    claims: Vec<String>,
    claims_at: usize,
}

/// A moved block, for the report `denim fix` prints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MovedBlock {
    pub file: usize,
    pub line: u32,
    pub type_name: String,
}

/// Moves every `impl` block of a package into its type. Returns the new sources and what moved.
/// A block whose type is not in `sources` is left for the user.
#[must_use]
pub fn move_impl_blocks_into_types(sources: &[String]) -> (Vec<String>, Vec<MovedBlock>) {
    let mut blocks = Vec::new();
    let mut types = Vec::new();
    for (file, source) in sources.iter().enumerate() {
        scan_file(file, source, &mut blocks, &mut types);
    }
    let mut edits: Vec<(usize, usize, usize, String)> = Vec::new();
    let mut moved = Vec::new();
    for ty in &types {
        let own: Vec<&OldBlock> = blocks.iter().filter(|b| b.type_name == ty.name).collect();
        if own.is_empty() {
            continue;
        }
        let methods: Vec<String> = own.iter().filter_map(|b| indented_methods(b)).collect();
        let (start, end, text) = body_with_methods(&sources[ty.file], ty, &methods.join("\n\n"));
        edits.push((ty.file, start, end, text));
        let mut claims = ty.claims.clone();
        for claim in own.iter().flat_map(|b| &b.claims) {
            if !claims.contains(claim) {
                claims.push(claim.clone());
            }
        }
        let added = claims.split_off(ty.claims.len());
        if !added.is_empty() {
            let lead = if ty.claims.is_empty() { ": " } else { ", " };
            let text = format!("{lead}{}", added.join(", "));
            edits.push((ty.file, ty.claims_at, ty.claims_at, text));
        }
        for b in own {
            edits.push((b.file, b.start, b.end, String::new()));
            moved.push(MovedBlock {
                file: b.file,
                line: b.line,
                type_name: b.type_name.clone(),
            });
        }
    }
    let mut out = sources.to_vec();
    edits.sort_by_key(|e| std::cmp::Reverse((e.0, e.1)));
    for (file, start, end, text) in edits {
        out[file].replace_range(start..end, &text);
    }
    for (file, source) in out.iter_mut().enumerate() {
        if moved.iter().any(|m| m.file == file) {
            let trimmed = source.trim_end().len();
            source.truncate(trimmed);
            source.push('\n');
        }
    }
    moved.sort_by_key(|m| (m.file, m.line));
    (out, moved)
}

fn scan_file(file: usize, source: &str, blocks: &mut Vec<OldBlock>, types: &mut Vec<TypeBody>) {
    let tokens: Vec<Token> = lex(source)
        .tokens
        .into_iter()
        .filter(|t| !matches!(t.kind, TokenKind::Newline | TokenKind::Eof))
        .collect();
    let mut depth = 0usize;
    for i in 0..tokens.len() {
        match &tokens[i].kind {
            TokenKind::LBrace => depth += 1,
            TokenKind::RBrace => depth = depth.saturating_sub(1),
            TokenKind::Struct | TokenKind::Enum if depth == 0 => {
                if let Some((open, close)) = braces_after(&tokens, i) {
                    let (claims, claims_at) = claims_between(&tokens, i + 2, open);
                    types.push(TypeBody {
                        claims,
                        claims_at,
                        file,
                        name: ident_at(&tokens, i + 1),
                        braces: Some((tokens[open].span.start, tokens[close].span.start)),
                        end: tokens[close].span.end,
                    });
                }
            }
            TokenKind::Type if depth == 0 => types.extend(distinct_type(file, source, &tokens, i)),
            TokenKind::Ident(word) if depth == 0 && word == "impl" => {
                blocks.extend(old_block(file, source, &tokens, i));
            }
            _ => {}
        }
    }
}

fn ident_at(tokens: &[Token], i: usize) -> String {
    match tokens.get(i).map(|t| &t.kind) {
        Some(TokenKind::Ident(name)) => name.clone(),
        _ => String::new(),
    }
}

/// Token indices of the first `{` after `from` and its matching `}`.
fn braces_after(tokens: &[Token], from: usize) -> Option<(usize, usize)> {
    let open = from
        + tokens[from..]
            .iter()
            .position(|t| t.kind == TokenKind::LBrace)?;
    let mut depth = 0usize;
    for (i, t) in tokens.iter().enumerate().skip(open) {
        match t.kind {
            TokenKind::LBrace => depth += 1,
            TokenKind::RBrace => {
                depth -= 1;
                if depth == 0 {
                    return Some((open, i));
                }
            }
            _ => {}
        }
    }
    None
}

/// The concepts named after `:` in `tokens[from..to]`, past any `[T: Bound]`, and the offset
/// where that part ends.
fn claims_between(tokens: &[Token], from: usize, to: usize) -> (Vec<String>, usize) {
    let mut depth = 0usize;
    let mut claims: Option<Vec<String>> = None;
    for t in &tokens[from..to] {
        match (&t.kind, &mut claims) {
            (TokenKind::LBracket, _) => depth += 1,
            (TokenKind::RBracket, _) => depth = depth.saturating_sub(1),
            (TokenKind::Colon, None) if depth == 0 => claims = Some(vec![String::new()]),
            (TokenKind::Comma, Some(names)) => names.push(String::new()),
            (TokenKind::Dot, Some(names)) => names.last_mut().unwrap().push('.'),
            (TokenKind::Ident(name), Some(names)) => names.last_mut().unwrap().push_str(name),
            _ => {}
        }
    }
    let mut claims = claims.unwrap_or_default();
    claims.retain(|c| !c.is_empty());
    (claims, tokens[to - 1].span.end)
}

fn distinct_type(file: usize, source: &str, tokens: &[Token], i: usize) -> Option<TypeBody> {
    let eq = i + tokens[i..].iter().position(|t| t.kind == TokenKind::Eq)?;
    if ident_at(tokens, eq + 1) != "distinct" {
        return None;
    }
    let (claims, claims_at) = claims_between(tokens, i + 2, eq);
    let start = tokens[i].span.start;
    let line_end = source[start..]
        .find('\n')
        .map_or(source.len(), |n| start + n);
    let last = tokens[i..]
        .iter()
        .take_while(|t| t.span.end <= line_end)
        .last()?;
    Some(TypeBody {
        file,
        name: ident_at(tokens, i + 1),
        claims,
        claims_at,
        braces: None,
        end: last.span.end,
    })
}

fn old_block(file: usize, source: &str, tokens: &[Token], i: usize) -> Option<OldBlock> {
    let type_name = ident_at(tokens, i + 1);
    let (open, close) = braces_after(tokens, i)?;
    // `impl pkg.T` needs the user.
    if type_name.is_empty() || tokens[i + 2].kind == TokenKind::Dot {
        return None;
    }
    let (claims, _) = claims_between(tokens, i + 2, open);
    let impl_start = tokens[i].span.start;
    let mut start = source[..impl_start].rfind('\n').map_or(0, |n| n + 1);
    let block_line = start;
    while let Some(prev) = source[..start].strip_suffix('\n') {
        let line_start = prev.rfind('\n').map_or(0, |n| n + 1);
        if !prev[line_start..].starts_with("//") {
            break;
        }
        start = line_start;
    }
    let mut end = tokens[close].span.end;
    let after = &source[end..];
    let line_len = after.find('\n').map_or(after.len(), |n| n + 1);
    if after[..line_len].trim().is_empty() {
        end += line_len;
        if source[end..].starts_with('\n') {
            end += 1;
        }
    }
    let line = source[..impl_start].matches('\n').count() + 1;
    Some(OldBlock {
        file,
        type_name,
        claims,
        comment: source[start..block_line].to_string(),
        body: source[tokens[open].span.end..tokens[close].span.start].to_string(),
        start,
        end,
        line: u32::try_from(line).unwrap_or(u32::MAX),
    })
}

/// The block's methods as body lines, its own comment first. `None` when there is nothing to keep.
fn indented_methods(block: &OldBlock) -> Option<String> {
    let mut text = String::new();
    for line in block.comment.lines() {
        text.push_str("    ");
        text.push_str(line);
        text.push('\n');
    }
    let body = block.body.trim_end();
    let body = if body.contains('\n') {
        body.trim_start_matches([' ', '\t', '\r'])
            .trim_start_matches('\n')
            .to_string()
    } else if body.trim().is_empty() {
        String::new()
    } else {
        format!("    {}", body.trim())
    };
    if !text.is_empty() && !body.is_empty() {
        // The blank line keeps the block's comment from becoming the first method's doc.
        text.push('\n');
    }
    text.push_str(&body);
    let text = text.trim_end();
    (!text.is_empty()).then(|| text.to_string())
}

/// The replacement for a type's body (`start..end`) that adds `methods` after its members.
fn body_with_methods(source: &str, ty: &TypeBody, methods: &str) -> (usize, usize, String) {
    let Some((open, close)) = ty.braces else {
        if methods.is_empty() {
            return (ty.end, ty.end, String::new());
        }
        return (ty.end, ty.end, format!(" {{\n{methods}\n}}"));
    };
    let members = source[open + 1..close].trim_end();
    if methods.is_empty() {
        return (open, open, String::new());
    }
    if members.trim().is_empty() {
        return (open + 1, close, format!("\n{methods}\n"));
    }
    if source[open..close].contains('\n') {
        let members_end = open + 1 + members.len();
        return (members_end, close, format!("\n\n{methods}\n"));
    }
    let members = members.trim().trim_end_matches(',');
    (open + 1, close, format!("\n    {members}\n\n{methods}\n"))
}
