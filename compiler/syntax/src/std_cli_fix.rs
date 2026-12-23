//! `denim fix` for the old package name `std.args`: it is now `std.cli`.
//!
//! Works on tokens, like `impl_fix`, and only in a file that says `use std.args`. A local
//! named `args` hides the package, so what stands after one is left alone.

use crate::lexer::lex;
use crate::token::{Token, TokenKind};

/// Rewrites one file. Returns the new source and the lines that changed.
#[must_use]
pub fn rename_std_args(source: &str) -> (String, Vec<u32>) {
    let tokens: Vec<Token> = lex(source)
        .tokens
        .into_iter()
        .filter(|t| t.kind != TokenKind::Newline)
        .collect();
    let Some(use_name) = (0..tokens.len()).find_map(|i| use_std_args(&tokens, i)) else {
        return (source.to_string(), Vec::new());
    };
    let mut edits = vec![(use_name, "cli")];
    // One entry per open bracket: the bracket, and whether a local `args` lives inside it.
    let mut open = vec![(TokenKind::LBrace, false)];
    // A local that was just declared and counts from the next line or `{` on.
    let mut declared = false;
    for i in 0..tokens.len() {
        let in_block = open.last().is_some_and(|b| b.0 == TokenKind::LBrace);
        let past =
            i > 0 && (tokens[i - 1].kind == TokenKind::LBrace || starts_line(source, &tokens, i));
        if declared && in_block && past {
            if let Some(block) = open.last_mut() {
                block.1 = true;
            }
            declared = false;
        }
        let hidden = open.iter().any(|b| b.1);
        match &tokens[i].kind {
            TokenKind::LBrace | TokenKind::LParen | TokenKind::LBracket => {
                open.push((tokens[i].kind.clone(), false));
            }
            TokenKind::RBrace | TokenKind::RParen | TokenKind::RBracket if open.len() > 1 => {
                open.pop();
            }
            TokenKind::Ident(word) if word == "args" => {
                if declares_local(source, &tokens, i, !in_block) {
                    declared = true;
                } else if !hidden {
                    edits.extend(renamed_member(&tokens, i));
                }
            }
            _ => {}
        }
    }
    let mut out = source.to_string();
    let mut lines = Vec::new();
    for (token, text) in edits.iter().rev() {
        let span = tokens[*token].span;
        out.replace_range(span.start..span.end, text);
        lines.push(1 + source[..span.start].matches('\n').count() as u32);
    }
    lines.sort_unstable();
    lines.dedup();
    (out, lines)
}

/// Whether the token at `i` is the first one on its line.
fn starts_line(source: &str, tokens: &[Token], i: usize) -> bool {
    i == 0 || source[tokens[i - 1].span.end..tokens[i].span.start].contains('\n')
}

/// The index of the `args` token when a `use std.args` starts at `i`.
fn use_std_args(tokens: &[Token], i: usize) -> Option<usize> {
    let is = |at: usize, word: &str| matches!(tokens.get(at).map(|t| &t.kind), Some(TokenKind::Ident(w)) if w == word);
    let found = tokens[i].kind == TokenKind::Use
        && is(i + 1, "std")
        && tokens.get(i + 2).is_some_and(|t| t.kind == TokenKind::Dot)
        && is(i + 3, "args");
    found.then_some(i + 3)
}

/// Whether the `args` at `i` names a new local: `args :=`, `for args in`, `or args`,
/// a parameter `args:` inside brackets, or a `case` binding.
fn declares_local(source: &str, tokens: &[Token], i: usize, in_brackets: bool) -> bool {
    let next = tokens.get(i + 1).map(|t| &t.kind);
    let previous = i.checked_sub(1).map(|p| &tokens[p].kind);
    let case_binding = matches!(next, Some(TokenKind::RParen | TokenKind::Comma))
        && (0..i)
            .rev()
            .take_while(|&at| !starts_line(source, tokens, at + 1))
            .any(|at| tokens[at].kind == TokenKind::Case);
    matches!(next, Some(TokenKind::ColonEq | TokenKind::In))
        || previous == Some(&TokenKind::Or)
        || (in_brackets && next == Some(&TokenKind::Colon))
        || case_binding
}

/// The edit for `args.of`, `args.Args`, `args.Arg` or `args.Error` at `i`: first the
/// package name, then the member if its name changed too.
fn renamed_member(tokens: &[Token], i: usize) -> Vec<(usize, &'static str)> {
    let field_of_something = i > 0 && tokens[i - 1].kind == TokenKind::Dot;
    let dot = tokens.get(i + 1).is_some_and(|t| t.kind == TokenKind::Dot);
    let Some(TokenKind::Ident(member)) = tokens.get(i + 2).map(|t| &t.kind) else {
        return Vec::new();
    };
    if field_of_something || !dot {
        return Vec::new();
    }
    match member.as_str() {
        "of" => vec![(i, "cli"), (i + 2, "parser")],
        "Args" => vec![(i, "cli"), (i + 2, "Parser")],
        "Arg" | "Error" => vec![(i, "cli")],
        _ => Vec::new(),
    }
}
