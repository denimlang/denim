//! Checking the rest of the program when some of it has syntax errors.
//!
//! A declaration with a syntax error is blanked, along with every declaration that
//! mentions what a blanked one declares, and what is left is checked as usual. Blanking
//! the ones that mention it is what keeps an error that only follows from the syntax
//! error, such as "unknown name", from being reported.

use std::collections::HashSet;

use denim_syntax::{SourceMap, Span, SyntaxError, Token, TokenKind};

use crate::target::LoadedTarget;
use crate::{lock, run_check_pipeline, verbose};

/// Words that start a declaration when they are the first thing on a line.
const ITEM_WORDS: [&str; 11] = [
    "fn", "pub", "struct", "enum", "const", "use", "test", "type", "distinct", "concept", "unsafe",
];
/// Words that can stand before the name a declaration declares.
const DECL_WORDS: [&str; 12] = [
    "fn", "pub", "struct", "enum", "const", "use", "type", "distinct", "concept", "unsafe",
    "extern", "mut",
];
/// How often blanking may uncover a further syntax error before giving up.
const MAX_ROUNDS: usize = 8;

/// One top-level declaration of one file, with whatever follows it up to the next.
struct Chunk {
    entry: usize,
    /// Where it is in the combined source.
    span: Span,
    declared: Vec<String>,
    mentions: HashSet<String>,
    blanked: bool,
}

/// The errors of the declarations that the syntax errors of `target` do not touch.
pub(crate) fn errors_in_the_rest(
    target: &LoadedTarget,
    enforce_unproved: bool,
    is_test_build: bool,
    stages: &mut verbose::StageLog,
) -> Vec<SyntaxError> {
    let Some(rest) = without_broken_code(target) else {
        return Vec::new();
    };
    let outcome = run_check_pipeline(
        &rest,
        enforce_unproved,
        lock::LockMode::Skip,
        false,
        is_test_build,
        stages,
    );
    // A failure of the compiler itself on what is left is not news about the syntax errors.
    outcome.map(|o| o.errors).unwrap_or_default()
}

/// `target` with the broken declarations and their users blanked, if what is left parses.
fn without_broken_code(target: &LoadedTarget) -> Option<LoadedTarget> {
    let map = &target.source_map;
    let mut chunks = Vec::new();
    for (entry, file) in map.entries()[..target.user_file_count].iter().enumerate() {
        if !file.name.ends_with(".facts") {
            split_into_chunks(entry, map.slice_entry(file), file.start, &mut chunks);
        }
    }

    let mut errors = target.parse_errors.clone();
    for _ in 0..MAX_ROUNDS {
        if !blank_broken(map.combined(), &mut chunks, &errors) {
            return None;
        }
        blank_users(&mut chunks);
        let (rest, left) = rebuild(target, &chunks);
        if left.is_empty() {
            return Some(rest);
        }
        errors = left;
    }
    None
}

fn split_into_chunks(entry: usize, text: &str, offset: usize, chunks: &mut Vec<Chunk>) {
    let tokens = denim_syntax::lex(text).tokens;
    let word = |t: &Token| word_of(text, t);
    let mut starts = vec![0];
    starts.extend(
        tokens
            .iter()
            .filter(|t| at_margin(text, t) && ITEM_WORDS.contains(&word(t)))
            .map(|t| t.span.start)
            .filter(|&start| start > 0),
    );
    starts.push(text.len());

    for bounds in starts.windows(2) {
        let (start, end) = (bounds[0], bounds[1]);
        let inside: Vec<&Token> = tokens
            .iter()
            .filter(|t| t.span.start >= start && t.span.end <= end && t.kind != TokenKind::Eof)
            .collect();
        chunks.push(Chunk {
            entry,
            span: Span::new(offset + start, offset + end),
            declared: declared_names(text, &inside),
            mentions: inside
                .iter()
                .flat_map(|t| words_in(word(t)))
                .map(ToString::to_string)
                .collect(),
            blanked: false,
        });
    }
}

/// The names declared on the lines of a chunk that start at the margin: the words
/// before the first bracket, `=` or `:`. A misspelled keyword leaves its name in too.
fn declared_names(text: &str, tokens: &[&Token]) -> Vec<String> {
    let mut names = Vec::new();
    let mut reading = false;
    let mut previous_end = 0;
    for token in tokens {
        let word = word_of(text, token);
        if at_margin(text, token) {
            reading = word != "test";
        } else if text
            .get(previous_end..token.span.start)
            .is_some_and(|between| between.contains('\n'))
        {
            reading = false;
        }
        previous_end = token.span.end;
        if word.starts_with(['(', '[', '{', '=', ':']) {
            reading = false;
        }
        let is_name = words_in(word).next() == Some(word)
            && !DECL_WORDS.contains(&word)
            && TokenKind::keyword_from_str(word).is_none()
            && !denim_syntax::is_builtin_type_name(word);
        if reading && is_name {
            names.push(word.to_string());
        }
    }
    names
}

/// The text of a token. The lexer's tokens for text it could not read may not cover any.
fn word_of<'a>(text: &'a str, token: &Token) -> &'a str {
    text.get(token.span.start..token.span.end).unwrap_or("")
}

fn at_margin(text: &str, token: &Token) -> bool {
    text.get(..token.span.start)
        .is_some_and(|before| before.is_empty() || before.ends_with('\n'))
}

/// The identifiers in the text of one token; a string can hold several, between `{}`.
fn words_in(text: &str) -> impl Iterator<Item = &str> {
    text.split(|c: char| !c.is_alphanumeric() && c != '_')
        .filter(|w| w.starts_with(|c: char| c.is_alphabetic() || c == '_'))
}

/// Blanks the chunk each error is in, and says whether that blanked anything new without
/// losing track of a name: what a chunk declares has to be known to blank its users.
fn blank_broken(source: &str, chunks: &mut [Chunk], errors: &[SyntaxError]) -> bool {
    let mut blanked_more = false;
    for error in errors {
        let at = error.span.start;
        let Some(mut i) = chunks
            .iter()
            .rposition(|c| c.span.start <= at && at <= c.span.end)
        else {
            return false;
        };
        // An error on the first word of a declaration usually means that the one before
        // it was left open.
        let before_is_open = at == chunks[i].span.start
            && i > 0
            && chunks[i - 1].entry == chunks[i].entry
            && !chunks[i - 1].blanked;
        if before_is_open {
            i -= 1;
        } else if !keeps_its_name(source, at) {
            return false;
        }
        blanked_more |= !chunks[i].blanked;
        chunks[i].blanked = true;
    }
    blanked_more
}

/// Whether the syntax error at `at` leaves the name of its declaration readable. An
/// indented line is inside one. A line at the margin is a header, or a misspelled one, and
/// is trusted only when it reads as far as the token after the name, before the error.
fn keeps_its_name(source: &str, at: usize) -> bool {
    let start = source[..at].rfind('\n').map_or(0, |newline| newline + 1);
    let line = source[start..].lines().next().unwrap_or("");
    if line.is_empty() || line.starts_with([' ', '\t', '}', ')', ']']) {
        return true;
    }
    let tokens = denim_syntax::lex(line).tokens;
    let mut rest = tokens
        .iter()
        .skip_while(|t| ["pub", "unsafe", "extern"].contains(&word_of(line, t)));
    let mut next = || {
        rest.next()
            .map_or(("", 0), |t| (word_of(line, t), t.span.start))
    };
    let after_name: &[&str] = match next().0 {
        "test" => return true,
        "fn" => &["(", "["],
        "struct" | "enum" | "concept" => &["{", "["],
        "const" => &["=", ":"],
        "type" | "distinct" => &["="],
        "mut" => &[":=", ":"],
        _ => return false,
    };
    next();
    let mut delimiter = next();
    if delimiter.0 == "." {
        next();
        delimiter = next();
    }
    after_name.contains(&delimiter.0) && at - start > delimiter.1
}

/// Blanks every chunk that mentions a name a blanked chunk declares, and theirs in turn.
fn blank_users(chunks: &mut [Chunk]) {
    let mut gone: HashSet<String> = chunks
        .iter()
        .filter(|c| c.blanked)
        .flat_map(|c| c.declared.iter().cloned())
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for chunk in chunks.iter_mut().filter(|c| !c.blanked) {
            if chunk.mentions.iter().any(|m| gone.contains(m)) {
                chunk.blanked = true;
                gone.extend(chunk.declared.iter().cloned());
                changed = true;
            }
        }
    }
}

/// `target` with the blanked chunks turned into spaces, and the syntax errors still there.
///
/// Newlines stay, so every byte that is left keeps its place, line and column.
fn rebuild(target: &LoadedTarget, chunks: &[Chunk]) -> (LoadedTarget, Vec<SyntaxError>) {
    let map = &target.source_map;
    let mut combined = map.combined().as_bytes().to_vec();
    for chunk in chunks.iter().filter(|c| c.blanked) {
        for byte in &mut combined[chunk.span.start..chunk.span.end] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    }
    // Chunks end between tokens, so no character is cut in half.
    let combined = String::from_utf8_lossy(&combined).into_owned();
    let source_map = SourceMap::from_files(
        map.entries()
            .iter()
            .map(|e| (e.name.clone(), combined[e.start..e.end].to_string()))
            .collect(),
    );

    let mut errors = Vec::new();
    let mut packages = target.packages.clone();
    for file in packages.iter_mut().flat_map(|p| p.files.iter_mut()) {
        let entry = source_map.file_for_offset(file.span.start);
        if !entry.name.ends_with(".facts") {
            let parsed =
                denim_syntax::parse_with_offset(source_map.slice_entry(entry), entry.start);
            *file = parsed.file;
            errors.extend(parsed.errors);
        }
    }

    let rest = LoadedTarget {
        display_name: target.display_name.clone(),
        target_file_label: target.target_file_label.clone(),
        root_dir: target.root_dir.clone(),
        manifest: target.manifest.clone(),
        cache_fingerprint: target.cache_fingerprint.clone(),
        source_map,
        user_file_count: target.user_file_count,
        std_offsets: target.std_offsets.clone(),
        packages,
        lock_meta: target.lock_meta.clone(),
        expected_lock_pkgs: target.expected_lock_pkgs.clone(),
        parse_errors: Vec::new(),
        c: target.c.clone(),
    };
    (rest, errors)
}
