//! Plain-text diagnostic renderer (diagnostic frame and excerpt layout).
//!
//! Full form:
//! ```text
//! app.den:12:19: `top` cannot leave the arena block
//!    12 │ best: top,
//!       │       ─── allocated in the arena on line 6
//!   fix │ best: top.clone_in(mem.heap),
//! ```
//!
//! Report form:
//! ```text
//! test.den:13:10  in main: could overflow int
//!    13 │ i := os.args().len * 1000
//!       │      ────────────────────
//!
//!       known    os.args().len >= 0
//!       missing  os.args().len * 1000 fits in int
//! ```
//!
//! Short (`--short`) diff form:
//! ```text
//! app.den:12:19: `top` cannot leave the arena block (allocated on line 6)
//!   - best: top,
//!   + best: top.clone_in(mem.heap),
//! ```

use std::fmt::Write;

use crate::span::{DiagnosticKind, Fix, FixTarget, NoteTag, Span, SyntaxError, TaggedNote};

/// ANSI colour palette (`spec/messages.md`): says where and what to do, never uses red.
pub mod ansi {
    pub const RESET: &str = "\x1b[0m";
    pub const BOLD: &str = "\x1b[1m";
    pub const YELLOW: &str = "\x1b[33m";
    pub const GREEN: &str = "\x1b[32m";
    pub const BLUE: &str = "\x1b[34m";
    pub const GREY: &str = "\x1b[90m";
}

/// Splits `fixed` into `(common_prefix, new_part, common_suffix)` relative to `orig`
/// so colour rendering highlights only the new part of a fix line (`spec/messages.md`).
#[must_use]
pub fn diff_fix_parts<'a>(orig: &str, fixed: &'a str) -> (&'a str, &'a str, &'a str) {
    let mut prefix_len = 0;
    for (oc, fc) in orig.chars().zip(fixed.chars()) {
        if oc == fc {
            prefix_len += fc.len_utf8();
        } else {
            break;
        }
    }
    let orig_rest = &orig[prefix_len..];
    let fixed_rest = &fixed[prefix_len..];
    let mut suffix_len = 0;
    for (oc, fc) in orig_rest.chars().rev().zip(fixed_rest.chars().rev()) {
        if oc == fc {
            suffix_len += fc.len_utf8();
        } else {
            break;
        }
    }
    let mid_end = fixed.len() - suffix_len;
    (
        &fixed[..prefix_len],
        &fixed[prefix_len..mid_end],
        &fixed[mid_end..],
    )
}

/// How a resolved fix is labelled in the diagnostic text gutter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedFixKind {
    /// Same-file line replacement or deletion (from `SyntaxError::fix`).
    Code,
    /// Fix targeting a line in another file (from `FixTarget::File`).
    External,
    /// Suggested code line from a `fix:` note.
    NoteFix,
    /// Alternative code line from an `or:` note.
    NoteOr,
}

/// A single-line code fix resolved against source text (shared by text and JSON renderers).
///
/// `file` is `Some(path)` when the fix targets another file (such as `package.toml`), and `None`
/// when it targets the diagnostic's own file. `text` is `None` when the fix deletes `line`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedFix {
    pub kind: ResolvedFixKind,
    pub file: Option<String>,
    pub line: usize,
    pub text: Option<String>,
}

/// A diagnostic label resolved to its byte span and display text (shared by text and JSON renderers).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedLabel {
    pub span: Span,
    pub is_primary: bool,
    pub text: String,
    pub inline_text: String,
}

/// Resolved diagnostic parts shared between the plain-text and `--json` renderers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedDiagnostic {
    pub labels: Vec<ResolvedLabel>,
    pub fixes: Vec<ResolvedFix>,
    pub known: Vec<String>,
    pub missing: Option<String>,
    pub hint: Option<String>,
}

/// Converts a byte offset in `source` into 1-based `(line, col)` where `col` is in UTF-8 bytes.
#[must_use]
pub fn byte_pos_to_line_col(source: &str, byte_offset: usize) -> (usize, usize) {
    let clamped = byte_offset.min(source.len());
    let prefix = &source.as_bytes()[..clamped];
    let line = prefix.iter().filter(|&&b| b == b'\n').count() + 1;
    let line_start = prefix
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |pos| pos + 1);
    let col = (clamped - line_start) + 1;
    (line, col)
}

/// Expands `{line}` in a secondary label template using `sec_line`.
#[must_use]
pub fn format_label_with_line(msg: &str, sec_line: usize) -> String {
    if msg.contains("{line}") {
        msg.replace("{line}", &sec_line.to_string())
    } else {
        msg.to_string()
    }
}

fn format_inline_secondary(msg: &str, primary_line: usize, sec_line: usize) -> String {
    if msg.contains("{line}") {
        format_label_with_line(msg, sec_line)
    } else if msg.contains("line ") || (sec_line == primary_line && msg.ends_with(" here")) {
        msg.to_string()
    } else if let Some(base) = msg.strip_suffix(" here") {
        format!("{base} on line {sec_line}")
    } else {
        format!("{msg} on line {sec_line}")
    }
}

fn format_inline_labels(
    source: &str,
    primary_line: usize,
    labels: &[ResolvedLabel],
    include_primary: bool,
) -> Vec<String> {
    let mut out = Vec::new();
    let mut consumed = vec![false; labels.len()];
    for (i, label) in labels.iter().enumerate() {
        if consumed[i] || (!include_primary && label.is_primary) {
            continue;
        }
        if label.is_primary || label.text.contains("line ") || label.text.contains("{line}") {
            out.push(label.inline_text.clone());
            continue;
        }
        let mut lines = vec![line_number_of(source, label.span.start)];
        for (j, other) in labels.iter().enumerate().skip(i + 1) {
            if !consumed[j] && !other.is_primary && other.text == label.text {
                consumed[j] = true;
                lines.push(line_number_of(source, other.span.start));
            }
        }
        lines.sort_unstable();
        lines.dedup();
        if lines.len() == 1 {
            out.push(format_inline_secondary(&label.text, primary_line, lines[0]));
        } else {
            let base = label.text.strip_suffix(" here").unwrap_or(&label.text);
            out.push(format!("{base} on lines {}", format_line_list(&lines)));
        }
    }
    out
}

fn format_line_list(lines: &[usize]) -> String {
    match lines {
        [] => String::new(),
        [a] => a.to_string(),
        [a, b] => format!("{a} and {b}"),
        [init @ .., last] => {
            let head: Vec<String> = init.iter().map(usize::to_string).collect();
            format!("{}, and {last}", head.join(", "))
        }
    }
}

/// Resolves a localized `SyntaxError` into structured labels, whole-line fixes, report facts,
/// and hint text. Both the plain-text renderer and `--json` render directly from this.
#[must_use]
pub fn resolve_diagnostic(source: &str, err: &SyntaxError) -> ResolvedDiagnostic {
    let info = line_info(source, err.span.start);
    let notes = partition_notes(&err.notes);
    let single_line_fix = apply_single_line_fix(source, err);

    let mut labels = Vec::new();
    if let Some(lbl) = &err.label {
        labels.push(ResolvedLabel {
            span: err.span,
            is_primary: true,
            text: lbl.clone(),
            inline_text: lbl.clone(),
        });
    }
    for (sec_span, msg) in &err.secondary {
        let sec_line = line_number_of(source, sec_span.start);
        labels.push(ResolvedLabel {
            span: *sec_span,
            is_primary: false,
            text: format_label_with_line(msg, sec_line),
            inline_text: format_inline_secondary(msg, info.line_no, sec_line),
        });
    }

    let mut fixes = Vec::new();
    if let Some(fix) = &single_line_fix {
        fixes.push(ResolvedFix {
            kind: ResolvedFixKind::Code,
            file: None,
            line: fix.line_no,
            text: (!fix.deletes_line).then(|| fix.corrected.clone()),
        });
    } else if let Some(Fix {
        target: FixTarget::File { path, line },
        code,
        ..
    }) = &err.fix
    {
        fixes.push(ResolvedFix {
            kind: ResolvedFixKind::External,
            file: Some(path.clone()),
            line: *line,
            text: Some(code.clone()),
        });
    }
    for (tag, body) in &notes.gutter_fixes {
        let kind = if *tag == "or" {
            ResolvedFixKind::NoteOr
        } else {
            ResolvedFixKind::NoteFix
        };
        fixes.push(ResolvedFix {
            kind,
            file: None,
            line: info.line_no,
            text: Some((*body).to_string()),
        });
    }

    let hint = err.hint.clone();

    ResolvedDiagnostic {
        labels,
        fixes,
        known: notes.known.into_iter().map(ToString::to_string).collect(),
        missing: notes.missing.map(ToString::to_string),
        hint,
    }
}

/// Source location and slice of the single line containing a diagnostic span.
struct LineInfo<'a> {
    line_no: usize,
    col_no: usize,
    line_start: usize,
    line_end: usize,
    text: &'a str,
}

/// Renders a single diagnostic in full frame layout (no ANSI colors).
#[must_use]
pub fn render_error(file_name: &str, source: &str, error: &SyntaxError) -> String {
    render_errors_colored(file_name, source, std::slice::from_ref(error), false)
}

/// Renders a single diagnostic in full frame layout, optionally with ANSI colours.
#[must_use]
pub fn render_error_colored(
    file_name: &str,
    source: &str,
    error: &SyntaxError,
    color: bool,
) -> String {
    render_errors_colored(file_name, source, std::slice::from_ref(error), color)
}

/// Renders all diagnostics in source order in full frame layout (no ANSI colors).
#[must_use]
pub fn render_errors(file_name: &str, source: &str, errors: &[SyntaxError]) -> String {
    render_errors_colored(file_name, source, errors, false)
}

/// A secondary diagnostic location in a different file from the primary span.
pub(crate) struct ExternalSecondary<'a> {
    pub file_name: &'a str,
    pub source: &'a str,
    pub span: Span,
    pub label: &'a str,
}

/// Renders a single diagnostic in full frame layout, optionally with ANSI colours
/// and cross-file secondary excerpts.
#[must_use]
pub(crate) fn render_error_with_external_colored(
    file_name: &str,
    source: &str,
    error: &SyntaxError,
    external_secondary: &[ExternalSecondary<'_>],
    color: bool,
) -> String {
    let mut out = String::new();
    write_full_diagnostic(
        &mut out,
        file_name,
        source,
        error,
        external_secondary,
        color,
    );
    out
}

/// Renders a single diagnostic in `--short` diff form, optionally with ANSI colours
/// and cross-file secondary locations.
#[must_use]
pub(crate) fn render_error_short_with_external_colored(
    file_name: &str,
    source: &str,
    error: &SyntaxError,
    external_secondary: &[ExternalSecondary<'_>],
    color: bool,
) -> String {
    let mut out = String::new();
    write_short_diagnostic(
        &mut out,
        file_name,
        source,
        error,
        external_secondary,
        color,
    );
    out
}

/// Renders all diagnostics in source order in full frame layout, optionally with ANSI colours.
#[must_use]
pub fn render_errors_colored(
    file_name: &str,
    source: &str,
    errors: &[SyntaxError],
    color: bool,
) -> String {
    let mut sorted: Vec<&SyntaxError> = errors.iter().collect();
    sorted.sort_by_key(|e| (e.span.start, e.span.end));

    let mut out = String::new();
    for (idx, error) in sorted.iter().enumerate() {
        if idx > 0 {
            out.push_str("\n\n");
        }
        write_full_diagnostic(&mut out, file_name, source, error, &[], color);
    }
    out
}

/// Renders a single diagnostic in `--short` diff form (no ANSI colors).
#[must_use]
pub fn render_error_short(file_name: &str, source: &str, error: &SyntaxError) -> String {
    render_errors_short_colored(file_name, source, std::slice::from_ref(error), false)
}

/// Renders a single diagnostic in `--short` diff form, optionally with ANSI colours.
#[must_use]
pub fn render_error_short_colored(
    file_name: &str,
    source: &str,
    error: &SyntaxError,
    color: bool,
) -> String {
    render_errors_short_colored(file_name, source, std::slice::from_ref(error), color)
}

/// Renders all diagnostics in source order in `--short` diff form (no ANSI colors).
#[must_use]
pub fn render_errors_short(file_name: &str, source: &str, errors: &[SyntaxError]) -> String {
    render_errors_short_colored(file_name, source, errors, false)
}

/// Renders all diagnostics in source order in `--short` diff form, optionally with ANSI colours.
#[must_use]
pub fn render_errors_short_colored(
    file_name: &str,
    source: &str,
    errors: &[SyntaxError],
    color: bool,
) -> String {
    let mut sorted: Vec<&SyntaxError> = errors.iter().collect();
    sorted.sort_by_key(|e| (e.span.start, e.span.end));

    let mut out = String::new();
    for (idx, error) in sorted.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        write_short_diagnostic(&mut out, file_name, source, error, &[], color);
    }
    out
}

struct SingleLineFix<'a> {
    line_no: usize,
    orig: &'a str,
    corrected: String,
    deletes_line: bool,
}

fn write_full_diagnostic(
    out: &mut String,
    file_name: &str,
    source: &str,
    err: &SyntaxError,
    external_secondary: &[ExternalSecondary<'_>],
    color: bool,
) {
    let info = line_info(source, err.span.start);
    write_headline(out, file_name, &info, err, None, color);

    let resolved = resolve_diagnostic(source, err);
    let line_label = info.line_no.to_string();
    let code_fix = resolved
        .fixes
        .iter()
        .find(|f| f.kind == ResolvedFixKind::Code);
    let external_fix = resolved
        .fixes
        .iter()
        .find(|f| f.kind == ResolvedFixKind::External);
    let note_fixes: Vec<(&str, &str)> = resolved
        .fixes
        .iter()
        .filter_map(|f| {
            let tag = match f.kind {
                ResolvedFixKind::NoteFix => "fix",
                ResolvedFixKind::NoteOr => "or",
                ResolvedFixKind::Code | ResolvedFixKind::External => return None,
            };
            Some((tag, f.text.as_deref()?))
        })
        .collect();

    let fix_label = compute_fix_label(&info, code_fix, external_fix);
    let max_ext_line = external_secondary
        .iter()
        .map(|ext| line_number_of(ext.source, ext.span.start).to_string().len())
        .max()
        .unwrap_or(0);
    let gutter =
        compute_gutter_width(&line_label, &note_fixes, fix_label.as_deref()).max(max_ext_line);

    // Rule 1: strip trailing `//` comment (unless the diagnostic span itself points into it).
    let span_end_in_line = clamp_char_boundary(source, err.span.end)
        .clamp(info.line_start, info.line_end)
        - info.line_start;
    let shown_raw = strip_trailing_comment(info.text, Some(span_end_in_line));
    let fix_raw = code_fix
        .and_then(|f| f.text.as_deref())
        .map(|s| strip_trailing_comment(s, None));

    // Rule 7: drop shared leading indentation of excerpt and its fix.
    let common_indent = match fix_raw {
        Some(fr) => common_leading_ws(shown_raw, fr),
        None => leading_ws_len(shown_raw),
    };
    let shown_line = &shown_raw[common_indent..];

    let deletes_line = code_fix.is_some_and(|f| f.text.is_none());
    write_gutter_prefix(out, &line_label, gutter, color, false);
    let _ = writeln!(out, "{shown_line}");
    write_underline_line(
        out,
        source,
        &info,
        shown_raw,
        common_indent,
        err.span,
        &resolved.labels,
        gutter,
        color,
        deletes_line,
    );

    // Fixes stay directly under the excerpt line (no blank line before `fix`).
    if let Some(fr) = fix_raw
        && let Some(label) = &fix_label
    {
        let fix_line = &fr[common_indent..];
        write_gutter_prefix(out, label, gutter, color, true);
        write_diff_fix_text(out, shown_line, fix_line, color);
        out.push('\n');
    } else if deletes_line && let Some(label) = &fix_label {
        write_gutter_prefix(out, label, gutter, color, true);
        write_green_text(out, "delete this line", color);
        out.push('\n');
    } else if let Some(ext) = external_fix
        && let Some(code) = ext.text.as_deref()
        && let Some(label) = &fix_label
    {
        write_gutter_prefix(out, label, gutter, color, true);
        write_green_text(out, code, color);
        out.push('\n');
    }
    for (tag, body) in note_fixes {
        write_tagged_lines(out, tag, body, shown_line, gutter, color);
    }

    for ext in external_secondary {
        write_external_secondary(out, ext, gutter, color);
    }

    // Rule 4: report facts (`known`, `missing`) sit indented below the excerpt after a blank line.
    let known_joined = resolved.known.join(", ");
    let mut report_facts: Vec<(&str, &str)> = Vec::new();
    if !known_joined.is_empty() {
        report_facts.push(("known", &known_joined));
    }
    if let Some(missing) = resolved.missing.as_deref() {
        report_facts.push(("missing", missing));
    }
    if !report_facts.is_empty() {
        out.push('\n');
        write_below_notes(out, &report_facts, gutter, color);
    }

    // Spacing: one blank line comes before `hint:` (at most one per message).
    if let Some(hint) = resolved.hint.as_deref() {
        out.push('\n');
        write_prose_hint(out, hint, color);
    }
}

fn write_external_secondary(
    out: &mut String,
    ext: &ExternalSecondary<'_>,
    gutter: usize,
    color: bool,
) {
    let info = line_info(ext.source, ext.span.start);
    let label = format_label_with_line(ext.label, info.line_no);
    let _ = writeln!(
        out,
        "{}:{}:{}  {label}",
        ext.file_name, info.line_no, info.col_no
    );
    let span_end_in_line = clamp_char_boundary(ext.source, ext.span.end)
        .clamp(info.line_start, info.line_end)
        - info.line_start;
    let shown_raw = strip_trailing_comment(info.text, Some(span_end_in_line));
    let indent = leading_ws_len(shown_raw);
    let shown_line = &shown_raw[indent..];
    let line_label = info.line_no.to_string();
    write_gutter_prefix(out, &line_label, gutter, color, false);
    let _ = writeln!(out, "{shown_line}");
    write_underline_line(
        out,
        ext.source,
        &info,
        shown_raw,
        indent,
        ext.span,
        &[],
        gutter,
        color,
        false,
    );
}

fn write_gutter_prefix(out: &mut String, label: &str, gutter: usize, color: bool, is_fix: bool) {
    if !color {
        let _ = write!(out, "{label:>gutter$} │ ");
    } else if is_fix {
        let _ = write!(
            out,
            "{}{label:>gutter$}{} {}│{} ",
            ansi::GREEN,
            ansi::RESET,
            ansi::GREY,
            ansi::RESET
        );
    } else {
        let _ = write!(out, "{}{label:>gutter$} │{} ", ansi::GREY, ansi::RESET);
    }
}

fn write_green_text(out: &mut String, text: &str, color: bool) {
    if color && !text.is_empty() {
        let _ = write!(out, "{}{text}{}", ansi::GREEN, ansi::RESET);
    } else {
        out.push_str(text);
    }
}

fn write_diff_fix_text(out: &mut String, orig: &str, fixed: &str, color: bool) {
    if !color {
        out.push_str(fixed);
        return;
    }
    let (pre, mid, suf) = diff_fix_parts(orig, fixed);
    out.push_str(pre);
    write_green_text(out, mid, true);
    out.push_str(suf);
}

fn write_headline(
    out: &mut String,
    file_name: &str,
    info: &LineInfo<'_>,
    err: &SyntaxError,
    suffix: Option<&str>,
    color: bool,
) {
    let is_hint = matches!(err.kind, DiagnosticKind::Hint);
    let tail = suffix.unwrap_or("");
    if color {
        let _ = write!(out, "{file_name}:{}:{}", info.line_no, info.col_no);
        if let Some(ctx) = &err.context {
            let _ = write!(out, "  {ctx}: ");
        } else {
            out.push_str(": ");
        }
        if is_hint {
            let _ = write!(out, "{}hint: {}", ansi::BLUE, ansi::RESET);
        }
        let _ = writeln!(out, "{}{}{}{tail}", ansi::BOLD, err.message, ansi::RESET);
        return;
    }
    let hint_prefix = if is_hint { "hint: " } else { "" };
    if let Some(ctx) = &err.context {
        let _ = writeln!(
            out,
            "{file_name}:{}:{}  {ctx}: {hint_prefix}{}{tail}",
            info.line_no, info.col_no, err.message
        );
    } else {
        let _ = writeln!(
            out,
            "{file_name}:{}:{}: {hint_prefix}{}{tail}",
            info.line_no, info.col_no, err.message
        );
    }
}

fn compute_fix_label(
    info: &LineInfo<'_>,
    code_fix: Option<&ResolvedFix>,
    external_fix: Option<&ResolvedFix>,
) -> Option<String> {
    if let Some(fix) = code_fix {
        if fix.line == info.line_no {
            Some("fix".to_string())
        } else {
            Some(format!("fix {}", fix.line))
        }
    } else if let Some(ext) = external_fix
        && let Some(path) = ext.file.as_deref()
    {
        Some(format!("fix {path}:{}", ext.line))
    } else {
        None
    }
}

fn write_short_diagnostic(
    out: &mut String,
    file_name: &str,
    source: &str,
    err: &SyntaxError,
    external_secondary: &[ExternalSecondary<'_>],
    color: bool,
) {
    let info = line_info(source, err.span.start);
    let resolved = resolve_diagnostic(source, err);
    let mut sec_parts = format_inline_labels(source, info.line_no, &resolved.labels, false);
    for ext in external_secondary {
        let ext_info = line_info(ext.source, ext.span.start);
        let label = format_label_with_line(ext.label, ext_info.line_no);
        let base = label.strip_suffix(" here").unwrap_or(&label);
        sec_parts.push(format!(
            "{base} at {}:{}:{}",
            ext.file_name, ext_info.line_no, ext_info.col_no
        ));
    }
    let sec_suffix = if sec_parts.is_empty() {
        String::new()
    } else {
        format!(" ({})", sec_parts.join("; "))
    };
    write_headline(out, file_name, &info, err, Some(&sec_suffix), color);

    if let Some(fix) = apply_single_line_fix(source, err) {
        let orig_clean = strip_trailing_comment(fix.orig, None);
        if fix.deletes_line {
            if color {
                let _ = writeln!(
                    out,
                    "  {}-{} {}",
                    ansi::GREY,
                    ansi::RESET,
                    orig_clean.trim_start_matches([' ', '\t'])
                );
            } else {
                let _ = writeln!(out, "  - {}", orig_clean.trim_start_matches([' ', '\t']));
            }
        } else {
            let fixed_clean = strip_trailing_comment(&fix.corrected, None);
            let (orig_trimmed, fixed_trimmed) = strip_common_indent(orig_clean, fixed_clean);
            if color {
                let _ = writeln!(out, "  {}-{} {orig_trimmed}", ansi::GREY, ansi::RESET);
                let _ = write!(out, "  {}+{} ", ansi::GREEN, ansi::RESET);
                write_diff_fix_text(out, orig_trimmed, fixed_trimmed, true);
                out.push('\n');
            } else {
                let _ = writeln!(out, "  - {orig_trimmed}");
                let _ = writeln!(out, "  + {fixed_trimmed}");
            }
            if let Some(hint) = &err.hint {
                write_prose_hint(out, hint, color);
            }
        }
    } else if let Some(ext) = resolved
        .fixes
        .iter()
        .find(|f| f.kind == ResolvedFixKind::External)
        && let Some(path) = ext.file.as_deref()
        && let Some(code) = ext.text.as_deref()
    {
        if color {
            let _ = write!(
                out,
                "  {}+{} {path}:{}: ",
                ansi::GREEN,
                ansi::RESET,
                ext.line
            );
            write_green_text(out, code, true);
            out.push('\n');
        } else {
            let _ = writeln!(out, "  + {path}:{}: {code}", ext.line);
        }
        if let Some(hint) = &err.hint {
            write_prose_hint(out, hint, color);
        }
    } else if let Some(hint) = &err.hint {
        write_prose_hint(out, hint, color);
    }
}

fn write_prose_hint(out: &mut String, prose: &str, color: bool) {
    for (idx, line) in prose.lines().enumerate() {
        if idx == 0 {
            if color {
                let _ = writeln!(out, "  {}hint:{} {line}", ansi::BLUE, ansi::RESET);
            } else {
                let _ = writeln!(out, "  hint: {line}");
            }
        } else {
            let _ = writeln!(out, "        {line}");
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn write_underline_line(
    out: &mut String,
    source: &str,
    info: &LineInfo<'_>,
    shown_raw: &str,
    common_indent: usize,
    span: Span,
    labels: &[ResolvedLabel],
    gutter: usize,
    color: bool,
    force_underline: bool,
) {
    let shown_end_abs = info.line_start + shown_raw.len();
    let first_non_ws = leading_ws_len(shown_raw);
    let first_non_ws_abs = info.line_start + first_non_ws;
    let span_start = clamp_char_boundary(source, span.start).clamp(info.line_start, info.line_end);
    let span_end =
        clamp_char_boundary(source, span.end).clamp(span_start, shown_end_abs.max(span_start));

    let annotation = format_inline_labels(source, info.line_no, labels, true).join("; ");

    // Rule 2: thin `───`, drawn only when marking part of the line, never under a whole statement.
    let covers_whole_line = !force_underline
        && !shown_raw.trim().is_empty()
        && span.end > span.start
        && span_start <= first_non_ws_abs
        && span.end >= shown_end_abs;
    if covers_whole_line {
        if !annotation.is_empty() {
            let lead_ws = &shown_raw[common_indent..first_non_ws.max(common_indent)];
            write_gutter_prefix(out, "", gutter, color, false);
            if color {
                let _ = writeln!(out, "{lead_ws}{}{annotation}{}", ansi::YELLOW, ansi::RESET);
            } else {
                let _ = writeln!(out, "{lead_ws}{annotation}");
            }
        }
        return;
    }

    let same_line_disjoint: Vec<&ResolvedLabel> = labels
        .iter()
        .filter(|l| {
            !l.is_primary
                && l.span.end > l.span.start
                && line_number_of(source, l.span.start) == info.line_no
                && (l.span.end <= span.start || l.span.start >= span.end)
        })
        .collect();
    if !same_line_disjoint.is_empty() && !covers_whole_line {
        let other_labels: Vec<ResolvedLabel> = labels
            .iter()
            .filter(|l| {
                l.is_primary
                    || !(l.span.end > l.span.start
                        && line_number_of(source, l.span.start) == info.line_no
                        && (l.span.end <= span.start || l.span.start >= span.end))
            })
            .cloned()
            .collect();
        let primary_ann =
            format_inline_labels(source, info.line_no, &other_labels, true).join("; ");
        let mut items: Vec<(Span, String)> = same_line_disjoint
            .iter()
            .map(|l| (l.span, l.text.clone()))
            .collect();
        items.push((span, primary_ann));
        items.sort_by_key(|(sp, _)| (sp.start, sp.end));
        for (item_span, item_ann) in items {
            let s_start =
                clamp_char_boundary(source, item_span.start).clamp(info.line_start, info.line_end);
            let s_end = clamp_char_boundary(source, item_span.end)
                .clamp(s_start, shown_end_abs.max(s_start));
            write_single_underline(
                out,
                source,
                info,
                common_indent,
                s_start,
                s_end,
                &item_ann,
                gutter,
                color,
            );
        }
        return;
    }

    write_single_underline(
        out,
        source,
        info,
        common_indent,
        span_start,
        span_end,
        &annotation,
        gutter,
        color,
    );
}

#[allow(clippy::too_many_arguments)]
fn write_single_underline(
    out: &mut String,
    source: &str,
    info: &LineInfo<'_>,
    common_indent: usize,
    span_start: usize,
    span_end: usize,
    annotation: &str,
    gutter: usize,
    color: bool,
) {
    let prefix_start = (info.line_start + common_indent).min(span_start);
    let prefix_chars = &source[prefix_start..span_start];
    let mut indent = String::with_capacity(prefix_chars.len());
    for ch in prefix_chars.chars() {
        if ch == '\t' {
            indent.push('\t');
        } else {
            indent.push(' ');
        }
    }
    let underline_len = source[span_start..span_end].chars().count().max(1);
    let underline = "─".repeat(underline_len);
    write_gutter_prefix(out, "", gutter, color, false);
    if annotation.is_empty() {
        if color {
            let _ = writeln!(out, "{indent}{}{underline}{}", ansi::YELLOW, ansi::RESET);
        } else {
            let _ = writeln!(out, "{indent}{underline}");
        }
    } else if color {
        let _ = writeln!(
            out,
            "{indent}{}{underline} {annotation}{}",
            ansi::YELLOW,
            ansi::RESET
        );
    } else {
        let _ = writeln!(out, "{indent}{underline} {annotation}");
    }
}

fn write_tagged_lines(
    out: &mut String,
    tag: &str,
    body: &str,
    orig_line: &str,
    gutter: usize,
    color: bool,
) {
    let mut lines = body.lines();
    if let Some(first) = lines.next() {
        write_gutter_prefix(out, tag, gutter, color, true);
        write_diff_fix_text(out, orig_line, first, color);
        out.push('\n');
        for rest in lines {
            write_gutter_prefix(out, "", gutter, color, false);
            write_green_text(out, rest, color);
            out.push('\n');
        }
    }
}

fn write_below_notes(out: &mut String, notes: &[(&str, &str)], gutter: usize, color: bool) {
    let pad = gutter + 1;
    let has_report_fact = notes
        .iter()
        .any(|(tag, _)| matches!(*tag, "known" | "missing"));
    let max_tag = notes.iter().map(|(tag, _)| tag.len()).max().unwrap_or(0);
    let tag_width = if has_report_fact {
        max_tag.max(7)
    } else {
        max_tag
    };
    let cont_pad = pad + tag_width + 2;
    for (tag, body) in notes {
        let mut lines = body.lines();
        if let Some(first) = lines.next() {
            if !color {
                let _ = writeln!(out, "{:>pad$}{tag:<tag_width$}  {first}", "");
                for rest in lines {
                    let _ = writeln!(out, "{:>cont_pad$}{rest}", "");
                }
            } else if *tag == "known" {
                let _ = writeln!(
                    out,
                    "{:>pad$}{}{tag:<tag_width$}  {first}{}",
                    "",
                    ansi::GREY,
                    ansi::RESET
                );
                for rest in lines {
                    let _ = writeln!(out, "{:>cont_pad$}{}{rest}{}", "", ansi::GREY, ansi::RESET);
                }
            } else if *tag == "missing" {
                let _ = writeln!(
                    out,
                    "{:>pad$}{}{tag:<tag_width$}{}  {first}",
                    "",
                    ansi::YELLOW,
                    ansi::RESET
                );
                for rest in lines {
                    let _ = writeln!(out, "{:>cont_pad$}{rest}", "");
                }
            } else {
                let _ = writeln!(out, "{:>pad$}{tag:<tag_width$}  {first}", "");
                for rest in lines {
                    let _ = writeln!(out, "{:>cont_pad$}{rest}", "");
                }
            }
        }
    }
}

fn compute_gutter_width(
    line_label: &str,
    gutter_fixes: &[(&str, &str)],
    fix_label: Option<&str>,
) -> usize {
    let max_fix_note = gutter_fixes
        .iter()
        .map(|(tag, _)| tag.len())
        .max()
        .unwrap_or(0);
    let fix_width = fix_label.map_or(0, str::len);
    5.max(line_label.len()).max(max_fix_note).max(fix_width)
}

struct PartitionedNotes<'a> {
    gutter_fixes: Vec<(&'static str, &'a str)>,
    known: Vec<&'a str>,
    missing: Option<&'a str>,
}

fn partition_notes(notes: &[TaggedNote]) -> PartitionedNotes<'_> {
    let mut out = PartitionedNotes {
        gutter_fixes: Vec::new(),
        known: Vec::new(),
        missing: None,
    };
    for note in notes {
        let body = note.text.trim();
        match note.tag {
            NoteTag::Fix | NoteTag::Or => out.gutter_fixes.push((note.tag.as_str(), body)),
            NoteTag::Known => out.known.push(body),
            NoteTag::Missing if out.missing.is_none() => out.missing = Some(body),
            NoteTag::Missing => {}
        }
    }
    out
}

/// Rule 1: strips a trailing `// ...` comment outside string/char literals and trims trailing spaces.
/// Never strips a comment if `protected_end` extends into it (e.g. a diagnostic inside a comment).
fn strip_trailing_comment(line: &str, protected_end: Option<usize>) -> &str {
    let bytes = line.as_bytes();
    let mut i = 0;
    let mut in_str = false;
    let mut in_char = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if in_char {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'\'' {
                in_char = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'\'' => in_char = true,
            b'/' if i + 1 < bytes.len() && bytes[i + 1] == b'/' => {
                if protected_end.is_none_or(|pe| i >= pe) {
                    return line[..i].trim_end_matches([' ', '\t']);
                }
                break;
            }
            _ => {}
        }
        i += 1;
    }
    line.trim_end_matches([' ', '\t'])
}

fn leading_ws_len(s: &str) -> usize {
    s.len() - s.trim_start_matches([' ', '\t']).len()
}

fn common_leading_ws(a: &str, b: &str) -> usize {
    let a_bytes = a.as_bytes();
    let b_bytes = b.as_bytes();
    let limit = leading_ws_len(a).min(leading_ws_len(b));
    let mut n = 0;
    while n < limit && a_bytes[n] == b_bytes[n] {
        n += 1;
    }
    n
}

fn apply_single_line_fix<'a>(source: &'a str, err: &SyntaxError) -> Option<SingleLineFix<'a>> {
    let fix = err.fix.as_ref()?;
    let (explicit_line, fix_span) = match fix.target {
        FixTarget::SameLine(sp) => (None, sp),
        FixTarget::Line { line, span } => (Some(line), span),
        FixTarget::File { .. } => return None,
    };
    let replacement = fix.code.as_str();

    if replacement.contains('\n') || replacement.contains('\r') || fix_span.start > fix_span.end {
        return None;
    }
    if fix_span.end > source.len()
        || !source.is_char_boundary(fix_span.start)
        || !source.is_char_boundary(fix_span.end)
    {
        return None;
    }
    let fix_info = line_info(source, fix_span.start);
    let line_no = explicit_line.unwrap_or(fix_info.line_no);
    if replacement.is_empty()
        && fix_span.start == fix_info.line_start
        && fix_span.end >= fix_info.line_end
        && matches!(&source[fix_info.line_end..fix_span.end], "" | "\n" | "\r\n")
    {
        return Some(SingleLineFix {
            line_no,
            orig: fix_info.text,
            corrected: String::new(),
            deletes_line: true,
        });
    }
    if fix_span.start < fix_info.line_start || fix_span.end > fix_info.line_end {
        return None;
    }
    let before = &source[fix_info.line_start..fix_span.start];
    let after = &source[fix_span.end..fix_info.line_end];
    Some(SingleLineFix {
        line_no,
        orig: fix_info.text,
        corrected: format!("{before}{replacement}{after}"),
        deletes_line: false,
    })
}

fn strip_common_indent<'a>(a: &'a str, b: &'a str) -> (&'a str, &'a str) {
    let common = common_leading_ws(a, b);
    (&a[common..], &b[common..])
}

fn line_info(source: &str, byte_offset: usize) -> LineInfo<'_> {
    let clamped = clamp_char_boundary(source, byte_offset);
    let prefix = &source.as_bytes()[..clamped];
    let line_no = prefix.iter().filter(|&&b| b == b'\n').count() + 1;
    let line_start = prefix
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |pos| pos + 1);
    let raw_line_end = source[line_start..]
        .find('\n')
        .map_or(source.len(), |off| line_start + off);
    let line_end = if raw_line_end > line_start && source.as_bytes()[raw_line_end - 1] == b'\r' {
        raw_line_end - 1
    } else {
        raw_line_end
    };
    let col_no = source[line_start..clamped].chars().count() + 1;
    LineInfo {
        line_no,
        col_no,
        line_start,
        line_end,
        text: &source[line_start..line_end],
    }
}

fn line_number_of(source: &str, byte_offset: usize) -> usize {
    let clamped = byte_offset.min(source.len());
    source.as_bytes()[..clamped]
        .iter()
        .filter(|&&b| b == b'\n')
        .count()
        + 1
}

fn clamp_char_boundary(source: &str, offset: usize) -> usize {
    let mut pos = offset.min(source.len());
    while pos > 0 && !source.is_char_boundary(pos) {
        pos -= 1;
    }
    pos
}
