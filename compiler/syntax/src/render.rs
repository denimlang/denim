//! Plain-text diagnostic renderer (`spec/contracts.md` CNT-10 Layout & Excerpt rules).
//!
//! Full form:
//! ```text
//! app.pk:12:19: `top` cannot leave the arena block
//!    12 │ best: top,
//!       │       ─── allocated in the arena on line 6
//!   fix │ best: top.clone_in(mem.heap),
//! ```
//!
//! Report form:
//! ```text
//! test.pk:13:10  in main: could overflow int
//!    13 │ i := os.args().len * 1000
//!       │      ────────────────────
//!
//!       known    os.args().len >= 0
//!       missing  os.args().len * 1000 fits in int
//! ```
//!
//! Short (`--short`) diff form:
//! ```text
//! app.pk:12:19: `top` cannot leave the arena block (allocated on line 6)
//!   - best: top,
//!   + best: top.clone_in(mem.heap),
//! ```

use std::fmt::Write;

use crate::span::{DiagnosticKind, Fix, FixTarget, Span, SyntaxError};

/// How a resolved fix is labelled in the CNT-10 text gutter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResolvedFixKind {
    /// Same-file line replacement or deletion (from `SyntaxError::fix`).
    Code,
    /// Fix targeting a line in another file (from `FixTarget::File`).
    External,
    /// Suggested code line from a `fix:` note (e.g. CNT-08).
    NoteFix,
    /// Alternative code line from an `or:` note (e.g. CNT-08).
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

/// Resolves a localized `SyntaxError` into structured labels, whole-line fixes, report facts,
/// and hint text. Both the plain-text CNT-10 renderer and `--json` render directly from this.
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

    let hint = resolve_hint_text(err, single_line_fix.as_ref(), notes.fallback_hint)
        .map(ToString::to_string);

    ResolvedDiagnostic {
        labels,
        fixes,
        known: notes.known.into_iter().map(ToString::to_string).collect(),
        missing: notes.missing.map(ToString::to_string),
        hint,
    }
}

fn resolve_hint_text<'a>(
    err: &'a SyntaxError,
    single_line_fix: Option<&SingleLineFix<'_>>,
    fallback_hint: Option<&'a str>,
) -> Option<&'a str> {
    if single_line_fix.is_some_and(|f| f.deletes_line) {
        Some(
            err.hint
                .as_deref()
                .or(fallback_hint)
                .unwrap_or("delete this line"),
        )
    } else {
        err.hint.as_deref().or(fallback_hint)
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

/// Renders a single diagnostic in full CNT-10 layout.
#[must_use]
pub fn render_error(file_name: &str, source: &str, error: &SyntaxError) -> String {
    render_errors(file_name, source, std::slice::from_ref(error))
}

/// Renders all diagnostics in source order in full CNT-10 layout (no ANSI colors).
#[must_use]
pub fn render_errors(file_name: &str, source: &str, errors: &[SyntaxError]) -> String {
    let mut sorted: Vec<&SyntaxError> = errors.iter().collect();
    sorted.sort_by_key(|e| (e.span.start, e.span.end));

    let mut out = String::new();
    for (idx, error) in sorted.iter().enumerate() {
        if idx > 0 {
            if matches!(sorted[idx - 1].kind, DiagnosticKind::Check)
                && matches!(error.kind, DiagnosticKind::Check)
            {
                out.push_str("\n\n");
            } else {
                out.push('\n');
            }
        }
        write_full_diagnostic(&mut out, file_name, source, error);
    }
    out
}

/// Renders a single diagnostic in `--short` diff form.
#[must_use]
pub fn render_error_short(file_name: &str, source: &str, error: &SyntaxError) -> String {
    render_errors_short(file_name, source, std::slice::from_ref(error))
}

/// Renders all diagnostics in source order in `--short` diff form.
#[must_use]
pub fn render_errors_short(file_name: &str, source: &str, errors: &[SyntaxError]) -> String {
    let mut sorted: Vec<&SyntaxError> = errors.iter().collect();
    sorted.sort_by_key(|e| (e.span.start, e.span.end));

    let mut out = String::new();
    for (idx, error) in sorted.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        write_short_diagnostic(&mut out, file_name, source, error);
    }
    out
}

struct SingleLineFix<'a> {
    line_no: usize,
    orig: &'a str,
    corrected: String,
    deletes_line: bool,
}

fn write_full_diagnostic(out: &mut String, file_name: &str, source: &str, err: &SyntaxError) {
    let info = line_info(source, err.span.start);
    write_headline(out, file_name, &info, err, None);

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
    let gutter = compute_gutter_width(&line_label, &note_fixes, fix_label.as_deref());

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

    let _ = writeln!(out, "{line_label:>gutter$} │ {shown_line}");
    write_underline_line(
        out,
        source,
        &info,
        shown_raw,
        common_indent,
        err.span,
        &resolved.labels,
        gutter,
    );

    // Fixes stay directly under the excerpt line (no blank line before `fix`).
    if let Some(fr) = fix_raw
        && let Some(label) = &fix_label
    {
        let fix_line = &fr[common_indent..];
        let _ = writeln!(out, "{label:>gutter$} │ {fix_line}");
    } else if let Some(ext) = external_fix
        && let Some(code) = ext.text.as_deref()
        && let Some(label) = &fix_label
    {
        let _ = writeln!(out, "{label:>gutter$} │ {code}");
    }
    for (tag, body) in note_fixes {
        write_tagged_lines(out, tag, body, gutter);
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
        write_below_notes(out, &report_facts, gutter);
    }

    // Spacing: one blank line comes before `hint:` (at most one per message, `CNT-10`).
    if let Some(hint) = resolved.hint.as_deref() {
        out.push('\n');
        write_prose_hint(out, hint);
    }
}

fn write_headline(
    out: &mut String,
    file_name: &str,
    info: &LineInfo<'_>,
    err: &SyntaxError,
    suffix: Option<&str>,
) {
    let hint_prefix = if matches!(err.kind, DiagnosticKind::Hint) {
        "hint: "
    } else {
        ""
    };
    let tail = suffix.unwrap_or("");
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
        fix.text.as_ref()?;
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

fn write_short_diagnostic(out: &mut String, file_name: &str, source: &str, err: &SyntaxError) {
    let info = line_info(source, err.span.start);
    let resolved = resolve_diagnostic(source, err);
    let sec_parts: Vec<&str> = resolved
        .labels
        .iter()
        .filter(|l| !l.is_primary)
        .map(|l| l.inline_text.as_str())
        .collect();
    let sec_suffix = if sec_parts.is_empty() {
        String::new()
    } else {
        format!(" ({})", sec_parts.join("; "))
    };
    write_headline(out, file_name, &info, err, Some(&sec_suffix));

    if let Some(fix) = apply_single_line_fix(source, err) {
        let orig_clean = strip_trailing_comment(fix.orig, None);
        if fix.deletes_line {
            let _ = writeln!(out, "  - {}", orig_clean.trim_start_matches([' ', '\t']));
        } else {
            let fixed_clean = strip_trailing_comment(&fix.corrected, None);
            let (orig_trimmed, fixed_trimmed) = strip_common_indent(orig_clean, fixed_clean);
            let _ = writeln!(out, "  - {orig_trimmed}");
            let _ = writeln!(out, "  + {fixed_trimmed}");
            if let Some(hint) = &err.hint {
                write_prose_hint(out, hint);
            }
        }
    } else if let Some(ext) = resolved
        .fixes
        .iter()
        .find(|f| f.kind == ResolvedFixKind::External)
        && let Some(path) = ext.file.as_deref()
        && let Some(code) = ext.text.as_deref()
    {
        let _ = writeln!(out, "  + {path}:{}: {code}", ext.line);
        if let Some(hint) = &err.hint {
            write_prose_hint(out, hint);
        }
    } else if let Some(hint) = &err.hint {
        write_prose_hint(out, hint);
    }
}

fn write_prose_hint(out: &mut String, prose: &str) {
    for (idx, line) in prose.lines().enumerate() {
        if idx == 0 {
            let _ = writeln!(out, "  hint: {line}");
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
) {
    let shown_end_abs = info.line_start + shown_raw.len();
    let first_non_ws = leading_ws_len(shown_raw);
    let first_non_ws_abs = info.line_start + first_non_ws;
    let span_start = clamp_char_boundary(source, span.start).clamp(info.line_start, info.line_end);
    let span_end =
        clamp_char_boundary(source, span.end).clamp(span_start, shown_end_abs.max(span_start));

    let annotation: String = labels
        .iter()
        .map(|l| l.inline_text.as_str())
        .collect::<Vec<_>>()
        .join("; ");

    // Rule 2: thin `───`, drawn only when marking part of the line, never under a whole statement.
    let covers_whole_line = !shown_raw.trim().is_empty()
        && span.end > span.start
        && span_start <= first_non_ws_abs
        && span.end >= shown_end_abs;
    if covers_whole_line {
        if !annotation.is_empty() {
            let lead_ws = &shown_raw[common_indent..first_non_ws.max(common_indent)];
            let _ = writeln!(out, "{:>gutter$} │ {lead_ws}{annotation}", "");
        }
        return;
    }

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
    if annotation.is_empty() {
        let _ = writeln!(out, "{:>gutter$} │ {indent}{underline}", "");
    } else {
        let _ = writeln!(out, "{:>gutter$} │ {indent}{underline} {annotation}", "");
    }
}

fn write_tagged_lines(out: &mut String, tag: &str, body: &str, gutter: usize) {
    let mut lines = body.lines();
    if let Some(first) = lines.next() {
        let _ = writeln!(out, "{tag:>gutter$} │ {first}");
        for rest in lines {
            let _ = writeln!(out, "{:>gutter$} │ {rest}", "");
        }
    }
}

fn write_below_notes(out: &mut String, notes: &[(&str, &str)], gutter: usize) {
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
            let _ = writeln!(out, "{:>pad$}{tag:<tag_width$}  {first}", "");
            for rest in lines {
                let _ = writeln!(out, "{:>cont_pad$}{rest}", "");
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
    gutter_fixes: Vec<(&'a str, &'a str)>,
    known: Vec<&'a str>,
    missing: Option<&'a str>,
    fallback_hint: Option<&'a str>,
}

fn partition_notes(notes: &[String]) -> PartitionedNotes<'_> {
    let mut out = PartitionedNotes {
        gutter_fixes: Vec::new(),
        known: Vec::new(),
        missing: None,
        fallback_hint: None,
    };
    for note in notes {
        let (tag, body) = split_note_tag(note);
        match tag {
            "fix" | "or" => out.gutter_fixes.push((tag, body)),
            "known" => out.known.push(body),
            "missing" if out.missing.is_none() => out.missing = Some(body),
            "missing" => {}
            _ if out.fallback_hint.is_none() => out.fallback_hint = Some(body),
            _ => {}
        }
    }
    out
}

fn split_note_tag(note: &str) -> (&str, &str) {
    if let Some(rest) = note.strip_prefix("known:") {
        ("known", rest.trim())
    } else if let Some(rest) = note.strip_prefix("missing:") {
        ("missing", rest.trim())
    } else if let Some(rest) = note.strip_prefix("fix:") {
        ("fix", rest.trim())
    } else if let Some(rest) = note.strip_prefix("or:") {
        ("or", rest.trim())
    } else {
        ("hint", note)
    }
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
