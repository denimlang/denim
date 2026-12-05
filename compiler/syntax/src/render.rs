//! Plain-text diagnostic renderer (`spec/contracts.md` CNT-10 Layout).
//!
//! Full form:
//! ```text
//! app.pk:12:19: `top` cannot leave the arena block
//!     12 │     best: top,
//!        │           ^^^ allocated in the arena on line 6
//!    fix │     best: top.clone_in(mem.heap),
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
            out.push('\n');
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
    let hint_prefix = if matches!(err.kind, DiagnosticKind::Hint) {
        "hint: "
    } else {
        ""
    };
    let _ = writeln!(
        out,
        "{file_name}:{}:{}: {hint_prefix}{}",
        info.line_no, info.col_no, err.message
    );

    let line_label = info.line_no.to_string();
    let parsed_notes: Vec<(&str, &str)> = err.notes.iter().map(|n| split_note_tag(n)).collect();
    let single_line_fix = apply_single_line_fix(source, err);
    let external_fix = match &err.fix {
        Some(Fix {
            target: FixTarget::File { path, line },
            code,
            ..
        }) => Some((path.as_str(), *line, code.as_str())),
        _ => None,
    };
    let fix_label = if let Some(fix) = &single_line_fix {
        if fix.deletes_line {
            None
        } else if fix.line_no == info.line_no {
            Some("fix".to_string())
        } else {
            Some(format!("fix {}", fix.line_no))
        }
    } else {
        external_fix.map(|(path, line, _)| format!("fix {path}:{line}"))
    };
    let gutter = compute_gutter_width(&line_label, &parsed_notes, fix_label.as_deref());

    let _ = writeln!(out, "{line_label:>gutter$} │ {}", info.text);
    write_caret_line(out, source, &info, err, gutter);

    for (tag, body) in parsed_notes {
        write_tagged_lines(out, tag, body, gutter);
    }

    if let Some(fix) = &single_line_fix {
        if fix.deletes_line {
            write_prose_hint(out, err.hint.as_deref().unwrap_or("delete this line"));
        } else {
            if let Some(label) = &fix_label {
                let _ = writeln!(out, "{label:>gutter$} │ {}", fix.corrected);
            }
            if let Some(hint) = &err.hint {
                write_prose_hint(out, hint);
            }
        }
    } else if let Some((_, _, code)) = external_fix
        && let Some(label) = &fix_label
    {
        let _ = writeln!(out, "{label:>gutter$} │ {code}");
        if let Some(hint) = &err.hint {
            write_prose_hint(out, hint);
        }
    } else if let Some(hint) = &err.hint {
        write_prose_hint(out, hint);
    }
}

fn write_short_diagnostic(out: &mut String, file_name: &str, source: &str, err: &SyntaxError) {
    let info = line_info(source, err.span.start);
    let hint_prefix = if matches!(err.kind, DiagnosticKind::Hint) {
        "hint: "
    } else {
        ""
    };
    let sec_suffix = format_secondary(source, info.line_no, &err.secondary)
        .map(|s| format!(" ({s})"))
        .unwrap_or_default();
    let _ = writeln!(
        out,
        "{file_name}:{}:{}: {hint_prefix}{}{sec_suffix}",
        info.line_no, info.col_no, err.message
    );

    if let Some(fix) = apply_single_line_fix(source, err) {
        if fix.deletes_line {
            let _ = writeln!(out, "  - {}", fix.orig.trim_start_matches([' ', '\t']));
        } else {
            let (orig_trimmed, fixed_trimmed) = strip_common_indent(fix.orig, &fix.corrected);
            let _ = writeln!(out, "  - {orig_trimmed}");
            let _ = writeln!(out, "  + {fixed_trimmed}");
            if let Some(hint) = &err.hint {
                write_prose_hint(out, hint);
            }
        }
    } else if let Some(Fix {
        target: FixTarget::File { path, line },
        code,
        ..
    }) = &err.fix
    {
        let _ = writeln!(out, "  + {path}:{line}: {code}");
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

fn write_caret_line(
    out: &mut String,
    source: &str,
    info: &LineInfo<'_>,
    err: &SyntaxError,
    gutter: usize,
) {
    let span_start = clamp_char_boundary(source, err.span.start).clamp(info.line_start, info.line_end);
    let span_end = clamp_char_boundary(source, err.span.end).clamp(span_start, info.line_end);

    let prefix_chars = &source[info.line_start..span_start];
    let mut indent = String::with_capacity(prefix_chars.len());
    for ch in prefix_chars.chars() {
        if ch == '\t' {
            indent.push('\t');
        } else {
            indent.push(' ');
        }
    }
    let caret_len = source[span_start..span_end].chars().count().max(1);
    let carets = "^".repeat(caret_len);

    let sec = format_secondary(source, info.line_no, &err.secondary);
    let annotation = match (err.label.as_deref(), sec.as_deref()) {
        (Some(lbl), Some(sec_lbl)) => format!(" {lbl}; {sec_lbl}"),
        (Some(lbl), None) => format!(" {lbl}"),
        (None, Some(sec_lbl)) => format!(" {sec_lbl}"),
        (None, None) => String::new(),
    };
    let _ = writeln!(out, "{:>gutter$} │ {indent}{carets}{annotation}", "");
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

fn compute_gutter_width(
    line_label: &str,
    notes: &[(&str, &str)],
    fix_label: Option<&str>,
) -> usize {
    let max_note = notes.iter().map(|(tag, _)| tag.len()).max().unwrap_or(0);
    let fix_width = fix_label.map_or(0, str::len);
    6.max(line_label.len()).max(max_note).max(fix_width)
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
        ("note", note)
    }
}

fn format_secondary(
    source: &str,
    primary_line: usize,
    secondary: &[(Span, String)],
) -> Option<String> {
    if secondary.is_empty() {
        return None;
    }
    let parts: Vec<String> = secondary
        .iter()
        .map(|(sec_span, msg)| {
            let sec_line = line_number_of(source, sec_span.start);
            if msg.contains("line ") || (sec_line == primary_line && msg.ends_with(" here")) {
                msg.clone()
            } else if let Some(base) = msg.strip_suffix(" here") {
                format!("{base} on line {sec_line}")
            } else {
                format!("{msg} on line {sec_line}")
            }
        })
        .collect();
    Some(parts.join("; "))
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
    let a_ws = a.len() - a.trim_start_matches([' ', '\t']).len();
    let b_ws = b.len() - b.trim_start_matches([' ', '\t']).len();
    let common = a_ws.min(b_ws);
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
