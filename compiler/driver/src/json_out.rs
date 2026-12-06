//! Structured JSON output for `proto check --json` (S1 / S4 / Proto LSP).
//!
//! Shares diagnostic resolution (`proto_syntax::render::resolve_diagnostic`) and
//! check wording (`crate::report`) with the plain-text renderers so there is one
//! wording everywhere.

use std::fmt::Write as _;

use proto_mir::{CheckKind, MirModule};
use proto_prove::{CheckReportEntry, ProofSummary};
use proto_syntax::ast::{Item, SourceFile};
use proto_syntax::render::{
    ResolvedFix, byte_pos_to_line_col, format_label_with_line, resolve_diagnostic,
};
use proto_syntax::{DiagnosticKind, Span, SyntaxError};

use crate::report;
use crate::target::LoadedTarget;

struct OutlineItem {
    file: String,
    name: String,
    kind: &'static str,
    line: usize,
    col: usize,
    end_line: usize,
}

struct JsonLabel {
    file: String,
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
    text: String,
}

/// Renders one `proto check --json` response object covering the whole package
/// (1-based lines, 1-based UTF-8 byte columns).
pub(crate) fn render_check_json(
    target: &LoadedTarget,
    diagnostics: &[SyntaxError],
    proved: Option<(&MirModule, &ProofSummary)>,
) -> String {
    let file_name = target
        .target_file_label
        .as_deref()
        .unwrap_or(&target.display_name);

    let mut out = String::new();
    out.push_str("{\n");
    out.push_str("  \"version\": 1,\n");
    out.push_str("  \"file\": ");
    push_json_str(&mut out, file_name);
    out.push_str(",\n");

    write_diagnostics_json(&mut out, target, diagnostics);
    out.push_str(",\n");
    write_checks_json(&mut out, target, proved);
    out.push_str(",\n");
    write_outline_json(&mut out, target);
    out.push_str("\n}\n");
    out
}

fn write_diagnostics_json(out: &mut String, target: &LoadedTarget, diagnostics: &[SyntaxError]) {
    let mut sorted: Vec<&SyntaxError> = diagnostics.iter().collect();
    sorted.sort_by_key(|d| (d.span.start, d.span.end));

    if sorted.is_empty() {
        out.push_str("  \"diagnostics\": []");
        return;
    }
    out.push_str("  \"diagnostics\": [\n");
    for (idx, diag) in sorted.iter().enumerate() {
        if idx > 0 {
            out.push_str(",\n");
        }
        write_one_diagnostic(out, target, diag);
    }
    out.push_str("\n  ]");
}

fn write_one_diagnostic(out: &mut String, target: &LoadedTarget, diag: &SyntaxError) {
    let (entry, local) = target.source_map.localize_error_with_entry(diag);
    let file_src = target.source_map.slice_entry(entry);
    let (line, col) = byte_pos_to_line_col(file_src, local.span.start);
    let (end_line, end_col) = byte_pos_to_line_col(file_src, local.span.end.max(local.span.start));
    let resolved = resolve_diagnostic(file_src, &local);
    let severity = match local.kind {
        DiagnosticKind::Hint => "hint",
        DiagnosticKind::Error | DiagnosticKind::Check => "error",
    };
    let labels = collect_json_labels(target, entry, file_src, diag, &resolved.labels);

    out.push_str("    {\n");
    let _ = writeln!(out, "      \"severity\": \"{severity}\",");
    out.push_str("      \"file\": ");
    push_json_str(out, &entry.name);
    out.push_str(",\n");
    let _ = writeln!(out, "      \"line\": {line},");
    let _ = writeln!(out, "      \"col\": {col},");
    let _ = writeln!(out, "      \"end_line\": {end_line},");
    let _ = writeln!(out, "      \"end_col\": {end_col},");
    out.push_str("      \"message\": ");
    push_json_str(out, &local.message);
    out.push_str(",\n");
    out.push_str("      \"context\": ");
    push_opt_json_str(out, local.context.as_deref());
    out.push_str(",\n");

    write_labels_json(out, &labels);
    out.push_str(",\n");
    write_fixes_json(out, &entry.name, &resolved.fixes);
    out.push_str(",\n");
    out.push_str("      \"known\": ");
    write_str_array(out, &resolved.known);
    out.push_str(",\n");
    out.push_str("      \"missing\": ");
    push_opt_json_str(out, resolved.missing.as_deref());
    out.push_str(",\n");
    out.push_str("      \"hint\": ");
    push_opt_json_str(out, resolved.hint.as_deref());
    out.push_str("\n    }");
}

fn collect_json_labels(
    target: &LoadedTarget,
    primary_entry: &proto_syntax::SourceEntry,
    primary_src: &str,
    raw: &SyntaxError,
    resolved_labels: &[proto_syntax::render::ResolvedLabel],
) -> Vec<JsonLabel> {
    let mut labels = Vec::new();
    for lbl in resolved_labels {
        let (line, col) = byte_pos_to_line_col(primary_src, lbl.span.start);
        let (end_line, end_col) =
            byte_pos_to_line_col(primary_src, lbl.span.end.max(lbl.span.start));
        labels.push(JsonLabel {
            file: primary_entry.name.clone(),
            line,
            col,
            end_line,
            end_col,
            text: lbl.text.clone(),
        });
    }
    for (sec_span, msg) in &raw.secondary {
        if sec_span.start >= primary_entry.start && sec_span.end <= primary_entry.end {
            continue;
        }
        let sec_entry = target.source_map.file_for_offset(sec_span.start);
        let sec_src = target.source_map.slice_entry(sec_entry);
        let start = sec_span
            .start
            .saturating_sub(sec_entry.start)
            .min(sec_src.len());
        let end = sec_span
            .end
            .saturating_sub(sec_entry.start)
            .min(sec_src.len())
            .max(start);
        let (line, col) = byte_pos_to_line_col(sec_src, start);
        let (end_line, end_col) = byte_pos_to_line_col(sec_src, end);
        labels.push(JsonLabel {
            file: sec_entry.name.clone(),
            line,
            col,
            end_line,
            end_col,
            text: format_label_with_line(msg, line),
        });
    }
    labels
}

fn write_labels_json(out: &mut String, labels: &[JsonLabel]) {
    if labels.is_empty() {
        out.push_str("      \"labels\": []");
        return;
    }
    out.push_str("      \"labels\": [\n");
    for (idx, lbl) in labels.iter().enumerate() {
        if idx > 0 {
            out.push_str(",\n");
        }
        out.push_str("        {\"file\": ");
        push_json_str(out, &lbl.file);
        let _ = write!(
            out,
            ", \"line\": {}, \"col\": {}, \"end_line\": {}, \"end_col\": {}, \"text\": ",
            lbl.line, lbl.col, lbl.end_line, lbl.end_col
        );
        push_json_str(out, &lbl.text);
        out.push('}');
    }
    out.push_str("\n      ]");
}

fn write_fixes_json(out: &mut String, default_file: &str, fixes: &[ResolvedFix]) {
    if fixes.is_empty() {
        out.push_str("      \"fixes\": []");
        return;
    }
    out.push_str("      \"fixes\": [\n");
    for (idx, fix) in fixes.iter().enumerate() {
        if idx > 0 {
            out.push_str(",\n");
        }
        let file = fix.file.as_deref().unwrap_or(default_file);
        out.push_str("        {\"file\": ");
        push_json_str(out, file);
        let _ = write!(out, ", \"line\": {}, \"text\": ", fix.line);
        push_opt_json_str(out, fix.text.as_deref());
        out.push('}');
    }
    out.push_str("\n      ]");
}

fn write_checks_json(
    out: &mut String,
    target: &LoadedTarget,
    proved: Option<(&MirModule, &ProofSummary)>,
) {
    let Some((mir, summary)) = proved else {
        out.push_str("  \"checks\": []");
        return;
    };
    let mut entries: Vec<&CheckReportEntry> = summary.reachable_entries(mir);
    entries.sort_by_key(|e| (e.span.start, e.span.end));

    if entries.is_empty() {
        out.push_str("  \"checks\": []");
        return;
    }
    let combined = target.source_map.combined();
    out.push_str("  \"checks\": [\n");
    for (idx, entry) in entries.iter().enumerate() {
        if idx > 0 {
            out.push_str(",\n");
        }
        write_one_check(out, target, combined, mir, entry);
    }
    out.push_str("\n  ]");
}

fn write_one_check(
    out: &mut String,
    target: &LoadedTarget,
    combined: &str,
    mir: &MirModule,
    entry: &CheckReportEntry,
) {
    let file_entry = target.source_map.file_for_offset(entry.span.start);
    let file_src = target.source_map.slice_entry(file_entry);
    let local_start = entry.span.start.saturating_sub(file_entry.start);
    let (line, col) = byte_pos_to_line_col(file_src, local_start);
    let kind = check_kind_name(entry.kind);

    let (known, missing) = if entry.proved {
        (Vec::new(), None)
    } else {
        let fmt = report::format_entry(mir, entry);
        let known = report::format_known_facts(&fmt.known);
        let missing = report::filter_missing_fact(combined, entry, fmt.missing.as_deref());
        (known, missing)
    };

    out.push_str("    {\n");
    out.push_str("      \"file\": ");
    push_json_str(out, &file_entry.name);
    out.push_str(",\n");
    let _ = writeln!(out, "      \"line\": {line},");
    let _ = writeln!(out, "      \"col\": {col},");
    let _ = writeln!(out, "      \"kind\": \"{kind}\",");
    let _ = writeln!(out, "      \"proved\": {},", entry.proved);
    out.push_str("      \"known\": ");
    write_str_array(out, &known);
    out.push_str(",\n");
    out.push_str("      \"missing\": ");
    push_opt_json_str(out, missing.as_deref());
    out.push_str("\n    }");
}

const fn check_kind_name(kind: CheckKind) -> &'static str {
    match kind {
        CheckKind::Overflow => "overflow",
        CheckKind::Bounds => "bounds",
        CheckKind::DivZero => "div_zero",
        CheckKind::ShiftRange => "shift_range",
        CheckKind::ConvRange => "conv_range",
        CheckKind::Panic => "panic",
        CheckKind::Assert => "assert",
        CheckKind::TestAssert => "test_assert",
        CheckKind::BorrowDistinct => "borrow_distinct",
    }
}

fn write_outline_json(out: &mut String, target: &LoadedTarget) {
    let mut items = Vec::new();
    for pkg in &target.packages {
        if !pkg.is_root {
            continue;
        }
        for file in &pkg.files {
            collect_file_outline(target, file, &mut items);
        }
    }
    if items.is_empty() {
        out.push_str("  \"outline\": []");
        return;
    }
    out.push_str("  \"outline\": [\n");
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.push_str(",\n");
        }
        out.push_str("    {\"file\": ");
        push_json_str(out, &item.file);
        out.push_str(", \"name\": ");
        push_json_str(out, &item.name);
        let _ = write!(
            out,
            ", \"kind\": \"{}\", \"line\": {}, \"col\": {}, \"end_line\": {}}}",
            item.kind, item.line, item.col, item.end_line
        );
    }
    out.push_str("\n  ]");
}

fn collect_file_outline(target: &LoadedTarget, file: &SourceFile, out: &mut Vec<OutlineItem>) {
    for item in &file.items {
        match item {
            Item::Use(_) => {}
            Item::Fn(d) => push_outline(target, d.name.name.clone(), "fn", d.span, out),
            Item::Struct(d) => push_outline(target, d.name.name.clone(), "struct", d.span, out),
            Item::Enum(d) => push_outline(target, d.name.name.clone(), "enum", d.span, out),
            Item::Type(d) => push_outline(target, d.name.name.clone(), "type", d.span, out),
            Item::Const(d) => push_outline(target, d.name.name.clone(), "const", d.span, out),
            Item::Global(d) => push_outline(target, d.name.name.clone(), "global", d.span, out),
            Item::Test(d) => push_outline(target, d.name.clone(), "test", d.span, out),
            Item::Impl(imp) => {
                for m in &imp.methods {
                    let name = format!("{}.{}", imp.target.name, m.name.name);
                    push_outline(target, name, "method", m.span, out);
                }
            }
        }
    }
}

fn push_outline(
    target: &LoadedTarget,
    name: String,
    kind: &'static str,
    span: Span,
    out: &mut Vec<OutlineItem>,
) {
    let file_entry = target.source_map.file_for_offset(span.start);
    let file_src = target.source_map.slice_entry(file_entry);
    let start = span
        .start
        .saturating_sub(file_entry.start)
        .min(file_src.len());
    let mut end = span
        .end
        .saturating_sub(file_entry.start)
        .min(file_src.len());
    if end > start && file_src.as_bytes().get(end - 1) == Some(&b'\n') {
        end -= 1;
    }
    let (line, col) = byte_pos_to_line_col(file_src, start);
    let (end_line, _) = byte_pos_to_line_col(file_src, end.max(start));
    out.push(OutlineItem {
        file: file_entry.name.clone(),
        name,
        kind,
        line,
        col,
        end_line,
    });
}

fn write_str_array(out: &mut String, items: &[String]) {
    out.push('[');
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        push_json_str(out, item);
    }
    out.push(']');
}

fn push_opt_json_str(out: &mut String, value: Option<&str>) {
    match value {
        Some(s) => push_json_str(out, s),
        None => out.push_str("null"),
    }
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}
