//! Structured JSON output for `denim check --json` (S1 / S4 / Denim LSP).
//!
//! Shares diagnostic resolution (`denim_syntax::render::resolve_diagnostic`) and
//! check wording (`crate::report`) with the plain-text renderers so there is one
//! wording everywhere.

use std::fmt::Write as _;

use denim_mir::{AssertOrigin, CheckFact, CheckKind, MirModule};
use denim_prove::{CheckHistory, CheckReportEntry, ProofSummary};
use denim_sema::hir::HirModule;
use denim_syntax::ast::{Item, SourceFile};
use denim_syntax::render::{
    ResolvedFix, ResolvedFixKind, byte_pos_to_line_col, format_label_with_line, resolve_diagnostic,
};
use denim_syntax::{DiagnosticKind, Span, SyntaxError};

use crate::hover::file_binding_types;
use crate::report;
use crate::target::{LoadError, LoadedTarget, NO_PACKAGE_HEADLINE};

struct OutlineItem {
    file: String,
    name: String,
    kind: &'static str,
    line: usize,
    col: usize,
    end_line: usize,
    signature: String,
}

struct JsonLabel {
    file: String,
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
    text: String,
}

/// Renders one `denim check --json` response object covering the whole package
/// (1-based lines, 1-based UTF-8 byte columns).
pub(crate) fn render_check_json(
    target: &LoadedTarget,
    diagnostics: &[SyntaxError],
    proved: Option<(&MirModule, &ProofSummary)>,
    module: Option<&HirModule>,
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
    write_checks_json(&mut out, target, module, proved);
    out.push_str(",\n");
    if let Some(module) = module {
        write_bindings_json(&mut out, target, module);
        out.push_str(",\n");
    }
    write_outline_json(&mut out, target);
    out.push_str("\n}\n");
    out
}

struct JsonDiagnostic {
    severity: &'static str,
    file: String,
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
    message: String,
    context: Option<String>,
    labels: Vec<JsonLabel>,
    fixes: Vec<ResolvedFix>,
    known: Vec<String>,
    missing: Option<String>,
    hint: Option<String>,
}

impl JsonDiagnostic {
    fn plain_error(file: &str, line: usize, message: &str, fixes: Vec<ResolvedFix>) -> Self {
        Self {
            severity: "error",
            file: file.to_string(),
            line,
            col: 1,
            end_line: line,
            end_col: 1,
            message: message.to_string(),
            context: None,
            labels: Vec::new(),
            fixes,
            known: Vec::new(),
            missing: None,
            hint: None,
        }
    }

    fn from_standalone(file: &str, file_src: &str, diag: &SyntaxError) -> Self {
        let (line, col) = byte_pos_to_line_col(file_src, diag.span.start);
        let (end_line, end_col) =
            byte_pos_to_line_col(file_src, diag.span.end.max(diag.span.start));
        let resolved = resolve_diagnostic(file_src, diag);
        let labels = resolved
            .labels
            .iter()
            .map(|lbl| {
                let (l, c) = byte_pos_to_line_col(file_src, lbl.span.start);
                let (el, ec) = byte_pos_to_line_col(file_src, lbl.span.end.max(lbl.span.start));
                JsonLabel {
                    file: file.to_string(),
                    line: l,
                    col: c,
                    end_line: el,
                    end_col: ec,
                    text: lbl.text.clone(),
                }
            })
            .collect();
        Self {
            severity: "error",
            file: file.to_string(),
            line,
            col,
            end_line,
            end_col,
            message: diag.message.clone(),
            context: diag.context.clone(),
            labels,
            fixes: resolved.fixes,
            known: resolved.known,
            missing: resolved.missing,
            hint: resolved.hint,
        }
    }

    fn from_target(target: &LoadedTarget, diag: &SyntaxError) -> Self {
        let (entry, local) = target.source_map.localize_error_with_entry(diag);
        let file_src = target.source_map.slice_entry(entry);
        let (line, col) = byte_pos_to_line_col(file_src, local.span.start);
        let (end_line, end_col) =
            byte_pos_to_line_col(file_src, local.span.end.max(local.span.start));
        let resolved = resolve_diagnostic(file_src, &local);
        let severity = match local.kind {
            DiagnosticKind::Hint => "hint",
            DiagnosticKind::Error | DiagnosticKind::Check => "error",
        };
        let labels = collect_json_labels(target, entry, file_src, diag, &resolved.labels);
        Self {
            severity,
            file: entry.name.clone(),
            line,
            col,
            end_line,
            end_col,
            message: local.message,
            context: local.context,
            labels,
            fixes: resolved.fixes,
            known: resolved.known,
            missing: resolved.missing,
            hint: resolved.hint,
        }
    }
}

/// Renders one `denim check --json` response for a package-level or load-stage failure so
/// editors always receive a valid JSON object on stdout with the error inside `diagnostics`.
pub(crate) fn render_load_error_json(top_file_hint: Option<&str>, err: &LoadError) -> String {
    let default_file = match err {
        LoadError::Structured(s) => s.file.as_str(),
        LoadError::NoPackage { .. } => "package.toml",
        LoadError::Message { file, .. } | LoadError::FixMessage { file, .. } => {
            file.as_deref().unwrap_or("package.toml")
        }
    };
    let top_file = top_file_hint.unwrap_or(default_file);
    let diag = match err {
        LoadError::Structured(s) => JsonDiagnostic::from_standalone(&s.file, &s.source, &s.diag),
        LoadError::NoPackage { cmd } => {
            let fixes = vec![
                ResolvedFix {
                    kind: ResolvedFixKind::NoteFix,
                    file: Some("package.toml".to_string()),
                    line: 1,
                    text: Some("denim new <name>".to_string()),
                },
                ResolvedFix {
                    kind: ResolvedFixKind::NoteOr,
                    file: Some("package.toml".to_string()),
                    line: 1,
                    text: Some(format!("denim {cmd} <file.den>")),
                },
            ];
            JsonDiagnostic::plain_error("package.toml", 1, NO_PACKAGE_HEADLINE, fixes)
        }
        LoadError::FixMessage {
            file,
            headline,
            fix,
        } => {
            let diag_file = file.as_deref().unwrap_or(top_file);
            let fixes = vec![ResolvedFix {
                kind: ResolvedFixKind::NoteFix,
                file: Some(diag_file.to_string()),
                line: 1,
                text: Some(fix.clone()),
            }];
            JsonDiagnostic::plain_error(diag_file, 1, headline, fixes)
        }
        LoadError::Message { file, msg } => {
            let diag_file = file.as_deref().unwrap_or(top_file);
            JsonDiagnostic::plain_error(diag_file, 1, msg, Vec::new())
        }
    };
    render_single_diagnostic_json(top_file, &diag)
}

/// Renders one `denim check --json` response for a single plain error with an optional fix
/// (e.g. stale `package.lock` or stdin I/O failure).
pub(crate) fn render_plain_error_json(
    top_file: &str,
    diag_file: &str,
    line: Option<usize>,
    message: &str,
    fix_text: Option<&str>,
) -> String {
    let line_no = line.unwrap_or(1);
    let fixes: Vec<ResolvedFix> = fix_text
        .map(|t| ResolvedFix {
            kind: ResolvedFixKind::NoteFix,
            file: Some(diag_file.to_string()),
            line: line_no,
            text: Some(t.to_string()),
        })
        .into_iter()
        .collect();
    let diag = JsonDiagnostic::plain_error(diag_file, line_no, message, fixes);
    render_single_diagnostic_json(top_file, &diag)
}

fn render_single_diagnostic_json(top_file: &str, diag: &JsonDiagnostic) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str("  \"version\": 1,\n");
    out.push_str("  \"file\": ");
    push_json_str(&mut out, top_file);
    out.push_str(",\n  \"diagnostics\": [\n");
    write_json_diagnostic(&mut out, diag);
    out.push_str("\n  ],\n  \"checks\": [],\n  \"outline\": []\n}\n");
    out
}

fn write_json_diagnostic(out: &mut String, diag: &JsonDiagnostic) {
    out.push_str("    {\n");
    let _ = writeln!(out, "      \"severity\": \"{}\",", diag.severity);
    out.push_str("      \"file\": ");
    push_json_str(out, &diag.file);
    out.push_str(",\n");
    let _ = writeln!(out, "      \"line\": {},", diag.line);
    let _ = writeln!(out, "      \"col\": {},", diag.col);
    let _ = writeln!(out, "      \"end_line\": {},", diag.end_line);
    let _ = writeln!(out, "      \"end_col\": {},", diag.end_col);
    out.push_str("      \"message\": ");
    push_json_str(out, &diag.message);
    out.push_str(",\n");
    out.push_str("      \"context\": ");
    push_opt_json_str(out, diag.context.as_deref());
    out.push_str(",\n");
    write_labels_json(out, &diag.labels);
    out.push_str(",\n");
    write_fixes_json(out, &diag.file, &diag.fixes);
    out.push_str(",\n");
    out.push_str("      \"known\": ");
    write_str_array(out, &diag.known);
    out.push_str(",\n");
    out.push_str("      \"missing\": ");
    push_opt_json_str(out, diag.missing.as_deref());
    out.push_str(",\n");
    out.push_str("      \"hint\": ");
    push_opt_json_str(out, diag.hint.as_deref());
    out.push_str("\n    }");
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
        let json_diag = JsonDiagnostic::from_target(target, diag);
        write_json_diagnostic(out, &json_diag);
    }
    out.push_str("\n  ]");
}

fn collect_json_labels(
    target: &LoadedTarget,
    primary_entry: &denim_syntax::SourceEntry,
    primary_src: &str,
    raw: &SyntaxError,
    resolved_labels: &[denim_syntax::render::ResolvedLabel],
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
    module: Option<&HirModule>,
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
    let histories = report::check_histories(mir, &entries);
    for (idx, (entry, history)) in entries.iter().zip(&histories).enumerate() {
        if idx > 0 {
            out.push_str(",\n");
        }
        let cond = module.and_then(|m| type_assert_text(m, entry));
        write_one_check(out, target, combined, mir, entry, history, cond);
    }
    out.push_str("\n  ]");
}

/// The condition as written, when `entry` checks an `assert` of a type; `None` for the rule of a
/// field and for every other check.
fn type_assert_text<'a>(module: &'a HirModule, entry: &CheckReportEntry) -> Option<&'a str> {
    let CheckFact::Assert {
        origin:
            AssertOrigin::StructInvariant {
                struct_id,
                rule_span,
            },
        ..
    } = &entry.fact
    else {
        return None;
    };
    let invariants = &module.structs.get(struct_id.0)?.invariants;
    invariants
        .iter()
        .find(|inv| inv.span == *rule_span)
        .map(|inv| inv.text.as_str())
}

fn write_one_check(
    out: &mut String,
    target: &LoadedTarget,
    combined: &str,
    mir: &MirModule,
    entry: &CheckReportEntry,
    history: &CheckHistory,
    cond: Option<&str>,
) {
    let file_entry = target.source_map.file_for_offset(entry.span.start);
    let file_src = target.source_map.slice_entry(file_entry);
    let local_start = entry.span.start.saturating_sub(file_entry.start);
    let (line, col) = byte_pos_to_line_col(file_src, local_start);
    let (end_line, end_col) =
        byte_pos_to_line_col(file_src, entry.span.end.saturating_sub(file_entry.start));
    let kind = check_kind_name(entry.kind);

    let (known, missing, reason, guard) = if entry.proved {
        (Vec::new(), None, None, None)
    } else {
        let fmt = report::format_entry(mir, entry);
        let known = report::format_known_facts(mir, entry, &fmt.known);
        let missing = report::filter_missing_fact(combined, entry, fmt.missing.as_deref());
        (known, missing, fmt.full_reason.or(fmt.reason), fmt.guard)
    };

    out.push_str("    {\n");
    out.push_str("      \"file\": ");
    push_json_str(out, &file_entry.name);
    out.push_str(",\n");
    let _ = writeln!(out, "      \"line\": {line},");
    let _ = writeln!(out, "      \"col\": {col},");
    let _ = writeln!(out, "      \"end_line\": {end_line},");
    let _ = writeln!(out, "      \"end_col\": {end_col},");
    let _ = writeln!(out, "      \"kind\": \"{kind}\",");
    let _ = writeln!(out, "      \"proved\": {},", entry.proved);
    out.push_str("      \"known\": ");
    write_str_array(out, &known);
    out.push_str(",\n");
    out.push_str("      \"missing\": ");
    push_opt_json_str(out, missing.as_deref());
    out.push_str(",\n      \"reason\": ");
    push_opt_json_str(out, reason.as_deref());
    out.push_str(",\n      \"guard\": ");
    push_opt_json_str(out, guard.as_deref());
    out.push_str(",\n      \"held_until\": ");
    match history.ended_by {
        Some(span) => {
            let start = span.start.saturating_sub(file_entry.start);
            let _ = write!(out, "{}", byte_pos_to_line_col(file_src, start).0);
        }
        None => out.push_str("null"),
    }
    out.push_str(",\n      \"raw_reachable\": ");
    push_opt_json_str(out, history.raw_reachable.as_deref());
    out.push_str(",\n      \"cond\": ");
    push_opt_json_str(out, cond);
    out.push_str("\n    }");
}

/// Types of the locals in the file under check, for the editor's inline type hints.
fn write_bindings_json(out: &mut String, target: &LoadedTarget, module: &HirModule) {
    out.push_str("  \"bindings\": [");
    let types = file_binding_types(target, module);
    for (idx, (span, ty)) in types.iter().enumerate() {
        let file_entry = target.source_map.file_for_offset(span.start);
        let file_src = target.source_map.slice_entry(file_entry);
        let (line, col) = byte_pos_to_line_col(file_src, span.start - file_entry.start);
        out.push_str(if idx > 0 { ",\n    " } else { "\n    " });
        let _ = write!(out, "{{\"line\": {line}, \"col\": {col}, \"type\": ");
        push_json_str(out, ty);
        out.push('}');
    }
    out.push_str(if types.is_empty() { "]" } else { "\n  ]" });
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
        CheckKind::StackDepth => "stack_depth",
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
            ", \"kind\": \"{}\", \"line\": {}, \"col\": {}, \"end_line\": {}, \"signature\": ",
            item.kind, item.line, item.col, item.end_line
        );
        push_json_str(out, &item.signature);
        out.push('}');
    }
    out.push_str("\n  ]");
}

fn collect_file_outline(target: &LoadedTarget, file: &SourceFile, out: &mut Vec<OutlineItem>) {
    for item in &file.items {
        match item {
            Item::Use(_) => {}
            Item::Fn(d) => push_outline(
                target,
                d.name.name.clone(),
                "fn",
                d.span,
                Some(d.body.span.start),
                out,
            ),
            Item::Struct(d) => {
                push_outline(target, d.name.name.clone(), "struct", d.span, None, out);
            }
            Item::Enum(d) => push_outline(target, d.name.name.clone(), "enum", d.span, None, out),
            Item::Concept(d) => {
                push_outline(target, d.name.name.clone(), "concept", d.span, None, out);
            }
            Item::Type(d) => push_outline(
                target,
                d.name.name.clone(),
                "type",
                d.span,
                Some(d.ty.span.end),
                out,
            ),
            Item::Const(d) => push_outline(target, d.name.name.clone(), "const", d.span, None, out),
            Item::Global(d) => {
                push_outline(target, d.name.name.clone(), "global", d.span, None, out);
            }
            Item::Test(d) => push_outline(
                target,
                d.name.clone(),
                "test",
                d.span,
                Some(d.body.span.start),
                out,
            ),
            Item::Builtin(_) => {}
        }
        if let Some((owner, methods)) = item.type_methods() {
            for m in methods {
                let name = format!("{}.{}", owner.name, m.name.name);
                push_outline(target, name, "method", m.span, Some(m.body.span.start), out);
            }
        }
    }
}

fn push_outline(
    target: &LoadedTarget,
    name: String,
    kind: &'static str,
    span: Span,
    sig_end_abs: Option<usize>,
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
    let sig_end = match sig_end_abs {
        Some(abs_end) => abs_end
            .saturating_sub(file_entry.start)
            .clamp(start, end.max(start)),
        None => {
            if matches!(kind, "struct" | "enum") {
                file_src[start..end.max(start)]
                    .find('{')
                    .map_or(end.max(start), |rel| start + rel)
            } else {
                end.max(start)
            }
        }
    };
    let signature = normalize_outline_signature(&file_src[start..sig_end]);
    let (line, col) = byte_pos_to_line_col(file_src, start);
    let (end_line, _) = byte_pos_to_line_col(file_src, end.max(start));
    out.push(OutlineItem {
        file: file_entry.name.clone(),
        name,
        kind,
        line,
        col,
        end_line,
        signature,
    });
}

fn normalize_outline_signature(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut in_str = false;
    let mut escaped = false;
    let mut pending_space = false;
    for ch in raw.chars() {
        if in_str {
            out.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        if ch == '"' {
            if pending_space && !out.is_empty() {
                out.push(' ');
            }
            pending_space = false;
            in_str = true;
            out.push(ch);
            continue;
        }
        if ch.is_whitespace() {
            pending_space = true;
            continue;
        }
        if pending_space
            && !out.is_empty()
            && !matches!(ch, ')' | ',' | ']')
            && !out.ends_with('(')
            && !out.ends_with('[')
        {
            out.push(' ');
        }
        pending_space = false;
        out.push(ch);
    }
    out.trim().to_string()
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

pub(crate) fn push_json_str(out: &mut String, s: &str) {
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
