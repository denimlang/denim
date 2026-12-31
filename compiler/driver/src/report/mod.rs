//! Unproved check report formatting (`denim report`, `--short`, and `unproved = "error"`).
//!
//! `denim-prove` returns raw numeric evidence (`CheckReportEntry` + `UnprovedEvidence`);
//! all human-readable sentences, known/missing lines, and fix suggestions live here.

mod arena_fix;
mod c_ffi;
mod check_hints;
mod effects;
mod ghosts;
mod recursion;
mod render_check;
#[cfg(test)]
mod wording_tests;

pub(crate) use self::arena_fix::check_errors_to_syntax_errors;
use self::ghosts::{format_kept_ghosts, kept_ghost_lines};

use std::collections::{BTreeMap, HashSet};

use denim_mir::{FnId, MirLocalId, MirModule};
use denim_prove::{CheckHistory, CheckReportEntry, HeldQuery, ProofCounts, ProofSummary};
use denim_syntax::SyntaxError;

pub(crate) use self::render_check::collect_hover_known_facts;
use self::render_check::{ReportCtx, build_unproved_report, collect_temp_len_names, describe_fact};

/// A single known fact formatted with its 1-based source line (if any).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct KnownFact {
    pub text: String,
    pub line: Option<u32>,
}

/// Rendered report details for one unproved check.
#[derive(Debug, Clone)]
pub(crate) struct FormattedReport {
    pub fact_desc: String,
    pub reason: Option<String>,
    pub full_reason: Option<String>,
    pub known: Vec<KnownFact>,
    pub missing: Option<String>,
    pub guard: Option<String>,
}

/// Formats one `CheckReportEntry` into plain-English sentences using `mir`.
pub(crate) fn format_entry(mir: &MirModule, entry: &CheckReportEntry) -> FormattedReport {
    let func = &mir.functions[entry.fn_id.0];
    let temp_len_names: BTreeMap<MirLocalId, String> = collect_temp_len_names(mir, func);
    let ctx = ReportCtx {
        module: mir,
        func,
        temp_len_names,
    };
    let fact_desc = describe_fact(&entry.fact, &ctx);
    if entry.proved {
        return FormattedReport {
            fact_desc,
            reason: None,
            full_reason: None,
            known: Vec::new(),
            missing: None,
            guard: None,
        };
    }
    let mut rep = build_unproved_report(entry.evidence.as_ref(), &entry.fact, &ctx);
    if let Some(ref wt) = entry.when_type {
        rep.reason = format!("{} ({wt})", rep.reason);
        if let Some(ref mut full) = rep.full_reason {
            *full = format!("{full} ({wt})");
        }
    }
    FormattedReport {
        fact_desc,
        reason: Some(rep.reason),
        full_reason: rep.full_reason,
        known: rep.known,
        missing: rep.missing,
        guard: rep.guard,
    }
}

/// For each entry, why its check is not known to hold (empty when it is proved).
pub(crate) fn check_histories(mir: &MirModule, entries: &[&CheckReportEntry]) -> Vec<CheckHistory> {
    let mut by_fn: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (i, entry) in entries.iter().enumerate() {
        if !entry.proved {
            by_fn.entry(entry.fn_id.0).or_default().push(i);
        }
    }
    let mut histories = vec![CheckHistory::default(); entries.len()];
    for (fn_id, indices) in by_fn {
        let queries: Vec<HeldQuery<'_>> = indices
            .iter()
            .map(|&i| HeldQuery {
                span: entries[i].span,
                fact: &entries[i].fact,
            })
            .collect();
        let found = denim_prove::check_histories(mir, &mir.functions[fn_id], &queries);
        for (i, history) in indices.into_iter().zip(found) {
            histories[i] = history;
        }
    }
    histories
}

pub(crate) fn check_snippet<'a>(
    source: &'a str,
    entry: &CheckReportEntry,
    fact_desc: &'a str,
) -> &'a str {
    source
        .get(entry.span.start..entry.span.end)
        .map(str::trim)
        .filter(|s| !s.is_empty() && !s.contains('\n') && s.len() <= 60)
        .unwrap_or(fact_desc)
}

fn source_line_at(source: &str, byte_offset: usize) -> &str {
    let mut pos = byte_offset.min(source.len());
    while pos > 0 && !source.is_char_boundary(pos) {
        pos -= 1;
    }
    let start = source[..pos].rfind('\n').map_or(0, |i| i + 1);
    let end = source[start..]
        .find('\n')
        .map_or(source.len(), |i| start + i);
    source[start..end].trim_end_matches('\r')
}

pub(crate) fn format_known_facts(
    mir: &MirModule,
    entry: &CheckReportEntry,
    known: &[KnownFact],
) -> Vec<String> {
    let fn_span = mir.functions[entry.fn_id.0].span;
    known
        .iter()
        .map(|k| match k.line {
            Some(raw_line) => {
                let (_, local_line) = mir.resolve_loc(entry.span, raw_line, fn_span);
                format!("{} (line {local_line})", k.text)
            }
            None => k.text.clone(),
        })
        .collect()
}

pub(crate) fn filter_missing_fact(
    source: &str,
    entry: &CheckReportEntry,
    missing: Option<&str>,
) -> Option<String> {
    let missing = missing?;
    let src_line = source_line_at(source, entry.span.start);
    let restates_assert = matches!(entry.fact, denim_mir::CheckFact::Assert { .. })
        && src_line.contains("assert(")
        && src_line.contains(missing);
    if restates_assert {
        None
    } else {
        Some(missing.to_string())
    }
}

pub(crate) fn entry_to_check_diagnostic(
    source: &str,
    mir: &MirModule,
    entry: &CheckReportEntry,
) -> SyntaxError {
    let fmt = format_entry(mir, entry);
    let snippet = check_snippet(source, entry, &fmt.fact_desc);
    let headline = fmt
        .full_reason
        .clone()
        .or_else(|| fmt.reason.clone())
        .unwrap_or_else(|| format!("`{snippet}` runs at runtime"));
    let mut diag =
        SyntaxError::check(headline, entry.span).with_context(format!("in {}", entry.fn_name));
    for known in format_known_facts(mir, entry, &fmt.known) {
        diag = diag.with_known(known);
    }
    if let Some(missing) = filter_missing_fact(source, entry, fmt.missing.as_deref()) {
        diag = diag.with_missing(missing);
    }
    let mut hints: Vec<String> = fmt
        .guard
        .iter()
        .map(|cond| format!("guard with `if {cond} {{ ... }}`"))
        .collect();
    if let Some(keeps) = format_kept_ghosts(&kept_ghost_lines(source, mir, entry)) {
        hints.push(keeps);
    }
    if entry
        .evidence
        .as_ref()
        .is_some_and(|e| e.fact_limit_reached)
    {
        hints.push(format!(
            "split `{}` into smaller functions: it has more facts than the prover keeps, so it may have dropped the one needed here",
            entry.fn_name
        ));
    }
    if !hints.is_empty() {
        diag = diag.with_fix(hints.join("\n"));
    }
    diag
}

/// The Denim function made from each `extern fn` line: it checks the line's rules and
/// calls C. Only it can name the C function itself.
fn c_wrapper_fns(mir: &MirModule) -> HashSet<FnId> {
    let externs: HashSet<FnId> = mir.c_bindings.externs.iter().map(|e| e.fn_id).collect();
    let calls_c = |stmt: &denim_mir::MirStmt| matches!(stmt, denim_mir::MirStmt::Call { callee, .. } if externs.contains(callee));
    mir.functions
        .iter()
        .enumerate()
        .filter(|(_, f)| f.blocks.iter().any(|b| b.stmts.iter().any(calls_c)))
        .map(|(i, _)| FnId(i))
        .collect()
}

/// A rule checked as a function returns. On a C function, nothing can prove it.
fn is_callee_promise(fact: &denim_mir::CheckFact) -> bool {
    matches!(
        fact,
        denim_mir::CheckFact::Assert {
            origin: denim_mir::AssertOrigin::CalleePromise { .. },
            ..
        }
    )
}

pub(crate) fn collect_unproved_error_diags(
    source: &str,
    summary: &ProofSummary,
    mir: &MirModule,
) -> Vec<SyntaxError> {
    let mut entries: Vec<&CheckReportEntry> = summary
        .reachable_entries(mir)
        .into_iter()
        .filter(|e| !e.proved && e.kind != denim_mir::CheckKind::TestAssert)
        .collect();
    let wrappers = c_wrapper_fns(mir);
    entries.retain(|e| !(wrappers.contains(&e.fn_id) && is_callee_promise(&e.fact)));
    entries.sort_by_key(|e| (e.span.start, e.span.end));
    let mut diags: Vec<SyntaxError> = Vec::new();
    let mut loop_term_idx: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
    for entry in entries {
        if let denim_mir::CheckFact::Assert {
            origin: denim_mir::AssertOrigin::LoopTermination { arm_span, .. },
            ..
        } = &entry.fact
        {
            let key = (entry.fn_id.0, entry.span.start, entry.span.end);
            if let Some(&idx) = loop_term_idx.get(&key) {
                if let Some(sp) = *arm_span
                    && !diags[idx].secondary.iter().any(|(s, _)| *s == sp)
                {
                    diags[idx]
                        .secondary
                        .push((sp, "does not shrink on this arm".to_string()));
                }
                continue;
            }
            let mut diag = entry_to_check_diagnostic(source, mir, entry);
            diag.kind = denim_syntax::DiagnosticKind::Error;
            diag.message = format!("{} (`[checks] unproved = \"error\"`)", diag.message);
            if let Some(sp) = *arm_span {
                diag.secondary
                    .push((sp, "does not shrink on this arm".to_string()));
            }
            loop_term_idx.insert(key, diags.len());
            diags.push(diag);
            continue;
        }
        let mut diag = entry_to_check_diagnostic(source, mir, entry);
        diag.kind = denim_syntax::DiagnosticKind::Error;
        diag.message = format!("{} (`[checks] unproved = \"error\"`)", diag.message);
        diags.push(diag);
    }
    diags
}

pub(crate) fn collect_contract_error_diags(
    summary: &ProofSummary,
    mir: &MirModule,
) -> Vec<SyntaxError> {
    let mut diags = Vec::new();
    for entry in &summary.entries {
        if entry.always_fails {
            diags.push(build_always_fails_diag(mir, entry));
        } else if entry.statically_refuted {
            diags.push(build_refuted_contract_diag(entry, mir));
        } else if let Some(ref req) = entry.pub_missing_req {
            let hint = if let Some(ref require_code) = req.require_code {
                format!(
                    "add `{require_code}` at the top of `{}`, or check first: `{}`",
                    entry.fn_name, req.handle_code
                )
            } else {
                format!("check before use: `{}`", req.handle_code)
            };
            let diag = SyntaxError::new(
                format!(
                    "`pub fn {}` must require or check `{}`",
                    entry.fn_name, req.missing_fact
                ),
                entry.span,
            )
            .with_label("depends only on unchecked caller parameters")
            .with_hint(hint);
            diags.push(diag);
        }
    }
    for (_, reqs) in &summary.impossible_reqs {
        diags.push(build_impossible_reqs_diag(mir, reqs));
    }
    diags.sort_by_key(|e| (e.span.start, e.span.end));
    diags
}

/// `reqs` cannot hold together: the last one gets the error, the others a second underline.
fn build_impossible_reqs_diag(mir: &MirModule, reqs: &[denim_syntax::Span]) -> SyntaxError {
    let texts: Vec<String> = reqs
        .iter()
        .filter_map(|&span| {
            let raw = mir.source_expr(span)?;
            let cond = raw
                .strip_prefix("assert(")
                .and_then(|r| r.strip_suffix(')'))
                .unwrap_or(raw);
            Some(format!("`{cond}`"))
        })
        .collect();
    let word = if reqs.len() == 1 {
        "requirement"
    } else {
        "requirements"
    };
    let named = if texts.len() == reqs.len() {
        format!("this function's {word} {}", texts.join(" and "))
    } else {
        format!("this function's {word}")
    };
    let (&last, others) = reqs
        .split_last()
        .expect("a contradiction names a requirement");
    let mut diag = SyntaxError::new(format!("no caller can meet {named}"), last);
    diag = diag.with_label(match others.len() {
        0 => "false for every value its types allow",
        1 => "contradicts the other",
        _ => "contradicts the others",
    });
    for &span in others {
        diag = diag.with_secondary(span, "required here");
    }
    diag
}

fn build_always_fails_diag(mir: &MirModule, entry: &CheckReportEntry) -> SyntaxError {
    let message = match entry.kind {
        denim_mir::CheckKind::Bounds => "index is out of bounds every time it runs",
        denim_mir::CheckKind::DivZero => "divisor is zero every time it runs",
        denim_mir::CheckKind::Overflow => "arithmetic overflows every time it runs",
        denim_mir::CheckKind::ConvRange => "conversion is out of range every time it runs",
        _ => "assertion or rule fails every time it runs",
    };
    let fmt = format_entry(mir, entry);
    let mut diag = SyntaxError::new(message, entry.span);
    for known in format_known_facts(mir, entry, &fmt.known) {
        diag = diag.with_known(known);
    }
    diag
}

fn build_refuted_contract_diag(entry: &CheckReportEntry, mir: &MirModule) -> SyntaxError {
    let denim_mir::CheckFact::Assert {
        origin, message, ..
    } = &entry.fact
    else {
        return SyntaxError::new("contract rule is always violated", entry.span);
    };
    match origin {
        denim_mir::AssertOrigin::CalleePromise { promise_span } => {
            let headline = match extract_contract_rule_text(message) {
                Some(rule_text) => format!(
                    "`{}` breaks its promised return/exit rule: `{rule_text}`",
                    entry.fn_name
                ),
                None => format!("`{}` breaks its promised return/exit rule", entry.fn_name),
            };
            let mut d = SyntaxError::new(headline, entry.span);
            if *promise_span != entry.span {
                d = d.with_secondary(*promise_span, "promise declared here");
            }
            d
        }
        denim_mir::AssertOrigin::CallerReq {
            callee,
            req_span,
            inferred,
        } => {
            let cname = mir.functions.get(callee.0).map_or_else(
                || "callee".to_string(),
                |f| f.display_name_with_distincts(&mir.structs, &mir.enums, &mir.distincts),
            );
            let headline = match extract_contract_rule_text(message) {
                Some(rule_text) => {
                    format!("call violates requirement of `{cname}`: `{rule_text}`")
                }
                None => format!("call violates requirement of `{cname}`"),
            };
            let sec_label = if *inferred {
                match mir.source_expr(*req_span) {
                    Some(expr) => format!("inferred from `{expr}` here"),
                    None => "inferred from check here".to_string(),
                }
            } else {
                "requirement declared here".to_string()
            };
            SyntaxError::new(headline, entry.span).with_secondary(*req_span, sec_label)
        }
        denim_mir::AssertOrigin::StructInvariant {
            struct_id,
            rule_span,
        } => {
            let sname = mir
                .structs
                .get(struct_id.0)
                .map_or_else(|| "struct".to_string(), |s| s.name.clone());
            SyntaxError::new(format!("value violates rule on `{sname}`"), entry.span)
                .with_secondary(*rule_span, "rule declared here")
        }
        denim_mir::AssertOrigin::EnumFieldRule { enum_id, rule_span } => {
            let ename = mir
                .enums
                .get(enum_id.0)
                .map_or_else(|| "enum".to_string(), |e| e.name.clone());
            SyntaxError::new(format!("value violates rule on `{ename}`"), entry.span)
                .with_secondary(*rule_span, "rule declared here")
        }
        denim_mir::AssertOrigin::ElemRule { rule_span } => {
            let mut diag = SyntaxError::new("element violates type rule", entry.span)
                .with_secondary(*rule_span, "rule declared here");
            for known in format_known_facts(mir, entry, &format_entry(mir, entry).known) {
                diag = diag.with_known(known);
            }
            diag
        }
        _ => SyntaxError::new("contract rule is always violated", entry.span),
    }
}

fn extract_contract_rule_text(message: &[denim_mir::MirPrintPart]) -> Option<&str> {
    let denim_mir::MirPrintPart::Literal(lit) = message.first()? else {
        return None;
    };
    for prefix in ["requirement failed: ", "rule failed: ", "promise failed: "] {
        if let Some(rest) = lit.strip_prefix(prefix) {
            let text = rest.split(" (").next().unwrap_or(rest).trim();
            if !text.is_empty() && !matches!(text, "requirement" | "rule" | "promise") {
                return Some(text);
            }
        }
    }
    None
}

pub(crate) fn format_counts(counts: ProofCounts) -> String {
    let checks_word = if counts.total_checks == 1 {
        "check"
    } else {
        "checks"
    };
    format!(
        "{} {checks_word}, {} proved, {}",
        counts.total_checks,
        counts.proved_checks,
        format_runtime(counts)
    )
}

fn format_runtime(counts: ProofCounts) -> String {
    let runs_word = if counts.runtime_checks == 1 {
        "runs"
    } else {
        "run"
    };
    let walks_suffix = match counts.runtime_walks_list {
        0 => String::new(),
        1 => " (1 walks a list)".to_string(),
        n => format!(" ({n} walk a list)"),
    };
    format!(
        "{} {runs_word} at runtime{walks_suffix}",
        counts.runtime_checks
    )
}

pub(crate) use c_ffi::{assumed_facts, c_call_diagnostics, short_calls_section, with_c_calls};
pub(crate) use effects::effects_section;

/// What follows the checks in `denim report`: what the build takes on trust, from C and from
/// std's recursion.
pub(crate) fn assumed_section(
    mir: &MirModule,
    source_map: &denim_syntax::SourceMap,
    c_sources: &[crate::c_pkg::CSource],
) -> String {
    let mut out = c_ffi::assumed_section(mir, source_map, c_sources);
    out.push_str(&recursion::unproved_recursion_section(mir, source_map));
    out
}

pub(crate) fn format_counts_with_unsafe(counts: ProofCounts, unsafe_count: usize) -> String {
    with_unsafe(format_counts(counts), unsafe_count)
}

/// The counts of the first line of `denim report`: the program's own `unsafe`, then the
/// `unsafe` of std that it reaches.
pub(crate) fn summary_counts(mir: &MirModule, counts: ProofCounts) -> String {
    with_std_unsafe(
        format_counts_with_unsafe(counts, mir.own_unsafe_sites().count()),
        mir.reached_std_unsafe_count(),
    )
}

/// The same facts, worded for the `proved` line of the record a progress panel leaves.
pub(crate) fn format_proved_with_unsafe(counts: ProofCounts, unsafe_count: usize) -> String {
    let checks_word = if counts.total_checks == 1 {
        "check"
    } else {
        "checks"
    };
    let line = format!(
        "{} of {} {checks_word}, {}",
        counts.proved_checks,
        counts.total_checks,
        format_runtime(counts)
    );
    with_unsafe(line, unsafe_count)
}

/// `line` with the number of `unsafe` sites of std the program reaches, when there are any.
pub(crate) fn with_std_unsafe(line: String, count: usize) -> String {
    match count {
        0 => line,
        n => format!("{line}, {n} unsafe in std"),
    }
}

fn with_unsafe(base: String, unsafe_count: usize) -> String {
    if unsafe_count == 0 {
        base
    } else {
        format!("{base}, {unsafe_count} unsafe")
    }
}

pub(crate) fn unsafe_site_to_diagnostic(site: &denim_mir::MirUnsafeSite) -> SyntaxError {
    let label = match site.kind {
        denim_mir::MirUnsafeSiteKind::Fn => format!("unsafe fn `{}`", site.name),
        denim_mir::MirUnsafeSiteKind::Block => "unsafe block".to_string(),
    };
    let diag = SyntaxError::check(label, site.span);
    if site.kind == denim_mir::MirUnsafeSiteKind::Block && !site.name.is_empty() {
        diag.with_context(format!("in {}", site.name))
    } else {
        diag
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn format_short_report(
    display_name: &str,
    source_map: &denim_syntax::SourceMap,
    multi_file: bool,
    mir: &MirModule,
    counts: ProofCounts,
    unproved: &[(&CheckReportEntry, u32, u32)],
    hints: &[SyntaxError],
    verbose: bool,
    c_sources: &[crate::c_pkg::CSource],
) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    let source = source_map.combined();
    let summary_line = format!(
        "{display_name}: {}",
        with_c_calls(summary_counts(mir, counts), mir.c_bindings.calls.len())
    );
    let c_assumed = assumed_section(mir, source_map, c_sources);
    let _ = writeln!(
        out,
        "{}",
        crate::verbose::format_closing_line_stdout(
            &summary_line,
            verbose,
            crate::help::stdout_color()
        )
    );
    if unproved.is_empty()
        && hints.is_empty()
        && mir.own_unsafe_sites().next().is_none()
        && mir.c_bindings.calls.is_empty()
        && c_assumed.is_empty()
    {
        return out;
    }
    type LocatedCheck<'a> = (
        &'a CheckReportEntry,
        String,
        FormattedReport,
        Option<String>,
    );
    let mut groups: Vec<(&str, Vec<LocatedCheck<'_>>)> = Vec::new();
    for &(entry, line, col) in unproved {
        let fmt = format_entry(mir, entry);
        let keeps = format_kept_ghosts(&kept_ghost_lines(source, mir, entry));
        let loc = if multi_file {
            let file = &source_map.file_for_offset(entry.span.start).name;
            format!("{file}:{line}:{col}")
        } else {
            format!("{line}:{col}")
        };
        if let Some((_, list)) = groups.iter_mut().find(|(name, _)| *name == entry.fn_name) {
            list.push((entry, loc, fmt, keeps));
        } else {
            groups.push((entry.fn_name.as_str(), vec![(entry, loc, fmt, keeps)]));
        }
    }
    for (fn_name, items) in &groups {
        if fn_name.starts_with("the closure on line ") || fn_name.starts_with("global ") {
            let _ = writeln!(out, "\n  {fn_name}");
        } else {
            let _ = writeln!(out, "\n  fn {fn_name}");
        }
        let max_loc = items
            .iter()
            .map(|(_, loc, _, _)| loc.len())
            .max()
            .unwrap_or(0);
        let max_snip = items
            .iter()
            .map(|(e, _, f, _)| check_snippet(source, e, &f.fact_desc).len())
            .max()
            .unwrap_or(0);
        for (entry, loc, fmt, keeps) in items {
            let snip = check_snippet(source, entry, &fmt.fact_desc);
            let reason = fmt.reason.as_deref().unwrap_or("");
            if let Some(k) = keeps {
                let _ = writeln!(
                    out,
                    "    {loc:<max_loc$}  {snip:<max_snip$}   {reason} ({k})"
                );
            } else {
                let _ = writeln!(out, "    {loc:<max_loc$}  {snip:<max_snip$}   {reason}");
            }
        }
    }
    if let Some(&(first_entry, first_line, first_col)) = unproved.first() {
        let detail_target = if multi_file {
            source_map
                .file_for_offset(first_entry.span.start)
                .name
                .as_str()
        } else {
            display_name
        };
        let _ = writeln!(
            out,
            "\ndetails: denim report {detail_target}:{first_line}:{first_col}"
        );
    }
    if mir.own_unsafe_sites().next().is_some() {
        let sites: Vec<_> = mir.own_unsafe_sites().collect();
        write_short_unsafe_sites(&mut out, source_map, multi_file, &sites);
    }
    out.push_str(&short_calls_section(mir, source_map, multi_file));
    out.push_str(&c_assumed);
    if !hints.is_empty() {
        write_short_hints(&mut out, source_map, multi_file, hints);
    }
    out
}

fn write_short_unsafe_sites(
    out: &mut String,
    source_map: &denim_syntax::SourceMap,
    multi_file: bool,
    sites: &[&denim_mir::MirUnsafeSite],
) {
    use std::fmt::Write as _;
    let _ = writeln!(out, "\n  unsafe");
    let entries: Vec<(String, String)> = sites
        .iter()
        .map(|s| {
            let (l, c) = super::source_map_line_col(source_map, s.span.start);
            let loc = if multi_file {
                let file = &source_map.file_for_offset(s.span.start).name;
                format!("{file}:{l}:{c}")
            } else {
                format!("{l}:{c}")
            };
            let desc = match s.kind {
                denim_mir::MirUnsafeSiteKind::Fn => format!("unsafe fn {}", s.name),
                denim_mir::MirUnsafeSiteKind::Block => {
                    if s.name.is_empty() {
                        "unsafe block".to_string()
                    } else {
                        format!("unsafe block in {}", s.name)
                    }
                }
            };
            (loc, desc)
        })
        .collect();
    let max_loc = entries.iter().map(|(l, _)| l.len()).max().unwrap_or(0);
    for (loc, desc) in entries {
        let _ = writeln!(out, "    {loc:<max_loc$}  {desc}");
    }
}

fn write_short_hints(
    out: &mut String,
    source_map: &denim_syntax::SourceMap,
    multi_file: bool,
    hints: &[SyntaxError],
) {
    use std::fmt::Write as _;
    let _ = writeln!(out, "\n  hints");
    let locs: Vec<String> = hints
        .iter()
        .map(|h| {
            let (l, c) = super::source_map_line_col(source_map, h.span.start);
            if multi_file {
                let file = &source_map.file_for_offset(h.span.start).name;
                format!("{file}:{l}:{c}")
            } else {
                format!("{l}:{c}")
            }
        })
        .collect();
    let max_loc = locs.iter().map(String::len).max().unwrap_or(0);
    for (h, loc) in hints.iter().zip(&locs) {
        let _ = writeln!(out, "    {loc:<max_loc$}  {}", h.message);
    }
}
