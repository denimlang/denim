//! Compiler-backed go-to-definition for `denim check --json --definition <line>:<col>`.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use denim_sema::hir::{HirExpr, HirExprKind, HirModule};
use denim_sema::hir_walk::{walk_block_exprs, walk_expr};
use denim_sema::{StdPkg, StdValueIntrinsic};
use denim_syntax::Span;
use denim_syntax::render::byte_pos_to_line_col;

use crate::json_out::push_json_str;
use crate::package_file::{find_package_use, package_file};
use crate::target::{LoadedTarget, load_target, load_target_with_stdin};

struct DefinitionLoc {
    file: String,
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
}

/// Resolves the definition of the symbol at `(line_1, col_1)` (1-based line, 1-based UTF-8 byte column)
/// and renders `{"version": 1, "definition": ...}`.
pub(crate) fn run_definition_json(
    path: &Path,
    stdin_source: Option<String>,
    short_mode: bool,
    line_1: usize,
    col_1: usize,
) -> String {
    let loc = resolve_definition(path, stdin_source, short_mode, line_1, col_1);
    render_definition_json(loc.as_ref())
}

fn resolve_definition(
    path: &Path,
    stdin_source: Option<String>,
    short_mode: bool,
    line_1: usize,
    col_1: usize,
) -> Option<DefinitionLoc> {
    let raw_src = match &stdin_source {
        Some(s) => s.clone(),
        None => std::fs::read_to_string(path).ok()?,
    };
    let local_off = exact_cursor_offset(&raw_src, line_1, col_1)?;
    let target = match stdin_source {
        Some(src) => load_target_with_stdin(path, src, short_mode).ok()?,
        None => load_target(path, short_mode).ok()?,
    };
    let cursor_offset = find_entry_start(&target) + local_off;

    let oom_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.oom == denim_pkg::OomMode::Error);
    let checked = denim_sema::check_workspace_with_options(
        target.source_map.combined(),
        &target.packages,
        denim_sema::WorkspaceOptions {
            oom_error,
            is_test_build: false,
            std_offsets: target.std_offsets.clone(),
            std_sources: Vec::new(),
        },
    );

    if let Some((_, def_span)) = lookup_def_entry(&checked.definitions, cursor_offset) {
        // A package name leads to the top of its `<pkg>.den`, or to the `use` line without one.
        let package_start = find_package_use(&target, def_span)
            .and_then(|package_use| package_file(&target, &package_use))
            .map(|entry| Span::new(entry.start, entry.start));
        return span_to_definition_loc(&target, path, package_start.unwrap_or(def_span));
    }
    if let Some((_, intr)) = find_std_value_intrinsic_at_cursor(&checked.module, cursor_offset) {
        let file = resolve_std_source_file(intr.pkg)?;
        return Some(DefinitionLoc {
            file,
            line: 1,
            col: 1,
            end_line: 1,
            end_col: 1,
        });
    }
    None
}

pub(crate) fn find_std_value_intrinsic_at_cursor(
    hir: &HirModule,
    cursor_offset: usize,
) -> Option<(Span, &'static StdValueIntrinsic)> {
    let mut best: Option<(Span, Option<&'static StdValueIntrinsic>)> = None;
    let mut consider = |expr: &HirExpr| {
        if !expr.ty.is_error() && expr.span.start <= cursor_offset && cursor_offset < expr.span.end
        {
            let len = expr.span.end - expr.span.start;
            let replace = match best {
                None => true,
                Some((prev_span, _)) => len <= prev_span.end - prev_span.start,
            };
            if replace {
                let intr = match &expr.kind {
                    HirExprKind::StdIntrinsic { kind, .. } => StdValueIntrinsic::from_kind(*kind),
                    _ => None,
                };
                best = Some((expr.span, intr));
            }
        }
    };
    for f in &hir.functions {
        if f.body.span.start <= cursor_offset && cursor_offset < f.body.span.end {
            walk_block_exprs(&f.body, &mut consider);
        }
    }
    for c in &hir.consts {
        if c.value.span.start <= cursor_offset && cursor_offset < c.value.span.end {
            walk_expr(&c.value, &mut consider);
        }
    }
    for g in &hir.globals {
        if g.value.span.start <= cursor_offset && cursor_offset < g.value.span.end {
            walk_expr(&g.value, &mut consider);
        }
    }
    best.and_then(|(span, intr)| intr.map(|i| (span, i)))
}

pub(crate) fn exact_cursor_offset(source: &str, line_1: usize, col_1: usize) -> Option<usize> {
    if line_1 == 0 || col_1 == 0 {
        return None;
    }
    let mut offset = 0usize;
    for (idx, part) in source.split('\n').enumerate() {
        let line_text = part.strip_suffix('\r').unwrap_or(part);
        if idx + 1 == line_1 {
            let col_0 = col_1 - 1;
            return (col_0 < line_text.len()).then_some(offset + col_0);
        }
        offset += part.len() + 1;
    }
    None
}

pub(crate) fn find_entry_start(target: &LoadedTarget) -> usize {
    if let Some(label) = &target.target_file_label {
        for entry in target.source_map.entries() {
            if &entry.name == label {
                return entry.start;
            }
        }
    }
    0
}

pub(crate) fn lookup_def_entry(
    definitions: &[(Span, Span)],
    cursor_offset: usize,
) -> Option<(Span, Span)> {
    let mut best: Option<(Span, Span)> = None;
    for &(use_span, def_span) in definitions {
        if use_span.start <= cursor_offset && cursor_offset < use_span.end {
            let len = use_span.end - use_span.start;
            let replace = match best {
                None => true,
                Some((prev_use, _)) => len < prev_use.end - prev_use.start,
            };
            if replace {
                best = Some((use_span, def_span));
            }
        }
    }
    best
}

fn span_to_definition_loc(
    target: &LoadedTarget,
    edited_path: &Path,
    def_span: Span,
) -> Option<DefinitionLoc> {
    let entry = target.source_map.file_for_offset(def_span.start);
    let file_src = target.source_map.slice_entry(entry);
    let start = def_span
        .start
        .saturating_sub(entry.start)
        .min(file_src.len());
    let end = def_span
        .end
        .saturating_sub(entry.start)
        .min(file_src.len())
        .max(start);
    let (line, col) = byte_pos_to_line_col(file_src, start);
    let (end_line, end_col) = byte_pos_to_line_col(file_src, end);
    let file = resolve_absolute_file(target, &entry.name, edited_path)?;
    Some(DefinitionLoc {
        file,
        line,
        col,
        end_line,
        end_col,
    })
}

fn resolve_absolute_file(
    target: &LoadedTarget,
    entry_name: &str,
    edited_path: &Path,
) -> Option<String> {
    if entry_name == "<stdin>" {
        return None;
    }
    if let Some(pkg) = StdPkg::ALL
        .into_iter()
        .find(|p| p.file_name() == entry_name)
    {
        return resolve_std_source_file(pkg);
    }
    let raw = if target.target_file_label.as_deref() == Some(entry_name)
        && edited_path != Path::new("<stdin>")
    {
        edited_path
    } else {
        Path::new(entry_name)
    };
    let abs = to_absolute_path(raw)?;
    Some(abs.to_string_lossy().into_owned())
}

fn to_absolute_path(path: &Path) -> Option<PathBuf> {
    if path.is_absolute() {
        Some(path.to_path_buf())
    } else {
        Some(std::env::current_dir().ok()?.join(path))
    }
}

fn resolve_std_source_file(pkg: StdPkg) -> Option<String> {
    let rel = format!("{}/{}.den", pkg.name(), pkg.name());
    if let Ok(exe) = std::env::current_exe()
        && let Some(exe_dir) = exe.parent()
    {
        let mut bases = vec![exe_dir.join("std")];
        if let Some(p1) = exe_dir.parent() {
            bases.push(p1.join("std"));
            bases.push(p1.join("share/denim/std"));
            bases.push(p1.join("lib/denim/std"));
            if let Some(p2) = p1.parent() {
                bases.push(p2.join("std"));
                if let Some(p3) = p2.parent() {
                    bases.push(p3.join("std"));
                }
            }
        }
        for base in bases {
            let candidate = base.join(&rel);
            if candidate.is_file() {
                return Some(candidate.to_string_lossy().into_owned());
            }
        }
    }
    if let Some(std_dir) = option_env!("DENIM_STD_DIR") {
        let candidate = Path::new(std_dir).join(&rel);
        if candidate.is_file() {
            return Some(candidate.to_string_lossy().into_owned());
        }
    }
    materialize_std_fallback(pkg, &rel)
}

fn materialize_std_fallback(pkg: StdPkg, rel: &str) -> Option<String> {
    let base = std::env::var_os("DENIM_CACHE_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| std::env::temp_dir().join("denim-cache"));
    let commit = option_env!("DENIM_GIT_COMMIT").unwrap_or("unknown");
    let dest = base.join("std").join(commit).join(rel);
    if !dest.is_file() {
        if let Some(parent) = dest.parent() {
            std::fs::create_dir_all(parent).ok()?;
        }
        std::fs::write(&dest, pkg.source()).ok()?;
    }
    Some(dest.to_string_lossy().into_owned())
}

fn render_definition_json(loc: Option<&DefinitionLoc>) -> String {
    let Some(loc) = loc else {
        return "{\"version\": 1, \"definition\": null}\n".to_string();
    };
    let mut out = String::from("{\"version\": 1, \"definition\": {\"file\": ");
    push_json_str(&mut out, &loc.file);
    let _ = writeln!(
        out,
        ", \"line\": {}, \"col\": {}, \"end_line\": {}, \"end_col\": {}}}}}",
        loc.line, loc.col, loc.end_line, loc.end_col
    );
    out
}
