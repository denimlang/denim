//! Compiler-backed code completion for `denim check --json --complete <line>:<col>`.
//!
//! Uses `denim-syntax`, `denim-sema`, and embedded `StdPkg::ALL` directly so the
//! editor never maintains a second Denim parser or duplicate standard library table.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;

use denim_sema::hir::{HirFn, HirModule};
use denim_sema::{ParamMode, StdPkg, Type, TypeOwner, Visibility};
use denim_syntax::ast::{Item, SourceFile, TypeExpr};

use crate::hover::{doc_comment_above, doc_comment_at_span};
use crate::json_out::push_json_str;
use crate::target::{LoadedTarget, load_target, load_target_with_stdin};

struct CompletionItem {
    label: String,
    kind: &'static str,
    detail: String,
    doc: Option<String>,
    sort_text: String,
    snippet: Option<String>,
    replace_start: Option<usize>,
    /// The `use` path the editor must add when this item is accepted.
    import: Option<String>,
}

impl CompletionItem {
    fn plain(
        label: impl Into<String>,
        kind: &'static str,
        detail: impl Into<String>,
        doc: Option<String>,
        sort_text: impl Into<String>,
    ) -> Self {
        Self {
            label: label.into(),
            kind,
            detail: detail.into(),
            doc,
            sort_text: sort_text.into(),
            snippet: None,
            replace_start: None,
            import: None,
        }
    }

    fn snippet_item(
        label: impl Into<String>,
        detail: impl Into<String>,
        snippet: impl Into<String>,
        replace_start: usize,
        sort_text: impl Into<String>,
    ) -> Self {
        Self {
            label: label.into(),
            kind: "snippet",
            detail: detail.into(),
            doc: None,
            sort_text: sort_text.into(),
            snippet: Some(snippet.into()),
            replace_start: Some(replace_start),
            import: None,
        }
    }
}

struct DotCtx<'a> {
    target: &'a LoadedTarget,
    hir: &'a HirModule,
    names: &'a TypeNames,
    root_pkg: Option<&'a str>,
    enclosing_fn: Option<&'a HirFn>,
    recv: &'a str,
    replace_start: usize,
}

struct TypeNames {
    structs: Vec<String>,
    enums: Vec<String>,
    distincts: Vec<String>,
}

/// Computes completion items for `(line_1, col_1)` (1-based line, 1-based UTF-8 byte column)
/// and renders them as a JSON object `{"version": 1, "items": [...]}`.
pub(crate) fn run_complete_json(
    path: &Path,
    stdin_source: Option<String>,
    short_mode: bool,
    line_1: usize,
    col_1: usize,
) -> String {
    let raw_src = match &stdin_source {
        Some(s) => s.clone(),
        None => std::fs::read_to_string(path).unwrap_or_default(),
    };
    let line_prefix = line_prefix_at(&raw_src, line_1, col_1);

    if let Some(items) = try_complete_use_import(path, &line_prefix) {
        return render_items_json(&items);
    }

    let (ident_prefix, dot_receiver) = split_cursor_context(&line_prefix);
    let replace_start = dot_receiver.map_or(col_1, |recv| {
        let before_ident = line_prefix
            .strip_suffix(ident_prefix)
            .unwrap_or(&line_prefix);
        let before_dot = before_ident.strip_suffix('.').unwrap_or(before_ident);
        before_dot.trim_end().len().saturating_sub(recv.len()) + 1
    });
    let sanitized = sanitize_for_completion(&raw_src, line_1);
    let target = load_target_for_complete(path, &raw_src, &sanitized, short_mode);

    let items = match target {
        Ok(loaded) => compute_completions(
            &loaded,
            &raw_src,
            line_1,
            col_1,
            ident_prefix,
            dot_receiver,
            replace_start,
        ),
        Err(_) => {
            let mut fallback = Vec::new();
            if dot_receiver.is_none() {
                add_std_core_prelude_items(ident_prefix, &mut fallback);
                add_builtins_and_keywords(ident_prefix, &mut fallback);
            }
            fallback
        }
    };
    render_items_json(&dedupe_and_sort(items))
}

fn load_target_for_complete(
    path: &Path,
    raw_src: &str,
    sanitized: &str,
    short_mode: bool,
) -> Result<LoadedTarget, String> {
    if let Ok(t) = load_target_with_stdin(path, raw_src.to_string(), short_mode)
        && t.parse_errors.is_empty()
    {
        return Ok(t);
    }
    if let Ok(t) = load_target_with_stdin(path, sanitized.to_string(), short_mode) {
        return Ok(t);
    }
    load_target(path, short_mode).map_err(|_| String::new())
}

fn line_prefix_at(source: &str, line_1: usize, col_1: usize) -> String {
    if line_1 == 0 {
        return String::new();
    }
    let Some(line) = source.split('\n').nth(line_1 - 1) else {
        return String::new();
    };
    let line = line.strip_suffix('\r').unwrap_or(line);
    let mut byte_end = col_1.saturating_sub(1).min(line.len());
    while byte_end > 0 && !line.is_char_boundary(byte_end) {
        byte_end -= 1;
    }
    line[..byte_end].to_string()
}

fn cursor_byte_offset(source: &str, line_1: usize, col_1: usize) -> usize {
    if line_1 <= 1 {
        return col_1.saturating_sub(1).min(source.len());
    }
    let mut offset = 0usize;
    for (idx, part) in source.split('\n').enumerate() {
        if idx + 1 == line_1 {
            let col = col_1.saturating_sub(1).min(part.len());
            return offset + col;
        }
        offset += part.len() + 1;
    }
    source.len()
}

/// Blanks the incomplete cursor line with spaces (preserving line numbers and offsets
/// of every other line) so `denim-syntax` and `denim-sema` parse and type-check cleanly.
fn sanitize_for_completion(source: &str, line_1: usize) -> String {
    if line_1 == 0 {
        return source.to_string();
    }
    let mut out = String::with_capacity(source.len());
    for (idx, line) in source.split('\n').enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        if idx + 1 == line_1 {
            let clean = line.strip_suffix('\r').unwrap_or(line);
            for _ in 0..clean.len() {
                out.push(' ');
            }
            if line.ends_with('\r') {
                out.push('\r');
            }
        } else {
            out.push_str(line);
        }
    }
    out
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn split_cursor_context(line_prefix: &str) -> (&str, Option<&str>) {
    let bytes = line_prefix.as_bytes();
    let mut ps = bytes.len();
    while ps > 0 && is_ident_byte(bytes[ps - 1]) {
        ps -= 1;
    }
    let ident_prefix = &line_prefix[ps..];
    if ps > 0 && bytes[ps - 1] == b'.' {
        let recv_end = ps - 1;
        let recv = extract_receiver_expr(&line_prefix[..recv_end]);
        (ident_prefix, Some(recv))
    } else {
        (ident_prefix, None)
    }
}

fn extract_receiver_expr(before_dot: &str) -> &str {
    let trimmed = before_dot.trim_end();
    let bytes = trimmed.as_bytes();
    let mut i = bytes.len();
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    while i > 0 {
        let b = bytes[i - 1];
        if b == b')' {
            paren_depth += 1;
            i -= 1;
        } else if b == b'(' {
            if paren_depth == 0 {
                break;
            }
            paren_depth -= 1;
            i -= 1;
        } else if b == b']' {
            bracket_depth += 1;
            i -= 1;
        } else if b == b'[' {
            if bracket_depth == 0 {
                break;
            }
            bracket_depth -= 1;
            i -= 1;
        } else if paren_depth > 0 || bracket_depth > 0 || is_ident_byte(b) || b == b'.' {
            i -= 1;
        } else {
            break;
        }
    }
    &trimmed[i..]
}

fn matches_prefix(candidate: &str, prefix: &str) -> bool {
    if prefix.is_empty() {
        return true;
    }
    candidate.len() >= prefix.len()
        && candidate.as_bytes()[..prefix.len()].eq_ignore_ascii_case(prefix.as_bytes())
}

fn try_complete_use_import(path: &Path, line_prefix: &str) -> Option<Vec<CompletionItem>> {
    let trimmed = line_prefix.trim_start();
    let rest = trimmed.strip_prefix("use ")?.trim_start();
    if let Some(sub) = rest.strip_prefix("std.") {
        if sub.bytes().all(is_ident_byte) {
            return Some(collect_std_pkg_items(sub));
        }
        return Some(Vec::new());
    }
    if rest.bytes().all(is_ident_byte) {
        let mut items = Vec::new();
        if matches_prefix("std", rest) {
            items.push(CompletionItem {
                label: "std".to_string(),
                kind: "module",
                detail: "standard library".to_string(),
                doc: None,
                sort_text: "0_std".to_string(),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
        for dep in find_manifest_dep_names(path) {
            if matches_prefix(&dep, rest) {
                items.push(CompletionItem {
                    label: dep.clone(),
                    kind: "module",
                    detail: format!("package {dep}"),
                    doc: None,
                    sort_text: format!("1_{dep}"),
                    snippet: None,
                    replace_start: None,
                    import: None,
                });
            }
        }
        return Some(items);
    }
    None
}

fn collect_std_pkg_items(prefix: &str) -> Vec<CompletionItem> {
    let mut items = Vec::new();
    for pkg in StdPkg::ALL {
        if pkg == StdPkg::Core {
            continue;
        }
        let name = pkg.name();
        if matches_prefix(name, prefix) {
            items.push(CompletionItem {
                label: name.to_string(),
                kind: "module",
                detail: format!("std.{name}"),
                doc: None,
                sort_text: format!("0_{name}"),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    items
}

fn find_manifest_dep_names(path: &Path) -> Vec<String> {
    let mut cur = path.parent();
    while let Some(dir) = cur {
        let toml_path = dir.join("package.toml");
        if toml_path.is_file() {
            if let Ok(m) = denim_pkg::read_manifest(&toml_path) {
                return m.deps.keys().cloned().collect();
            }
            break;
        }
        cur = dir.parent();
    }
    Vec::new()
}

fn compute_completions(
    target: &LoadedTarget,
    raw_src: &str,
    line_1: usize,
    col_1: usize,
    prefix: &str,
    dot_receiver: Option<&str>,
    replace_start: usize,
) -> Vec<CompletionItem> {
    let source = target.source_map.combined();
    let oom_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.oom == denim_pkg::OomMode::Error);
    let checked = denim_sema::check_workspace_with_options(
        source,
        &target.packages,
        denim_sema::WorkspaceOptions {
            oom_error,
            is_test_build: false,
            std_offsets: target.std_offsets.clone(),
            std_sources: Vec::new(),
        },
    );
    let hir = &checked.module;
    let names = TypeNames {
        structs: hir.structs.iter().map(|s| s.name.clone()).collect(),
        enums: hir.enums.iter().map(|e| e.name.clone()).collect(),
        distincts: hir.distincts.iter().map(|d| d.name.clone()).collect(),
    };
    let target_offset = find_target_file_offset(target, raw_src, line_1, col_1);
    let imports = collect_file_imports(target, raw_src);
    let root_pkg: Option<String> = target
        .packages
        .iter()
        .find(|p| p.is_root)
        .and_then(|p| p.name.as_deref())
        .map(denim_sema::sanitize_pkg_c_prefix);
    let root_pkg_ref = root_pkg.as_deref();
    let enclosing_fn = find_enclosing_fn(hir, root_pkg_ref, target_offset);

    let dot_ctx = DotCtx {
        target,
        hir,
        names: &names,
        root_pkg: root_pkg_ref,
        enclosing_fn,
        recv: dot_receiver.unwrap_or_default(),
        replace_start,
    };
    if dot_receiver.is_some() {
        return complete_dot(&dot_ctx, &imports, prefix);
    }

    let mut items = Vec::new();
    if let Some(func) = enclosing_fn {
        add_local_items(func, target_offset, &names, prefix, &mut items);
    }
    add_import_alias_items(target, &imports, prefix, &mut items);
    add_root_pkg_items(target, hir, &names, root_pkg_ref, prefix, &mut items);
    add_std_core_prelude_items(prefix, &mut items);
    add_builtins_and_keywords(prefix, &mut items);
    add_std_qualified_items(&dot_ctx, &imports, prefix, &mut items);
    items
}

fn find_target_file_offset(
    target: &LoadedTarget,
    raw_src: &str,
    line_1: usize,
    col_1: usize,
) -> usize {
    let local_off = cursor_byte_offset(raw_src, line_1, col_1);
    if let Some(label) = &target.target_file_label {
        for entry in target.source_map.entries() {
            if &entry.name == label {
                return entry.start + local_off;
            }
        }
    }
    local_off
}

#[derive(Clone)]
enum ImportedPkg {
    Std(StdPkg),
    Dep(String),
}

fn collect_file_imports(target: &LoadedTarget, raw_src: &str) -> HashMap<String, ImportedPkg> {
    let mut map = HashMap::new();
    for line in raw_src.lines() {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("use ") else {
            continue;
        };
        let rest = rest.trim();
        if let Some(std_name) = rest.strip_prefix("std.") {
            let std_name = std_name.split_whitespace().next().unwrap_or("");
            if let Some(pkg) = StdPkg::from_name(std_name) {
                map.insert(std_name.to_string(), ImportedPkg::Std(pkg));
            }
        } else if let Some(dep_name) = rest.split_whitespace().next()
            && !dep_name.is_empty()
            && dep_name.bytes().all(is_ident_byte)
        {
            map.insert(dep_name.to_string(), ImportedPkg::Dep(dep_name.to_string()));
        }
    }
    if let Some(root) = target.packages.iter().find(|p| p.is_root) {
        for dep in root.deps.keys() {
            if raw_src.contains(&format!("use {dep}")) {
                map.entry(dep.clone())
                    .or_insert_with(|| ImportedPkg::Dep(dep.clone()));
            }
        }
    }
    map
}

fn find_enclosing_fn<'a>(
    hir: &'a HirModule,
    root_pkg: Option<&str>,
    offset: usize,
) -> Option<&'a HirFn> {
    let mut best: Option<&HirFn> = None;
    for func in &hir.functions {
        if func.pkg.as_deref() != root_pkg {
            continue;
        }
        if func.span.start <= offset
            && offset <= func.span.end
            && best.is_none_or(|b| func.span.end - func.span.start < b.span.end - b.span.start)
        {
            best = Some(func);
        }
    }
    best
}

#[allow(clippy::too_many_arguments)]
fn complete_dot(
    ctx: &DotCtx<'_>,
    imports: &HashMap<String, ImportedPkg>,
    prefix: &str,
) -> Vec<CompletionItem> {
    let recv = ctx.recv;
    if recv == "std" {
        return collect_std_pkg_items(prefix);
    }
    if let Some(std_name) = recv.strip_prefix("std.")
        && let Some(pkg) = StdPkg::from_name(std_name)
    {
        return complete_std_pkg_members(pkg, prefix);
    }
    if let Some(imp) = imports.get(recv) {
        return match imp {
            ImportedPkg::Std(pkg) => complete_std_pkg_members(*pkg, prefix),
            ImportedPkg::Dep(dep) => complete_dep_pkg_members(ctx.target, dep, prefix),
        };
    }
    if let Some(items) = complete_builtin_static(recv, prefix) {
        return items;
    }
    if let Some(items) = complete_type_static(
        ctx.target,
        ctx.hir,
        ctx.names,
        ctx.root_pkg,
        imports,
        recv,
        prefix,
    ) {
        return items;
    }
    if let Some(ty) = resolve_expr_type(ctx.hir, ctx.root_pkg, imports, ctx.enclosing_fn, recv) {
        return complete_value_members(ctx, &ty, prefix);
    }
    // `mem.` before `use std.mem` is written: offer the members and the import together.
    match StdPkg::from_name(recv) {
        Some(pkg) if pkg != StdPkg::Core => {
            let mut items = complete_std_pkg_members(pkg, prefix);
            for item in &mut items {
                item.import = Some(format!("std.{recv}"));
            }
            items
        }
        _ => Vec::new(),
    }
}

/// Std packages and their members for a bare name: typing `none` offers `mem.none`.
/// The label stays qualified because that is how the member has to be written.
fn add_std_qualified_items(
    ctx: &DotCtx<'_>,
    imports: &HashMap<String, ImportedPkg>,
    prefix: &str,
    items: &mut Vec<CompletionItem>,
) {
    // With nothing typed this would list the whole standard library.
    if prefix.is_empty() {
        return;
    }
    for pkg in StdPkg::ALL {
        let name = pkg.name();
        let imported = matches!(imports.get(name), Some(ImportedPkg::Std(_)));
        // A dependency or a value of the user's with this name wins over the std package.
        let taken = !imported
            && (imports.contains_key(name)
                || resolve_expr_type(ctx.hir, ctx.root_pkg, imports, ctx.enclosing_fn, name)
                    .is_some());
        if pkg == StdPkg::Core || taken {
            continue;
        }
        let import = (!imported).then(|| format!("std.{name}"));
        if !imported && matches_prefix(name, prefix) {
            let mut module = CompletionItem::plain(
                name,
                "module",
                format!("std.{name}"),
                None,
                format!("4_{name}"),
            );
            module.import.clone_from(&import);
            items.push(module);
        }
        for mut item in complete_std_pkg_members(pkg, prefix) {
            item.label = format!("{name}.{}", item.label);
            item.sort_text = format!("4_{}", item.label);
            item.import.clone_from(&import);
            items.push(item);
        }
    }
}

fn complete_std_pkg_members(pkg: StdPkg, prefix: &str) -> Vec<CompletionItem> {
    let src = pkg.source();
    let parsed = denim_syntax::parse(src);
    let origin = format!("std.{}", pkg.name());
    let mut items = collect_pub_ast_members(&parsed.file, &origin, prefix, &|off| {
        doc_comment_above(src, off)
    });
    for intr in pkg.value_intrinsics() {
        if matches_prefix(intr.name, prefix) {
            items.push(CompletionItem {
                label: intr.name.to_string(),
                kind: "const",
                detail: format!("{} · {origin}", intr.type_name()),
                doc: Some(intr.doc.to_string()),
                sort_text: format!("0_{}", intr.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    items
}

fn complete_dep_pkg_members(
    target: &LoadedTarget,
    dep_alias: &str,
    prefix: &str,
) -> Vec<CompletionItem> {
    let dep_name = resolve_dep_pkg_name(target, dep_alias);
    let Some(pkg) = target
        .packages
        .iter()
        .find(|p| p.name.as_deref() == Some(dep_name))
    else {
        return Vec::new();
    };
    let mut items = Vec::new();
    for file in &pkg.files {
        items.extend(collect_pub_ast_members(file, dep_name, prefix, &|off| {
            doc_comment_at_span(&target.source_map, off)
        }));
    }
    items
}

fn collect_pub_ast_members(
    file: &SourceFile,
    origin: &str,
    prefix: &str,
    doc_at: &dyn Fn(usize) -> Option<String>,
) -> Vec<CompletionItem> {
    let mut items = Vec::new();
    for item in &file.items {
        match item {
            Item::Fn(d) if d.vis == Visibility::Pub && matches_prefix(&d.name.name, prefix) => {
                let sig = format_ast_fn_sig(d);
                items.push(CompletionItem {
                    label: d.name.name.clone(),
                    kind: "fn",
                    detail: format_detail_with_origin(sig, Some(origin)),
                    doc: doc_at(d.span.start),
                    sort_text: format!("0_{}", d.name.name),
                    snippet: None,
                    replace_start: None,
                    import: None,
                });
            }
            Item::Struct(d) if d.vis == Visibility::Pub && matches_prefix(&d.name.name, prefix) => {
                items.push(CompletionItem {
                    label: d.name.name.clone(),
                    kind: "struct",
                    detail: format!("struct {} · {origin}", d.name.name),
                    doc: doc_at(d.span.start),
                    sort_text: format!("1_{}", d.name.name),
                    snippet: None,
                    replace_start: None,
                    import: None,
                });
            }
            Item::Enum(d) if d.vis == Visibility::Pub && matches_prefix(&d.name.name, prefix) => {
                items.push(CompletionItem {
                    label: d.name.name.clone(),
                    kind: "enum",
                    detail: format!("enum {} · {origin}", d.name.name),
                    doc: doc_at(d.span.start),
                    sort_text: format!("1_{}", d.name.name),
                    snippet: None,
                    replace_start: None,
                    import: None,
                });
            }
            Item::Type(d) if d.vis == Visibility::Pub && matches_prefix(&d.name.name, prefix) => {
                items.push(CompletionItem {
                    label: d.name.name.clone(),
                    kind: "type",
                    detail: format!("type {} · {origin}", d.name.name),
                    doc: doc_at(d.span.start),
                    sort_text: format!("1_{}", d.name.name),
                    snippet: None,
                    replace_start: None,
                    import: None,
                });
            }
            Item::Const(d) if d.vis == Visibility::Pub && matches_prefix(&d.name.name, prefix) => {
                items.push(CompletionItem {
                    label: d.name.name.clone(),
                    kind: "const",
                    detail: format!("const {} · {origin}", d.name.name),
                    doc: doc_at(d.span.start),
                    sort_text: format!("1_{}", d.name.name),
                    snippet: None,
                    replace_start: None,
                    import: None,
                });
            }
            _ => {}
        }
    }
    items
}

fn complete_builtin_static(recv: &str, prefix: &str) -> Option<Vec<CompletionItem>> {
    let entries: &[(&str, &str, &str)] = match recv {
        "ref" => &[
            ("new", "fn", "fn new(own value: T) -> ref T"),
            (
                "try_new",
                "fn",
                "fn try_new(own value: T) -> Result[ref T, AllocError]",
            ),
        ],
        "Atomic" => &[("new", "fn", "fn new(value: T) -> Atomic[T]")],
        "Lock" => &[("new", "fn", "fn new(own value: T) -> Lock[T]")],
        "f64" => &[("from_bits", "fn", "fn from_bits(bits: u64) -> f64")],
        "f32" => &[("from_bits", "fn", "fn from_bits(bits: u32) -> f32")],
        _ => return None,
    };
    let mut items = Vec::new();
    for (label, kind, detail) in entries {
        if matches_prefix(label, prefix) {
            items.push(CompletionItem {
                label: (*label).to_string(),
                kind,
                detail: (*detail).to_string(),
                doc: None,
                sort_text: format!("0_{label}"),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    Some(items)
}

fn strip_trailing_generic_args(recv: &str) -> &str {
    let trimmed = recv.trim_end();
    if !trimmed.ends_with(']') {
        return trimmed;
    }
    let bytes = trimmed.as_bytes();
    let mut depth = 0usize;
    let mut i = bytes.len();
    while i > 0 {
        i -= 1;
        match bytes[i] {
            b']' => depth += 1,
            b'[' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return trimmed[..i].trim_end();
                }
            }
            _ => {}
        }
    }
    trimmed
}

fn complete_type_static(
    target: &LoadedTarget,
    hir: &HirModule,
    names: &TypeNames,
    root_pkg: Option<&str>,
    imports: &HashMap<String, ImportedPkg>,
    recv: &str,
    prefix: &str,
) -> Option<Vec<CompletionItem>> {
    let base_recv = strip_trailing_generic_args(recv);
    if let Some((mod_alias, type_name)) = base_recv.split_once('.') {
        let mod_name = mod_alias.strip_prefix("std.").unwrap_or(mod_alias);
        if let Some(ImportedPkg::Std(pkg)) = imports.get(mod_name) {
            return complete_std_type_static(*pkg, type_name, prefix);
        }
        if let Some(pkg) = StdPkg::from_name(mod_name) {
            return complete_std_type_static(pkg, type_name, prefix);
        }
        let dep_name = resolve_dep_pkg_name(target, mod_name);
        let c_pref = denim_sema::sanitize_pkg_c_prefix(dep_name);
        return complete_hir_type_static(
            target,
            hir,
            names,
            Some(&c_pref),
            true,
            type_name,
            prefix,
        );
    }
    complete_hir_type_static(target, hir, names, root_pkg, false, base_recv, prefix)
        .or_else(|| complete_std_type_static(StdPkg::Core, base_recv, prefix))
}

fn complete_std_type_static(
    pkg: StdPkg,
    type_name: &str,
    prefix: &str,
) -> Option<Vec<CompletionItem>> {
    let src = pkg.source();
    let parsed = denim_syntax::parse(src);
    let origin = format!("std.{}", pkg.name());
    let mut found = false;
    let mut items = Vec::new();
    for item in &parsed.file.items {
        match item {
            Item::Enum(d) if d.vis == Visibility::Pub && d.name.name == type_name => {
                found = true;
                for v in &d.variants {
                    if matches_prefix(&v.name.name, prefix) {
                        items.push(CompletionItem {
                            label: v.name.name.clone(),
                            kind: "enum_member",
                            detail: format!("{}.{} · {origin}", d.name.name, v.name.name),
                            doc: doc_comment_above(src, v.span.start),
                            sort_text: format!("0_{}", v.name.name),
                            snippet: None,
                            replace_start: None,
                            import: None,
                        });
                    }
                }
            }
            Item::Struct(d) if d.vis == Visibility::Pub && d.name.name == type_name => {
                found = true;
            }
            _ => {}
        }
        if let Some((target, methods)) = item.type_methods()
            && target.name == type_name
        {
            for m in methods {
                if m.vis == Visibility::Pub
                    && m.receiver.is_none()
                    && matches_prefix(&m.name.name, prefix)
                {
                    found = true;
                    let sig = format_ast_fn_sig(m);
                    items.push(CompletionItem {
                        label: m.name.name.clone(),
                        kind: "method",
                        detail: format_detail_with_origin(sig, Some(&origin)),
                        doc: doc_comment_above(src, m.span.start),
                        sort_text: format!("0_{}", m.name.name),
                        snippet: None,
                        replace_start: None,
                        import: None,
                    });
                }
            }
        }
    }
    found.then_some(items)
}

fn complete_hir_type_static(
    target: &LoadedTarget,
    hir: &HirModule,
    names: &TypeNames,
    pkg_filter: Option<&str>,
    external: bool,
    type_name: &str,
    prefix: &str,
) -> Option<Vec<CompletionItem>> {
    let owner = find_hir_type_owner(hir, pkg_filter, type_name)?;
    let mut items = Vec::new();
    if let TypeOwner::Enum(eid) = owner
        && let Some(e) = hir.enums.get(eid.0)
    {
        let origin = external
            .then(|| hir_pkg_display_name(target, e.pkg.as_deref()))
            .flatten();
        for v in &e.variants {
            if matches_prefix(&v.name, prefix) {
                items.push(CompletionItem {
                    label: v.name.clone(),
                    kind: "enum_member",
                    detail: format_detail_with_origin(
                        format!("{}.{}", e.name, v.name),
                        origin.as_deref(),
                    ),
                    doc: doc_comment_at_span(&target.source_map, v.span.start),
                    sort_text: format!("0_{}", v.name),
                    snippet: None,
                    replace_start: None,
                    import: None,
                });
            }
        }
    }
    for f in &hir.functions {
        if f.owner == Some(owner)
            && f.receiver.is_none()
            && (!external || f.vis == Visibility::Pub)
            && matches_prefix(&f.name, prefix)
        {
            let origin = external
                .then(|| hir_pkg_display_name(target, f.pkg.as_deref()))
                .flatten();
            items.push(CompletionItem {
                label: f.name.clone(),
                kind: "method",
                detail: format_detail_with_origin(format_hir_fn_sig(f, names), origin.as_deref()),
                doc: doc_comment_at_span(&target.source_map, f.span.start),
                sort_text: format!("1_{}", f.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    Some(items)
}

fn find_hir_type_owner(
    hir: &HirModule,
    pkg_filter: Option<&str>,
    type_name: &str,
) -> Option<TypeOwner> {
    if let Some(s) = hir
        .structs
        .iter()
        .find(|s| s.name == type_name && s.pkg.as_deref() == pkg_filter)
    {
        return Some(TypeOwner::Struct(s.id));
    }
    if let Some(e) = hir
        .enums
        .iter()
        .find(|e| e.name == type_name && e.pkg.as_deref() == pkg_filter)
    {
        return Some(TypeOwner::Enum(e.id));
    }
    if let Some(d) = hir
        .distincts
        .iter()
        .find(|d| d.name == type_name && d.pkg.as_deref() == pkg_filter)
    {
        return Some(TypeOwner::Distinct(d.id));
    }
    None
}

fn resolve_expr_type(
    hir: &HirModule,
    root_pkg: Option<&str>,
    imports: &HashMap<String, ImportedPkg>,
    enclosing_fn: Option<&HirFn>,
    expr: &str,
) -> Option<Type> {
    let e = expr.trim();
    if e.is_empty() {
        return None;
    }
    if e.starts_with('"') || e.starts_with('`') {
        return Some(Type::String);
    }
    if let Some(inner) = strip_outer_parens(e) {
        return resolve_expr_type(hir, root_pkg, imports, enclosing_fn, inner);
    }
    if let Some((base, index_inner)) = split_trailing_brackets(e) {
        let base_ty = resolve_expr_type(hir, root_pkg, imports, enclosing_fn, base)?;
        return resolve_index_or_slice_type(&base_ty, index_inner.contains(".."));
    }
    if let Some(base) = e.strip_suffix('?') {
        let inner = resolve_expr_type(hir, root_pkg, imports, enclosing_fn, base)?;
        return match inner.peel_alias() {
            Type::Option(t) => Some((**t).clone()),
            Type::Result { ok, .. } => Some((**ok).clone()),
            _ => None,
        };
    }
    if let Some((lhs, call)) = split_last_dot(e)
        && let Some(method_name) = call.strip_suffix(')').and_then(|s| s.split('(').next())
    {
        if let Some(imp) = imports.get(lhs) {
            let pkg_c = match imp {
                ImportedPkg::Std(p) => p.c_prefix().to_string(),
                ImportedPkg::Dep(d) => denim_sema::sanitize_pkg_c_prefix(d),
            };
            if let Some(f) = hir.functions.iter().find(|f| {
                f.owner.is_none()
                    && f.name == method_name
                    && f.pkg.as_deref() == Some(pkg_c.as_str())
            }) {
                return Some(f.return_type.clone());
            }
        }
        if let Some(recv_ty) = resolve_expr_type(hir, root_pkg, imports, enclosing_fn, lhs)
            && let Some(ret) = find_method_return_type(hir, &recv_ty, method_name)
        {
            return Some(ret);
        }
    }
    if let Some((lhs, field)) = split_last_dot(e)
        && field.bytes().all(is_ident_byte)
        && let Some(recv_ty) = resolve_expr_type(hir, root_pkg, imports, enclosing_fn, lhs)
    {
        return find_field_type(hir, &recv_ty, field);
    }
    if let Some(func) = enclosing_fn {
        if e == "self"
            && let Some(owner) = func.owner
        {
            return match owner {
                TypeOwner::Struct(id) => Some(Type::Struct(id)),
                TypeOwner::Enum(id) => Some(Type::Enum(id)),
                TypeOwner::Distinct(id) => Some(Type::Distinct(id)),
                TypeOwner::BuiltinString => Some(Type::String),
                TypeOwner::BuiltinAlloc => Some(Type::Cap(denim_sema::CapKind::Alloc)),
                TypeOwner::BuiltinBytes => {
                    Some(Type::View(Box::new(Type::Int(denim_sema::IntKind::U8))))
                }
                TypeOwner::BuiltinInt(k) => Some(Type::Int(k)),
            };
        }
        if let Some(loc) = func.locals.iter().rev().find(|l| l.name == e) {
            return Some(loc.ty.clone());
        }
        if let Some(p) = func.params.iter().find(|p| p.name == e) {
            return Some(p.ty.clone());
        }
    }
    if let Some(c) = hir
        .consts
        .iter()
        .find(|c| c.pkg.as_deref() == root_pkg && c.name == e)
    {
        return Some(c.ty.clone());
    }
    if let Some(g) = hir
        .globals
        .iter()
        .find(|g| g.pkg.as_deref() == root_pkg && g.name == e)
    {
        return Some(g.ty.clone());
    }
    if let Some(fn_name) = e.strip_suffix(')').and_then(|s| s.split('(').next())
        && let Some(f) = hir
            .functions
            .iter()
            .find(|f| f.owner.is_none() && f.pkg.as_deref() == root_pkg && f.name == fn_name)
    {
        return Some(f.return_type.clone());
    }
    None
}

fn split_last_dot(expr: &str) -> Option<(&str, &str)> {
    let bytes = expr.as_bytes();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b')' => paren += 1,
            b'(' => paren = paren.saturating_sub(1),
            b']' => bracket += 1,
            b'[' => bracket = bracket.saturating_sub(1),
            b'.' if paren == 0 && bracket == 0 => {
                return Some((&expr[..i], &expr[i + 1..]));
            }
            _ => {}
        }
    }
    None
}

fn find_field_type(hir: &HirModule, ty: &Type, field_name: &str) -> Option<Type> {
    match ty.peel_alias() {
        Type::Struct(sid) => hir
            .structs
            .get(sid.0)?
            .fields
            .iter()
            .find(|f| f.name == field_name)
            .map(|f| f.ty.clone()),
        Type::Ref(inner) => find_field_type(hir, inner, field_name),
        _ => None,
    }
}

fn strip_outer_parens(expr: &str) -> Option<&str> {
    let bytes = expr.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'(' || bytes[bytes.len() - 1] != b')' {
        return None;
    }
    let mut depth = 0usize;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 && i + 1 < bytes.len() {
                    return None;
                }
            }
            _ => {}
        }
    }
    (depth == 0).then(|| &expr[1..bytes.len() - 1])
}

fn split_trailing_brackets(expr: &str) -> Option<(&str, &str)> {
    let bytes = expr.as_bytes();
    if bytes.last() != Some(&b']') {
        return None;
    }
    let mut depth = 0usize;
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b']' => depth += 1,
            b'[' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    let base = expr[..i].trim_end();
                    if base.is_empty() {
                        return None;
                    }
                    return Some((base, &expr[i + 1..bytes.len() - 1]));
                }
            }
            _ => {}
        }
    }
    None
}

fn resolve_index_or_slice_type(base_ty: &Type, is_slice: bool) -> Option<Type> {
    match base_ty.peel_alias() {
        Type::List(el) | Type::View(el) | Type::Array { elem: el, .. } => {
            if is_slice {
                Some(Type::View(el.clone()))
            } else {
                Some((**el).clone())
            }
        }
        Type::String => {
            if is_slice {
                Some(Type::String)
            } else {
                Some(Type::Int(denim_sema::IntKind::U8))
            }
        }
        Type::Ref(inner) => resolve_index_or_slice_type(inner, is_slice),
        _ => None,
    }
}

fn find_method_return_type(hir: &HirModule, ty: &Type, method_name: &str) -> Option<Type> {
    if let Some(ptr) = raw_ptr_method_return(ty.peel_alias(), method_name) {
        return Some(ptr);
    }
    match ty.peel_alias() {
        Type::Struct(id) => find_owner_method_return(hir, TypeOwner::Struct(*id), method_name),
        Type::Enum(id) => find_owner_method_return(hir, TypeOwner::Enum(*id), method_name),
        Type::Distinct(id) => find_owner_method_return(hir, TypeOwner::Distinct(*id), method_name),
        Type::Ref(inner) => match method_name {
            "clone" | "clone_in" => Some(ty.clone()),
            "downgrade" => Some(Type::Weak(inner.clone())),
            "make_mut" | "get" => Some((**inner).clone()),
            _ => find_method_return_type(hir, inner, method_name),
        },
        Type::Weak(inner) => match method_name {
            "upgrade" => Some(Type::Option(Box::new(Type::Ref(inner.clone())))),
            "clone" => Some(ty.clone()),
            _ => None,
        },
        Type::Atomic(inner) => match method_name {
            "load" | "swap" | "add" => Some((**inner).clone()),
            "compare_exchange" => Some(Type::Bool),
            _ => None,
        },
        Type::Lock(inner) => match method_name {
            "get" | "replace" => Some((**inner).clone()),
            _ => None,
        },
        Type::List(elem) => match method_name {
            "pop" => Some(Type::Option(elem.clone())),
            "clone" | "clone_in" => Some(ty.clone()),
            "utf8" if *elem.peel_alias() == Type::Int(denim_sema::IntKind::U8) => {
                find_owner_method_return(hir, TypeOwner::BuiltinBytes, "utf8")
            }
            "raw_str" if *elem.peel_alias() == Type::Int(denim_sema::IntKind::U8) => {
                Some(Type::String)
            }
            _ => None,
        },
        Type::View(elem) | Type::Array { elem, .. } => match method_name {
            "clone" | "clone_in" => Some(if matches!(ty.peel_alias(), Type::View(_)) {
                Type::List(elem.clone())
            } else {
                ty.clone()
            }),
            "utf8" if *elem.peel_alias() == Type::Int(denim_sema::IntKind::U8) => {
                find_owner_method_return(hir, TypeOwner::BuiltinBytes, "utf8")
            }
            "raw_str" if *elem.peel_alias() == Type::Int(denim_sema::IntKind::U8) => {
                Some(Type::String)
            }
            _ => None,
        },
        Type::String => match method_name {
            "clone" | "clone_in" => Some(Type::String),
            _ => find_owner_method_return(hir, TypeOwner::BuiltinString, method_name),
        },
        Type::Int(k) => match method_name {
            "clone" | "clone_in" => Some(Type::Int(*k)),
            _ => find_owner_method_return(hir, TypeOwner::BuiltinInt(*k), method_name),
        },
        Type::Float(k) => match method_name {
            "sqrt" | "abs" | "floor" | "ceil" | "trunc" | "round" | "clone" | "clone_in" => {
                Some(Type::Float(*k))
            }
            "is_nan" | "is_finite" => Some(Type::Bool),
            "to_bits" => Some(Type::Int(k.bits_int_kind())),
            "checked_int" => Some(Type::Option(Box::new(Type::Int(denim_sema::IntKind::Int)))),
            _ => None,
        },
        Type::Result { .. } if matches!(method_name, "is_ok" | "is_err") => Some(Type::Bool),
        _ => None,
    }
}

/// Result type of raw pointer methods and of `as_ptr` / `as_mut_ptr`.
fn raw_ptr_method_return(ty: &Type, method_name: &str) -> Option<Type> {
    let u8_ty = Type::Int(denim_sema::IntKind::U8);
    match (ty, method_name) {
        (Type::List(el) | Type::View(el) | Type::Array { elem: el, .. }, "as_ptr") => {
            Some(Type::RawPtr(el.clone()))
        }
        (Type::List(el) | Type::View(el) | Type::Array { elem: el, .. }, "as_mut_ptr") => {
            Some(Type::RawMutPtr(el.clone()))
        }
        (Type::String, "as_ptr") => Some(Type::RawPtr(Box::new(u8_ty))),
        (Type::RawPtr(el) | Type::RawMutPtr(el), "read") => Some((**el).clone()),
        (Type::RawPtr(el) | Type::RawMutPtr(el), "slice") => Some(Type::View(el.clone())),
        (Type::RawPtr(_) | Type::RawMutPtr(_), "add" | "sub" | "offset") => Some(ty.clone()),
        (Type::RawPtr(_) | Type::RawMutPtr(_), "addr") => Some(Type::Int(denim_sema::IntKind::U64)),
        (Type::RawPtr(el), "as_mut") => Some(Type::RawMutPtr(el.clone())),
        (Type::RawMutPtr(el), "as_const") => Some(Type::RawPtr(el.clone())),
        _ => None,
    }
}

fn find_owner_method_return(hir: &HirModule, owner: TypeOwner, method_name: &str) -> Option<Type> {
    hir.functions
        .iter()
        .find(|f| f.owner == Some(owner) && f.receiver.is_some() && f.name == method_name)
        .map(|f| f.return_type.clone())
}

fn complete_value_members(ctx: &DotCtx<'_>, ty: &Type, prefix: &str) -> Vec<CompletionItem> {
    let mut items = Vec::new();
    collect_value_members_inner(ctx, ty, prefix, true, &mut items);
    items
}

fn collect_value_members_inner(
    ctx: &DotCtx<'_>,
    ty: &Type,
    prefix: &str,
    include_snippets: bool,
    items: &mut Vec<CompletionItem>,
) {
    let ty_str = ty.display(&ctx.names.structs, &ctx.names.enums, &ctx.names.distincts);
    match ty.peel_alias() {
        Type::Struct(sid) => add_struct_members(ctx, *sid, &ty_str, prefix, items),
        Type::Enum(eid) => {
            let external = ctx
                .hir
                .enums
                .get(eid.0)
                .is_some_and(|e| e.pkg.as_deref() != ctx.root_pkg);
            add_owner_instance_methods(
                ctx.target,
                ctx.hir,
                ctx.names,
                TypeOwner::Enum(*eid),
                external,
                prefix,
                items,
            );
            add_clone_members(&ty_str, prefix, items);
        }
        Type::Distinct(did) => {
            let external = ctx
                .hir
                .distincts
                .get(did.0)
                .is_some_and(|d| d.pkg.as_deref() != ctx.root_pkg);
            add_owner_instance_methods(
                ctx.target,
                ctx.hir,
                ctx.names,
                TypeOwner::Distinct(*did),
                external,
                prefix,
                items,
            );
            if let Some(d) = ctx.hir.distincts.get(did.0) {
                collect_value_members_inner(ctx, &d.repr_ty, prefix, include_snippets, items);
            }
        }
        Type::String => add_string_members(prefix, items),
        Type::List(elem) => add_seq_members(SeqKind::List, elem, ctx.names, prefix, items),
        Type::View(elem) => add_seq_members(SeqKind::View, elem, ctx.names, prefix, items),
        Type::Array { elem, len } => {
            add_seq_members(SeqKind::Array(*len), elem, ctx.names, prefix, items);
        }
        Type::Int(kind) => add_int_members(*kind, prefix, items),
        Type::Float(kind) => add_float_members(*kind, prefix, items),
        Type::Bool => {}
        Type::Option(_) => {
            if include_snippets {
                add_option_snippets(ctx, prefix, items);
            }
            add_clone_members(&ty_str, prefix, items);
        }
        Type::Result { ok, err } => {
            if include_snippets {
                add_result_snippets(ctx, ok, err, prefix, items);
            }
            add_static_list(
                &[
                    ("is_ok", "method", "fn is_ok(self) -> bool"),
                    ("is_err", "method", "fn is_err(self) -> bool"),
                ],
                prefix,
                items,
            );
            add_clone_members(&ty_str, prefix, items);
        }
        // Matches when type is `ref`, `Type` is the type inside
        Type::Ref(inner) => {
            add_ref_members(prefix, items);
            collect_value_members_inner(ctx, inner, prefix, false, items);
        }
        Type::Weak(_) => add_static_list(
            &[
                ("upgrade", "method", "fn upgrade(self) -> Option[ref T]"),
                ("clone", "method", "fn clone(self) -> weak T"),
            ],
            prefix,
            items,
        ),
        Type::Atomic(_) => add_static_list(
            &[
                ("load", "method", "fn load(self) -> T"),
                ("store", "method", "fn store(self, value: T)"),
                ("add", "method", "fn add(self, delta: T) -> T"),
                (
                    "compare_exchange",
                    "method",
                    "fn compare_exchange(self, current: T, new: T) -> bool",
                ),
            ],
            prefix,
            items,
        ),
        Type::Lock(_) => add_static_list(
            &[
                ("get", "method", "fn get(self) -> T"),
                ("set", "method", "fn set(self, value: T)"),
                ("replace", "method", "fn replace(self, value: T) -> T"),
            ],
            prefix,
            items,
        ),
        Type::MutPtr(t) => {
            // Apply the same method on the inner value/s of `Type`
            // MutPtr[Option[T]] doesn't work, so include_snippets should be false
            collect_value_members_inner(ctx, t, prefix, false, items);
        }
        // Remember items.len() has been populated, so most reasonably
        // i is much less than items.len() which has been populated
        // but this is not always true
        Type::Ptr(inner) => {
            collect_value_members_inner(ctx, inner, prefix, false, items);
            items.retain(|x| !x.detail.contains("(mut self"));
        }
        Type::RawPtr(inner) => {
            let mut methods: Vec<(&str, &str, &str)> = vec![
                ("cast", "method", "fn cast[U](self) -> RawPtr[U]"),
                ("as_mut", "method", "fn as_mut(self) -> RawMutPtr[T]"),
                ("addr", "method", "fn addr(self) -> u64"),
            ];
            if **inner != Type::Void {
                methods.extend([
                    ("read", "method", "fn read(self) -> T"),
                    ("add", "method", "fn add(self, n: int) -> RawPtr[T]"),
                    ("sub", "method", "fn sub(self, n: int) -> RawPtr[T]"),
                    ("offset", "method", "fn offset(self, n: int) -> RawPtr[T]"),
                    ("slice", "method", "fn slice(self, len: int) -> []T"),
                ]);
            }
            add_static_list(&methods, prefix, items);
        }
        Type::RawMutPtr(inner) => {
            let mut methods: Vec<(&str, &str, &str)> = vec![
                ("cast", "method", "fn cast[U](self) -> RawMutPtr[U]"),
                ("as_const", "method", "fn as_const(self) -> RawPtr[T]"),
                ("addr", "method", "fn addr(self) -> u64"),
            ];
            if **inner != Type::Void {
                methods.extend([
                    ("read", "method", "fn read(self) -> T"),
                    ("write", "method", "fn write(self, own val: T)"),
                    ("add", "method", "fn add(self, n: int) -> RawMutPtr[T]"),
                    ("sub", "method", "fn sub(self, n: int) -> RawMutPtr[T]"),
                    (
                        "offset",
                        "method",
                        "fn offset(self, n: int) -> RawMutPtr[T]",
                    ),
                    ("slice", "method", "fn slice(self, len: int) -> []T"),
                ]);
            }
            add_static_list(&methods, prefix, items);
        }
        _ => {}
    }
}

fn add_struct_members(
    ctx: &DotCtx<'_>,
    sid: denim_sema::StructId,
    ty_str: &str,
    prefix: &str,
    items: &mut Vec<CompletionItem>,
) {
    let Some(s) = ctx.hir.structs.get(sid.0) else {
        return;
    };
    let external = s.pkg.as_deref() != ctx.root_pkg;
    let origin = external
        .then(|| hir_pkg_display_name(ctx.target, s.pkg.as_deref()))
        .flatten();
    for f in &s.fields {
        if (!external || f.vis == Visibility::Pub) && matches_prefix(&f.name, prefix) {
            items.push(CompletionItem::plain(
                f.name.clone(),
                "field",
                format_detail_with_origin(
                    f.ty.display(&ctx.names.structs, &ctx.names.enums, &ctx.names.distincts),
                    origin.as_deref(),
                ),
                doc_comment_at_span(&ctx.target.source_map, f.span.start),
                format!("0_{}", f.name),
            ));
        }
    }
    add_owner_instance_methods(
        ctx.target,
        ctx.hir,
        ctx.names,
        TypeOwner::Struct(sid),
        external,
        prefix,
        items,
    );
    if !s.is_cursor {
        add_clone_members(ty_str, prefix, items);
    }
}

fn add_owner_instance_methods(
    target: &LoadedTarget,
    hir: &HirModule,
    names: &TypeNames,
    owner: TypeOwner,
    external: bool,
    prefix: &str,
    items: &mut Vec<CompletionItem>,
) {
    let mut seen: HashSet<String> = HashSet::new();
    for f in &hir.functions {
        if f.owner == Some(owner)
            && f.receiver.is_some()
            && f.instantiated_from.is_none()
            && (!external || f.vis == Visibility::Pub)
            && matches_prefix(&f.name, prefix)
            && seen.insert(f.name.clone())
        {
            let origin = external
                .then(|| hir_pkg_display_name(target, f.pkg.as_deref()))
                .flatten();
            items.push(CompletionItem {
                label: f.name.clone(),
                kind: "method",
                detail: format_detail_with_origin(format_hir_fn_sig(f, names), origin.as_deref()),
                doc: doc_comment_at_span(&target.source_map, f.span.start),
                sort_text: format!("1_{}", f.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    let tmpl_info = match owner {
        TypeOwner::Struct(sid) => hir.structs.get(sid.0).and_then(|s| {
            s.template.as_ref().map(|(tid, args)| {
                let tps = &hir.structs[tid.0].type_params;
                let subst: Vec<(denim_sema::TypeParamId, Type)> = tps
                    .iter()
                    .zip(args.iter())
                    .map(|(&tp, ty)| (tp, ty.clone()))
                    .collect();
                (TypeOwner::Struct(*tid), subst)
            })
        }),
        TypeOwner::Enum(eid) => hir.enums.get(eid.0).and_then(|e| {
            e.template.as_ref().map(|(tid, args)| {
                let tps = &hir.enums[tid.0].type_params;
                let subst: Vec<(denim_sema::TypeParamId, Type)> = tps
                    .iter()
                    .zip(args.iter())
                    .map(|(&tp, ty)| (tp, ty.clone()))
                    .collect();
                (TypeOwner::Enum(*tid), subst)
            })
        }),
        _ => None,
    };
    if let Some((tmpl_owner, subst)) = tmpl_info {
        for f in &hir.functions {
            if f.owner == Some(tmpl_owner)
                && f.receiver.is_some()
                && (!external || f.vis == Visibility::Pub)
                && matches_prefix(&f.name, prefix)
                && seen.insert(f.name.clone())
            {
                let origin = external
                    .then(|| hir_pkg_display_name(target, f.pkg.as_deref()))
                    .flatten();
                items.push(CompletionItem {
                    label: f.name.clone(),
                    kind: "method",
                    detail: format_detail_with_origin(
                        format_hir_fn_sig_subst(f, hir, names, &subst),
                        origin.as_deref(),
                    ),
                    doc: doc_comment_at_span(&target.source_map, f.span.start),
                    sort_text: format!("1_{}", f.name),
                    snippet: None,
                    replace_start: None,
                    import: None,
                });
            }
        }
    }
}

fn add_string_members(prefix: &str, items: &mut Vec<CompletionItem>) {
    add_static_list(
        &[
            ("len", "field", "int"),
            ("as_ptr", "method", "fn as_ptr(self) -> RawPtr[u8]"),
            ("clone", "method", "fn clone(self) -> string"),
            (
                "try_clone",
                "method",
                "fn try_clone(self) -> Result[string, AllocError]",
            ),
            (
                "clone_in",
                "method",
                "fn clone_in(self, alloc: Alloc) -> string",
            ),
            (
                "try_clone_in",
                "method",
                "fn try_clone_in(self, alloc: Alloc) -> Result[string, AllocError]",
            ),
        ],
        prefix,
        items,
    );
    let core_src = StdPkg::Core.source();
    let parsed = denim_syntax::parse(core_src);
    for item in &parsed.file.items {
        if let Some((target, methods)) = item.type_methods()
            && target.name == "string"
        {
            for m in methods {
                if m.vis == Visibility::Pub && matches_prefix(&m.name.name, prefix) {
                    items.push(CompletionItem {
                        label: m.name.name.clone(),
                        kind: "method",
                        detail: format_ast_fn_sig(m),
                        doc: doc_comment_above(core_src, m.span.start),
                        sort_text: format!("1_{}", m.name.name),
                        snippet: None,
                        replace_start: None,
                        import: None,
                    });
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
enum SeqKind {
    List,
    View,
    Array(usize),
}

fn add_clone_members(ret_ty: &str, prefix: &str, items: &mut Vec<CompletionItem>) {
    let entries = [
        ("clone", format!("fn clone(self) -> {ret_ty}")),
        (
            "try_clone",
            format!("fn try_clone(self) -> Result[{ret_ty}, AllocError]"),
        ),
        (
            "clone_in",
            format!("fn clone_in(self, alloc: Alloc) -> {ret_ty}"),
        ),
        (
            "try_clone_in",
            format!("fn try_clone_in(self, alloc: Alloc) -> Result[{ret_ty}, AllocError]"),
        ),
    ];
    for (label, detail) in entries {
        if matches_prefix(label, prefix) {
            items.push(CompletionItem::plain(
                label,
                "method",
                detail,
                None,
                format!("2_{label}"),
            ));
        }
    }
}

fn add_seq_members(
    kind: SeqKind,
    elem: &Type,
    names: &TypeNames,
    prefix: &str,
    items: &mut Vec<CompletionItem>,
) {
    let elem_s = elem.display(&names.structs, &names.enums, &names.distincts);
    add_static_list(&[("len", "field", "int")], prefix, items);
    let ptr_entries = [
        ("as_ptr", format!("fn as_ptr(self) -> RawPtr[{elem_s}]")),
        (
            "as_mut_ptr",
            format!("fn as_mut_ptr(mut self) -> RawMutPtr[{elem_s}]"),
        ),
    ];
    for (label, detail) in &ptr_entries {
        add_static_list(&[(label, "method", detail.as_str())], prefix, items);
    }
    if matches!(kind, SeqKind::List | SeqKind::View) {
        add_static_list(
            &[("swap", "method", "fn swap(mut self, i: int, j: int)")],
            prefix,
            items,
        );
    }
    match kind {
        SeqKind::List => add_list_members(&elem_s, prefix, items),
        SeqKind::View => {
            let list_ty = format!("[..]{elem_s}");
            add_clone_members(&list_ty, prefix, items);
        }
        SeqKind::Array(len) => {
            let arr_ty = format!("[{len}]{elem_s}");
            add_clone_members(&arr_ty, prefix, items);
        }
    }
    if *elem.peel_alias() == Type::Int(denim_sema::IntKind::U8) {
        add_static_list(
            &[
                (
                    "utf8",
                    "method",
                    "fn utf8(self) -> Result[string, utf8.Error]",
                ),
                ("raw_str", "method", "fn raw_str(self) -> string"),
            ],
            prefix,
            items,
        );
    }
}

fn add_list_members(elem_s: &str, prefix: &str, items: &mut Vec<CompletionItem>) {
    let list_ty = format!("[..]{elem_s}");
    let entries = [
        ("cap", "field", "int".to_string()),
        (
            "push",
            "method",
            format!("fn push(mut self, value: {elem_s})"),
        ),
        (
            "try_push",
            "method",
            format!("fn try_push(mut self, value: {elem_s}) -> Result[void, AllocError]"),
        ),
        (
            "insert",
            "method",
            format!("fn insert(mut self, i: int, value: {elem_s})"),
        ),
        (
            "try_insert",
            "method",
            format!("fn try_insert(mut self, i: int, value: {elem_s}) -> Result[void, AllocError]"),
        ),
        (
            "append",
            "method",
            format!("fn append(mut self, items: []{elem_s})"),
        ),
        (
            "try_append",
            "method",
            format!("fn try_append(mut self, items: []{elem_s}) -> Result[void, AllocError]"),
        ),
        (
            "pop",
            "method",
            format!("fn pop(mut self) -> Option[{elem_s}]"),
        ),
        ("clear", "method", "fn clear(mut self)".to_string()),
        (
            "truncate",
            "method",
            "fn truncate(mut self, new_len: int)".to_string(),
        ),
        (
            "reserve",
            "method",
            "fn reserve(mut self, cap: int)".to_string(),
        ),
        (
            "try_reserve",
            "method",
            "fn try_reserve(mut self, cap: int) -> Result[void, AllocError]".to_string(),
        ),
    ];
    for (label, item_kind, detail) in entries {
        if matches_prefix(label, prefix) {
            items.push(CompletionItem::plain(
                label,
                item_kind,
                detail,
                None,
                format!("1_{label}"),
            ));
        }
    }
    add_clone_members(&list_ty, prefix, items);
}

fn add_int_members(kind: denim_sema::IntKind, prefix: &str, items: &mut Vec<CompletionItem>) {
    let type_name = kind.name();
    let core_src = StdPkg::Core.source();
    let parsed = denim_syntax::parse(core_src);
    for item in &parsed.file.items {
        if let Some((target, methods)) = item.type_methods()
            && target.name == type_name
        {
            for m in methods {
                if m.vis == Visibility::Pub && matches_prefix(&m.name.name, prefix) {
                    items.push(CompletionItem::plain(
                        m.name.name.clone(),
                        "method",
                        format_ast_fn_sig(m),
                        doc_comment_above(core_src, m.span.start),
                        format!("1_{}", m.name.name),
                    ));
                }
            }
        }
    }
}

fn add_float_members(kind: denim_sema::FloatKind, prefix: &str, items: &mut Vec<CompletionItem>) {
    let f = kind.name();
    let bits = kind.bits_int_kind().name();
    let entries = [
        ("sqrt", format!("fn sqrt(self) -> {f}")),
        ("abs", format!("fn abs(self) -> {f}")),
        ("floor", format!("fn floor(self) -> {f}")),
        ("ceil", format!("fn ceil(self) -> {f}")),
        ("trunc", format!("fn trunc(self) -> {f}")),
        ("round", format!("fn round(self) -> {f}")),
        ("is_nan", "fn is_nan(self) -> bool".to_string()),
        ("is_finite", "fn is_finite(self) -> bool".to_string()),
        ("to_bits", format!("fn to_bits(self) -> {bits}")),
        (
            "checked_int",
            "fn checked_int(self) -> Option[int]".to_string(),
        ),
    ];
    for (label, detail) in entries {
        if matches_prefix(label, prefix) {
            items.push(CompletionItem::plain(
                label,
                "method",
                detail,
                None,
                format!("1_{label}"),
            ));
        }
    }
}

fn add_option_snippets(ctx: &DotCtx<'_>, prefix: &str, items: &mut Vec<CompletionItem>) {
    let recv = ctx.recv;
    if matches_prefix("or", prefix) {
        items.push(CompletionItem::snippet_item(
            "or",
            format!("{recv} or default"),
            format!("{recv} or $0"),
            ctx.replace_start,
            "0_or",
        ));
    }
    if matches_prefix("if", prefix) {
        items.push(CompletionItem::snippet_item(
            "if",
            format!("if v := {recv} {{ }}"),
            format!("if ${{1:v}} := {recv} {{\n    $0\n}}"),
            ctx.replace_start,
            "0_if",
        ));
    }
    if matches_prefix("switch", prefix) {
        items.push(CompletionItem::snippet_item(
            "switch",
            format!("switch {recv} {{ case Some(v): ... case None: ... }}"),
            format!("switch {recv} {{\n    case Some(${{1:v}}):\n        $0\n    case None:\n}}"),
            ctx.replace_start,
            "0_switch",
        ));
    }
    let can_try = ctx
        .enclosing_fn
        .is_some_and(|f| matches!(f.return_type.peel_alias(), Type::Option(_)));
    if can_try && matches_prefix("?", prefix) {
        items.push(CompletionItem::snippet_item(
            "?",
            format!("{recv}?"),
            format!("{recv}?"),
            ctx.replace_start,
            "0_?",
        ));
    }
}

fn add_result_snippets(
    ctx: &DotCtx<'_>,
    ok: &Type,
    err: &Type,
    prefix: &str,
    items: &mut Vec<CompletionItem>,
) {
    let recv = ctx.recv;
    let is_void_ok = *ok.peel_alias() == Type::Void;
    if matches_prefix("or", prefix) {
        let (detail, snippet) = if is_void_ok {
            (
                format!("{recv} or e {{ }}"),
                format!("{recv} or ${{1:e}} {{\n    $0\n}}"),
            )
        } else {
            (format!("{recv} or default"), format!("{recv} or $0"))
        };
        items.push(CompletionItem::snippet_item(
            "or",
            detail,
            snippet,
            ctx.replace_start,
            "0_or",
        ));
    }
    if matches_prefix("switch", prefix) {
        let (detail, snippet) = if is_void_ok {
            (
                format!("switch {recv} {{ case Ok(): ... case Err(e): ... }}"),
                format!(
                    "switch {recv} {{\n    case Ok():\n        $0\n    case Err(${{1:e}}):\n}}"
                ),
            )
        } else {
            (
                format!("switch {recv} {{ case Ok(v): ... case Err(e): ... }}"),
                format!(
                    "switch {recv} {{\n    case Ok(${{1:v}}):\n        $0\n    case Err(${{2:e}}):\n}}"
                ),
            )
        };
        items.push(CompletionItem::snippet_item(
            "switch",
            detail,
            snippet,
            ctx.replace_start,
            "0_switch",
        ));
    }
    if can_propagate_result_err(ctx.hir, ctx.enclosing_fn, err) && matches_prefix("?", prefix) {
        items.push(CompletionItem::snippet_item(
            "?",
            format!("{recv}?"),
            format!("{recv}?"),
            ctx.replace_start,
            "0_?",
        ));
    }
}

fn can_propagate_result_err(hir: &HirModule, enclosing_fn: Option<&HirFn>, err_ty: &Type) -> bool {
    let Some(func) = enclosing_fn else {
        return false;
    };
    let Type::Result { err: fn_err, .. } = func.return_type.peel_alias() else {
        return false;
    };
    if fn_err.as_ref() == err_ty {
        return true;
    }
    let Type::Enum(eid) = fn_err.peel_alias() else {
        return false;
    };
    let Some(edef) = hir.enums.get(eid.0) else {
        return false;
    };
    if edef.is_error_set {
        return true;
    }
    let wrapping = edef
        .variants
        .iter()
        .filter(|v| v.fields.len() == 1 && v.fields[0].ty == *err_ty)
        .count();
    wrapping == 1
}

fn add_ref_members(prefix: &str, items: &mut Vec<CompletionItem>) {
    add_static_list(
        &[
            ("clone", "method", "fn clone(self) -> ref T"),
            ("downgrade", "method", "fn downgrade(self) -> weak T"),
            ("make_mut", "method", "fn make_mut(self) -> T"),
            (
                "clone_in",
                "method",
                "fn clone_in(self, alloc: Alloc) -> ref T",
            ),
        ],
        prefix,
        items,
    );
}

fn add_static_list(
    entries: &[(&str, &'static str, &str)],
    prefix: &str,
    items: &mut Vec<CompletionItem>,
) {
    for (label, kind, detail) in entries {
        if matches_prefix(label, prefix) {
            items.push(CompletionItem {
                label: (*label).to_string(),
                kind,
                detail: (*detail).to_string(),
                doc: None,
                sort_text: format!("1_{label}"),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
}

fn add_local_items(
    func: &HirFn,
    cursor_offset: usize,
    names: &TypeNames,
    prefix: &str,
    items: &mut Vec<CompletionItem>,
) {
    for p in &func.params {
        if !p.name.starts_with('_') && matches_prefix(&p.name, prefix) {
            items.push(CompletionItem {
                label: p.name.clone(),
                kind: "variable",
                detail: p.ty.display(&names.structs, &names.enums, &names.distincts),
                doc: None,
                sort_text: format!("0_{}", p.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    for loc in &func.locals {
        if loc.span.start <= cursor_offset
            && !loc.name.starts_with('_')
            && matches_prefix(&loc.name, prefix)
        {
            items.push(CompletionItem {
                label: loc.name.clone(),
                kind: "variable",
                detail: loc
                    .ty
                    .display(&names.structs, &names.enums, &names.distincts),
                doc: None,
                sort_text: format!("0_{}", loc.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
}

fn add_import_alias_items(
    target: &LoadedTarget,
    imports: &HashMap<String, ImportedPkg>,
    prefix: &str,
    items: &mut Vec<CompletionItem>,
) {
    for (alias, imp) in imports {
        if matches_prefix(alias, prefix) {
            let detail = match imp {
                ImportedPkg::Std(p) => format!("std.{}", p.name()),
                ImportedPkg::Dep(d) => format!("package {}", resolve_dep_pkg_name(target, d)),
            };
            items.push(CompletionItem {
                label: alias.clone(),
                kind: "module",
                detail,
                doc: None,
                sort_text: format!("1_{alias}"),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
}

fn add_root_pkg_items(
    target: &LoadedTarget,
    hir: &HirModule,
    names: &TypeNames,
    root_pkg: Option<&str>,
    prefix: &str,
    items: &mut Vec<CompletionItem>,
) {
    for f in &hir.functions {
        if f.pkg.as_deref() == root_pkg && f.owner.is_none() && matches_prefix(&f.name, prefix) {
            items.push(CompletionItem {
                label: f.name.clone(),
                kind: "fn",
                detail: format_hir_fn_sig(f, names),
                doc: doc_comment_at_span(&target.source_map, f.span.start),
                sort_text: format!("2_{}", f.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    for s in &hir.structs {
        if s.pkg.as_deref() == root_pkg && matches_prefix(&s.name, prefix) {
            items.push(CompletionItem {
                label: s.name.clone(),
                kind: "struct",
                detail: format!("struct {}", s.name),
                doc: doc_comment_at_span(&target.source_map, s.span.start),
                sort_text: format!("2_{}", s.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    for e in &hir.enums {
        if e.pkg.as_deref() == root_pkg && !e.is_error_set && matches_prefix(&e.name, prefix) {
            items.push(CompletionItem {
                label: e.name.clone(),
                kind: "enum",
                detail: format!("enum {}", e.name),
                doc: doc_comment_at_span(&target.source_map, e.span.start),
                sort_text: format!("2_{}", e.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    for c in &hir.consts {
        if c.pkg.as_deref() == root_pkg && matches_prefix(&c.name, prefix) {
            items.push(CompletionItem {
                label: c.name.clone(),
                kind: "const",
                detail: c.ty.display(&names.structs, &names.enums, &names.distincts),
                doc: doc_comment_at_span(&target.source_map, c.span.start),
                sort_text: format!("2_{}", c.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    for g in &hir.globals {
        if g.pkg.as_deref() == root_pkg && matches_prefix(&g.name, prefix) {
            items.push(CompletionItem {
                label: g.name.clone(),
                kind: "global",
                detail: g.ty.display(&names.structs, &names.enums, &names.distincts),
                doc: doc_comment_at_span(&target.source_map, g.span.start),
                sort_text: format!("2_{}", g.name),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    for pkg in &target.packages {
        if !pkg.is_root {
            continue;
        }
        for file in &pkg.files {
            for item in &file.items {
                if let Item::Type(d) = item
                    && matches_prefix(&d.name.name, prefix)
                {
                    items.push(CompletionItem {
                        label: d.name.name.clone(),
                        kind: "type",
                        detail: format!("type {}", d.name.name),
                        doc: doc_comment_at_span(&target.source_map, d.span.start),
                        sort_text: format!("2_{}", d.name.name),
                        snippet: None,
                        replace_start: None,
                        import: None,
                    });
                }
            }
        }
    }
}

const META_PRIMITIVE_TYPES: &[&str] = &[
    "int", "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "w8", "w16", "w32", "w64", "f32",
    "f64", "bool", "string", "void", "never",
];

const META_BUILTIN_TYPES: &[&str] = &[
    "c_char",
    "c_int",
    "c_uint",
    "c_long",
    "c_ulong",
    "c_size",
    "c_ssize",
    "Option",
    "Result",
    "Ptr",
    "MutPtr",
    "RawPtr",
    "RawMutPtr",
    "ref",
    "weak",
    "Atomic",
    "Lock",
    "Slot",
    "Alloc",
    "AllocError",
    "Fs",
    "Net",
    "Proc",
    "Vars",
    "Clock",
    "Random",
    "Key",
    "Ordered",
    "Int",
];

const META_BUILTIN_FNS: &[(&str, &str, &str)] = &[
    ("print", "fn", "fn print(value: string)"),
    ("eprint", "fn", "fn eprint(value: string)"),
    ("panic", "fn", "fn panic(msg: string) -> never"),
    ("assert", "fn", "assert(cond: bool)"),
    ("Ptr", "fn", "Ptr(value: T) -> Ptr[T]"),
    ("MutPtr", "fn", "MutPtr(mut value: T) -> MutPtr[T]"),
    ("RawPtr", "fn", "RawPtr(value: T) -> RawPtr[T]"),
    ("RawMutPtr", "fn", "RawMutPtr(mut value: T) -> RawMutPtr[T]"),
    ("size_of", "fn", "size_of[T]() -> int"),
    ("align_of", "fn", "align_of[T]() -> int"),
    ("Some", "fn", "Some(value: T) -> Option[T]"),
    ("None", "enum_member", "Option[T]"),
    ("Ok", "fn", "Ok(value: T) -> Result[T, E]"),
    ("Err", "fn", "Err(err: E) -> Result[T, E]"),
];

const META_KEYWORDS: &[&str] = &[
    "fn", "struct", "enum", "concept", "const", "type", "use", "pub", "mut", "own", "if", "then",
    "else", "for", "in", "switch", "case", "default", "or", "return", "break", "continue", "with",
    "defer", "test", "true", "false", "self", "unsafe", "distinct",
];

fn add_std_core_prelude_items(prefix: &str, items: &mut Vec<CompletionItem>) {
    let src = StdPkg::Core.source();
    let parsed = denim_syntax::parse(src);
    for mut item in collect_pub_ast_members(&parsed.file, "std.core", prefix, &|off| {
        doc_comment_above(src, off)
    }) {
        item.sort_text = format!("3_{}", item.label);
        items.push(item);
    }
}

/// Emits compiler metadata JSON for `denim check --json --meta` so editors and
/// language servers stay in sync with keywords, builtins, and `std.core` prelude items.
#[must_use]
pub fn run_meta_json() -> String {
    let mut builtin_types: Vec<String> = META_BUILTIN_TYPES
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    let mut builtin_fns: Vec<String> = META_BUILTIN_FNS
        .iter()
        .filter(|(label, kind, _)| {
            *kind == "fn"
                && !matches!(*label, "Some" | "Ok" | "Err")
                && !META_BUILTIN_TYPES.contains(label)
        })
        .map(|(label, _, _)| (*label).to_string())
        .collect();

    let core_src = StdPkg::Core.source();
    let parsed = denim_syntax::parse(core_src);
    for item in &parsed.file.items {
        match item {
            Item::Struct(d) if d.vis == Visibility::Pub => {
                if !builtin_types.iter().any(|x| x == &d.name.name) {
                    builtin_types.push(d.name.name.clone());
                }
            }
            Item::Enum(d) if d.vis == Visibility::Pub => {
                if !builtin_types.iter().any(|x| x == &d.name.name) {
                    builtin_types.push(d.name.name.clone());
                }
            }
            Item::Type(d) if d.vis == Visibility::Pub => {
                if !builtin_types.iter().any(|x| x == &d.name.name) {
                    builtin_types.push(d.name.name.clone());
                }
            }
            Item::Fn(d)
                if d.vis == Visibility::Pub && !builtin_fns.iter().any(|x| x == &d.name.name) =>
            {
                builtin_fns.push(d.name.name.clone());
            }
            _ => {}
        }
    }

    let mut out = String::from("{\"version\":1,\"keywords\":");
    push_json_str_array(&mut out, META_KEYWORDS);
    out.push_str(",\"primitiveTypes\":");
    push_json_str_array(&mut out, META_PRIMITIVE_TYPES);
    out.push_str(",\"builtinTypes\":");
    push_json_string_array(&mut out, &builtin_types);
    out.push_str(",\"builtinFns\":");
    push_json_string_array(&mut out, &builtin_fns);
    out.push_str("}\n");
    out
}

fn push_json_str_array(out: &mut String, items: &[&str]) {
    out.push('[');
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, s);
    }
    out.push(']');
}

fn push_json_string_array(out: &mut String, items: &[String]) {
    out.push('[');
    for (i, s) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(out, s);
    }
    out.push(']');
}

fn add_builtins_and_keywords(prefix: &str, items: &mut Vec<CompletionItem>) {
    for (label, kind, detail) in META_BUILTIN_FNS {
        if matches_prefix(label, prefix) {
            items.push(CompletionItem {
                label: (*label).to_string(),
                kind,
                detail: (*detail).to_string(),
                doc: None,
                sort_text: format!("3_{label}"),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    for ty in META_PRIMITIVE_TYPES.iter().chain(META_BUILTIN_TYPES.iter()) {
        if matches_prefix(ty, prefix) {
            items.push(CompletionItem {
                label: (*ty).to_string(),
                kind: "type",
                detail: "builtin type".to_string(),
                doc: None,
                sort_text: format!("4_{ty}"),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
    for kw in META_KEYWORDS {
        if matches_prefix(kw, prefix) {
            items.push(CompletionItem {
                label: (*kw).to_string(),
                kind: "keyword",
                detail: "keyword".to_string(),
                doc: None,
                sort_text: format!("5_{kw}"),
                snippet: None,
                replace_start: None,
                import: None,
            });
        }
    }
}

fn format_detail_with_origin(base: String, origin: Option<&str>) -> String {
    match origin {
        Some(pkg) if !pkg.is_empty() => format!("{base} · {pkg}"),
        _ => base,
    }
}

fn resolve_dep_pkg_name<'a>(target: &'a LoadedTarget, alias: &'a str) -> &'a str {
    target
        .packages
        .iter()
        .find(|p| p.is_root)
        .and_then(|r| r.deps.get(alias))
        .map_or(alias, String::as_str)
}

fn hir_pkg_display_name(target: &LoadedTarget, hir_pkg: Option<&str>) -> Option<String> {
    let raw = hir_pkg?;
    if let Some(std_sub) = raw.strip_prefix("std_")
        && StdPkg::from_name(std_sub).is_some()
    {
        return Some(format!("std.{std_sub}"));
    }
    for pkg in &target.packages {
        if let Some(name) = pkg.name.as_deref()
            && denim_sema::sanitize_pkg_c_prefix(name) == raw
        {
            return Some(name.to_string());
        }
    }
    None
}

fn subst_type_for_display(
    ty: &Type,
    hir: &HirModule,
    subst: &[(denim_sema::TypeParamId, Type)],
) -> Type {
    match ty {
        Type::TypeParam { id, .. } => subst
            .iter()
            .find_map(|(k, v)| (*k == *id).then(|| v.clone()))
            .unwrap_or_else(|| ty.clone()),
        Type::Array { elem, len } => Type::Array {
            elem: Box::new(subst_type_for_display(elem, hir, subst)),
            len: *len,
        },
        Type::View(e) => Type::View(Box::new(subst_type_for_display(e, hir, subst))),
        Type::List(e) => Type::List(Box::new(subst_type_for_display(e, hir, subst))),
        Type::Option(e) => Type::Option(Box::new(subst_type_for_display(e, hir, subst))),
        Type::Ref(e) => Type::Ref(Box::new(subst_type_for_display(e, hir, subst))),
        Type::Weak(e) => Type::Weak(Box::new(subst_type_for_display(e, hir, subst))),
        Type::Atomic(e) => Type::Atomic(Box::new(subst_type_for_display(e, hir, subst))),
        Type::Lock(e) => Type::Lock(Box::new(subst_type_for_display(e, hir, subst))),
        Type::Result { ok, err } => Type::Result {
            ok: Box::new(subst_type_for_display(ok, hir, subst)),
            err: Box::new(subst_type_for_display(err, hir, subst)),
        },
        Type::Fn {
            is_mut,
            params,
            ret,
        } => Type::Fn {
            is_mut: *is_mut,
            params: params
                .iter()
                .map(|p| denim_sema::FnParamType {
                    mode: p.mode,
                    ty: subst_type_for_display(&p.ty, hir, subst),
                })
                .collect(),
            ret: Box::new(subst_type_for_display(ret, hir, subst)),
        },
        Type::Struct(sid) => {
            if let Some(s) = hir.structs.get(sid.0)
                && let Some((tid, args)) = &s.template
            {
                let new_args: Vec<Type> = args
                    .iter()
                    .map(|a| subst_type_for_display(a, hir, subst))
                    .collect();
                if let Some(inst) = hir
                    .structs
                    .iter()
                    .find(|cand| cand.template.as_ref() == Some(&(*tid, new_args.clone())))
                {
                    return Type::Struct(inst.id);
                }
            }
            ty.clone()
        }
        Type::Enum(eid) => {
            if let Some(e) = hir.enums.get(eid.0)
                && let Some((tid, args)) = &e.template
            {
                let new_args: Vec<Type> = args
                    .iter()
                    .map(|a| subst_type_for_display(a, hir, subst))
                    .collect();
                if let Some(inst) = hir
                    .enums
                    .iter()
                    .find(|cand| cand.template.as_ref() == Some(&(*tid, new_args.clone())))
                {
                    return Type::Enum(inst.id);
                }
            }
            ty.clone()
        }
        _ => ty.clone(),
    }
}

/// `unsafe ` in front of the signature of an `unsafe fn`.
fn unsafe_prefix(is_unsafe: bool) -> &'static str {
    if is_unsafe { "unsafe " } else { "" }
}

fn format_hir_fn_sig_subst(
    f: &HirFn,
    hir: &HirModule,
    names: &TypeNames,
    subst: &[(denim_sema::TypeParamId, Type)],
) -> String {
    let unsafety = unsafe_prefix(f.is_unsafe);
    let mut parts = Vec::new();
    if let Some(recv) = f.receiver {
        parts.push(match recv.mode {
            ParamMode::Read => "self".to_string(),
            ParamMode::Mut => "mut self".to_string(),
            ParamMode::Own => "own self".to_string(),
        });
    }
    for p in &f.params {
        let mode = match p.mode {
            denim_sema::ParamMode::Read => "",
            denim_sema::ParamMode::Mut => "mut ",
            denim_sema::ParamMode::Own => "own ",
        };
        let ty = subst_type_for_display(&p.ty, hir, subst);
        parts.push(format!(
            "{mode}{}: {}",
            p.name,
            ty.display(&names.structs, &names.enums, &names.distincts)
        ));
    }
    let ret_ty = subst_type_for_display(&f.return_type, hir, subst);
    if matches!(ret_ty.peel_alias(), Type::Void) {
        format!("{unsafety}fn {}({})", f.name, parts.join(", "))
    } else {
        format!(
            "{unsafety}fn {}({}) -> {}",
            f.name,
            parts.join(", "),
            ret_ty.display(&names.structs, &names.enums, &names.distincts)
        )
    }
}

fn format_hir_fn_sig(f: &HirFn, names: &TypeNames) -> String {
    let unsafety = unsafe_prefix(f.is_unsafe);
    let mut parts = Vec::new();
    if let Some(recv) = f.receiver {
        parts.push(match recv.mode {
            ParamMode::Read => "self".to_string(),
            ParamMode::Mut => "mut self".to_string(),
            ParamMode::Own => "own self".to_string(),
        });
    }
    for p in &f.params {
        let mode = match p.mode {
            denim_sema::ParamMode::Read => "",
            denim_sema::ParamMode::Mut => "mut ",
            denim_sema::ParamMode::Own => "own ",
        };
        parts.push(format!(
            "{mode}{}: {}",
            p.name,
            p.ty.display(&names.structs, &names.enums, &names.distincts)
        ));
    }
    if matches!(f.return_type.peel_alias(), Type::Void) {
        format!("{unsafety}fn {}({})", f.name, parts.join(", "))
    } else {
        format!(
            "{unsafety}fn {}({}) -> {}",
            f.name,
            parts.join(", "),
            f.return_type
                .display(&names.structs, &names.enums, &names.distincts)
        )
    }
}

fn format_ast_fn_sig(decl: &denim_syntax::ast::FnDecl) -> String {
    let unsafety = unsafe_prefix(decl.is_unsafe);
    let name = &decl.name.name;
    let ps: Vec<String> = decl
        .params
        .iter()
        .map(|p| {
            let mode = match p.mode {
                denim_sema::ParamMode::Read => "",
                denim_sema::ParamMode::Mut => "mut ",
                denim_sema::ParamMode::Own => "own ",
            };
            format!("{mode}{}: {}", p.name.name, format_type_expr(&p.ty))
        })
        .collect();
    match &decl.return_type {
        Some(r) => format!(
            "{unsafety}fn {name}({}) -> {}",
            ps.join(", "),
            format_type_expr(r)
        ),
        None => format!("{unsafety}fn {name}({})", ps.join(", ")),
    }
}

fn format_type_expr(ty: &TypeExpr) -> String {
    use denim_syntax::ast::TypeKind;
    match &ty.kind {
        TypeKind::Named(id) => id.name.clone(),
        TypeKind::Qualified(q) => format!("{}.{}", q.pkg.name, q.name.name),
        TypeKind::Generic(g) => {
            let rendered: Vec<String> = g.args.iter().map(format_type_expr).collect();
            format!("{}[{}]", g.name.name, rendered.join(", "))
        }
        TypeKind::View { elem } => format!("[]{}", format_type_expr(elem)),
        TypeKind::List { elem } => format!("[..]{}", format_type_expr(elem)),
        TypeKind::Array { elem, .. } => format!("[_]{}", format_type_expr(elem)),
        TypeKind::Ref { inner } => format!("ref {}", format_type_expr(inner)),
        TypeKind::Weak { inner } => format!("weak {}", format_type_expr(inner)),
        TypeKind::Ruled { base, .. } => format_type_expr(base),
        TypeKind::Fn(_) => "fn(...)".to_string(),
    }
}

fn dedupe_and_sort(mut items: Vec<CompletionItem>) -> Vec<CompletionItem> {
    items.sort_by(|a, b| a.sort_text.cmp(&b.sort_text).then(a.label.cmp(&b.label)));
    let mut seen = HashSet::new();
    items.retain(|item| seen.insert(item.label.clone()));
    items
}

fn render_items_json(items: &[CompletionItem]) -> String {
    let mut out = String::new();
    out.push_str("{\"version\":1,\"items\":[");
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        out.push_str("{\"label\":");
        push_json_str(&mut out, &item.label);
        let _ = write!(out, ",\"kind\":\"{}\",\"detail\":", item.kind);
        push_json_str(&mut out, &item.detail);
        if let Some(doc) = &item.doc {
            out.push_str(",\"doc\":");
            push_json_str(&mut out, doc);
        }
        out.push_str(",\"sortText\":");
        push_json_str(&mut out, &item.sort_text);
        if let Some(snippet) = &item.snippet {
            out.push_str(",\"snippet\":");
            push_json_str(&mut out, snippet);
        }
        if let Some(col) = item.replace_start {
            let _ = write!(out, ",\"replaceStart\":{col}");
        }
        if let Some(import) = &item.import {
            out.push_str(",\"import\":");
            push_json_str(&mut out, import);
        }
        out.push('}');
    }
    out.push_str("]}\n");
    out
}
