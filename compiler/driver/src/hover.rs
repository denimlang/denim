//! Compiler-backed hover for `denim check --json --hover <line>:<col>`.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::path::Path;

use denim_prove::{PlaceBaseKey, PlaceKey};
use denim_sema::hir::{
    HirClosure, HirEnum, HirEnumVariant, HirExpr, HirExprKind, HirField, HirFn, HirLocal,
    HirModule, HirParam, HirStruct,
};
use denim_sema::hir_walk::{walk_block_exprs, walk_expr};
use denim_sema::{FnId, LocalId, ParamMode, StdPkg, Type, TypeOwner, Visibility};
use denim_syntax::ast::{
    ConstDecl, EnumDecl, EnumVariant, FnDecl, GlobalDecl, Item, Param, SourceFile, StructDecl,
    StructField, TypeDecl, TypeExpr, TypeKind, UseDecl,
};
use denim_syntax::render::byte_pos_to_line_col;
use denim_syntax::{SourceMap, Span, TokenKind};

use crate::definition::{
    exact_cursor_offset, find_entry_start, find_std_value_intrinsic_at_cursor, lookup_def_entry,
};
use crate::json_out::push_json_str;
use crate::package_file::{find_package_use, package_doc, package_file};
use crate::report::collect_hover_known_facts;
use crate::target::{LoadedTarget, load_target, load_target_with_stdin};
use crate::verbose::{StageLog, measure};

struct HoverRange {
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
}

struct HoverInfo {
    code: String,
    doc: Option<String>,
    package: Option<String>,
    facts: Vec<String>,
    /// Concepts the hovered type or method meets, and whether the type claims them.
    concepts: Vec<(String, bool)>,
    range: HoverRange,
}

enum HoverFactsTarget {
    Local {
        fn_id: FnId,
        local: LocalId,
        name: String,
        probe_span: Span,
    },
    SelfVal {
        fn_id: FnId,
        probe_span: Span,
    },
    LocalField {
        fn_id: FnId,
        local: LocalId,
        field_idx: usize,
        name: String,
        probe_span: Span,
    },
    SelfField {
        fn_id: FnId,
        field_idx: usize,
        name: String,
        probe_span: Span,
    },
}

struct TypeNames {
    structs: Vec<String>,
    enums: Vec<String>,
    distincts: Vec<String>,
}

struct HoverTypeCtx<'a> {
    target: &'a LoadedTarget,
    combined: &'a str,
    file_pkg: Option<&'a str>,
    file_aliases: &'a HashMap<String, String>,
    names: &'a TypeNames,
}

impl HoverTypeCtx<'_> {
    fn alias_for_pkg(&self, pkg: Option<&str>) -> Option<String> {
        alias_for_pkg(self.target, self.file_aliases, self.file_pkg, pkg)
    }

    fn format_ast_type(
        &self,
        ty: &TypeExpr,
        decl_pkg: Option<&str>,
        decl_file: Option<&SourceFile>,
    ) -> String {
        let decl_uses = decl_file
            .map(|f| collect_decl_uses(self.target, f, decl_pkg))
            .unwrap_or_default();
        self.format_type_expr(ty, decl_pkg, &decl_uses)
    }

    fn format_type_expr(
        &self,
        ty: &TypeExpr,
        decl_pkg: Option<&str>,
        decl_uses: &HashMap<String, String>,
    ) -> String {
        match &ty.kind {
            TypeKind::Named(ident) => {
                if is_builtin_type_name(&ident.name) {
                    ident.name.clone()
                } else if let Some(alias) = self.alias_for_pkg(decl_pkg) {
                    format!("{alias}.{}", ident.name)
                } else {
                    ident.name.clone()
                }
            }
            TypeKind::Qualified(qt) => {
                if let Some(target_pkg) = decl_uses.get(&qt.pkg.name) {
                    if let Some(alias) = self.alias_for_pkg(Some(target_pkg.as_str())) {
                        format!("{alias}.{}", qt.name.name)
                    } else {
                        qt.name.name.clone()
                    }
                } else {
                    format!("{}.{}", qt.pkg.name, qt.name.name)
                }
            }
            TypeKind::Generic(g) => {
                let args: Vec<String> = g
                    .args
                    .iter()
                    .map(|a| self.format_type_expr(a, decl_pkg, decl_uses))
                    .collect();
                format!("{}[{}]", g.name.name, args.join(", "))
            }
            TypeKind::Array { len, elem } => format!(
                "[{}]{}",
                collapse_ws(slice_span(self.combined, len.span)),
                self.format_type_expr(elem, decl_pkg, decl_uses)
            ),
            TypeKind::View { elem } => {
                format!("[]{}", self.format_type_expr(elem, decl_pkg, decl_uses))
            }
            TypeKind::List { elem } => {
                format!("[..]{}", self.format_type_expr(elem, decl_pkg, decl_uses))
            }
            TypeKind::Ref { inner } => {
                format!("ref {}", self.format_type_expr(inner, decl_pkg, decl_uses))
            }
            TypeKind::Weak { inner } => {
                format!("weak {}", self.format_type_expr(inner, decl_pkg, decl_uses))
            }
            TypeKind::Fn(f) => {
                let kw = if f.is_mut { "mut fn" } else { "fn" };
                let params: Vec<String> = f
                    .params
                    .iter()
                    .map(|p| {
                        let mode = param_mode_prefix(p.mode, false);
                        format!(
                            "{mode}{}",
                            self.format_type_expr(&p.ty, decl_pkg, decl_uses)
                        )
                    })
                    .collect();
                if let Some(ret) = &f.return_type {
                    format!(
                        "{kw}({}) -> {}",
                        params.join(", "),
                        self.format_type_expr(ret, decl_pkg, decl_uses)
                    )
                } else {
                    format!("{kw}({})", params.join(", "))
                }
            }
            TypeKind::Ruled { base, rule } => format!(
                "{} {}",
                self.format_type_expr(base, decl_pkg, decl_uses),
                collapse_ws(slice_span(self.combined, rule.span))
            ),
        }
    }
}

/// Extracts contiguous `//` comment lines directly above the line containing `decl_local_start`,
/// with no blank line between them and the declaration.
pub(crate) fn doc_comment_above(file_src: &str, decl_local_start: usize) -> Option<String> {
    let clamped = decl_local_start.min(file_src.len());
    let mut line_start = file_src[..clamped].rfind('\n').map_or(0, |i| i + 1);
    let mut lines = Vec::new();
    while line_start > 0 {
        let mut prev_end = line_start - 1;
        if file_src.as_bytes().get(prev_end.wrapping_sub(1)) == Some(&b'\r') {
            prev_end -= 1;
        }
        let prev_start = file_src[..prev_end].rfind('\n').map_or(0, |i| i + 1);
        let trimmed = file_src[prev_start..prev_end].trim();
        let Some(rest) = trimmed.strip_prefix("//") else {
            break;
        };
        let text = rest.strip_prefix(' ').unwrap_or(rest);
        lines.push(text);
        line_start = prev_start;
    }
    if lines.is_empty() {
        return None;
    }
    lines.reverse();
    Some(lines.join("\n"))
}

/// Extracts the doc comment directly above the declaration starting at `span_start` in `source_map`.
pub(crate) fn doc_comment_at_span(source_map: &SourceMap, span_start: usize) -> Option<String> {
    let entry = source_map.file_for_offset(span_start);
    let file_src = source_map.slice_entry(entry);
    let local = span_start.saturating_sub(entry.start);
    doc_comment_above(file_src, local)
}

/// Resolves hover information at `(line_1, col_1)` (1-based line, 1-based UTF-8 byte column)
/// and renders `{"version": 1, "hover": ...}`.
pub(crate) fn run_hover_json(
    path: &Path,
    stdin_source: Option<String>,
    short_mode: bool,
    line_1: usize,
    col_1: usize,
    stages: &mut StageLog,
) -> String {
    let info = resolve_hover(path, stdin_source, short_mode, line_1, col_1, stages);
    render_hover_json(info.as_ref())
}

fn resolve_hover(
    path: &Path,
    stdin_source: Option<String>,
    short_mode: bool,
    line_1: usize,
    col_1: usize,
    stages: &mut StageLog,
) -> Option<HoverInfo> {
    let raw_src = match &stdin_source {
        Some(s) => s.clone(),
        None => std::fs::read_to_string(path).ok()?,
    };
    let local_off = exact_cursor_offset(&raw_src, line_1, col_1)?;
    let lexed = denim_syntax::lex(&raw_src);
    let tok = lexed
        .tokens
        .iter()
        .find(|t| t.span.start <= local_off && local_off < t.span.end)?;
    if is_null_hover_token(&tok.kind) {
        return None;
    }

    let (target_res, read_dur) = measure(|| match stdin_source {
        Some(src) => load_target_with_stdin(path, src, short_mode),
        None => load_target(path, short_mode),
    });
    let target = target_res.ok()?;
    let file_count: usize = target.packages.iter().map(|p| p.files.len()).sum();
    stages.record_read(file_count, target.packages.len(), read_dur);

    let entry_start = find_entry_start(&target);
    let cursor_offset = entry_start + local_off;
    let file_entry = target.source_map.file_for_offset(entry_start);
    let file_src = target.source_map.slice_entry(file_entry);

    let oom_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.oom == denim_pkg::OomMode::Error);
    let (checked, check_dur) = measure(|| {
        denim_sema::check_workspace_with_options(
            target.source_map.combined(),
            &target.packages,
            denim_sema::WorkspaceOptions {
                oom_error,
                is_test_build: false,
                std_offsets: target.std_offsets.clone(),
                std_sources: Vec::new(),
            },
        )
    });
    let user_fns = checked
        .module
        .functions
        .iter()
        .filter(|f| f.pkg.as_deref().is_none_or(|p| !p.starts_with("std_")))
        .count();
    let user_types = checked
        .module
        .structs
        .iter()
        .filter(|s| s.pkg.as_deref().is_none_or(|p| !p.starts_with("std_")))
        .count()
        + checked
            .module
            .enums
            .iter()
            .filter(|e| !e.is_error_set && e.pkg.as_deref().is_none_or(|p| !p.starts_with("std_")))
            .count();
    stages.record_checked(user_fns, user_types, check_dur);

    let (info, hover_dur) = measure(|| {
        resolve_hover_item(
            &target,
            &checked,
            file_entry.start,
            file_entry.end,
            file_src,
            entry_start,
            cursor_offset,
            tok,
        )
    });
    stages.record_hover(hover_dur);
    info
}

#[allow(clippy::too_many_arguments)]
fn resolve_hover_item(
    target: &LoadedTarget,
    checked: &denim_sema::CheckResult,
    entry_start_bound: usize,
    entry_end_bound: usize,
    file_src: &str,
    entry_start: usize,
    cursor_offset: usize,
    tok: &denim_syntax::Token,
) -> Option<HoverInfo> {
    let file_pkg = root_pkg_prefix(target);
    let file_aliases = collect_hovered_file_aliases(target, entry_start_bound, entry_end_bound);
    let names = build_type_names(target, &checked.module, file_pkg.as_deref(), &file_aliases);
    let tctx = HoverTypeCtx {
        target,
        combined: target.source_map.combined(),
        file_pkg: file_pkg.as_deref(),
        file_aliases: &file_aliases,
        names: &names,
    };
    let can_prove = checked.errors.is_empty();

    if matches!(tok.kind, TokenKind::SelfKw) {
        let tok_span = Span::new(entry_start + tok.span.start, entry_start + tok.span.end);
        let (mut info, fact_target) = hover_self(
            &checked.module,
            &names,
            file_src,
            entry_start,
            cursor_offset,
            tok_span,
        )?;
        if can_prove {
            info.facts = compute_hover_facts(target, &checked.module, &fact_target);
        }
        return Some(info);
    }

    if let Some((use_span, def_span)) = lookup_def_entry(&checked.definitions, cursor_offset)
        && let Some((mut info, fact_target)) = hover_for_def(
            &tctx,
            &checked.module,
            file_src,
            entry_start,
            cursor_offset,
            use_span,
            def_span,
        )
    {
        if can_prove && let Some(ft) = fact_target {
            info.facts = compute_hover_facts(target, &checked.module, &ft);
        }
        return Some(info);
    }

    if let Some((expr_span, intr)) =
        find_std_value_intrinsic_at_cursor(&checked.module, cursor_offset)
    {
        let tok_span = Span::new(entry_start + tok.span.start, entry_start + tok.span.end);
        let range_span = match &tok.kind {
            TokenKind::Ident(name) if name == intr.name && span_encloses(expr_span, tok_span) => {
                tok_span
            }
            _ => expr_span,
        };
        return Some(HoverInfo {
            code: format!("const {}: {}", intr.name, intr.type_name()),
            doc: Some(intr.doc.to_string()),
            package: external_pkg_name(target, file_pkg.as_deref(), Some(intr.pkg.c_prefix())),
            facts: Vec::new(),
            concepts: Vec::new(),
            range: span_to_hover_range(file_src, entry_start, range_span),
        });
    }

    hover_innermost_expr(
        &checked.module,
        &names,
        file_src,
        entry_start,
        cursor_offset,
    )
}

fn is_null_hover_token(kind: &TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Fn
            | TokenKind::Struct
            | TokenKind::Enum
            | TokenKind::Const
            | TokenKind::Pub
            | TokenKind::Mut
            | TokenKind::Own
            | TokenKind::Use
            | TokenKind::With
            | TokenKind::Defer
            | TokenKind::Unsafe
            | TokenKind::Type
            | TokenKind::If
            | TokenKind::Then
            | TokenKind::Else
            | TokenKind::For
            | TokenKind::In
            | TokenKind::Switch
            | TokenKind::Case
            | TokenKind::Default
            | TokenKind::Or
            | TokenKind::Return
            | TokenKind::Break
            | TokenKind::Continue
            | TokenKind::Newline
            | TokenKind::Eof
    )
}

fn root_pkg_prefix(target: &LoadedTarget) -> Option<String> {
    target
        .packages
        .iter()
        .find(|p| p.is_root)
        .and_then(|p| p.name.as_deref())
        .map(denim_sema::sanitize_pkg_c_prefix)
}

fn build_type_names(
    target: &LoadedTarget,
    hir: &HirModule,
    file_pkg: Option<&str>,
    file_aliases: &HashMap<String, String>,
) -> TypeNames {
    let qualify =
        |pkg: Option<&str>, name: &str| match alias_for_pkg(target, file_aliases, file_pkg, pkg) {
            Some(alias) => format!("{alias}.{name}"),
            None => name.to_string(),
        };
    TypeNames {
        structs: hir
            .structs
            .iter()
            .map(|s| qualify(s.pkg.as_deref(), &s.name))
            .collect(),
        enums: hir
            .enums
            .iter()
            .map(|e| qualify(e.pkg.as_deref(), &e.name))
            .collect(),
        distincts: hir
            .distincts
            .iter()
            .map(|d| qualify(d.pkg.as_deref(), &d.name))
            .collect(),
    }
}

fn collect_hovered_file_aliases(
    target: &LoadedTarget,
    entry_start: usize,
    entry_end: usize,
) -> HashMap<String, String> {
    let mut out = HashMap::new();
    let Some(root) = target.packages.iter().find(|p| p.is_root) else {
        return out;
    };
    for file in &root.files {
        for item in &file.items {
            if let Item::Use(u) = item
                && entry_start <= u.span.start
                && u.span.start < entry_end
            {
                insert_use_alias(root, u, &mut out);
            }
        }
    }
    out
}

fn insert_use_alias(
    pkg: &denim_sema::PackageInput,
    u: &UseDecl,
    out: &mut HashMap<String, String>,
) {
    if u.path.len() == 2 && u.path[0].name == "std" {
        if let Some(sp) = StdPkg::from_name(&u.path[1].name) {
            out.insert(sp.c_prefix().to_string(), u.path[1].name.clone());
        }
    } else if u.path.len() == 1 {
        let alias = &u.path[0].name;
        let canonical = pkg
            .deps
            .get(alias)
            .or_else(|| pkg.test_deps.get(alias))
            .map_or(alias.as_str(), String::as_str);
        out.insert(denim_sema::sanitize_pkg_c_prefix(canonical), alias.clone());
    }
}

fn collect_decl_uses(
    target: &LoadedTarget,
    file: &SourceFile,
    decl_pkg: Option<&str>,
) -> HashMap<String, String> {
    let pkg_input = decl_pkg.and_then(|raw| {
        target.packages.iter().find(|p| {
            p.name
                .as_deref()
                .is_some_and(|n| denim_sema::sanitize_pkg_c_prefix(n) == raw)
        })
    });
    let mut out = HashMap::new();
    for item in &file.items {
        let Item::Use(u) = item else {
            continue;
        };
        if u.path.len() == 2 && u.path[0].name == "std" {
            if let Some(sp) = StdPkg::from_name(&u.path[1].name) {
                out.insert(u.path[1].name.clone(), sp.c_prefix().to_string());
            }
        } else if u.path.len() == 1 {
            let alias = &u.path[0].name;
            let canonical = pkg_input
                .and_then(|p| p.deps.get(alias).or_else(|| p.test_deps.get(alias)))
                .map_or(alias.as_str(), String::as_str);
            out.insert(alias.clone(), denim_sema::sanitize_pkg_c_prefix(canonical));
        }
    }
    out
}

fn alias_for_pkg(
    target: &LoadedTarget,
    file_aliases: &HashMap<String, String>,
    file_pkg: Option<&str>,
    item_pkg: Option<&str>,
) -> Option<String> {
    if item_pkg == file_pkg {
        return None;
    }
    let raw = item_pkg?;
    if let Some(alias) = file_aliases.get(raw) {
        return Some(alias.clone());
    }
    if let Some(std_sub) = raw.strip_prefix("std_")
        && StdPkg::from_name(std_sub).is_some()
    {
        return Some(std_sub.to_string());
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

fn external_pkg_name(
    target: &LoadedTarget,
    file_pkg: Option<&str>,
    item_pkg: Option<&str>,
) -> Option<String> {
    if item_pkg == file_pkg {
        return None;
    }
    let raw = item_pkg?;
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

fn is_builtin_type_name(name: &str) -> bool {
    matches!(
        name,
        "int"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "w8"
            | "w16"
            | "w32"
            | "w64"
            | "c_char"
            | "c_int"
            | "c_uint"
            | "c_long"
            | "c_ulong"
            | "c_size"
            | "c_ssize"
            | "bool"
            | "string"
            | "void"
            | "never"
            | "Alloc"
            | "Fs"
            | "Net"
            | "Proc"
            | "Vars"
            | "Clock"
            | "AllocError"
            | "Option"
            | "Result"
            | "Atomic"
            | "Lock"
            | "Slot"
            | "_"
    )
}

fn owner_bare_name(hir: &HirModule, owner: TypeOwner) -> String {
    match owner {
        TypeOwner::Struct(sid) => hir.structs[sid.0].name.clone(),
        TypeOwner::Enum(eid) => hir.enums[eid.0].name.clone(),
        TypeOwner::Distinct(did) => hir.distincts[did.0].name.clone(),
        TypeOwner::BuiltinString => "string".to_string(),
        TypeOwner::BuiltinAlloc => "Alloc".to_string(),
        TypeOwner::BuiltinBytes => "[]u8".to_string(),
        TypeOwner::BuiltinInt(k) => k.name().to_string(),
    }
}

fn hover_self(
    hir: &HirModule,
    names: &TypeNames,
    file_src: &str,
    entry_start: usize,
    cursor_offset: usize,
    tok_span: Span,
) -> Option<(HoverInfo, HoverFactsTarget)> {
    let f = hir.functions.iter().find(|f| {
        f.receiver
            .is_some_and(|r| span_contains(r.span, cursor_offset))
            || span_contains(f.body.span, cursor_offset)
    })?;
    let recv = f.receiver?;
    let owner = f.owner?;
    let owner_ty = match owner {
        TypeOwner::Struct(sid) => Type::Struct(sid),
        TypeOwner::Enum(eid) => Type::Enum(eid),
        TypeOwner::Distinct(did) => Type::Distinct(did),
        TypeOwner::BuiltinString => Type::String,
        TypeOwner::BuiltinAlloc => Type::Cap(denim_sema::CapKind::Alloc),
        TypeOwner::BuiltinBytes => Type::View(Box::new(Type::Int(denim_sema::IntKind::U8))),
        TypeOwner::BuiltinInt(k) => Type::Int(k),
    };
    let mode = param_mode_prefix(recv.mode, recv.mutable);
    let ty_str = owner_ty.display(&names.structs, &names.enums, &names.distincts);
    Some((
        HoverInfo {
            code: format!("{mode}self: {ty_str}"),
            doc: None,
            package: None,
            facts: Vec::new(),
            concepts: Vec::new(),
            range: span_to_hover_range(file_src, entry_start, tok_span),
        },
        HoverFactsTarget::SelfVal {
            fn_id: f.id,
            probe_span: tok_span,
        },
    ))
}

fn hover_for_def(
    tctx: &HoverTypeCtx<'_>,
    hir: &HirModule,
    file_src: &str,
    entry_start: usize,
    cursor_offset: usize,
    use_span: Span,
    def_span: Span,
) -> Option<(HoverInfo, Option<HoverFactsTarget>)> {
    let target = tctx.target;
    let range = span_to_hover_range(file_src, entry_start, use_span);

    if let Some(package_use) = find_package_use(target, def_span) {
        let path_str = package_use
            .decl
            .path
            .iter()
            .map(|id| id.name.as_str())
            .collect::<Vec<_>>()
            .join(".");
        return Some((
            HoverInfo {
                code: format!("use {path_str}"),
                doc: package_file(target, &package_use)
                    .and_then(|entry| package_doc(target.source_map.slice_entry(entry))),
                package: None,
                facts: Vec::new(),
                concepts: Vec::new(),
                range,
            },
            None,
        ));
    }

    let std_ast = parse_std_ast_for_span(target, def_span);
    let ast_files = collect_ast_files_for_span(target, std_ast.as_ref());

    if let Some((ast_file, ast_fn)) = find_fn_decl(&ast_files, def_span)
        && let Some(f) = hir.functions.iter().find(|f| f.span == ast_fn.span)
    {
        if use_span != def_span
            && f.is_generic_template
            && let Some(inst_fn) = find_instantiated_fn_at_cursor(hir, f.id, cursor_offset)
        {
            return Some((
                hover_instantiated_fn(tctx, hir, inst_fn, ast_fn, range),
                None,
            ));
        }
        return Some((hover_fn(tctx, hir, f, ast_file, ast_fn, range), None));
    }
    if let Some(s) = hir.structs.iter().find(|s| s.span == def_span) {
        let mut info = hover_struct(tctx, s, &ast_files, range);
        info.concepts = concepts_met(hir, Some(TypeOwner::Struct(s.id)), None);
        return Some((info, None));
    }
    for s in &hir.structs {
        if let Some((idx, field)) = s
            .fields
            .iter()
            .enumerate()
            .find(|(_, f)| f.span == def_span)
        {
            let info = hover_field(tctx, s, idx, field, &ast_files, range);
            let ft = find_field_facts_target(hir, cursor_offset, idx, &field.name);
            return Some((info, ft));
        }
    }
    if let Some(e) = hir
        .enums
        .iter()
        .find(|e| !e.is_error_set && e.span == def_span)
    {
        let mut info = hover_enum(tctx, e, &ast_files, range);
        info.concepts = concepts_met(hir, Some(TypeOwner::Enum(e.id)), None);
        return Some((info, None));
    }
    for e in &hir.enums {
        if !e.is_error_set
            && let Some((idx, v)) = e
                .variants
                .iter()
                .enumerate()
                .find(|(_, v)| v.span == def_span)
        {
            return Some((hover_variant(tctx, e, idx, v, &ast_files, range), None));
        }
    }
    if let Some((ast_file, ast_c)) = find_const_decl(&ast_files, def_span)
        && let Some(c) = hir
            .consts
            .iter()
            .find(|c| c.span == ast_c.span || c.span == def_span)
    {
        return Some((hover_const(tctx, c, ast_file, ast_c, range), None));
    }
    if let Some((_, ast_g)) = find_global_decl(&ast_files, def_span)
        && let Some(g) = hir
            .globals
            .iter()
            .find(|g| g.span == ast_g.span || g.span == def_span)
    {
        return Some((hover_global(tctx, g, ast_g, range), None));
    }
    if let Some((ast_file, td, pkg_prefix)) = find_type_decl(target, std_ast.as_ref(), def_span) {
        let distinct = if td.is_distinct { "distinct " } else { "" };
        let distinct_def = hir.distincts.iter().find(|d| d.span == def_span);
        let distinct_owner = distinct_def.map(|d| TypeOwner::Distinct(d.id));
        let ty_str = tctx.format_ast_type(&td.ty, pkg_prefix.as_deref(), Some(ast_file));
        return Some((
            HoverInfo {
                code: format!("type {} = {distinct}{ty_str}", td.name.name),
                doc: doc_comment_at_span(&target.source_map, td.span.start),
                package: external_pkg_name(target, tctx.file_pkg, pkg_prefix.as_deref()),
                facts: Vec::new(),
                concepts: concepts_met(hir, distinct_owner, None),
                range,
            },
            None,
        ));
    }

    hover_local_or_param(tctx, hir, &ast_files, use_span, def_span, range)
}

fn hover_const(
    tctx: &HoverTypeCtx<'_>,
    c: &denim_sema::hir::HirConst,
    ast_file: &SourceFile,
    ast_c: &ConstDecl,
    range: HoverRange,
) -> HoverInfo {
    let ty_str = ast_c
        .ty
        .as_ref()
        .map(|t| tctx.format_ast_type(t, c.pkg.as_deref(), Some(ast_file)))
        .unwrap_or_else(|| {
            c.ty.display(
                &tctx.names.structs,
                &tctx.names.enums,
                &tctx.names.distincts,
            )
        });
    HoverInfo {
        code: format!("const {}: {ty_str}", c.name),
        doc: doc_comment_at_span(&tctx.target.source_map, ast_c.span.start),
        package: external_pkg_name(tctx.target, tctx.file_pkg, c.pkg.as_deref()),
        facts: Vec::new(),
        concepts: Vec::new(),
        range,
    }
}

fn hover_global(
    tctx: &HoverTypeCtx<'_>,
    g: &denim_sema::hir::HirGlobal,
    ast_g: &GlobalDecl,
    range: HoverRange,
) -> HoverInfo {
    HoverInfo {
        code: format!(
            "mut {}: {}",
            g.name,
            g.ty.display(
                &tctx.names.structs,
                &tctx.names.enums,
                &tctx.names.distincts
            )
        ),
        doc: doc_comment_at_span(&tctx.target.source_map, ast_g.span.start),
        package: external_pkg_name(tctx.target, tctx.file_pkg, g.pkg.as_deref()),
        facts: Vec::new(),
        concepts: Vec::new(),
        range,
    }
}

fn find_instantiated_fn_at_cursor<'a>(
    hir: &'a HirModule,
    tmpl_id: denim_sema::FnId,
    cursor_offset: usize,
) -> Option<&'a HirFn> {
    let mut best: Option<(usize, &'a HirFn)> = None;
    for f in &hir.functions {
        if f.is_generic_template {
            continue;
        }
        if f.span.start <= cursor_offset && cursor_offset < f.span.end {
            find_inst_call_in_block(hir, &f.body, tmpl_id, cursor_offset, &mut best);
        }
    }
    if best.is_some() {
        return best.map(|(_, f)| f);
    }
    for f in &hir.functions {
        if let Some(inst) = &f.instantiated_from
            && inst.template_fn == tmpl_id
            && inst.call_span.start <= cursor_offset
            && cursor_offset < inst.call_span.end
        {
            let width = inst.call_span.end - inst.call_span.start;
            if best.is_none_or(|(bw, _)| width < bw) {
                best = Some((width, f));
            }
        }
    }
    best.map(|(_, f)| f)
}

fn find_inst_call_in_block<'a>(
    hir: &'a HirModule,
    block: &denim_sema::hir::HirBlock,
    tmpl_id: denim_sema::FnId,
    cursor: usize,
    best: &mut Option<(usize, &'a HirFn)>,
) {
    denim_sema::hir_walk::walk_block_exprs(block, &mut |e| {
        if !(e.span.start <= cursor && cursor < e.span.end) {
            return;
        }
        let callee_id = match &e.kind {
            denim_sema::hir::HirExprKind::Call { callee, .. } => Some(*callee),
            denim_sema::hir::HirExprKind::MethodCall {
                method:
                    denim_sema::hir::HirMethod::User(id)
                    | denim_sema::hir::HirMethod::ConceptDispatched(id),
                ..
            } => Some(*id),
            _ => None,
        };
        if let Some(cid) = callee_id
            && let Some(cf) = hir.functions.get(cid.0)
            && cf
                .instantiated_from
                .as_ref()
                .is_some_and(|i| i.template_fn == tmpl_id)
        {
            let width = e.span.end - e.span.start;
            if best.is_none_or(|(bw, _)| width < bw) {
                *best = Some((width, cf));
            }
        }
    });
}

/// The concepts `owner` meets; with `method`, only those that ask for that method.
pub(crate) fn concepts_met(
    hir: &HirModule,
    owner: Option<TypeOwner>,
    method: Option<&str>,
) -> Vec<(String, bool)> {
    // An instance such as `Stack[int]` answers for the declaration it comes from.
    let owner = match owner {
        Some(TypeOwner::Struct(id)) => {
            let template = hir.structs[id.0].template.as_ref();
            Some(TypeOwner::Struct(template.map_or(id, |t| t.0)))
        }
        Some(TypeOwner::Enum(id)) => {
            let template = hir.enums[id.0].template.as_ref();
            Some(TypeOwner::Enum(template.map_or(id, |t| t.0)))
        }
        other => other,
    };
    hir.type_concepts
        .iter()
        .filter(|c| Some(c.owner) == owner)
        .filter(|c| method.is_none_or(|m| c.methods.iter().any(|name| name == m)))
        .map(|c| (c.name.clone(), c.claimed))
        .collect()
}

fn hover_instantiated_fn(
    tctx: &HoverTypeCtx<'_>,
    hir: &HirModule,
    f: &HirFn,
    ast_fn: &FnDecl,
    range: HoverRange,
) -> HoverInfo {
    let mut parts = Vec::new();
    if let Some(recv) = f.receiver {
        parts.push(match recv.mode {
            ParamMode::Read => "self".to_string(),
            ParamMode::Mut => "mut self".to_string(),
            ParamMode::Own => "own self".to_string(),
        });
    }
    for p in &f.params {
        let mode = param_mode_prefix(p.mode, false);
        let ty_s = p.ty.display(
            &tctx.names.structs,
            &tctx.names.enums,
            &tctx.names.distincts,
        );
        parts.push(format!("{mode}{}: {ty_s}", p.name));
    }
    let owner_prefix = f
        .owner
        .map(|o| format!("{}.", owner_bare_name(hir, o)))
        .unwrap_or_default();
    let vis = if f.vis == Visibility::Pub { "pub " } else { "" };
    let code = if matches!(f.return_type.peel_alias(), Type::Void) {
        format!("{vis}fn {owner_prefix}{}({})", f.name, parts.join(", "))
    } else {
        let ret_s = f.return_type.display(
            &tctx.names.structs,
            &tctx.names.enums,
            &tctx.names.distincts,
        );
        format!(
            "{vis}fn {owner_prefix}{}({}) -> {ret_s}",
            f.name,
            parts.join(", ")
        )
    };
    HoverInfo {
        code,
        doc: doc_comment_at_span(&tctx.target.source_map, ast_fn.span.start),
        package: external_pkg_name(tctx.target, tctx.file_pkg, f.pkg.as_deref()),
        facts: Vec::new(),
        concepts: concepts_met(hir, f.owner, Some(&f.name)),
        range,
    }
}

fn hover_fn(
    tctx: &HoverTypeCtx<'_>,
    hir: &HirModule,
    f: &HirFn,
    ast_file: &SourceFile,
    ast_fn: &FnDecl,
    range: HoverRange,
) -> HoverInfo {
    let owner_name = f.owner.map(|o| owner_bare_name(hir, o));
    HoverInfo {
        code: format_fn_decl_sig(
            tctx,
            ast_fn,
            owner_name.as_deref(),
            f.pkg.as_deref(),
            ast_file,
        ),
        doc: doc_comment_at_span(&tctx.target.source_map, ast_fn.span.start),
        package: external_pkg_name(tctx.target, tctx.file_pkg, f.pkg.as_deref()),
        facts: Vec::new(),
        concepts: concepts_met(hir, f.owner, Some(&f.name)),
        range,
    }
}

fn hover_struct(
    tctx: &HoverTypeCtx<'_>,
    s: &HirStruct,
    ast_files: &[&SourceFile],
    range: HoverRange,
) -> HoverInfo {
    let same_pkg = s.pkg.as_deref() == tctx.file_pkg;
    let ast_hit = find_struct_decl(ast_files, s.span);
    let visible: Vec<String> = s
        .fields
        .iter()
        .enumerate()
        .filter(|(_, f)| same_pkg || f.vis == Visibility::Pub)
        .map(|(i, f)| {
            let vis = if f.vis == Visibility::Pub { "pub " } else { "" };
            let ty_str = ast_hit
                .and_then(|(af_file, d)| d.fields.get(i).map(|af| (af_file, af)))
                .map(|(af_file, af)| tctx.format_ast_type(&af.ty, s.pkg.as_deref(), Some(af_file)))
                .unwrap_or_else(|| {
                    f.ty.display(
                        &tctx.names.structs,
                        &tctx.names.enums,
                        &tctx.names.distincts,
                    )
                });
            format!("    {vis}{}: {ty_str}", f.name)
        })
        .collect();
    let code = if visible.is_empty() {
        format!("struct {}", s.name)
    } else {
        format!("struct {} {{\n{}\n}}", s.name, visible.join("\n"))
    };
    let doc_off = ast_hit.map_or(s.span.start, |(_, d)| d.span.start);
    HoverInfo {
        code,
        doc: doc_comment_at_span(&tctx.target.source_map, doc_off),
        package: external_pkg_name(tctx.target, tctx.file_pkg, s.pkg.as_deref()),
        facts: Vec::new(),
        concepts: Vec::new(),
        range,
    }
}

fn hover_field(
    tctx: &HoverTypeCtx<'_>,
    s: &HirStruct,
    idx: usize,
    field: &denim_sema::hir::HirFieldDef,
    ast_files: &[&SourceFile],
    range: HoverRange,
) -> HoverInfo {
    let ast_hit: Option<(&SourceFile, &StructField)> = find_struct_decl(ast_files, s.span)
        .and_then(|(af_file, d)| d.fields.get(idx).map(|f| (af_file, f)));
    let ty_str = ast_hit
        .map(|(af_file, af)| tctx.format_ast_type(&af.ty, s.pkg.as_deref(), Some(af_file)))
        .unwrap_or_else(|| {
            field.ty.display(
                &tctx.names.structs,
                &tctx.names.enums,
                &tctx.names.distincts,
            )
        });
    let doc_off = ast_hit.map_or(field.span.start, |(_, af)| af.span.start);
    HoverInfo {
        code: format!("{}.{}: {ty_str}", s.name, field.name),
        doc: doc_comment_at_span(&tctx.target.source_map, doc_off),
        package: external_pkg_name(tctx.target, tctx.file_pkg, s.pkg.as_deref()),
        facts: Vec::new(),
        concepts: Vec::new(),
        range,
    }
}

fn hover_enum(
    tctx: &HoverTypeCtx<'_>,
    e: &HirEnum,
    ast_files: &[&SourceFile],
    range: HoverRange,
) -> HoverInfo {
    let ast_hit = find_enum_decl(ast_files, e.span);
    let variants: Vec<String> = e
        .variants
        .iter()
        .enumerate()
        .map(|(i, v)| {
            let ast_v = ast_hit.and_then(|(af_file, d)| d.variants.get(i).map(|av| (af_file, av)));
            format!(
                "    {}",
                format_variant_body(tctx, e.pkg.as_deref(), v, ast_v)
            )
        })
        .collect();
    let code = if variants.is_empty() {
        format!("enum {}", e.name)
    } else {
        format!("enum {} {{\n{}\n}}", e.name, variants.join("\n"))
    };
    let doc_off = ast_hit.map_or(e.span.start, |(_, d)| d.span.start);
    HoverInfo {
        code,
        doc: doc_comment_at_span(&tctx.target.source_map, doc_off),
        package: external_pkg_name(tctx.target, tctx.file_pkg, e.pkg.as_deref()),
        facts: Vec::new(),
        concepts: Vec::new(),
        range,
    }
}

fn hover_variant(
    tctx: &HoverTypeCtx<'_>,
    e: &HirEnum,
    idx: usize,
    v: &HirEnumVariant,
    ast_files: &[&SourceFile],
    range: HoverRange,
) -> HoverInfo {
    let ast_v = find_enum_decl(ast_files, e.span)
        .and_then(|(af_file, d)| d.variants.get(idx).map(|av| (af_file, av)));
    let body = format_variant_body(tctx, e.pkg.as_deref(), v, ast_v);
    let doc_off = ast_v.map_or(v.span.start, |(_, av)| av.span.start);
    HoverInfo {
        code: format!("{}.{body}", e.name),
        doc: doc_comment_at_span(&tctx.target.source_map, doc_off),
        package: external_pkg_name(tctx.target, tctx.file_pkg, e.pkg.as_deref()),
        facts: Vec::new(),
        concepts: Vec::new(),
        range,
    }
}

fn format_variant_body(
    tctx: &HoverTypeCtx<'_>,
    decl_pkg: Option<&str>,
    v: &HirEnumVariant,
    ast_v: Option<(&SourceFile, &EnumVariant)>,
) -> String {
    if v.fields.is_empty() {
        return v.name.clone();
    }
    let fields: Vec<String> = v
        .fields
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let ty_str = ast_v
                .and_then(|(af_file, av)| av.fields.get(i).map(|af| (af_file, af)))
                .map(|(af_file, af)| tctx.format_ast_type(&af.ty, decl_pkg, Some(af_file)))
                .unwrap_or_else(|| {
                    f.ty.display(
                        &tctx.names.structs,
                        &tctx.names.enums,
                        &tctx.names.distincts,
                    )
                });
            format!("{}: {ty_str}", f.name)
        })
        .collect();
    format!("{}({})", v.name, fields.join(", "))
}

fn hover_local_or_param(
    tctx: &HoverTypeCtx<'_>,
    hir: &HirModule,
    ast_files: &[&SourceFile],
    use_span: Span,
    def_span: Span,
    range: HoverRange,
) -> Option<(HoverInfo, Option<HoverFactsTarget>)> {
    for f in &hir.functions {
        if let Some((code, local_id, name)) = find_in_params_and_locals(
            tctx,
            &f.params,
            &f.locals,
            Some((f.span, f.pkg.as_deref())),
            ast_files,
            def_span,
        ) {
            return Some((
                HoverInfo {
                    code,
                    doc: None,
                    package: None,
                    facts: Vec::new(),
                    concepts: Vec::new(),
                    range,
                },
                Some(HoverFactsTarget::Local {
                    fn_id: f.id,
                    local: local_id,
                    name,
                    probe_span: use_span,
                }),
            ));
        }
        let mut closure_hit: Option<String> = None;
        walk_block_exprs(&f.body, &mut |expr| {
            if closure_hit.is_none()
                && let HirExprKind::Closure(c) = &expr.kind
            {
                closure_hit =
                    find_in_closure(tctx, c, ast_files, def_span).map(|(code, _, _)| code);
            }
        });
        if let Some(code) = closure_hit {
            return Some((
                HoverInfo {
                    code,
                    doc: None,
                    package: None,
                    facts: Vec::new(),
                    concepts: Vec::new(),
                    range,
                },
                None,
            ));
        }
    }
    None
}

/// The type of every local declared in the file under check, by the span of its name, written as
/// hover writes it.
pub(crate) fn file_binding_types(target: &LoadedTarget, hir: &HirModule) -> Vec<(Span, String)> {
    let entry_start = find_entry_start(target);
    let entry = target.source_map.file_for_offset(entry_start);
    let file_pkg = root_pkg_prefix(target);
    let file_aliases = collect_hovered_file_aliases(target, entry.start, entry.end);
    let names = build_type_names(target, hir, file_pkg.as_deref(), &file_aliases);
    let mut types: BTreeMap<(usize, usize), String> = BTreeMap::new();
    let mut add = |locals: &[HirLocal]| {
        for l in locals {
            if l.span.start < l.span.end
                && entry.start <= l.span.start
                && l.span.end <= entry.end
                && !l.ty.is_error()
            {
                types.entry((l.span.start, l.span.end)).or_insert_with(|| {
                    l.ty.display(&names.structs, &names.enums, &names.distincts)
                });
            }
        }
    };
    for f in &hir.functions {
        add(&f.locals);
        walk_block_exprs(&f.body, &mut |expr| {
            if let HirExprKind::Closure(c) = &expr.kind {
                add(&c.locals);
            }
        });
    }
    types
        .into_iter()
        .map(|((start, end), ty)| (Span::new(start, end), ty))
        .collect()
}

fn find_in_closure(
    tctx: &HoverTypeCtx<'_>,
    c: &HirClosure,
    ast_files: &[&SourceFile],
    def_span: Span,
) -> Option<(String, LocalId, String)> {
    find_in_params_and_locals(tctx, &c.params, &c.locals, None, ast_files, def_span)
}

fn find_in_params_and_locals(
    tctx: &HoverTypeCtx<'_>,
    params: &[HirParam],
    locals: &[HirLocal],
    fn_info: Option<(Span, Option<&str>)>,
    ast_files: &[&SourceFile],
    def_span: Span,
) -> Option<(String, LocalId, String)> {
    let ast_hit = fn_info.and_then(|(sp, pkg)| {
        find_fn_decl_by_span(ast_files, sp).map(|(af_file, d)| (af_file, d, pkg))
    });
    for (idx, p) in params.iter().enumerate() {
        if span_encloses(p.span, def_span) {
            let mode = param_mode_prefix(p.mode, p.mutable);
            let ty_str = if p.rule.is_some() || p.elem_rule.is_some() {
                ast_hit
                    .and_then(|(af_file, d, pkg)| {
                        let ap: &Param = d.params.get(idx)?;
                        Some(tctx.format_ast_type(&ap.ty, pkg, Some(af_file)))
                    })
                    .unwrap_or_else(|| {
                        p.ty.display(
                            &tctx.names.structs,
                            &tctx.names.enums,
                            &tctx.names.distincts,
                        )
                    })
            } else {
                p.ty.display(
                    &tctx.names.structs,
                    &tctx.names.enums,
                    &tctx.names.distincts,
                )
            };
            return Some((
                format!("{mode}{}: {ty_str}", p.name),
                p.local_id,
                p.name.clone(),
            ));
        }
    }
    for l in locals {
        if l.span.start < l.span.end && span_encloses(l.span, def_span) {
            let mode = param_mode_prefix(l.mode, l.mutable);
            let ty_str = l.ty.display(
                &tctx.names.structs,
                &tctx.names.enums,
                &tctx.names.distincts,
            );
            return Some((format!("{mode}{}: {ty_str}", l.name), l.id, l.name.clone()));
        }
    }
    None
}

fn find_field_facts_target(
    hir: &HirModule,
    cursor_offset: usize,
    field_idx: usize,
    field_name: &str,
) -> Option<HoverFactsTarget> {
    let f = hir
        .functions
        .iter()
        .find(|f| span_contains(f.body.span, cursor_offset))?;
    let mut best: Option<(Span, HoverFactsTarget)> = None;
    walk_block_exprs(&f.body, &mut |expr| {
        if !span_contains(expr.span, cursor_offset) {
            return;
        }
        let HirExprKind::Field {
            object,
            field: HirField::StructField(fidx),
        } = &expr.kind
        else {
            return;
        };
        if *fidx != field_idx {
            return;
        }
        let cand = match &object.kind {
            HirExprKind::Local(lid) => {
                let base_name = &f.locals[lid.0].name;
                HoverFactsTarget::LocalField {
                    fn_id: f.id,
                    local: *lid,
                    field_idx,
                    name: format!("{base_name}.{field_name}"),
                    probe_span: expr.span,
                }
            }
            HirExprKind::SelfRef => HoverFactsTarget::SelfField {
                fn_id: f.id,
                field_idx,
                name: format!("self.{field_name}"),
                probe_span: expr.span,
            },
            _ => return,
        };
        let len = expr.span.end - expr.span.start;
        let replace = match &best {
            None => true,
            Some((prev, _)) => len <= prev.end - prev.start,
        };
        if replace {
            best = Some((expr.span, cand));
        }
    });
    best.map(|(_, t)| t)
}

fn compute_hover_facts(
    target: &LoadedTarget,
    hir: &HirModule,
    fact_target: &HoverFactsTarget,
) -> Vec<String> {
    let (fn_id, probe_span) = fact_target_fn_and_span(fact_target);
    let file_label = target.target_file_label.as_deref().unwrap_or("<hover>");
    let lowered = denim_mir::lower_single_fn_with_probe(
        file_label,
        target.source_map.combined(),
        hir,
        fn_id,
        probe_span,
    );
    let Some(hp) = lowered.hover_point else {
        return Vec::new();
    };
    let Some((pk, name)) = place_key_for_fact_target(&lowered, fact_target) else {
        return Vec::new();
    };
    let mir_fn = &lowered.module.functions[fn_id.0];
    let Some(core) =
        denim_prove::core_state_at_point(&lowered.module, mir_fn, hp.block, hp.stmt_idx)
    else {
        return Vec::new();
    };
    collect_hover_known_facts(&lowered.module, mir_fn, &core, &pk, name)
}

fn fact_target_fn_and_span(fact_target: &HoverFactsTarget) -> (FnId, Span) {
    match fact_target {
        HoverFactsTarget::Local {
            fn_id, probe_span, ..
        }
        | HoverFactsTarget::SelfVal { fn_id, probe_span }
        | HoverFactsTarget::LocalField {
            fn_id, probe_span, ..
        }
        | HoverFactsTarget::SelfField {
            fn_id, probe_span, ..
        } => (*fn_id, *probe_span),
    }
}

fn place_key_for_fact_target<'a>(
    lowered: &denim_mir::SingleFnLower,
    fact_target: &'a HoverFactsTarget,
) -> Option<(PlaceKey, &'a str)> {
    let make_base = |id: denim_mir::MirLocalId, by_ptr: bool| {
        if by_ptr {
            PlaceBaseKey::Deref(id.0)
        } else {
            PlaceBaseKey::Local(id.0)
        }
    };
    match fact_target {
        HoverFactsTarget::Local { local, name, .. } => {
            let &(mir_id, by_ptr) = lowered.local_map.get(local)?;
            Some((
                PlaceKey {
                    base: make_base(mir_id, by_ptr),
                    fields: Vec::new(),
                },
                name.as_str(),
            ))
        }
        HoverFactsTarget::SelfVal { .. } => {
            let (mir_id, by_ptr) = lowered.self_local?;
            Some((
                PlaceKey {
                    base: make_base(mir_id, by_ptr),
                    fields: Vec::new(),
                },
                "self",
            ))
        }
        HoverFactsTarget::LocalField {
            local,
            field_idx,
            name,
            ..
        } => {
            let &(mir_id, by_ptr) = lowered.local_map.get(local)?;
            Some((
                PlaceKey {
                    base: make_base(mir_id, by_ptr),
                    fields: vec![*field_idx],
                },
                name.as_str(),
            ))
        }
        HoverFactsTarget::SelfField {
            field_idx, name, ..
        } => {
            let (mir_id, by_ptr) = lowered.self_local?;
            Some((
                PlaceKey {
                    base: make_base(mir_id, by_ptr),
                    fields: vec![*field_idx],
                },
                name.as_str(),
            ))
        }
    }
}

fn hover_innermost_expr(
    hir: &HirModule,
    names: &TypeNames,
    file_src: &str,
    entry_start: usize,
    cursor_offset: usize,
) -> Option<HoverInfo> {
    let mut best: Option<(Span, Type)> = None;
    let mut consider = |expr: &HirExpr| {
        if !expr.ty.is_error() && span_contains(expr.span, cursor_offset) {
            let len = expr.span.end - expr.span.start;
            let replace = match &best {
                None => true,
                Some((prev_span, _)) => len <= prev_span.end - prev_span.start,
            };
            if replace {
                best = Some((expr.span, expr.ty.clone()));
            }
        }
    };
    for f in &hir.functions {
        if span_contains(f.body.span, cursor_offset) {
            walk_block_exprs(&f.body, &mut consider);
        }
    }
    for c in &hir.consts {
        if span_contains(c.value.span, cursor_offset) {
            walk_expr(&c.value, &mut consider);
        }
    }
    for g in &hir.globals {
        if span_contains(g.value.span, cursor_offset) {
            walk_expr(&g.value, &mut consider);
        }
    }
    let (span, ty) = best?;
    Some(HoverInfo {
        code: ty.display(&names.structs, &names.enums, &names.distincts),
        doc: None,
        package: None,
        facts: Vec::new(),
        concepts: Vec::new(),
        range: span_to_hover_range(file_src, entry_start, span),
    })
}

fn parse_std_ast_for_span(target: &LoadedTarget, span: Span) -> Option<(StdPkg, SourceFile)> {
    let mut idx_by_pkg: HashMap<StdPkg, usize> = HashMap::new();
    for &(pkg, offset) in &target.std_offsets {
        let idx = idx_by_pkg.entry(pkg).or_insert(0);
        // A package's facts files follow its `.den` files and hold nothing to hover on.
        let Some(&(_, src)) = pkg.sources().get(*idx) else {
            continue;
        };
        *idx += 1;
        let end = offset + src.len();
        if offset <= span.start && span.start < end {
            let parsed = denim_syntax::parse_with_offset(src, offset);
            return Some((pkg, parsed.file));
        }
    }
    None
}

fn collect_ast_files_for_span<'a>(
    target: &'a LoadedTarget,
    std_ast: Option<&'a (StdPkg, SourceFile)>,
) -> Vec<&'a SourceFile> {
    if let Some((_, file)) = std_ast {
        return vec![file];
    }
    let mut out = Vec::new();
    for pkg in &target.packages {
        for file in &pkg.files {
            out.push(file);
        }
    }
    out
}

fn find_fn_decl<'a>(
    files: &[&'a SourceFile],
    name_span: Span,
) -> Option<(&'a SourceFile, &'a FnDecl)> {
    for file in files {
        for item in &file.items {
            match item {
                Item::Fn(d) if d.name.span == name_span => return Some((file, d)),
                _ => {}
            }
            if let Some((_, methods)) = item.type_methods()
                && let Some(m) = methods.iter().find(|m| m.name.span == name_span)
            {
                return Some((file, m));
            }
        }
    }
    None
}

fn find_fn_decl_by_span<'a>(
    files: &[&'a SourceFile],
    decl_span: Span,
) -> Option<(&'a SourceFile, &'a FnDecl)> {
    for file in files {
        for item in &file.items {
            match item {
                Item::Fn(d) if d.span == decl_span => return Some((file, d)),
                _ => {}
            }
            if let Some((_, methods)) = item.type_methods()
                && let Some(m) = methods.iter().find(|m| m.span == decl_span)
            {
                return Some((file, m));
            }
        }
    }
    None
}

fn find_struct_decl<'a>(
    files: &[&'a SourceFile],
    name_span: Span,
) -> Option<(&'a SourceFile, &'a StructDecl)> {
    for file in files {
        for item in &file.items {
            if let Item::Struct(d) = item
                && d.name.span == name_span
            {
                return Some((file, d));
            }
        }
    }
    None
}

fn find_enum_decl<'a>(
    files: &[&'a SourceFile],
    name_span: Span,
) -> Option<(&'a SourceFile, &'a EnumDecl)> {
    for file in files {
        for item in &file.items {
            if let Item::Enum(d) = item
                && d.name.span == name_span
            {
                return Some((file, d));
            }
        }
    }
    None
}

fn find_const_decl<'a>(
    files: &[&'a SourceFile],
    name_span: Span,
) -> Option<(&'a SourceFile, &'a ConstDecl)> {
    for file in files {
        for item in &file.items {
            if let Item::Const(d) = item
                && d.name.span == name_span
            {
                return Some((file, d));
            }
        }
    }
    None
}

fn find_global_decl<'a>(
    files: &[&'a SourceFile],
    name_span: Span,
) -> Option<(&'a SourceFile, &'a GlobalDecl)> {
    for file in files {
        for item in &file.items {
            if let Item::Global(d) = item
                && d.name.span == name_span
            {
                return Some((file, d));
            }
        }
    }
    None
}

fn find_type_decl<'a>(
    target: &'a LoadedTarget,
    std_ast: Option<&'a (StdPkg, SourceFile)>,
    name_span: Span,
) -> Option<(&'a SourceFile, &'a TypeDecl, Option<String>)> {
    if let Some((pkg, file)) = std_ast {
        for item in &file.items {
            if let Item::Type(d) = item
                && d.name.span == name_span
            {
                return Some((file, d, Some(pkg.c_prefix().to_string())));
            }
        }
        return None;
    }
    for pkg in &target.packages {
        let prefix = pkg.name.as_deref().map(denim_sema::sanitize_pkg_c_prefix);
        for file in &pkg.files {
            for item in &file.items {
                if let Item::Type(d) = item
                    && d.name.span == name_span
                {
                    return Some((file, d, prefix));
                }
            }
        }
    }
    None
}

fn format_fn_decl_sig(
    tctx: &HoverTypeCtx<'_>,
    decl: &FnDecl,
    owner_name: Option<&str>,
    decl_pkg: Option<&str>,
    decl_file: &SourceFile,
) -> String {
    let decl_uses = collect_decl_uses(tctx.target, decl_file, decl_pkg);
    let mut parts = Vec::new();
    if let Some(recv) = decl.receiver {
        parts.push(match recv.mode {
            ParamMode::Read => "self".to_string(),
            ParamMode::Mut => "mut self".to_string(),
            ParamMode::Own => "own self".to_string(),
        });
    }
    for p in &decl.params {
        let mode = param_mode_prefix(p.mode, p.mutable);
        let ty_src = tctx.format_type_expr(&p.ty, decl_pkg, &decl_uses);
        parts.push(format!("{mode}{}: {ty_src}", p.name.name));
    }
    let fn_name = match owner_name {
        Some(owner) => format!("{owner}.{}", decl.name.name),
        None => decl.name.name.clone(),
    };
    let unsafety = if decl.is_unsafe { "unsafe " } else { "" };
    if let Some(ret) = &decl.return_type {
        let ret_src = tctx.format_type_expr(ret, decl_pkg, &decl_uses);
        format!("{unsafety}fn {fn_name}({}) -> {ret_src}", parts.join(", "))
    } else {
        format!("{unsafety}fn {fn_name}({})", parts.join(", "))
    }
}

fn param_mode_prefix(mode: ParamMode, mutable: bool) -> &'static str {
    match mode {
        ParamMode::Own => "own ",
        ParamMode::Mut => "mut ",
        ParamMode::Read if mutable => "mut ",
        ParamMode::Read => "",
    }
}

fn slice_span(source: &str, span: Span) -> &str {
    let start = span.start.min(source.len());
    let end = span.end.min(source.len()).max(start);
    &source[start..end]
}

fn collapse_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_space = false;
    for ch in s.trim().chars() {
        if ch.is_whitespace() {
            if !prev_space {
                out.push(' ');
                prev_space = true;
            }
        } else {
            out.push(ch);
            prev_space = false;
        }
    }
    out
}

fn span_contains(span: Span, off: usize) -> bool {
    span.start <= off && off < span.end
}

fn span_encloses(outer: Span, inner: Span) -> bool {
    outer.start <= inner.start && inner.end <= outer.end
}

fn span_to_hover_range(file_src: &str, entry_start: usize, span: Span) -> HoverRange {
    let start = span.start.saturating_sub(entry_start).min(file_src.len());
    let end = span
        .end
        .saturating_sub(entry_start)
        .min(file_src.len())
        .max(start);
    let (line, col) = byte_pos_to_line_col(file_src, start);
    let (end_line, end_col) = byte_pos_to_line_col(file_src, end);
    HoverRange {
        line,
        col,
        end_line,
        end_col,
    }
}

fn render_hover_json(info: Option<&HoverInfo>) -> String {
    let Some(info) = info else {
        return "{\"version\": 1, \"hover\": null}\n".to_string();
    };
    let mut out = String::from("{\"version\": 1, \"hover\": {\"code\": ");
    push_json_str(&mut out, &info.code);
    if let Some(doc) = &info.doc {
        out.push_str(", \"doc\": ");
        push_json_str(&mut out, doc);
    }
    if let Some(pkg) = &info.package {
        out.push_str(", \"package\": ");
        push_json_str(&mut out, pkg);
    }
    out.push_str(", \"facts\": [");
    for (idx, fact) in info.facts.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        push_json_str(&mut out, fact);
    }
    out.push(']');
    if !info.concepts.is_empty() {
        out.push_str(", \"concepts\": [");
        for (idx, (name, claimed)) in info.concepts.iter().enumerate() {
            let sep = if idx > 0 { ", " } else { "" };
            let _ = write!(out, "{sep}{{\"name\": ");
            push_json_str(&mut out, name);
            let _ = write!(out, ", \"claimed\": {claimed}}}");
        }
        out.push(']');
    }
    let _ = writeln!(
        out,
        ", \"range\": {{\"line\": {}, \"col\": {}, \"end_line\": {}, \"end_col\": {}}}}}}}",
        info.range.line, info.range.col, info.range.end_line, info.range.end_col
    );
    out
}
