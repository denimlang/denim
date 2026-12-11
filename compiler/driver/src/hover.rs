//! Compiler-backed hover for `proto check --json --hover <line>:<col>`.

use std::fmt::Write as _;
use std::path::Path;

use proto_sema::hir::{
    HirClosure, HirEnum, HirEnumVariant, HirExpr, HirExprKind, HirFn, HirLocal, HirModule,
    HirParam, HirStruct,
};
use proto_sema::hir_walk::{walk_block_exprs, walk_expr};
use proto_sema::{ParamMode, StdPkg, Type, TypeOwner, Visibility};
use proto_syntax::ast::{
    ConstDecl, EnumDecl, EnumVariant, FnDecl, GlobalDecl, Item, Param, SourceFile, StructDecl,
    StructField, TypeDecl, UseDecl,
};
use proto_syntax::render::byte_pos_to_line_col;
use proto_syntax::{SourceMap, Span, TokenKind};

use crate::definition::{exact_cursor_offset, find_entry_start, lookup_def_entry};
use crate::json_out::push_json_str;
use crate::target::{LoadedTarget, load_target, load_target_with_stdin};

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
    range: HoverRange,
}

struct TypeNames {
    structs: Vec<String>,
    enums: Vec<String>,
    distincts: Vec<String>,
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
) -> String {
    let info = resolve_hover(path, stdin_source, short_mode, line_1, col_1);
    render_hover_json(info.as_ref())
}

fn resolve_hover(
    path: &Path,
    stdin_source: Option<String>,
    short_mode: bool,
    line_1: usize,
    col_1: usize,
) -> Option<HoverInfo> {
    let raw_src = match &stdin_source {
        Some(s) => s.clone(),
        None => std::fs::read_to_string(path).ok()?,
    };
    let local_off = exact_cursor_offset(&raw_src, line_1, col_1)?;
    let lexed = proto_syntax::lex(&raw_src);
    let tok = lexed
        .tokens
        .iter()
        .find(|t| t.span.start <= local_off && local_off < t.span.end)?;
    if is_null_hover_token(&tok.kind) {
        return None;
    }

    let target = match stdin_source {
        Some(src) => load_target_with_stdin(path, src, short_mode).ok()?,
        None => load_target(path, short_mode).ok()?,
    };
    let entry_start = find_entry_start(&target);
    let cursor_offset = entry_start + local_off;
    let file_entry = target.source_map.file_for_offset(entry_start);
    let file_src = target.source_map.slice_entry(file_entry);

    let oom_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.oom == proto_pkg::OomMode::Error);
    let checked = proto_sema::check_workspace_with_options(
        target.source_map.combined(),
        &target.packages,
        proto_sema::WorkspaceOptions {
            oom_error,
            is_test_build: false,
            std_offsets: target.std_offsets.clone(),
            std_sources: Vec::new(),
        },
    );
    let names = TypeNames {
        structs: checked
            .module
            .structs
            .iter()
            .map(|s| s.name.clone())
            .collect(),
        enums: checked
            .module
            .enums
            .iter()
            .map(|e| e.name.clone())
            .collect(),
        distincts: checked
            .module
            .distincts
            .iter()
            .map(|d| d.name.clone())
            .collect(),
    };
    let file_pkg = root_pkg_prefix(&target);

    if matches!(tok.kind, TokenKind::SelfKw) {
        return hover_self(
            &checked.module,
            &names,
            file_src,
            entry_start,
            cursor_offset,
            Span::new(entry_start + tok.span.start, entry_start + tok.span.end),
        );
    }

    if let Some((use_span, def_span)) = lookup_def_entry(&checked.definitions, cursor_offset)
        && let Some(info) = hover_for_def(
            &target,
            &checked.module,
            &names,
            file_pkg.as_deref(),
            file_src,
            entry_start,
            use_span,
            def_span,
        )
    {
        return Some(info);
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
            | TokenKind::Impl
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
        .map(proto_sema::sanitize_pkg_c_prefix)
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
            && proto_sema::sanitize_pkg_c_prefix(name) == raw
        {
            return Some(name.to_string());
        }
    }
    None
}

fn hover_self(
    hir: &HirModule,
    names: &TypeNames,
    file_src: &str,
    entry_start: usize,
    cursor_offset: usize,
    tok_span: Span,
) -> Option<HoverInfo> {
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
        TypeOwner::BuiltinBytes => Type::View(Box::new(Type::Int(proto_sema::IntKind::U8))),
        TypeOwner::BuiltinInt(k) => Type::Int(k),
    };
    let mode = param_mode_prefix(recv.mode, recv.mutable);
    let ty_str = owner_ty.display(&names.structs, &names.enums, &names.distincts);
    Some(HoverInfo {
        code: format!("{mode}self: {ty_str}"),
        doc: None,
        package: None,
        facts: Vec::new(),
        range: span_to_hover_range(file_src, entry_start, tok_span),
    })
}

#[allow(clippy::too_many_arguments)]
fn hover_for_def(
    target: &LoadedTarget,
    hir: &HirModule,
    names: &TypeNames,
    file_pkg: Option<&str>,
    file_src: &str,
    entry_start: usize,
    use_span: Span,
    def_span: Span,
) -> Option<HoverInfo> {
    let range = span_to_hover_range(file_src, entry_start, use_span);
    let combined = target.source_map.combined();

    if let Some(use_decl) = find_use_decl(target, def_span) {
        let path_str = use_decl
            .path
            .iter()
            .map(|id| id.name.as_str())
            .collect::<Vec<_>>()
            .join(".");
        return Some(HoverInfo {
            code: format!("use {path_str}"),
            doc: None,
            package: None,
            facts: Vec::new(),
            range,
        });
    }

    let std_ast = parse_std_ast_for_span(target, def_span);
    let ast_files = collect_ast_files_for_span(target, std_ast.as_ref());

    if let Some(ast_fn) = find_fn_decl(&ast_files, def_span)
        && let Some(f) = hir.functions.iter().find(|f| f.span == ast_fn.span)
    {
        return Some(hover_fn(target, f, ast_fn, file_pkg, range));
    }
    if let Some(s) = hir.structs.iter().find(|s| s.span == def_span) {
        return Some(hover_struct(target, s, &ast_files, names, file_pkg, range));
    }
    for s in &hir.structs {
        if let Some((idx, field)) = s
            .fields
            .iter()
            .enumerate()
            .find(|(_, f)| f.span == def_span)
        {
            return Some(hover_field(
                target, s, idx, field, &ast_files, names, file_pkg, range,
            ));
        }
    }
    if let Some(e) = hir
        .enums
        .iter()
        .find(|e| !e.is_error_set && e.span == def_span)
    {
        return Some(hover_enum(target, e, &ast_files, names, file_pkg, range));
    }
    for e in &hir.enums {
        if !e.is_error_set
            && let Some((idx, v)) = e
                .variants
                .iter()
                .enumerate()
                .find(|(_, v)| v.span == def_span)
        {
            return Some(hover_variant(
                target, e, idx, v, &ast_files, names, file_pkg, range,
            ));
        }
    }
    if let Some(ast_c) = find_const_decl(&ast_files, def_span)
        && let Some(c) = hir
            .consts
            .iter()
            .find(|c| c.span == ast_c.span || c.span == def_span)
    {
        return Some(hover_const(target, c, ast_c, names, file_pkg, range));
    }
    if let Some(ast_g) = find_global_decl(&ast_files, def_span)
        && let Some(g) = hir
            .globals
            .iter()
            .find(|g| g.span == ast_g.span || g.span == def_span)
    {
        return Some(hover_global(target, g, ast_g, names, file_pkg, range));
    }
    if let Some((td, pkg_prefix)) = find_type_decl(target, std_ast.as_ref(), def_span) {
        let raw = collapse_ws(slice_span(combined, td.span));
        let code = raw.strip_prefix("pub ").unwrap_or(&raw).to_string();
        return Some(HoverInfo {
            code,
            doc: doc_comment_at_span(&target.source_map, td.span.start),
            package: external_pkg_name(target, file_pkg, pkg_prefix.as_deref()),
            facts: Vec::new(),
            range,
        });
    }

    hover_local_or_param(hir, &ast_files, combined, names, def_span, range)
}

fn hover_const(
    target: &LoadedTarget,
    c: &proto_sema::hir::HirConst,
    ast_c: &ConstDecl,
    names: &TypeNames,
    file_pkg: Option<&str>,
    range: HoverRange,
) -> HoverInfo {
    let combined = target.source_map.combined();
    let ty_str = ast_c
        .ty
        .as_ref()
        .map(|t| collapse_ws(slice_span(combined, t.span)))
        .unwrap_or_else(|| c.ty.display(&names.structs, &names.enums, &names.distincts));
    HoverInfo {
        code: format!("const {}: {ty_str}", c.name),
        doc: doc_comment_at_span(&target.source_map, ast_c.span.start),
        package: external_pkg_name(target, file_pkg, c.pkg.as_deref()),
        facts: Vec::new(),
        range,
    }
}

fn hover_global(
    target: &LoadedTarget,
    g: &proto_sema::hir::HirGlobal,
    ast_g: &GlobalDecl,
    names: &TypeNames,
    file_pkg: Option<&str>,
    range: HoverRange,
) -> HoverInfo {
    HoverInfo {
        code: format!(
            "mut {}: {}",
            g.name,
            g.ty.display(&names.structs, &names.enums, &names.distincts)
        ),
        doc: doc_comment_at_span(&target.source_map, ast_g.span.start),
        package: external_pkg_name(target, file_pkg, g.pkg.as_deref()),
        facts: Vec::new(),
        range,
    }
}

fn hover_fn(
    target: &LoadedTarget,
    f: &HirFn,
    ast_fn: &FnDecl,
    file_pkg: Option<&str>,
    range: HoverRange,
) -> HoverInfo {
    let combined = target.source_map.combined();
    HoverInfo {
        code: format_fn_decl_sig(ast_fn, combined),
        doc: doc_comment_at_span(&target.source_map, ast_fn.span.start),
        package: external_pkg_name(target, file_pkg, f.pkg.as_deref()),
        facts: Vec::new(),
        range,
    }
}

fn hover_struct(
    target: &LoadedTarget,
    s: &HirStruct,
    ast_files: &[&SourceFile],
    names: &TypeNames,
    file_pkg: Option<&str>,
    range: HoverRange,
) -> HoverInfo {
    let combined = target.source_map.combined();
    let same_pkg = s.pkg.as_deref() == file_pkg;
    let ast_s = find_struct_decl(ast_files, s.span);
    let visible: Vec<String> = s
        .fields
        .iter()
        .enumerate()
        .filter(|(_, f)| same_pkg || f.vis == Visibility::Pub)
        .map(|(i, f)| {
            let vis = if f.vis == Visibility::Pub { "pub " } else { "" };
            let ty_str = ast_s
                .and_then(|d| d.fields.get(i))
                .map(|af| collapse_ws(slice_span(combined, af.ty.span)))
                .unwrap_or_else(|| f.ty.display(&names.structs, &names.enums, &names.distincts));
            format!("    {vis}{}: {ty_str}", f.name)
        })
        .collect();
    let code = if visible.is_empty() {
        format!("struct {}", s.name)
    } else {
        format!("struct {} {{\n{}\n}}", s.name, visible.join("\n"))
    };
    let doc_off = ast_s.map_or(s.span.start, |d| d.span.start);
    HoverInfo {
        code,
        doc: doc_comment_at_span(&target.source_map, doc_off),
        package: external_pkg_name(target, file_pkg, s.pkg.as_deref()),
        facts: Vec::new(),
        range,
    }
}

#[allow(clippy::too_many_arguments)]
fn hover_field(
    target: &LoadedTarget,
    s: &HirStruct,
    idx: usize,
    field: &proto_sema::hir::HirFieldDef,
    ast_files: &[&SourceFile],
    names: &TypeNames,
    file_pkg: Option<&str>,
    range: HoverRange,
) -> HoverInfo {
    let combined = target.source_map.combined();
    let ast_f: Option<&StructField> =
        find_struct_decl(ast_files, s.span).and_then(|d| d.fields.get(idx));
    let ty_str = ast_f
        .map(|af| collapse_ws(slice_span(combined, af.ty.span)))
        .unwrap_or_else(|| {
            field
                .ty
                .display(&names.structs, &names.enums, &names.distincts)
        });
    let doc_off = ast_f.map_or(field.span.start, |af| af.span.start);
    HoverInfo {
        code: format!("{}.{}: {ty_str}", s.name, field.name),
        doc: doc_comment_at_span(&target.source_map, doc_off),
        package: external_pkg_name(target, file_pkg, s.pkg.as_deref()),
        facts: Vec::new(),
        range,
    }
}

fn hover_enum(
    target: &LoadedTarget,
    e: &HirEnum,
    ast_files: &[&SourceFile],
    names: &TypeNames,
    file_pkg: Option<&str>,
    range: HoverRange,
) -> HoverInfo {
    let combined = target.source_map.combined();
    let ast_e = find_enum_decl(ast_files, e.span);
    let variants: Vec<String> = e
        .variants
        .iter()
        .enumerate()
        .map(|(i, v)| {
            let ast_v = ast_e.and_then(|d| d.variants.get(i));
            format!("    {}", format_variant_body(v, ast_v, combined, names))
        })
        .collect();
    let code = if variants.is_empty() {
        format!("enum {}", e.name)
    } else {
        format!("enum {} {{\n{}\n}}", e.name, variants.join("\n"))
    };
    let doc_off = ast_e.map_or(e.span.start, |d| d.span.start);
    HoverInfo {
        code,
        doc: doc_comment_at_span(&target.source_map, doc_off),
        package: external_pkg_name(target, file_pkg, e.pkg.as_deref()),
        facts: Vec::new(),
        range,
    }
}

#[allow(clippy::too_many_arguments)]
fn hover_variant(
    target: &LoadedTarget,
    e: &HirEnum,
    idx: usize,
    v: &HirEnumVariant,
    ast_files: &[&SourceFile],
    names: &TypeNames,
    file_pkg: Option<&str>,
    range: HoverRange,
) -> HoverInfo {
    let combined = target.source_map.combined();
    let ast_v = find_enum_decl(ast_files, e.span).and_then(|d| d.variants.get(idx));
    let body = format_variant_body(v, ast_v, combined, names);
    let doc_off = ast_v.map_or(v.span.start, |av| av.span.start);
    HoverInfo {
        code: format!("{}.{body}", e.name),
        doc: doc_comment_at_span(&target.source_map, doc_off),
        package: external_pkg_name(target, file_pkg, e.pkg.as_deref()),
        facts: Vec::new(),
        range,
    }
}

fn format_variant_body(
    v: &HirEnumVariant,
    ast_v: Option<&EnumVariant>,
    combined: &str,
    names: &TypeNames,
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
                .and_then(|av| av.fields.get(i))
                .map(|af| collapse_ws(slice_span(combined, af.ty.span)))
                .unwrap_or_else(|| f.ty.display(&names.structs, &names.enums, &names.distincts));
            format!("{}: {ty_str}", f.name)
        })
        .collect();
    format!("{}({})", v.name, fields.join(", "))
}

fn hover_local_or_param(
    hir: &HirModule,
    ast_files: &[&SourceFile],
    combined: &str,
    names: &TypeNames,
    def_span: Span,
    range: HoverRange,
) -> Option<HoverInfo> {
    for f in &hir.functions {
        if let Some(info) = find_in_params_and_locals(
            &f.params,
            &f.locals,
            Some(f.span),
            ast_files,
            combined,
            names,
            def_span,
        ) {
            return Some(HoverInfo {
                code: info,
                doc: None,
                package: None,
                facts: Vec::new(),
                range,
            });
        }
        let mut closure_hit: Option<String> = None;
        walk_block_exprs(&f.body, &mut |expr| {
            if closure_hit.is_none()
                && let HirExprKind::Closure(c) = &expr.kind
            {
                closure_hit = find_in_closure(c, ast_files, combined, names, def_span);
            }
        });
        if let Some(code) = closure_hit {
            return Some(HoverInfo {
                code,
                doc: None,
                package: None,
                facts: Vec::new(),
                range,
            });
        }
    }
    None
}

fn find_in_closure(
    c: &HirClosure,
    ast_files: &[&SourceFile],
    combined: &str,
    names: &TypeNames,
    def_span: Span,
) -> Option<String> {
    find_in_params_and_locals(
        &c.params, &c.locals, None, ast_files, combined, names, def_span,
    )
}

fn find_in_params_and_locals(
    params: &[HirParam],
    locals: &[HirLocal],
    fn_span: Option<Span>,
    ast_files: &[&SourceFile],
    combined: &str,
    names: &TypeNames,
    def_span: Span,
) -> Option<String> {
    let ast_fn = fn_span.and_then(|sp| find_fn_decl_by_span(ast_files, sp));
    for (idx, p) in params.iter().enumerate() {
        if span_encloses(p.span, def_span) {
            let mode = param_mode_prefix(p.mode, p.mutable);
            let ast_param: Option<&Param> = ast_fn.and_then(|d| d.params.get(idx));
            let ty_str = if p.rule.is_some() || p.elem_rule.is_some() {
                ast_param
                    .map(|ap| collapse_ws(slice_span(combined, ap.ty.span)))
                    .unwrap_or_else(|| p.ty.display(&names.structs, &names.enums, &names.distincts))
            } else {
                p.ty.display(&names.structs, &names.enums, &names.distincts)
            };
            return Some(format!("{mode}{}: {ty_str}", p.name));
        }
    }
    for l in locals {
        if span_encloses(l.span, def_span) {
            let mode = param_mode_prefix(l.mode, l.mutable);
            let ty_str = l.ty.display(&names.structs, &names.enums, &names.distincts);
            return Some(format!("{mode}{}: {ty_str}", l.name));
        }
    }
    None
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
        range: span_to_hover_range(file_src, entry_start, span),
    })
}

fn parse_std_ast_for_span(target: &LoadedTarget, span: Span) -> Option<(StdPkg, SourceFile)> {
    for &(pkg, offset) in &target.std_offsets {
        let end = offset + pkg.source().len();
        if offset <= span.start && span.start < end {
            let parsed = proto_syntax::parse_with_offset(pkg.source(), offset);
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

fn find_use_decl(target: &LoadedTarget, def_span: Span) -> Option<&UseDecl> {
    for pkg in &target.packages {
        for file in &pkg.files {
            for item in &file.items {
                if let Item::Use(u) = item
                    && u.path.last().is_some_and(|id| id.span == def_span)
                {
                    return Some(u);
                }
            }
        }
    }
    None
}

fn find_fn_decl<'a>(files: &[&'a SourceFile], name_span: Span) -> Option<&'a FnDecl> {
    for file in files {
        for item in &file.items {
            match item {
                Item::Fn(d) if d.name.span == name_span => return Some(d),
                Item::Impl(imp) => {
                    if let Some(m) = imp.methods.iter().find(|m| m.name.span == name_span) {
                        return Some(m);
                    }
                }
                _ => {}
            }
        }
    }
    None
}

fn find_fn_decl_by_span<'a>(files: &[&'a SourceFile], decl_span: Span) -> Option<&'a FnDecl> {
    for file in files {
        for item in &file.items {
            match item {
                Item::Fn(d) if d.span == decl_span => return Some(d),
                Item::Impl(imp) => {
                    if let Some(m) = imp.methods.iter().find(|m| m.span == decl_span) {
                        return Some(m);
                    }
                }
                _ => {}
            }
        }
    }
    None
}

fn find_struct_decl<'a>(files: &[&'a SourceFile], name_span: Span) -> Option<&'a StructDecl> {
    for file in files {
        for item in &file.items {
            if let Item::Struct(d) = item
                && d.name.span == name_span
            {
                return Some(d);
            }
        }
    }
    None
}

fn find_enum_decl<'a>(files: &[&'a SourceFile], name_span: Span) -> Option<&'a EnumDecl> {
    for file in files {
        for item in &file.items {
            if let Item::Enum(d) = item
                && d.name.span == name_span
            {
                return Some(d);
            }
        }
    }
    None
}

fn find_const_decl<'a>(files: &[&'a SourceFile], name_span: Span) -> Option<&'a ConstDecl> {
    for file in files {
        for item in &file.items {
            if let Item::Const(d) = item
                && d.name.span == name_span
            {
                return Some(d);
            }
        }
    }
    None
}

fn find_global_decl<'a>(files: &[&'a SourceFile], name_span: Span) -> Option<&'a GlobalDecl> {
    for file in files {
        for item in &file.items {
            if let Item::Global(d) = item
                && d.name.span == name_span
            {
                return Some(d);
            }
        }
    }
    None
}

fn find_type_decl<'a>(
    target: &'a LoadedTarget,
    std_ast: Option<&'a (StdPkg, SourceFile)>,
    name_span: Span,
) -> Option<(&'a TypeDecl, Option<String>)> {
    if let Some((pkg, file)) = std_ast {
        for item in &file.items {
            if let Item::Type(d) = item
                && d.name.span == name_span
            {
                return Some((d, Some(pkg.c_prefix().to_string())));
            }
        }
        return None;
    }
    for pkg in &target.packages {
        let prefix = pkg.name.as_deref().map(proto_sema::sanitize_pkg_c_prefix);
        for file in &pkg.files {
            for item in &file.items {
                if let Item::Type(d) = item
                    && d.name.span == name_span
                {
                    return Some((d, prefix));
                }
            }
        }
    }
    None
}

fn format_fn_decl_sig(decl: &FnDecl, combined: &str) -> String {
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
        let ty_src = collapse_ws(slice_span(combined, p.ty.span));
        parts.push(format!("{mode}{}: {ty_src}", p.name.name));
    }
    if let Some(ret) = &decl.return_type {
        let ret_src = collapse_ws(slice_span(combined, ret.span));
        format!("fn {}({}) -> {ret_src}", decl.name.name, parts.join(", "))
    } else {
        format!("fn {}({})", decl.name.name, parts.join(", "))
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
    let _ = writeln!(
        out,
        "], \"range\": {{\"line\": {}, \"col\": {}, \"end_line\": {}, \"end_col\": {}}}}}}}",
        info.range.line, info.range.col, info.range.end_line, info.range.end_col
    );
    out
}
