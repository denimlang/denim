//! Single-pass `syn::visit` extractor for module docs and item signatures.

use proc_macro2::{LineColumn, Span};
use syn::spanned::Spanned;
use syn::visit::Visit;
use syn::{
    AttrStyle, Attribute, Expr, Fields, ImplItemConst, ImplItemFn, ImplItemType, ItemConst,
    ItemEnum, ItemFn, ItemImpl, ItemMod, ItemStatic, ItemStruct, ItemTrait, ItemType, Lit, Meta,
    TraitItemConst, TraitItemFn, TraitItemType, Visibility,
};

/// One item extracted from a Rust source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ItemEntry {
    /// 1-based start line of the item signature.
    pub line: usize,
    /// 1-based end line of the item's full span.
    pub end_line: usize,
    /// Nesting level (`0` for top-level, `1` for items inside `impl`/`trait`/inline `mod`, etc.).
    pub depth: usize,
    /// Item identifier for `--find`, or `None` for anonymous blocks like `impl`.
    pub name: Option<String>,
    /// Signature sliced verbatim from the source (collapsed to one line if multi-line).
    pub signature: String,
    /// First paragraph of the item's `///` doc comment joined into one line, if any.
    pub doc: Option<String>,
}

/// Parsed summary of a single `.rs` source file.
#[derive(Debug, Clone)]
pub struct FileMap {
    /// First paragraph of the file's `//!` module doc comment joined into one line, if any.
    pub module_doc: Option<String>,
    /// Items in source order.
    pub items: Vec<ItemEntry>,
}

/// Parse a Rust source string and extract its module doc and item map in one pass.
pub fn parse_file(source: &str) -> Result<FileMap, String> {
    let file = syn::parse_file(source).map_err(|e| e.to_string())?;
    let module_doc = first_doc_paragraph(&file.attrs, true);
    let mut visitor = Extractor::new(source);
    visitor.visit_file(&file);
    Ok(FileMap {
        module_doc,
        items: visitor.items,
    })
}

/// Extract the first paragraph from inner (`//!`) or outer (`///`) doc attributes, joined into one line.
fn first_doc_paragraph(attrs: &[Attribute], inner: bool) -> Option<String> {
    let mut lines = Vec::new();
    for attr in attrs {
        let is_inner = matches!(attr.style, AttrStyle::Inner(_));
        if is_inner != inner || !attr.path().is_ident("doc") {
            continue;
        }
        let Meta::NameValue(nv) = &attr.meta else {
            continue;
        };
        let Expr::Lit(expr_lit) = &nv.value else {
            continue;
        };
        let Lit::Str(lit_str) = &expr_lit.lit else {
            continue;
        };
        let value = lit_str.value();
        if value.trim().is_empty() {
            if !lines.is_empty() {
                return Some(lines.join(" "));
            }
            continue;
        }
        for line in value.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                if !lines.is_empty() {
                    return Some(lines.join(" "));
                }
            } else {
                lines.push(trimmed.to_string());
            }
        }
    }
    if lines.is_empty() {
        None
    } else {
        Some(lines.join(" "))
    }
}

struct Extractor<'a> {
    source: &'a str,
    line_starts: Vec<usize>,
    depth: usize,
    items: Vec<ItemEntry>,
}

impl<'a> Extractor<'a> {
    fn new(source: &'a str) -> Self {
        let mut line_starts = vec![0];
        for (idx, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(idx + 1);
            }
        }
        Self {
            source,
            line_starts,
            depth: 0,
            items: Vec::new(),
        }
    }

    fn byte_offset(&self, pos: LineColumn) -> usize {
        let line_idx = pos.line.saturating_sub(1);
        let Some(&line_start) = self.line_starts.get(line_idx) else {
            return self.source.len();
        };
        let rest = &self.source[line_start..];
        for (col, (byte_idx, _)) in rest.char_indices().enumerate() {
            if col == pos.column {
                return line_start + byte_idx;
            }
        }
        self.source.len()
    }

    fn slice_signature(&self, start: Span, end_before: Span) -> String {
        let start_byte = self.byte_offset(start.start());
        let end_byte = self.byte_offset(end_before.start());
        let raw = if start_byte <= end_byte && end_byte <= self.source.len() {
            &self.source[start_byte..end_byte]
        } else {
            ""
        };
        normalize_signature(raw)
    }

    fn push_item(
        &mut self,
        start: Span,
        end_before: Span,
        item_span: Span,
        name: Option<String>,
        attrs: &[Attribute],
    ) {
        let line = start.start().line;
        let end_line = item_span.end().line;
        let signature = self.slice_signature(start, end_before);
        let doc = first_doc_paragraph(attrs, false);
        self.items.push(ItemEntry {
            line,
            end_line,
            depth: self.depth,
            name,
            signature,
            doc,
        });
    }
}

fn vis_or(vis: &Visibility, fallback: Span) -> Span {
    if matches!(vis, Visibility::Inherited) {
        fallback
    } else {
        vis.span()
    }
}

fn const_or_static_end(eq_span: Span, semi_span: Span) -> Span {
    if semi_span.start().line > eq_span.start().line {
        eq_span
    } else {
        semi_span
    }
}

/// Keep single-line signatures verbatim; collapse multi-line signatures cleanly to one line.
fn normalize_signature(raw: &str) -> String {
    let trimmed = raw.trim();
    if !trimmed.contains('\n') {
        return trimmed.to_string();
    }
    let mut out = String::with_capacity(trimmed.len());
    for line in trimmed.lines() {
        let piece = strip_line_comment(line).trim();
        if piece.is_empty() {
            continue;
        }
        if matches!(piece.chars().next(), Some(')' | ']' | '>')) && out.ends_with(',') {
            out.pop();
        }
        if !out.is_empty() && needs_space_between(&out, piece) {
            out.push(' ');
        }
        out.push_str(piece);
    }
    out
}

fn strip_line_comment(line: &str) -> &str {
    let mut in_str = false;
    let mut escaped = false;
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_str = false;
            }
        } else if b == b'"' {
            in_str = true;
        } else if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            return &line[..i];
        }
        i += 1;
    }
    line
}

fn needs_space_between(prev: &str, next: &str) -> bool {
    let last = prev.chars().last();
    let first = next.chars().next();
    if matches!(last, Some('(' | '[' | '<')) {
        return false;
    }
    if matches!(first, Some(')' | ']' | '>' | ',' | ';' | ':')) {
        return false;
    }
    true
}

impl<'ast> Visit<'ast> for Extractor<'_> {
    fn visit_item_fn(&mut self, item: &'ast ItemFn) {
        let start = vis_or(&item.vis, item.sig.span());
        let end = item.block.brace_token.span.open();
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.sig.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_item_struct(&mut self, item: &'ast ItemStruct) {
        let start = vis_or(&item.vis, item.struct_token.span);
        let end = match &item.fields {
            Fields::Named(fields) => fields.brace_token.span.open(),
            Fields::Unnamed(_) | Fields::Unit => {
                item.semi_token.map_or_else(|| item.span(), |t| t.span)
            }
        };
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_item_enum(&mut self, item: &'ast ItemEnum) {
        let start = vis_or(&item.vis, item.enum_token.span);
        let end = item.brace_token.span.open();
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_item_trait(&mut self, item: &'ast ItemTrait) {
        let fallback = item
            .unsafety
            .map(|t| t.span)
            .or_else(|| item.modifiers.auto_token.map(|t| t.span))
            .unwrap_or(item.trait_token.span);
        let start = vis_or(&item.vis, fallback);
        let end = item.brace_token.span.open();
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );

        self.depth += 1;
        for ti in &item.items {
            self.visit_trait_item(ti);
        }
        self.depth -= 1;
    }

    fn visit_item_impl(&mut self, item: &'ast ItemImpl) {
        let start = item
            .modifiers
            .defaultness
            .map(|t| t.span)
            .or_else(|| item.unsafety.map(|t| t.span))
            .unwrap_or(item.impl_token.span);
        let end = item.brace_token.span.open();
        self.push_item(start, end, item.span(), None, &item.attrs);

        self.depth += 1;
        for ii in &item.items {
            self.visit_impl_item(ii);
        }
        self.depth -= 1;
    }

    fn visit_item_const(&mut self, item: &'ast ItemConst) {
        let start = vis_or(&item.vis, item.const_token.span);
        let end = const_or_static_end(item.eq_token.span, item.semi_token.span);
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_item_static(&mut self, item: &'ast ItemStatic) {
        let start = vis_or(&item.vis, item.static_token.span);
        let end = const_or_static_end(item.eq_token.span, item.semi_token.span);
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_item_type(&mut self, item: &'ast ItemType) {
        let start = vis_or(&item.vis, item.type_token.span);
        let end = const_or_static_end(item.eq_token.span, item.semi_token.span);
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_item_mod(&mut self, item: &'ast ItemMod) {
        let fallback = item.unsafety.map_or(item.mod_token.span, |t| t.span);
        let start = vis_or(&item.vis, fallback);
        let end = match &item.content {
            Some((brace, _)) => brace.span.open(),
            None => item.semi.map_or_else(|| item.span(), |t| t.span),
        };
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );

        if let Some((_, items)) = &item.content {
            self.depth += 1;
            for sub in items {
                self.visit_item(sub);
            }
            self.depth -= 1;
        }
    }

    fn visit_impl_item_fn(&mut self, item: &'ast ImplItemFn) {
        let fallback = item
            .modifiers
            .defaultness
            .map_or_else(|| item.sig.span(), |t| t.span);
        let start = vis_or(&item.vis, fallback);
        let end = item.block.brace_token.span.open();
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.sig.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_impl_item_const(&mut self, item: &'ast ImplItemConst) {
        let fallback = item
            .modifiers
            .defaultness
            .map_or(item.const_token.span, |t| t.span);
        let start = vis_or(&item.vis, fallback);
        let end = const_or_static_end(item.eq_token.span, item.semi_token.span);
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_impl_item_type(&mut self, item: &'ast ImplItemType) {
        let fallback = item
            .modifiers
            .defaultness
            .map_or(item.type_token.span, |t| t.span);
        let start = vis_or(&item.vis, fallback);
        let end = const_or_static_end(item.eq_token.span, item.semi_token.span);
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_trait_item_fn(&mut self, item: &'ast TraitItemFn) {
        let start = item.sig.span();
        let end = match &item.default {
            Some(block) => block.brace_token.span.open(),
            None => item.semi_token.map_or_else(|| item.span(), |t| t.span),
        };
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.sig.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_trait_item_const(&mut self, item: &'ast TraitItemConst) {
        let start = item.const_token.span;
        let end = match &item.default {
            Some((eq, _)) => const_or_static_end(eq.span, item.semi_token.span),
            None => item.semi_token.span,
        };
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );
    }

    fn visit_trait_item_type(&mut self, item: &'ast TraitItemType) {
        let start = item.type_token.span;
        let end = match &item.default {
            Some((eq, _)) => const_or_static_end(eq.span, item.semi_token.span),
            None => item.semi_token.span,
        };
        self.push_item(
            start,
            end,
            item.span(),
            Some(item.ident.to_string()),
            &item.attrs,
        );
    }
}
