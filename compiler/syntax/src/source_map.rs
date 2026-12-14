//! Multi-file source concatenation and span-to-file diagnostic mapping.

use crate::render::{
    ExternalSecondary, render_error_short_with_external_colored, render_error_with_external_colored,
};
use crate::span::{Fix, FixTarget, Span, SyntaxError};

/// One source file inside a `SourceMap`, occupying `[start, end)` in `combined`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceEntry {
    pub name: String,
    pub start: usize,
    pub end: usize,
}

/// Concatenates multiple `.den` files with disjoint byte ranges so downstream compiler
/// passes (`sema`, `mir`, `check`, `prove`, `lower`) use plain `Span` offsets while
/// every diagnostic maps back to its exact file name and 1-based line/column.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceMap {
    combined: String,
    entries: Vec<SourceEntry>,
}

impl SourceMap {
    /// Creates a `SourceMap` for a single source file at offset 0.
    #[must_use]
    pub fn single(name: impl Into<String>, source: impl Into<String>) -> Self {
        let combined = source.into();
        let len = combined.len();
        Self {
            combined,
            entries: vec![SourceEntry {
                name: name.into(),
                start: 0,
                end: len,
            }],
        }
    }

    /// Concatenates `(file_name, source)` pairs separated by `'\n'`.
    #[must_use]
    pub fn from_files(files: Vec<(String, String)>) -> Self {
        let mut combined = String::new();
        let mut entries = Vec::with_capacity(files.len());
        for (idx, (name, src)) in files.into_iter().enumerate() {
            if idx > 0 {
                combined.push('\n');
            }
            let start = combined.len();
            combined.push_str(&src);
            let end = combined.len();
            entries.push(SourceEntry { name, start, end });
        }
        Self { combined, entries }
    }

    /// Appends another file separated by `'\n'` and returns its starting byte offset.
    pub fn push_file(&mut self, name: impl Into<String>, source: &str) -> usize {
        if !self.entries.is_empty() {
            self.combined.push('\n');
        }
        let start = self.combined.len();
        self.combined.push_str(source);
        let end = self.combined.len();
        self.entries.push(SourceEntry {
            name: name.into(),
            start,
            end,
        });
        start
    }

    /// The concatenated virtual source text covering every file in the map.
    #[must_use]
    pub fn combined(&self) -> &str {
        &self.combined
    }

    /// All file entries in order.
    #[must_use]
    pub fn entries(&self) -> &[SourceEntry] {
        &self.entries
    }

    /// Slices the original source text of `entry`.
    #[must_use]
    pub fn slice_entry(&self, entry: &SourceEntry) -> &str {
        &self.combined[entry.start..entry.end]
    }

    /// Finds the file entry containing `byte_offset`.
    #[must_use]
    pub fn file_for_offset(&self, byte_offset: usize) -> &SourceEntry {
        for entry in &self.entries {
            if byte_offset >= entry.start && byte_offset <= entry.end {
                return entry;
            }
        }
        self.entries
            .last()
            .expect("SourceMap always has at least one entry")
    }

    /// Renders a slice of errors with each error localized to its own file name and line numbers.
    #[must_use]
    pub fn render_errors(&self, errors: &[SyntaxError], short_mode: bool) -> String {
        self.render_errors_with_override_colored(errors, None, short_mode, false)
    }

    /// Renders a slice of errors, optionally with ANSI colours.
    #[must_use]
    pub fn render_errors_colored(
        &self,
        errors: &[SyntaxError],
        short_mode: bool,
        color: bool,
    ) -> String {
        self.render_errors_with_override_colored(errors, None, short_mode, color)
    }

    /// Renders a slice of errors, optionally substituting `first_entry_name` for errors in entry 0
    /// while keeping every other entry's own file name (such as `std/<pkg>/<pkg>.den`).
    #[must_use]
    pub fn render_errors_with_override(
        &self,
        errors: &[SyntaxError],
        first_entry_name: Option<&str>,
        short_mode: bool,
    ) -> String {
        self.render_errors_with_override_colored(errors, first_entry_name, short_mode, false)
    }

    /// Renders a slice of errors with an optional entry-0 filename override and ANSI colour mode.
    #[must_use]
    pub fn render_errors_with_override_colored(
        &self,
        errors: &[SyntaxError],
        first_entry_name: Option<&str>,
        short_mode: bool,
        color: bool,
    ) -> String {
        let mut sorted: Vec<&SyntaxError> = errors.iter().collect();
        sorted.sort_by_key(|e| (e.span.start, e.span.end));
        let mut out = String::new();
        for (idx, err) in sorted.iter().enumerate() {
            if idx > 0 {
                if short_mode {
                    out.push('\n');
                } else {
                    out.push_str("\n\n");
                }
            }
            out.push_str(&self.render_one_with_override_colored(
                err,
                first_entry_name,
                short_mode,
                color,
            ));
        }
        out
    }

    /// Localizes `err` to the [`SourceEntry`] containing its primary span.
    #[must_use]
    pub fn localize_error_with_entry(&self, err: &SyntaxError) -> (&SourceEntry, SyntaxError) {
        let entry = self.file_for_offset(err.span.start);
        (entry, localize_error(err, entry))
    }

    /// Renders a single error localized to its own file.
    #[must_use]
    pub fn render_one(&self, err: &SyntaxError, short_mode: bool) -> String {
        self.render_one_with_override_colored(err, None, short_mode, false)
    }

    fn render_one_with_override_colored(
        &self,
        err: &SyntaxError,
        first_entry_name: Option<&str>,
        short_mode: bool,
        color: bool,
    ) -> String {
        let (entry, local) = self.localize_error_with_entry(err);
        let file_src = self.slice_entry(entry);
        let name = match first_entry_name {
            Some(over) if entry.start == 0 => over,
            _ => &entry.name,
        };
        let external_secondary: Vec<ExternalSecondary<'_>> = err
            .secondary
            .iter()
            .filter_map(|(sp, msg)| {
                if sp.start >= entry.start && sp.end <= entry.end {
                    return None;
                }
                let sec_entry = self.file_for_offset(sp.start);
                let sec_name = match first_entry_name {
                    Some(over) if sec_entry.start == 0 => over,
                    _ => &sec_entry.name,
                };
                Some(ExternalSecondary {
                    file_name: sec_name,
                    source: self.slice_entry(sec_entry),
                    span: localize_span(*sp, sec_entry),
                    label: msg.as_str(),
                })
            })
            .collect();
        if short_mode {
            render_error_short_with_external_colored(
                name,
                file_src,
                &local,
                &external_secondary,
                color,
            )
        } else {
            render_error_with_external_colored(name, file_src, &local, &external_secondary, color)
        }
    }
}

fn localize_span(span: Span, entry: &SourceEntry) -> Span {
    let start = span
        .start
        .saturating_sub(entry.start)
        .min(entry.end - entry.start);
    let end = span
        .end
        .saturating_sub(entry.start)
        .min(entry.end - entry.start);
    Span::new(start, end.max(start))
}

fn localize_error(err: &SyntaxError, entry: &SourceEntry) -> SyntaxError {
    let mut local = err.clone();
    local.span = localize_span(err.span, entry);
    local.secondary = err
        .secondary
        .iter()
        .filter_map(|(sp, msg)| {
            if sp.start >= entry.start && sp.end <= entry.end {
                Some((localize_span(*sp, entry), msg.clone()))
            } else {
                None
            }
        })
        .collect();
    local.fix = err.fix.as_ref().and_then(|f| match &f.target {
        FixTarget::SameLine(sp) => {
            if sp.start >= entry.start && sp.end <= entry.end {
                Some(Fix {
                    target: FixTarget::SameLine(localize_span(*sp, entry)),
                    code: f.code.clone(),
                    safe: f.safe,
                    description: f.description.clone(),
                })
            } else {
                None
            }
        }
        FixTarget::Line { line, span: sp } => {
            if sp.start >= entry.start && sp.end <= entry.end {
                Some(Fix {
                    target: FixTarget::Line {
                        line: *line,
                        span: localize_span(*sp, entry),
                    },
                    code: f.code.clone(),
                    safe: f.safe,
                    description: f.description.clone(),
                })
            } else {
                None
            }
        }
        FixTarget::File { .. } => Some(f.clone()),
    });
    local
}
