//! Source spans, structured syntax diagnostics, and `codespan-reporting` rendering.

use std::fmt;

use codespan_reporting::diagnostic::{Diagnostic, Label};
use codespan_reporting::files::SimpleFile;
use codespan_reporting::term::{self, Config};

/// A half-open byte range `[start, end)` in a source file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    /// Creates a span covering `[start, end)`.
    #[must_use]
    pub const fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    /// Returns the smallest span covering both `self` and `other`.
    #[must_use]
    pub const fn merge(self, other: Self) -> Self {
        let start = if self.start < other.start {
            self.start
        } else {
            other.start
        };
        let end = if self.end > other.end {
            self.end
        } else {
            other.end
        };
        Self { start, end }
    }
}

/// A lexing or parsing error with source spans, optional context notes, and a suggested fix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyntaxError {
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub secondary: Option<(Span, String)>,
    pub notes: Vec<String>,
    pub fix: Option<String>,
}

impl SyntaxError {
    /// Creates a new syntax error at `span`.
    #[must_use]
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            message: message.into(),
            span,
            label: None,
            secondary: None,
            notes: Vec::new(),
            fix: None,
        }
    }

    /// Attaches a primary label message displayed under the caret.
    #[must_use]
    pub fn with_label(mut self, label: impl Into<String>) -> Self {
        self.label = Some(label.into());
        self
    }

    /// Attaches a secondary label (for example, pointing to an unclosed opener).
    #[must_use]
    pub fn with_secondary(mut self, span: Span, label: impl Into<String>) -> Self {
        self.secondary = Some((span, label.into()));
        self
    }

    /// Appends a note line (for example, showing how C reads an expression).
    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Attaches a `fix:` suggestion line.
    #[must_use]
    pub fn with_fix(mut self, fix: impl Into<String>) -> Self {
        self.fix = Some(fix.into());
        self
    }

    /// Converts this error into a `codespan-reporting` diagnostic.
    #[must_use]
    pub fn to_diagnostic(&self, file_id: ()) -> Diagnostic<()> {
        let mut primary = Label::primary(file_id, self.span.start..self.span.end);
        if let Some(label) = &self.label {
            primary = primary.with_message(label);
        }

        let mut labels = vec![primary];
        if let Some((sec_span, sec_msg)) = &self.secondary {
            labels.push(
                Label::secondary(file_id, sec_span.start..sec_span.end).with_message(sec_msg),
            );
        }

        let mut notes = self.notes.clone();
        if let Some(fix) = &self.fix {
            notes.push(format!("fix: {fix}"));
        }

        Diagnostic::error()
            .with_message(&self.message)
            .with_labels(labels)
            .with_notes(notes)
    }
}

impl fmt::Display for SyntaxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "error: {}", self.message)?;
        for note in &self.notes {
            write!(f, "\n  {note}")?;
        }
        if let Some(fix) = &self.fix {
            write!(f, "\n  fix: {fix}")?;
        }
        Ok(())
    }
}

impl std::error::Error for SyntaxError {}

/// Renders a single syntax error with `file:line:col`, source line, carets, and `fix:`.
#[must_use]
pub fn render_error(file_name: &str, source: &str, error: &SyntaxError) -> String {
    render_errors(file_name, source, std::slice::from_ref(error))
}

/// Renders all syntax errors in source order using `codespan-reporting` (plain text, no ANSI colors).
#[must_use]
pub fn render_errors(file_name: &str, source: &str, errors: &[SyntaxError]) -> String {
    let mut sorted: Vec<&SyntaxError> = errors.iter().collect();
    sorted.sort_by_key(|e| (e.span.start, e.span.end));

    let file = SimpleFile::new(file_name, source);
    let config = Config::default();
    let mut out = String::new();
    for error in sorted {
        let diag = error.to_diagnostic(());
        let _ = term::emit_to_string(&mut out, &config, &file, &diag);
    }
    out
}
