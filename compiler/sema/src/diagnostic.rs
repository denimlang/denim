//! Semantic diagnostics rendered with `proto-syntax`'s `codespan-reporting` formatter.

use std::fmt;

use proto_syntax::{Span, SyntaxError};

/// A name-resolution or type-checking error with `codespan-reporting` metadata and a `fix:` line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaError {
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub secondary: Option<(Span, String)>,
    pub notes: Vec<String>,
    pub fix: Option<String>,
}

impl SemaError {
    /// Creates a new semantic error at `span`.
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

    #[must_use]
    pub fn with_label(mut self, label: impl Into<String>) -> Self {
        self.label = Some(label.into());
        self
    }

    #[must_use]
    pub fn with_secondary(mut self, span: Span, label: impl Into<String>) -> Self {
        self.secondary = Some((span, label.into()));
        self
    }

    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    #[must_use]
    pub fn with_fix(mut self, fix: impl Into<String>) -> Self {
        self.fix = Some(fix.into());
        self
    }

    /// Converts to `proto_syntax::SyntaxError` for unified `codespan-reporting` rendering.
    #[must_use]
    pub fn to_syntax_error(&self) -> SyntaxError {
        SyntaxError {
            message: self.message.clone(),
            span: self.span,
            label: self.label.clone(),
            secondary: self.secondary.clone(),
            notes: self.notes.clone(),
            fix: self.fix.clone(),
        }
    }
}

impl From<SyntaxError> for SemaError {
    fn from(err: SyntaxError) -> Self {
        Self {
            message: err.message,
            span: err.span,
            label: err.label,
            secondary: err.secondary,
            notes: err.notes,
            fix: err.fix,
        }
    }
}

impl fmt::Display for SemaError {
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

impl std::error::Error for SemaError {}

/// Renders a single semantic error using `codespan-reporting` (`file:line:col`, caret, `fix:`).
#[must_use]
pub fn render_error(file_name: &str, source: &str, error: &SemaError) -> String {
    render_errors(file_name, source, std::slice::from_ref(error))
}

/// Renders all semantic errors in source order using `codespan-reporting`.
#[must_use]
pub fn render_errors(file_name: &str, source: &str, errors: &[SemaError]) -> String {
    let syntax_errors: Vec<SyntaxError> = errors.iter().map(SemaError::to_syntax_error).collect();
    proto_syntax::render_errors(file_name, source, &syntax_errors)
}
