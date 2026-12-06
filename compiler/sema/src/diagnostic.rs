//! Semantic diagnostics rendered with `proto-syntax`'s CNT-10 formatter.

use std::fmt;

use proto_syntax::{DiagnosticKind, Fix, FixTarget, Span, SyntaxError};

/// A name-resolution or type-checking diagnostic with source span, notes, hint, and code fix.
///
/// Only two kinds exist (`contracts.md` CNT-10): [`DiagnosticKind::Error`] and [`DiagnosticKind::Hint`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaError {
    pub kind: DiagnosticKind,
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub secondary: Vec<(Span, String)>,
    pub notes: Vec<String>,
    pub hint: Option<String>,
    pub fix: Option<Fix>,
}

impl SemaError {
    /// Creates a new semantic error at `span`.
    #[must_use]
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            kind: DiagnosticKind::Error,
            message: message.into(),
            span,
            label: None,
            secondary: Vec::new(),
            notes: Vec::new(),
            hint: None,
            fix: None,
        }
    }

    /// Creates a non-blocking hint diagnostic at `span`.
    #[must_use]
    pub fn hint(message: impl Into<String>, span: Span) -> Self {
        Self {
            kind: DiagnosticKind::Hint,
            message: message.into(),
            span,
            label: None,
            secondary: Vec::new(),
            notes: Vec::new(),
            hint: None,
            fix: None,
        }
    }

    /// Returns `true` if this diagnostic is an error (stops the build).
    #[must_use]
    pub const fn is_error(&self) -> bool {
        matches!(self.kind, DiagnosticKind::Error)
    }

    /// Returns `true` if this diagnostic is a hint (never stops the build).
    #[must_use]
    pub const fn is_hint(&self) -> bool {
        matches!(self.kind, DiagnosticKind::Hint)
    }

    #[must_use]
    pub fn with_label(mut self, label: impl Into<String>) -> Self {
        self.label = Some(label.into());
        self
    }

    #[must_use]
    pub fn with_secondary(mut self, span: Span, label: impl Into<String>) -> Self {
        self.secondary.push((span, label.into()));
        self
    }

    #[must_use]
    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Appends a `known:` fact line (`contracts.md` §5).
    #[must_use]
    pub fn with_known(mut self, known: impl Into<String>) -> Self {
        self.notes.push(format!("known: {}", known.into()));
        self
    }

    /// Appends a `missing:` fact line (`contracts.md` §5).
    #[must_use]
    pub fn with_missing(mut self, missing: impl Into<String>) -> Self {
        self.notes.push(format!("missing: {}", missing.into()));
        self
    }

    #[must_use]
    pub fn with_fix(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    #[must_use]
    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    /// Attaches a single-line code replacement rendered as the corrected line under `fix │`.
    #[must_use]
    pub fn with_code_fix(mut self, span: Span, replacement: impl Into<String>) -> Self {
        self.fix = Some(Fix {
            target: FixTarget::SameLine(span),
            code: replacement.into(),
            safe: false,
            description: None,
        });
        self
    }

    /// Attaches a single-line code fix in another file (`fix <file>:<line> │ <replacement>`).
    #[must_use]
    pub fn with_external_fix(
        mut self,
        file: impl Into<String>,
        line: usize,
        replacement: impl Into<String>,
    ) -> Self {
        self.fix = Some(Fix {
            target: FixTarget::File {
                path: file.into(),
                line,
            },
            code: replacement.into(),
            safe: false,
            description: None,
        });
        self
    }

    #[must_use]
    pub fn with_safe_fix(
        mut self,
        span: Span,
        replacement: impl Into<String>,
        description: impl Into<String>,
    ) -> Self {
        self.fix = Some(Fix {
            target: FixTarget::SameLine(span),
            code: replacement.into(),
            safe: true,
            description: Some(description.into()),
        });
        self
    }

    /// Converts to `proto_syntax::SyntaxError` for unified rendering.
    #[must_use]
    pub fn to_syntax_error(&self) -> SyntaxError {
        SyntaxError {
            kind: self.kind,
            context: None,
            message: self.message.clone(),
            span: self.span,
            label: self.label.clone(),
            secondary: self.secondary.clone(),
            notes: self.notes.clone(),
            hint: self.hint.clone(),
            fix: self.fix.clone(),
        }
    }
}

impl From<SyntaxError> for SemaError {
    fn from(err: SyntaxError) -> Self {
        Self {
            kind: err.kind,
            message: err.message,
            span: err.span,
            label: err.label,
            secondary: err.secondary,
            notes: err.notes,
            hint: err.hint,
            fix: err.fix,
        }
    }
}

impl fmt::Display for SemaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if matches!(self.kind, DiagnosticKind::Hint) {
            write!(f, "hint: {}", self.message)?;
        } else {
            write!(f, "{}", self.message)?;
        }
        for note in &self.notes {
            write!(f, "\n  {note}")?;
        }
        if let Some(hint) = &self.hint {
            write!(f, "\n  fix: {hint}")?;
        }
        Ok(())
    }
}

impl std::error::Error for SemaError {}

/// Renders a single semantic error in full CNT-10 layout.
#[must_use]
pub fn render_error(file_name: &str, source: &str, error: &SemaError) -> String {
    render_errors(file_name, source, std::slice::from_ref(error))
}

/// Renders all semantic errors in source order in full CNT-10 layout.
#[must_use]
pub fn render_errors(file_name: &str, source: &str, errors: &[SemaError]) -> String {
    let syntax_errors: Vec<SyntaxError> = errors.iter().map(SemaError::to_syntax_error).collect();
    proto_syntax::render_errors(file_name, source, &syntax_errors)
}

/// Renders a single semantic error in `--short` diff form.
#[must_use]
pub fn render_error_short(file_name: &str, source: &str, error: &SemaError) -> String {
    render_errors_short(file_name, source, std::slice::from_ref(error))
}

/// Renders all semantic errors in source order in `--short` diff form.
#[must_use]
pub fn render_errors_short(file_name: &str, source: &str, errors: &[SemaError]) -> String {
    let syntax_errors: Vec<SyntaxError> = errors.iter().map(SemaError::to_syntax_error).collect();
    proto_syntax::render_errors_short(file_name, source, &syntax_errors)
}
