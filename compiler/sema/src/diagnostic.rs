//! Semantic diagnostics rendered with `proto-syntax`'s CNT-10 formatter.

use std::fmt;

use proto_syntax::{CodeFix, DiagnosticKind, ExternalFix, SafeFix, Span, SyntaxError};

/// A name-resolution or type-checking diagnostic with source span, notes, and a suggested fix.
///
/// Only two kinds exist (`contracts.md` CNT-10): [`DiagnosticKind::Error`] and [`DiagnosticKind::Hint`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SemaError {
    pub kind: DiagnosticKind,
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub secondary: Option<(Span, String)>,
    pub notes: Vec<String>,
    pub fix: Option<String>,
    pub hint: Option<String>,
    pub code_fix: Option<CodeFix>,
    pub external_fix: Option<ExternalFix>,
    pub safe_fix: Option<SafeFix>,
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
            secondary: None,
            notes: Vec::new(),
            fix: None,
            hint: None,
            code_fix: None,
            external_fix: None,
            safe_fix: None,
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
            secondary: None,
            notes: Vec::new(),
            fix: None,
            hint: None,
            code_fix: None,
            external_fix: None,
            safe_fix: None,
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
        self.secondary = Some((span, label.into()));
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
    pub fn with_fix(mut self, fix: impl Into<String>) -> Self {
        self.fix = Some(fix.into());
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
        self.code_fix = Some(CodeFix {
            span,
            replacement: replacement.into(),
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
        self.external_fix = Some(ExternalFix {
            file: file.into(),
            line,
            replacement: replacement.into(),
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
        self.safe_fix = Some(SafeFix {
            span,
            replacement: replacement.into(),
            description: description.into(),
        });
        self
    }

    /// Converts to `proto_syntax::SyntaxError` for unified rendering.
    #[must_use]
    pub fn to_syntax_error(&self) -> SyntaxError {
        SyntaxError {
            kind: self.kind,
            message: self.message.clone(),
            span: self.span,
            label: self.label.clone(),
            secondary: self.secondary.clone(),
            notes: self.notes.clone(),
            fix: self.fix.clone(),
            hint: self.hint.clone(),
            code_fix: self.code_fix.clone(),
            external_fix: self.external_fix.clone(),
            safe_fix: self.safe_fix.clone(),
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
            fix: err.fix,
            hint: err.hint,
            code_fix: err.code_fix,
            external_fix: err.external_fix,
            safe_fix: err.safe_fix,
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
        if let Some(fix) = &self.fix {
            write!(f, "\n  fix: {fix}")?;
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
