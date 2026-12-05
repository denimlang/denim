//! Source spans and structured syntax diagnostics.

use std::fmt;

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

/// Message kinds rendered by proto-lang's unified diagnostic frame (`contracts.md` CNT-10).
///
/// Warnings do not exist: compiler diagnostics are either [`Error`](Self::Error) (stops the
/// build) or [`Hint`](Self::Hint) (an optional invitation). `proto report` reuses the exact
/// same frame with [`Check`](Self::Check).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum DiagnosticKind {
    #[default]
    Error,
    Hint,
    Check,
}

impl DiagnosticKind {
    /// Returns the lowercase kind name (`"error"`, `"hint"`, or `"check"`).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Hint => "hint",
            Self::Check => "check",
        }
    }
}

/// A single machine-applicable edit that is the ONLY fix for an error and cannot change behaviour.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SafeFix {
    pub span: Span,
    pub replacement: String,
    pub description: String,
}

/// A single-line code replacement rendered directly as the corrected line under `fix │`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodeFix {
    pub span: Span,
    pub replacement: String,
}

/// A single-line code fix in another file, rendered as `fix <file>:<line> │ <replacement>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalFix {
    pub file: String,
    pub line: usize,
    pub replacement: String,
}

/// A lexing or parsing diagnostic with source spans, optional context notes, and a suggested fix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyntaxError {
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

impl SyntaxError {
    /// Creates a new syntax error at `span`.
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

    /// Creates a proof-report runtime check diagnostic at `span`.
    #[must_use]
    pub fn check(message: impl Into<String>, span: Span) -> Self {
        Self {
            kind: DiagnosticKind::Check,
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

    /// Attaches a primary label message displayed beside the carets.
    #[must_use]
    pub fn with_label(mut self, label: impl Into<String>) -> Self {
        self.label = Some(label.into());
        self
    }

    /// Attaches a secondary location rendered as a short inline label (never a second frame).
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

    /// Appends a `known:` fact line (`contracts.md` CNT-10).
    #[must_use]
    pub fn with_known(mut self, known: impl Into<String>) -> Self {
        self.notes.push(format!("known: {}", known.into()));
        self
    }

    /// Appends a `missing:` fact line (`contracts.md` CNT-10).
    #[must_use]
    pub fn with_missing(mut self, missing: impl Into<String>) -> Self {
        self.notes.push(format!("missing: {}", missing.into()));
        self
    }

    /// Attaches a prose `fix` suggestion line (used when no single-line code edit applies).
    #[must_use]
    pub fn with_fix(mut self, fix: impl Into<String>) -> Self {
        self.fix = Some(fix.into());
        self
    }

    /// Attaches a prose `hint:` line rendered even when a code `fix │` line is also present.
    #[must_use]
    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

    /// Attaches a single-line code edit shown as the corrected source line under `fix │`.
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

    /// Attaches a machine-applicable safe fix (`proto fix`) when this is the sole behaviour-preserving fix.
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
}

impl fmt::Display for SyntaxError {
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

impl std::error::Error for SyntaxError {}
