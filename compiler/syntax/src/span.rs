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

/// Message kinds rendered by proto-lang's unified diagnostic frame (`contracts.md` §5).
///
/// Warnings do not exist: compiler diagnostics are either [`Error`](Self::Error) (stops the
/// build) or [`Hint`](Self::Hint) (an optional invitation). `proto report` reuses the exact
/// same frame with [`Check`](Self::Check) (`check:`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum DiagnosticKind {
    #[default]
    Error,
    Hint,
    Check,
}

impl DiagnosticKind {
    /// Returns the lowercase prefix printed before the message (`"error"`, `"hint"`, or `"check"`).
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
            safe_fix: None,
        }
    }

    /// Creates a proof-report runtime check diagnostic (`check:`) at `span`.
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

    /// Attaches a `fix:` suggestion line containing concrete code.
    #[must_use]
    pub fn with_fix(mut self, fix: impl Into<String>) -> Self {
        self.fix = Some(fix.into());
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

    /// Converts this diagnostic into a `codespan-reporting` diagnostic.
    ///
    /// Note: `DiagnosticKind::Hint` maps onto `Diagnostic::help()` internally and is
    /// prefixed with `hint:` during rendering in [`render_errors`].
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
            if matches!(self.kind, DiagnosticKind::Check) {
                notes.push(format!("fix:     {fix}"));
            } else {
                notes.push(format!("fix: {fix}"));
            }
        }

        let diag = match self.kind {
            DiagnosticKind::Error => Diagnostic::error(),
            DiagnosticKind::Hint | DiagnosticKind::Check => Diagnostic::help(),
        };

        diag.with_message(&self.message)
            .with_labels(labels)
            .with_notes(notes)
    }
}

impl fmt::Display for SyntaxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.kind.as_str(), self.message)?;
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

/// Renders a single syntax diagnostic with `file:line:col`, source line, carets, and `fix:`.
#[must_use]
pub fn render_error(file_name: &str, source: &str, error: &SyntaxError) -> String {
    render_errors(file_name, source, std::slice::from_ref(error))
}

/// Renders all syntax diagnostics in source order using `codespan-reporting` (plain text, no ANSI colors).
#[must_use]
pub fn render_errors(file_name: &str, source: &str, errors: &[SyntaxError]) -> String {
    let mut sorted: Vec<&SyntaxError> = errors.iter().collect();
    sorted.sort_by_key(|e| (e.span.start, e.span.end));

    let file = SimpleFile::new(file_name, source);
    let default_config = Config::default();
    let check_config = Config {
        before_label_lines: 1,
        ..Config::default()
    };
    let mut out = String::new();
    for error in sorted {
        let diag = error.to_diagnostic(());
        match error.kind {
            DiagnosticKind::Error => {
                let _ = term::emit_to_string(&mut out, &default_config, &file, &diag);
            }
            DiagnosticKind::Hint => {
                let mut buf = String::new();
                let _ = term::emit_to_string(&mut buf, &default_config, &file, &diag);
                if let Some(rest) = buf.strip_prefix("help") {
                    out.push_str("hint");
                    out.push_str(rest);
                } else {
                    out.push_str(&buf);
                }
            }
            DiagnosticKind::Check => {
                let mut buf = String::new();
                let _ = term::emit_to_string(&mut buf, &check_config, &file, &diag);
                if let Some(rest) = buf.strip_prefix("help") {
                    out.push_str("check");
                    out.push_str(rest);
                } else {
                    out.push_str(&buf);
                }
            }
        }
    }
    out
}
