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

/// Where a code fix applies (`contracts.md` CNT-10).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FixTarget {
    /// Replaces `span` on the primary diagnostic's line (or another line in the same file).
    SameLine(Span),
    /// Replaces `span` on an explicit 1-based line in the same file (`fix <line> │ ...`).
    Line { line: usize, span: Span },
    /// Replaces a full line in another file (`fix <path>:<line> │ ...`).
    File { path: String, line: usize },
}

/// A single-line code fix rendered under `fix │`, optionally auto-applied by `proto fix`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Fix {
    pub target: FixTarget,
    pub code: String,
    pub safe: bool,
    pub description: Option<String>,
}

impl Fix {
    /// Returns the byte span in the current file if this fix targets the same file.
    #[must_use]
    pub const fn span(&self) -> Option<Span> {
        match self.target {
            FixTarget::SameLine(sp) | FixTarget::Line { span: sp, .. } => Some(sp),
            FixTarget::File { .. } => None,
        }
    }
}

/// Structured note tag allowed on a diagnostic (`contracts.md` CNT-10).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum NoteTag {
    Fix,
    Or,
    Known,
    Missing,
}

impl NoteTag {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fix => "fix",
            Self::Or => "or",
            Self::Known => "known",
            Self::Missing => "missing",
        }
    }
}

/// A tagged diagnostic note line (`fix`, `or`, `known`, or `missing`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TaggedNote {
    pub tag: NoteTag,
    pub text: String,
}

impl fmt::Display for TaggedNote {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.tag.as_str(), self.text)
    }
}

/// A lexing or parsing diagnostic with source spans, tagged notes, hint, and code fix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyntaxError {
    pub kind: DiagnosticKind,
    pub context: Option<String>,
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub secondary: Vec<(Span, String)>,
    pub notes: Vec<TaggedNote>,
    pub hint: Option<String>,
    pub fix: Option<Fix>,
}

impl SyntaxError {
    /// Creates a new syntax error at `span`.
    #[must_use]
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            kind: DiagnosticKind::Error,
            context: None,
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
            context: None,
            message: message.into(),
            span,
            label: None,
            secondary: Vec::new(),
            notes: Vec::new(),
            hint: None,
            fix: None,
        }
    }

    /// Creates a proof-report runtime check diagnostic at `span`.
    #[must_use]
    pub fn check(message: impl Into<String>, span: Span) -> Self {
        Self {
            kind: DiagnosticKind::Check,
            context: None,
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

    /// Attaches a short context prefix rendered between location and message (e.g. `"in main"`).
    #[must_use]
    pub fn with_context(mut self, context: impl Into<String>) -> Self {
        self.context = Some(context.into());
        self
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
        self.secondary.push((span, label.into()));
        self
    }

    /// Appends a `fix` code-suggestion note line (`contracts.md` CNT-08 / CNT-10).
    #[must_use]
    pub fn with_fix_note(mut self, code: impl Into<String>) -> Self {
        self.notes.push(TaggedNote {
            tag: NoteTag::Fix,
            text: code.into(),
        });
        self
    }

    /// Appends an `or` alternative code-suggestion note line (`contracts.md` CNT-08 / CNT-10).
    #[must_use]
    pub fn with_or_note(mut self, code: impl Into<String>) -> Self {
        self.notes.push(TaggedNote {
            tag: NoteTag::Or,
            text: code.into(),
        });
        self
    }

    /// Appends a `known:` fact line (`contracts.md` CNT-10).
    #[must_use]
    pub fn with_known(mut self, known: impl Into<String>) -> Self {
        self.notes.push(TaggedNote {
            tag: NoteTag::Known,
            text: known.into(),
        });
        self
    }

    /// Appends a `missing:` fact line (`contracts.md` CNT-10).
    #[must_use]
    pub fn with_missing(mut self, missing: impl Into<String>) -> Self {
        self.notes.push(TaggedNote {
            tag: NoteTag::Missing,
            text: missing.into(),
        });
        self
    }

    /// Attaches a prose `hint:` line (used when no single-line code edit applies, or as prose reason).
    #[must_use]
    pub fn with_fix(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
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

    /// Attaches a machine-applicable safe fix (`proto fix`) when this is the sole behaviour-preserving fix.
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
        if let Some(hint) = &self.hint {
            write!(f, "\n  fix: {hint}")?;
        }
        Ok(())
    }
}

impl std::error::Error for SyntaxError {}
