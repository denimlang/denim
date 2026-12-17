#![forbid(unsafe_code)]

mod elem_rules;
mod ghost;
mod liveness;
mod ownership;
mod rule_check_fns;
mod struct_rules;
mod views;

use denim_mir::{FnId, MirLocalId, MirModule, Span};
use denim_syntax::{Fix, FixTarget, SyntaxError};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CopyViewSite {
    Return,
    Lock,
    Store,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckFix {
    ArenaCloneExpr,
    ArenaReturnExpr,
    ArenaPushArg,
    ArenaCallMut,
    ArenaCallClosure,
    ArenaCallLock,
    ArenaOpaqueFnCall,
    CalleeArenaCallback,
    CalleeLocalCallback,
    OwnParamViewReturn,
    OwnParamViewStore,
    ReturnLocalView {
        fn_id: FnId,
        local_id: MirLocalId,
    },
    ViewInOwnedSlot,
    ViewInOwnedSlotParam,
    BorrowIntoTypeParam,
    BorrowIndexElem,
    TakeOrReplace,
    StringReadNeedsOwn {
        read_span: Span,
    },
    InnerLocalBorrow {
        fn_id: FnId,
        src_id: MirLocalId,
        dest_id: MirLocalId,
    },
    CopyViewEscape {
        fn_id: FnId,
        src_id: MirLocalId,
        dest_id: Option<MirLocalId>,
        site: CopyViewSite,
        clone_in: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckError {
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub secondary: Vec<(Span, String)>,
    pub hint: Option<String>,
    pub fix: Option<Fix>,
    pub check_fix: Option<CheckFix>,
}

impl CheckError {
    #[must_use]
    pub fn new(message: impl Into<String>, span: Span) -> Self {
        Self {
            message: message.into(),
            span,
            label: None,
            secondary: Vec::new(),
            hint: None,
            fix: None,
            check_fix: None,
        }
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
    pub fn with_fix(mut self, hint: impl Into<String>) -> Self {
        self.hint = Some(hint.into());
        self
    }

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

    #[must_use]
    pub fn with_check_fix(mut self, kind: CheckFix) -> Self {
        self.check_fix = Some(kind);
        self
    }

    #[must_use]
    pub fn to_syntax_error(&self) -> SyntaxError {
        let mut diag = SyntaxError::new(self.message.clone(), self.span);
        if let Some(ref label) = self.label {
            diag = diag.with_label(label.clone());
        }
        for (sec_span, sec_label) in &self.secondary {
            diag = diag.with_secondary(*sec_span, sec_label.clone());
        }
        diag.hint.clone_from(&self.hint);
        diag.fix.clone_from(&self.fix);
        diag
    }
}

pub fn check_module(source: &str, mir: &mut MirModule) -> Vec<CheckError> {
    let mut errors = Vec::new();
    let fn_count = mir.functions.len();
    let (escape_summaries, keeping_fns) = views::infer_escape_summaries(mir);
    let impure_fns = ghost::compute_impure_fns(mir);

    let mut inst_reported = std::collections::HashSet::new();
    for fn_idx in 0..fn_count {
        if mir.functions[fn_idx].instantiated_from.is_some() {
            views::check_fn_clone_in(source, mir, fn_idx, &mut inst_reported, &mut errors);
            continue;
        }
        let flow_info = views::check_fn_views(
            source,
            mir,
            fn_idx,
            &escape_summaries,
            &keeping_fns,
            &mut errors,
        );

        elem_rules::check_fn_elem_rules(source, mir, fn_idx, &mut errors);

        ownership::check_fn_ownership(
            source,
            mir,
            fn_idx,
            &escape_summaries,
            flow_info.as_ref(),
            &mut errors,
        );

        ghost::check_fn_ghosts(source, mir, fn_idx, &impure_fns, &mut errors);
        struct_rules::check_fn_struct_rules(source, mir, fn_idx, &mut errors);
    }

    errors.sort_by_key(|e| (e.span.start, e.span.end));
    errors
}

#[must_use]
pub fn render_error(file_name: &str, source: &str, err: &CheckError) -> String {
    denim_syntax::render_error(file_name, source, &err.to_syntax_error())
}

#[must_use]
pub fn render_errors(file_name: &str, source: &str, errors: &[CheckError]) -> String {
    let syntax_errs: Vec<SyntaxError> = errors.iter().map(CheckError::to_syntax_error).collect();
    denim_syntax::render_errors(file_name, source, &syntax_errs)
}

#[must_use]
pub fn render_errors_short(file_name: &str, source: &str, errors: &[CheckError]) -> String {
    let syntax_errs: Vec<SyntaxError> = errors.iter().map(CheckError::to_syntax_error).collect();
    denim_syntax::render_errors_short(file_name, source, &syntax_errs)
}

pub(crate) fn effective_span(source: &str, span: Span, line_no: u32) -> Span {
    if span.end > span.start && span.end <= source.len() {
        span
    } else {
        span_of_line(source, line_no)
    }
}

pub(crate) fn span_of_line(source: &str, line_no: u32) -> Span {
    if line_no == 0 {
        return Span::new(0, 0);
    }
    let mut cur_line = 1u32;
    let mut start = 0usize;
    for (idx, b) in source.bytes().enumerate() {
        if cur_line == line_no {
            let line_end = source[start..]
                .find('\n')
                .map_or(source.len(), |off| start + off);
            let slice = &source[start..line_end];
            let trimmed_start = start + slice.len().saturating_sub(slice.trim_start().len());
            let trimmed_end = trimmed_start + slice.trim().len();
            return Span::new(trimmed_start, trimmed_end.max(trimmed_start));
        }
        if b == b'\n' {
            cur_line += 1;
            start = idx + 1;
        }
    }
    if cur_line == line_no && start <= source.len() {
        let slice = &source[start..];
        let trimmed_start = start + slice.len().saturating_sub(slice.trim_start().len());
        let trimmed_end = trimmed_start + slice.trim().len();
        return Span::new(trimmed_start, trimmed_end.max(trimmed_start));
    }
    Span::new(0, 0)
}

pub(crate) fn line_of_offset(source: &str, byte_offset: usize) -> u32 {
    let clamped = byte_offset.min(source.len());
    let mut line = 1u32;
    for &b in &source.as_bytes()[..clamped] {
        if b == b'\n' {
            line += 1;
        }
    }
    line
}

pub(crate) fn push_unique(
    errors: &mut Vec<CheckError>,
    reported: &mut std::collections::HashSet<(u32, String)>,
    line: u32,
    key: String,
    err: CheckError,
) {
    if reported.insert((line, key)) {
        errors.push(err);
    }
}

#[cfg(test)]
mod tests;
