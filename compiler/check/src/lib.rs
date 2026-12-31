//! Safety checks on MIR: ownership, views, ghosts, and element and struct rules, with the errors they report.

#![forbid(unsafe_code)]

mod elem_rules;
mod ghost;
mod liveness;
mod ownership;
mod rule_check_fns;
mod struct_rules;
mod views;

use denim_mir::{FnId, LoanKind, MirLocalId, MirModule, Span};
use denim_syntax::SyntaxError;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CopyViewSite {
    Return,
    Lock,
    Store,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckFix {
    ArenaCloneExpr,
    ArenaReturnExpr,
    ArenaPushArg,
    ArenaNoClone,
    ArenaCallMut,
    ArenaMixedValues {
        container: MirLocalId,
    },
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
    NestedElemRule,
    HolderDrops {
        fn_id: FnId,
        holder: MirLocalId,
        line: u32,
    },
    TakeOrReplace {
        has_take: bool,
    },
    StringReadNeedsOwn {
        read_span: Span,
    },
    InnerLocalBorrow {
        fn_id: FnId,
        src_id: MirLocalId,
        dest_id: MirLocalId,
        dest_name: String,
    },
    CellCopy {
        is_payload: bool,
    },
    CopyViewEscape {
        fn_id: FnId,
        src_id: MirLocalId,
        dest_id: Option<MirLocalId>,
        site: CopyViewSite,
        clone_in: bool,
        holds_view: bool,
    },
    BindTemporaryFirst {
        dest_name: String,
    },
    BorrowFromParam,
    BorrowingClosureOrCopy,
    CellMethods,
    CloneBeforeLock,
    CloneBeforeMove {
        name: String,
    },
    CloneBeforeMovingField {
        field: String,
    },
    CloneInstead,
    CloneLocal {
        name: String,
    },
    CloneNotCloneIn,
    CloneOrPop,
    CloneSelfInFormat {
        is_string: bool,
    },
    CloneViewThere,
    CopyFirst,
    CopyOrDeclareInner,
    DifferentIndices,
    DisjointRanges,
    DropWeakHandles,
    FieldMovedEarlier {
        field: String,
        whole: String,
    },
    FieldMovedInPreviousPass {
        field: String,
    },
    FreedWhileBorrowed {
        holder: String,
        target: Option<String>,
    },
    GhostCallNamedFn,
    GhostCallPureFn,
    GhostKeepPure {
        name: String,
    },
    LoanConflict {
        kind: LoanKind,
        mutable: bool,
        holder: String,
        holder_is_temp: bool,
        used_until: Option<u32>,
        target_name: String,
    },
    MakeWithCurrentAlloc,
    MovedInPreviousPass {
        name: String,
    },
    MovedOnLine {
        name: String,
        line: u32,
    },
    MovedTwice {
        name: String,
        in_call: bool,
    },
    OwnCapturedClosure,
    OwnClosureMovesCaptures,
    OwnClosureOrDeclareOuter {
        name: String,
    },
    OwnClosureOwnsCaptures,
    OwnParamOrClone {
        name: String,
    },
    ReturnOwnedValue,
    SeparateStatement,
    StoreOwnText {
        holds_text: bool,
    },
    StoreOwnedList,
    UseDifferentIndices,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckError {
    pub message: String,
    pub span: Span,
    pub label: Option<String>,
    pub secondary: Vec<(Span, String)>,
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
        diag
    }
}

pub fn check_module(source: &str, mir: &mut MirModule) -> Vec<CheckError> {
    let mut errors = Vec::new();
    let fn_count = mir.functions.len();
    let (mut escape_summaries, keeping_fns) = views::infer_escape_summaries(mir);
    let mut self_view_errors = Vec::new();
    ownership::check_self_views(source, mir, &mut escape_summaries, &mut self_view_errors);
    let impure_fns = ghost::compute_impure_fns(mir);

    let mut inst_reported = std::collections::HashSet::new();
    for fn_idx in 0..fn_count {
        ownership::check_fn_cell_copies(source, mir, fn_idx, &mut errors);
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

    self_view_errors.retain(|new| {
        errors
            .iter()
            .all(|e| new.span.end <= e.span.start || e.span.end <= new.span.start)
    });
    errors.append(&mut self_view_errors);
    errors.sort_by_key(|e| (e.span.start, e.span.end));
    errors.dedup_by(|a, b| a.span == b.span && a.message == b.message);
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
    let start = if line_no == 1 {
        0
    } else {
        let Some((newline, _)) = source.match_indices('\n').nth(line_no as usize - 2) else {
            return Span::new(0, 0);
        };
        newline + 1
    };
    let line = source[start..].split('\n').next().unwrap_or("");
    let trimmed_start = start + line.len() - line.trim_start().len();
    Span::new(trimmed_start, trimmed_start + line.trim().len())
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
