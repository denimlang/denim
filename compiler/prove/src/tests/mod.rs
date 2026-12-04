mod core;
mod soundness;
mod summaries;

use proto_mir::lower;
use proto_sema::{check, render_errors};

use crate::{ProofSummary, prove_module};

pub(super) fn prove_src(file_name: &str, src: &str) -> (proto_mir::MirModule, ProofSummary) {
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors(file_name, src, &checked.errors)
    );
    let mut mir = lower(file_name, src, &checked.module);
    let summary = prove_module(&mut mir);
    (mir, summary)
}


pub(super) fn checks_in_fn<'a>(summary: &'a ProofSummary, fn_name: &str) -> Vec<&'a crate::CheckReportEntry> {
    summary
        .entries
        .iter()
        .filter(|e| e.fn_name == fn_name)
        .collect()
}

