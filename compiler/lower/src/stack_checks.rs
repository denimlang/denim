//! Adds the stack test on entry to every recursive function, so that running out of stack is
//! a crash report instead of a segmentation fault.
//!
//! This runs after the proved checks are deleted, so the test is never proved away, never
//! counted as an unproved check, and present in every build.

use denim_mir::{CheckFact, CheckKind, MirModule, MirStmt};

pub(crate) fn add_stack_checks(mir: &mut MirModule) {
    for (id, below) in denim_mir::stack_needs(mir) {
        let f = &mut mir.functions[id.0];
        let check = MirStmt::Check {
            kind: CheckKind::StackDepth,
            span: f.span,
            line: f.decl_line,
            fact: Box::new(CheckFact::StackDepth { below }),
            proved: false,
            certified: false,
            check_id: 0,
            template_check_idx: None,
        };
        if let Some(entry) = f.blocks.first_mut() {
            entry.stmts.insert(0, check);
        }
    }
}
