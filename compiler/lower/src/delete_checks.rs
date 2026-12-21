//! Deletes the runtime checks that the certifier has marked as proved.

use denim_mir::{MirFn, MirStmt};

pub(crate) fn delete_certified_checks(f: &mut MirFn) {
    for bb in &mut f.blocks {
        bb.stmts.retain(|stmt| {
            !matches!(
                stmt,
                MirStmt::Check {
                    certified: true,
                    ..
                }
            )
        });
    }
}
