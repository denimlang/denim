use proto_mir::{MirFn, MirStmt};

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
