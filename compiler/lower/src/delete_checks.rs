//! Trusted check deletion (`CHK-12`, `M5c` item 16).
//!
//! A `MirStmt::Check` is deleted ONLY when `proto-certify` has marked `certified == true`.
//! `proved == true` alone NEVER deletes a runtime check.

use proto_mir::{MirFn, MirStmt};

/// Deletes only checks explicitly certified by `proto-certify`.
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
