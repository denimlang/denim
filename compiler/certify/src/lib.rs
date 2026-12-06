//! Trusted linear-arithmetic certificate checker (`proto-certify`, `CHK-12`):
//! 1. Entry state implies `blocks[0]`.
//! 2. Each CFG edge meets its target block's linear state via checked `i128` recipes.
//! 3. Each `MirStmt::Check { proved: true }` meets its linear goal at that program point.
//! 4. Function summaries verify bottom-up in SCC order.

#![forbid(unsafe_code)]

pub mod linear;

pub use linear::{
    LinearBlockCert as BlockCert, LinearCertRejection as CertRejection,
    LinearCertReport as CertReport, LinearFnCert as FnCert, LinearModuleCert as ModuleCert,
    certify_linear_module as certify_module, corrupt_first_linear_fact as corrupt_first_fact,
};
