//! Proof certifier: checks the certificates made by `denim-prove` again, on its own, before any runtime check is deleted.

#![forbid(unsafe_code)]

pub mod linear;

pub use linear::{
    LinearBlockCert as BlockCert, LinearCertRejection as CertRejection,
    LinearCertReport as CertReport, LinearFnCert as FnCert, LinearModuleCert as ModuleCert,
    certify_linear_module as certify_module, corrupt_first_linear_fact as corrupt_first_fact,
};
