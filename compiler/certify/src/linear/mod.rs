//! The linear certifier: facts, goals, statement meaning, proof steps, function summaries and verification.

pub mod facts;
pub mod goals;
pub mod meaning;
pub mod recipe;
pub mod summary;
pub mod vars;
pub mod verify;

#[cfg(test)]
mod tests_meaning;
#[allow(clippy::too_many_lines)]
#[cfg(test)]
mod tests_verify;

pub use facts::{
    Affine, Fact, FactBank, Ineq, LinExpr, NeFact, StateAtom, StateFact, StateIneq, StateNe,
    StateTerm, VarSnapshot,
};
pub use goals::{CheckCert, Goal, check_goal, verify_check_cert};
pub use recipe::{
    FactProof, FactRef, NeProof, Recipe, Step, check_dead, check_guarded_fact, check_guarded_ne,
    check_ne_proof, check_recipe,
};
pub use summary::{
    LinearSummary, ReturnCert, SummaryFact, SummaryIneq, SummaryLookup, SummaryVar, WriteEffect,
};
pub use vars::{
    AtomVar, BaseVar, ElemIndex, ElemStep, MIN_MAXINT, PlacePath, Var, VarLeaf, payload_tag,
};
pub use verify::{
    EdgeCert, IntSpecCerts, LinearBlockCert, LinearCertRejection, LinearCertReport, LinearFnCert,
    LinearModuleCert, certify_linear_module, corrupt_first_linear_fact,
};
