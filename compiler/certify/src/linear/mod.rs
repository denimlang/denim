//! Linear-arithmetic certificate checker (`certify-linear.md`, M5c item 15).
//!
//! Separates *what MIR means* (`meaning`) from *how proofs are checked* (`recipe`):
//! - `vars`: tracked integer variables (`PlacePath`, `len`, `tag`, `payload`, `MININT`/`MAXINT`).
//! - `facts`: linear inequalities, guarded facts, and per-block versioned `FactBank`.
//! - `recipe`: `Add`, `Round`, and `Use` steps verified in checked `i128` arithmetic.
//! - `goals`: linear goals for every `MirStmt::Check` kind.
//! - `meaning`: the trusted MIR meaning table (rvalues, statements, terminators).
//! - `summary`: function summaries, write-effect verification, and two-tier SCC lookup.
//! - `verify`: bottom-up SCC module verifier (`certify_linear_module`).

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
    VarSnapshot,
};
pub use goals::{CheckCert, Goal, check_goal, verify_check_cert};
pub use recipe::{
    FactProof, FactRef, NeProof, Recipe, Step, check_dead, check_guarded_fact, check_guarded_ne,
    check_ne_proof, check_recipe,
};
pub use summary::{
    LinearSummary, ReturnCert, SummaryFact, SummaryIneq, SummaryLookup, SummaryVar, WriteEffect,
};
pub use vars::{BaseVar, MIN_MAXINT, PlacePath, Var, VarLeaf, payload_tag};
pub use verify::{
    EdgeCert, LinearBlockCert, LinearCertRejection, LinearCertReport, LinearFnCert,
    LinearModuleCert, certify_linear_module, corrupt_first_linear_fact,
};
