//! Unit tests for the proof store: codec round-trips, key invalidation, re-checking, and size-cap eviction.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::Duration;

use denim_certify::linear::{
    BaseVar, CheckCert, EdgeCert, FactProof, FactRef, LinearBlockCert, LinearFnCert, LinearSummary,
    NeProof, PlacePath, Recipe, ReturnCert, StateAtom, StateFact, StateIneq, StateNe, StateTerm,
    Step, SummaryFact, SummaryIneq, SummaryVar, VarLeaf, WriteEffect,
};

use super::codec::{decode_cert_bundle, encode_cert_bundle};
use super::{DEFAULT_MAX_BYTES, ProofStore};
use crate::prove_module_with_store;

static TEST_DIR_SEQ: AtomicUsize = AtomicUsize::new(0);

fn fresh_store_dir(tag: &str) -> PathBuf {
    let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "denim_proof_store_test_{tag}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp proof store dir");
    dir
}

fn lower_src(src: &str) -> denim_mir::MirModule {
    let checked = denim_sema::check(src);
    assert!(
        checked.errors.is_empty(),
        "sema errors: {:?}",
        checked.errors
    );
    denim_mir::lower("test.den", src, &checked.module)
}

fn dir_cert_files(dir: &std::path::Path) -> Vec<(PathBuf, u64)> {
    fs::read_dir(dir)
        .expect("read store dir")
        .flatten()
        .filter_map(|e| {
            let p = e.path();
            (p.extension().and_then(|x| x.to_str()) == Some("cert"))
                .then(|| (p, e.metadata().expect("meta").len()))
        })
        .collect()
}

fn sample_full_cert() -> LinearFnCert {
    let path = PlacePath {
        deref: true,
        local: 2,
        fields: vec![0, 1],
    };
    let mut terms = BTreeMap::new();
    terms.insert(StateTerm::Var(BaseVar::MaxInt), 1);
    terms.insert(StateTerm::Var(BaseVar::MinInt), -1);
    terms.insert(
        StateTerm::Var(BaseVar::Place {
            path: path.clone(),
            leaf: VarLeaf::Len,
        }),
        2,
    );
    terms.insert(
        StateTerm::Var(BaseVar::Payload {
            path,
            tag: 1,
            field_idx: 0,
            subfields: vec![3],
            leaf: VarLeaf::Tag,
        }),
        -3,
    );
    terms.insert(
        StateTerm::Var(BaseVar::EntryParam {
            param_idx: 0,
            fields: vec![1],
            leaf: VarLeaf::Value,
        }),
        4,
    );
    terms.insert(
        StateTerm::prod(
            BaseVar::place_val(PlacePath::local(0)),
            BaseVar::place_val(PlacePath::local(1)),
        ),
        5,
    );
    let ineq = StateIneq { terms, rhs: -7 };
    let recipe = Recipe {
        steps: vec![
            Step::Add(vec![(FactRef::Bank(0), 2), (FactRef::Bank(1), -1)]),
            Step::Round(FactRef::Step(0)),
            Step::Use {
                fact: 3,
                guard_proofs: vec![FactRef::Step(1)],
            },
            Step::Mul(FactRef::Bank(0), FactRef::Step(1)),
        ],
        result: Some(FactRef::Step(3)),
    };
    LinearFnCert {
        blocks: vec![
            LinearBlockCert::Live(vec![StateFact::guarded(
                vec![ineq.clone()],
                ineq.clone(),
                true,
            )]),
            LinearBlockCert::Dead,
        ],
        block_ne: BTreeMap::from([(
            0,
            vec![StateNe::new(
                vec![ineq],
                StateAtom::Var(BaseVar::place_val(PlacePath::local(1))),
                StateAtom::Const(0),
            )],
        )]),
        entry_edge: EdgeCert::live_with_ne(
            vec![FactProof::both(recipe.clone(), Recipe::bank(0))],
            vec![NeProof::FromBank {
                ne_idx: 0,
                guard_proofs: vec![Recipe::bank(1)],
                negated: true,
                eq_proof: Some(FactProof::single(Recipe::bank(2))),
            }],
        ),
        edges: BTreeMap::from([((0, 1), EdgeCert::dead(recipe.clone()))]),
        unreachable_proofs: BTreeMap::from([(1, recipe.clone())]),
        checks: BTreeMap::from([
            ((0, 0), CheckCert::choice(1, recipe.clone())),
            ((0, 1), CheckCert::ne(NeProof::Lt(Recipe::bank(0)))),
        ]),
        returns: BTreeMap::from([(
            0,
            ReturnCert {
                dead_proof: None,
                post_proofs: vec![FactProof::single(recipe)],
            },
        )]),
        summary: Some(sample_live_summary()),
    }
}

fn sample_live_summary() -> LinearSummary {
    let mut fields = BTreeSet::new();
    fields.insert(vec![0, 2]);
    let mut sum_terms = BTreeMap::new();
    sum_terms.insert(SummaryVar::MaxInt, 1);
    sum_terms.insert(SummaryVar::MinInt, -1);
    sum_terms.insert(
        SummaryVar::ParamPre {
            param_idx: 0,
            fields: vec![],
            leaf: VarLeaf::Len,
        },
        1,
    );
    sum_terms.insert(
        SummaryVar::ParamPost {
            param_idx: 0,
            fields: vec![1],
            leaf: VarLeaf::Value,
        },
        -1,
    );
    sum_terms.insert(
        SummaryVar::Ret {
            fields: vec![],
            leaf: VarLeaf::Tag,
        },
        1,
    );
    sum_terms.insert(
        SummaryVar::RetPayload {
            tag: 1,
            field_idx: 0,
            subfields: vec![],
            leaf: VarLeaf::Value,
        },
        2,
    );
    let sum_ineq = SummaryIneq {
        terms: sum_terms,
        rhs: 5,
    };
    LinearSummary::Live {
        writes: vec![WriteEffect {
            full: false,
            fields,
            len_or_tag: true,
        }],
        post: vec![SummaryFact {
            guards: vec![sum_ineq.clone()],
            body: sum_ineq,
            is_eq: false,
        }],
    }
}

#[test]
fn codec_round_trips_all_linear_cert_variants_and_rejects_corruption() {
    let cert = sample_full_cert();

    let encoded = encode_cert_bundle(std::slice::from_ref(&cert));
    let decoded = decode_cert_bundle(&encoded).expect("decode valid bundle");
    assert_eq!(decoded, vec![cert]);

    // Truncation, trailing garbage, and bad magic all return None.
    assert!(decode_cert_bundle(&encoded[..encoded.len() - 1]).is_none());
    let mut with_tail = encoded.clone();
    with_tail.push(0);
    assert!(decode_cert_bundle(&with_tail).is_none());
    let mut bad_magic = encoded;
    bad_magic[0] = b'X';
    assert!(decode_cert_bundle(&bad_magic).is_none());
}

#[test]
fn proof_store_hits_on_repeat_and_still_recertifies() {
    let dir = fresh_store_dir("hits");
    let src = "\
fn helper(xs: []int, i: int) -> int {
    if i >= 0 && i < xs.len {
        return xs[i]
    }
    return 0
}
fn main() {
    xs := [10, 20, 30]
    mut sum := 0
    for i in 0..xs.len {
        sum += helper(xs[..], i)
    }
    print(\"{sum}\")
}
";
    let mut store = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");

    // Cold run: every function misses and is written.
    let mut mir1 = lower_src(src);
    let (mut sum1, cert1) = prove_module_with_store(&mut mir1, &mut store, false);
    let rep1 = denim_certify::certify_module(&mut mir1, &cert1);
    sum1.sync_certified(&mir1);
    assert_eq!(rep1.rejected_checks, 0);
    assert!(sum1.proved_checks > 0);
    let s1 = store.stats();
    assert_eq!(s1.hits, 0);
    assert!(s1.misses >= 2 && s1.writes >= 2);

    // Warm run: every function hits the proof store and still certifies cleanly.
    let mut store2 = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir2 = lower_src(src);
    let (mut sum2, cert2) = prove_module_with_store(&mut mir2, &mut store2, false);
    let rep2 = denim_certify::certify_module(&mut mir2, &cert2);
    sum2.sync_certified(&mir2);
    assert_eq!(rep2.rejected_checks, 0);
    assert_eq!(sum2.total_checks, sum1.total_checks);
    assert_eq!(sum2.proved_checks, sum1.proved_checks);
    let s2 = store2.stats();
    assert_eq!(s2.misses, 0);
    assert_eq!(s2.writes, 0);
    assert!(s2.hits >= 2);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proof_store_invalidates_on_body_contract_summary_and_prover_version() {
    let dir = fresh_store_dir("invalidation");
    let base = "\
fn clamp_idx(xs: []int) -> int {
    if xs.len > 0 {
        return 0
    }
    return 0
}
pub fn read_at(xs: []int, i: int) -> int {
    assert(i >= 0 && i < xs.len)
    return xs[i]
}
fn main() {
    xs := [1, 2, 3]
    k := clamp_idx(xs[..])
    print(\"{read_at(xs[..], k)}\")
}
";
    let mut store = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir = lower_src(base);
    let (_, cert) = prove_module_with_store(&mut mir, &mut store, false);
    assert_eq!(
        denim_certify::certify_module(&mut mir, &cert).rejected_checks,
        0
    );

    // 1. Prover version bump invalidates every function.
    let mut store_v2 = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v2");
    let mut mir_v2 = lower_src(base);
    let _ = prove_module_with_store(&mut mir_v2, &mut store_v2, false);
    assert_eq!(store_v2.stats().hits, 0);
    assert_eq!(store_v2.stats().misses, 3);

    // 2. Changing `clamp_idx`'s body (and summary) misses `clamp_idx` and `main`, hits `read_at`.
    let changed_summary = base.replace(
        "return 0\n    }\n    return 0",
        "return 1\n    }\n    return 1",
    );
    let mut store_s = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir_s = lower_src(&changed_summary);
    let _ = prove_module_with_store(&mut mir_s, &mut store_s, false);
    assert_eq!(store_s.stats().hits, 1, "unchanged `read_at` must hit");
    assert_eq!(
        store_s.stats().misses,
        2,
        "`clamp_idx` and caller `main` must miss"
    );

    // 3. Changing `read_at`'s contract misses `read_at` and caller `main`, hits `clamp_idx`.
    let changed_contract =
        base.replace("i >= 0 && i < xs.len", "i >= 0 && i < xs.len && xs.len > 0");
    let mut store_c = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir_c = lower_src(&changed_contract);
    let _ = prove_module_with_store(&mut mir_c, &mut store_c, false);
    assert_eq!(store_c.stats().hits, 1, "unchanged `clamp_idx` must hit");
    assert_eq!(
        store_c.stats().misses,
        2,
        "`read_at` and caller `main` must miss"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn tampered_cached_cert_is_rejected_by_certify_and_corrupt_bytes_recover() {
    let dir = fresh_store_dir("tamper");
    let src = "\
fn pick(xs: []int, i: int) -> int {
    if i >= 0 && i < xs.len {
        return xs[i]
    }
    return 0
}
fn main() {
    print(\"{pick([4, 5, 6], 1)}\")
}
";
    let mut store = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir = lower_src(src);
    let (_, cert) = prove_module_with_store(&mut mir, &mut store, false);
    assert_eq!(
        denim_certify::certify_module(&mut mir, &cert).rejected_checks,
        0
    );

    // Tamper with a valid cached certificate's fact so it still decodes cleanly but fails verification.
    let mut tampered_any = false;
    for (path, _) in dir_cert_files(&dir) {
        let bytes = fs::read(&path).expect("read cert");
        let mut bundle = decode_cert_bundle(&bytes).expect("decode cert");
        for fc in &mut bundle {
            for blk in &mut fc.blocks {
                if let LinearBlockCert::Live(facts) = blk
                    && let Some(first) = facts.first_mut()
                {
                    first.body.rhs -= 1000;
                    tampered_any = true;
                }
            }
        }
        fs::write(&path, encode_cert_bundle(&bundle)).expect("write tampered cert");
    }
    assert!(
        tampered_any,
        "expected at least one cached block fact to tamper"
    );

    // Warm load hits the tampered file, and `certify_module` MUST reject it.
    let mut store2 = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir2 = lower_src(src);
    let (mut sum2, cert2) = prove_module_with_store(&mut mir2, &mut store2, false);
    assert!(
        store2.stats().hits > 0,
        "tampered file should be loaded from store"
    );
    let rep2 = denim_certify::certify_module(&mut mir2, &cert2);
    sum2.sync_certified(&mir2);
    assert!(
        rep2.rejected_checks > 0,
        "certify_module must reject tampered cached certificate"
    );
    assert!(
        sum2.runtime_checks > 0,
        "rejected check must stay at runtime"
    );

    // Corrupt bytes on disk are silently ignored as a miss and overwritten with a valid cert.
    for (path, _) in dir_cert_files(&dir) {
        fs::write(&path, b"not-a-valid-cert").expect("write garbage");
    }
    let mut store3 = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir3 = lower_src(src);
    let (_, cert3) = prove_module_with_store(&mut mir3, &mut store3, false);
    assert_eq!(store3.stats().hits, 0);
    assert!(store3.stats().writes > 0);
    assert_eq!(
        denim_certify::certify_module(&mut mir3, &cert3).rejected_checks,
        0
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proof_store_enforces_size_cap_by_evicting_oldest_entries() {
    let dir = fresh_store_dir("cap");
    let make_cert = |n: usize| {
        let mut facts = Vec::new();
        for i in 0..n {
            let mut terms = BTreeMap::new();
            terms.insert(StateTerm::Var(BaseVar::place_val(PlacePath::local(i))), 1);
            facts.push(StateFact::ineq(StateIneq {
                terms,
                rhs: i as i128,
            }));
        }
        vec![LinearFnCert {
            blocks: vec![LinearBlockCert::Live(facts)],
            ..LinearFnCert::default()
        }]
    };
    let sample = make_cert(8);
    let entry_size = encode_cert_bundle(&sample).len() as u64;
    // Cap allows at most 2 entries at a time.
    let cap = entry_size * 2 + 16;
    // An entry an earlier run left, then a later run that saves two more.
    ProofStore::in_dir(dir.clone(), cap, "v1").save("key_oldest", &sample);
    thread::sleep(Duration::from_millis(20));
    let mut store = ProofStore::in_dir(dir.clone(), cap, "v1");
    store.save("key_middle", &sample);
    thread::sleep(Duration::from_millis(20));
    store.save("key_newest", &sample);
    store.trim();

    let files = dir_cert_files(&dir);
    let total_bytes: u64 = files.iter().map(|(_, sz)| *sz).sum();
    assert!(
        total_bytes <= cap,
        "store total bytes ({total_bytes}) exceeded cap ({cap})"
    );
    assert!(store.stats().evictions >= 1);
    assert!(
        !dir.join("key_oldest.cert").exists(),
        "oldest entry must be evicted first"
    );
    assert!(dir.join("key_newest.cert").exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proof_store_keeps_what_the_current_run_used_even_over_the_cap() {
    let dir = fresh_store_dir("cap_used");
    let cert = vec![LinearFnCert::default()];
    let entry_size = encode_cert_bundle(&cert).len() as u64;
    // Room for one entry.
    let cap = entry_size + entry_size / 2;
    let mut earlier = ProofStore::in_dir(dir.clone(), u64::MAX, "v1");
    for key in ["loaded", "unused_1", "unused_2"] {
        earlier.save(key, &cert);
    }
    thread::sleep(Duration::from_millis(20));

    let mut run = ProofStore::in_dir(dir.clone(), cap, "v1");
    assert!(run.load("loaded").is_some());
    run.save("saved_1", &cert);
    run.save("saved_2", &cert);
    run.trim();
    for key in ["loaded", "saved_1", "saved_2"] {
        assert!(dir.join(format!("{key}.cert")).exists(), "{key} was used");
    }
    assert_eq!(dir_cert_files(&dir).len(), 3);

    // The next run uses none of them and writes one, so the store comes back within the cap.
    let mut next = ProofStore::in_dir(dir.clone(), cap, "v1");
    next.save("other", &cert);
    next.trim();
    let left = dir_cert_files(&dir);
    assert_eq!(left.len(), 1, "{left:?}");
    assert!(dir.join("other.cert").exists());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proof_store_caches_cyclic_scc_partial_hit_and_evidence_mode() {
    let dir = fresh_store_dir("cyclic_partial");
    let src = "\
fn count_down(n: int) -> int {
    if n <= 0 {
        return 0
    }
    return count_down(n - 1)
}
fn nonneg(x: int) -> int {
    if x < 0 {
        return 0
    }
    return x
}
fn caller(xs: []int, x: int) -> int {
    idx := nonneg(x)
    c := count_down(idx)
    if idx < xs.len {
        return xs[idx] + x + c
    }
    return c
}
fn main() {
    print(\"{caller([1, 2, 3], 1)}\")
}
";
    // Cold run populates all SCCs (including cyclic `count_down`).
    let mut store1 = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir1 = lower_src(src);
    let (_, cert1) = prove_module_with_store(&mut mir1, &mut store1, false);
    assert_eq!(
        denim_certify::certify_module(&mut mir1, &cert1).rejected_checks,
        0
    );
    assert!(store1.stats().writes >= 4);

    // Warm run with `need_evidence = true`: all SCCs hit, runtime check still carries evidence.
    let mut store2 = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir2 = lower_src(src);
    let (sum2, cert2) = prove_module_with_store(&mut mir2, &mut store2, true);
    assert_eq!(
        denim_certify::certify_module(&mut mir2, &cert2).rejected_checks,
        0
    );
    assert_eq!(store2.stats().misses, 0);
    assert!(store2.stats().hits >= 4);
    assert!(
        sum2.entries
            .iter()
            .any(|e| !e.proved && e.evidence.is_some()),
        "cached function with runtime checks must still yield UnprovedEvidence when requested"
    );

    // Partial hit: edit `caller` only so `nonneg` and `count_down` hit while `caller` misses
    // and still lazily receives `nonneg`'s Layer 1 summary to prove `xs[idx]`'s `idx >= 0`.
    let edited = src.replace("return xs[idx] + x + c", "return xs[idx]");
    let mut store3 = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir3 = lower_src(&edited);
    let (mut sum3, cert3) = prove_module_with_store(&mut mir3, &mut store3, false);
    let rep3 = denim_certify::certify_module(&mut mir3, &cert3);
    sum3.sync_certified(&mir3);
    assert_eq!(rep3.rejected_checks, 0);
    assert!(store3.stats().hits >= 2, "callees must hit store");
    assert!(store3.stats().misses >= 1, "edited caller must miss");
    let bounds_proved = sum3
        .entries
        .iter()
        .any(|e| e.fn_name == "caller" && e.kind == denim_mir::CheckKind::Bounds && e.proved);
    assert!(
        bounds_proved,
        "caller must still prove xs[idx] via lazy callee summary"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proof_store_preserves_dead_block_certified_checks_on_warm_hit() {
    let dir = fresh_store_dir("dead_block");
    let src = "\
fn dead_branch(xs: []int, i: int) -> int {
    if i >= 0 && i < xs.len {
        if i < 0 {
            return xs[i] + 1
        }
        return xs[i]
    }
    return 0
}
fn main() {
    print(\"{dead_branch([1, 2], 0)}\")
}
";
    let mut store1 = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir1 = lower_src(src);
    let (mut sum1, cert1) = prove_module_with_store(&mut mir1, &mut store1, false);
    assert_eq!(
        denim_certify::certify_module(&mut mir1, &cert1).rejected_checks,
        0
    );
    sum1.sync_certified(&mir1);

    let mut store2 = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
    let mut mir2 = lower_src(src);
    let (mut sum2, cert2) = prove_module_with_store(&mut mir2, &mut store2, false);
    assert_eq!(
        denim_certify::certify_module(&mut mir2, &cert2).rejected_checks,
        0
    );
    sum2.sync_certified(&mir2);
    assert_eq!(store2.stats().misses, 0);
    assert_eq!(sum2.proved_checks, sum1.proved_checks);
    assert_eq!(sum2.runtime_checks, sum1.runtime_checks);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn proof_store_key_distinguishes_int_width_modes() {
    let src = "fn widen_u32(u: u32) -> int {\n    return int(u)\n}\n";
    let mir_portable = lower_src(src);
    let mut mir_pin64 = mir_portable.clone();
    mir_pin64.pin_64_bit = true;
    mir_pin64.functions[0].int_width = denim_sema::IntWidth::Pin64;

    let empty = BTreeMap::new();
    let k_port = super::key::compute_fn_key(
        &mir_portable,
        &mir_portable.functions[0],
        &mir_portable.functions,
        None,
        &empty,
        &[],
        &[],
        super::PROVER_VERSION,
    );
    let k_pin = super::key::compute_fn_key(
        &mir_pin64,
        &mir_pin64.functions[0],
        &mir_pin64.functions,
        None,
        &empty,
        &[],
        &[],
        super::PROVER_VERSION,
    );
    assert_ne!(
        k_port, k_pin,
        "proof-store key must include package int width mode"
    );
}

#[test]
fn proof_store_key_changes_when_a_raw_pointer_is_made_elsewhere() {
    let dir = fresh_store_dir("exposure");
    // `n.a` and `k` cannot overlap by their types, until a raw pointer is made.
    let plain = "
struct N {
    a: int
}

fn pick(mut n: N, mut k: i32) {
    xs := [10, 20, 30, 40]
    n.a = 2
    k = 7
    print(xs[n.a])
}

fn main() {
    mut n := N{a: 0}
    mut k := i32(0)
    pick(mut n, mut k)
}
";
    let raw =
        format!("{plain}\nfn poke(mut x: int) {{\n    unsafe {{ RawMutPtr(x).write(1) }}\n}}\n");

    let prove = |src: &str| {
        let mut store = ProofStore::in_dir(dir.clone(), DEFAULT_MAX_BYTES, "v1");
        let mut mir = lower_src(src);
        let (mut summary, cert) = prove_module_with_store(&mut mir, &mut store, false);
        let rejected = denim_certify::certify_module(&mut mir, &cert).rejected_checks;
        summary.sync_certified(&mir);
        (summary.proved_checks, rejected)
    };
    let (plain_proved, _) = prove(plain);
    let (raw_proved, rejected) = prove(&raw);
    assert!(
        raw_proved < plain_proved,
        "the raw pointer must cost a proof"
    );
    assert_eq!(
        rejected, 0,
        "a proof made without the raw pointer was reused"
    );

    let _ = fs::remove_dir_all(&dir);
}
