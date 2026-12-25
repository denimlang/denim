//! Deterministic binary codec for `LinearFnCert` and `LinearSummary` in the proof store.

use std::collections::{BTreeMap, BTreeSet};

use denim_certify::linear::{
    BaseVar, CheckCert, EdgeCert, ElemIndex, ElemStep, FactProof, FactRef, LinearBlockCert,
    LinearFnCert, LinearSummary, NeProof, PlacePath, Recipe, ReturnCert, StateAtom, StateFact,
    StateIneq, StateNe, StateTerm, Step, SummaryFact, SummaryIneq, SummaryVar, VarLeaf,
    WriteEffect,
};

const MAGIC: [u8; 4] = *b"PRTC";
pub const CERT_FORMAT_VERSION: u32 = 2;
/// Upper bound on any decoded collection length so corrupt files never trigger huge allocations.
const MAX_DECODE_LEN: usize = 1 << 20;

/// Encodes one function's (or cyclic SCC's) certificate bundle into bytes.
#[must_use]
pub fn encode_cert_bundle(certs: &[LinearFnCert]) -> Vec<u8> {
    let mut enc = Encoder { buf: Vec::new() };
    enc.buf.extend_from_slice(&MAGIC);
    enc.write_u32(CERT_FORMAT_VERSION);
    enc.write_usize(certs.len());
    for cert in certs {
        enc.write_fn_cert(cert);
    }
    enc.buf
}

/// Decodes a certificate bundle, returning `None` on magic/version mismatch, corruption, or trailing bytes.
#[must_use]
pub fn decode_cert_bundle(bytes: &[u8]) -> Option<Vec<LinearFnCert>> {
    if bytes.len() < 8 || bytes[..4] != MAGIC {
        return None;
    }
    let mut dec = Decoder { bytes, pos: 4 };
    if dec.read_u32()? != CERT_FORMAT_VERSION {
        return None;
    }
    let len = dec.read_len()?;
    let mut certs = Vec::with_capacity(len.min(64));
    for _ in 0..len {
        certs.push(dec.read_fn_cert()?);
    }
    (dec.pos == bytes.len()).then_some(certs)
}

/// Encodes one `LinearSummary` deterministically (used by both the proof store and key hashing).
pub fn encode_linear_summary(sum: &LinearSummary, out: &mut Vec<u8>) {
    let mut enc = Encoder {
        buf: std::mem::take(out),
    };
    enc.write_summary(sum);
    *out = enc.buf;
}

struct Encoder {
    buf: Vec<u8>,
}

impl Encoder {
    fn write_u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    fn write_bool(&mut self, v: bool) {
        self.write_u8(u8::from(v));
    }

    fn write_u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn write_u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn write_usize(&mut self, v: usize) {
        self.write_u64(v as u64);
    }

    fn write_i128(&mut self, v: i128) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn write_usize_slice(&mut self, items: &[usize]) {
        self.write_usize(items.len());
        for &x in items {
            self.write_usize(x);
        }
    }

    fn write_var_leaf(&mut self, leaf: VarLeaf) {
        let tag = match leaf {
            VarLeaf::Value => 0,
            VarLeaf::Len => 1,
            VarLeaf::Tag => 2,
        };
        self.write_u8(tag);
    }

    fn write_place_path(&mut self, p: &PlacePath) {
        self.write_bool(p.deref);
        self.write_usize(p.local);
        self.write_usize_slice(&p.fields);
    }

    fn write_base_var(&mut self, v: &BaseVar) {
        match v {
            BaseVar::MaxInt => self.write_u8(0),
            BaseVar::MinInt => self.write_u8(1),
            BaseVar::Place { path, leaf } => {
                self.write_u8(2);
                self.write_place_path(path);
                self.write_var_leaf(*leaf);
            }
            BaseVar::Payload {
                path,
                tag,
                field_idx,
                subfields,
                leaf,
            } => {
                self.write_u8(3);
                self.write_place_path(path);
                self.write_i128(*tag);
                self.write_usize(*field_idx);
                self.write_usize_slice(subfields);
                self.write_var_leaf(*leaf);
            }
            BaseVar::ElemLen { root, steps } => {
                self.write_u8(5);
                self.write_place_path(root);
                self.write_usize(steps.len());
                for step in steps {
                    match step.index {
                        ElemIndex::Const(v) => {
                            self.write_bool(true);
                            self.write_i128(v);
                        }
                        ElemIndex::Local(id) => {
                            self.write_bool(false);
                            self.write_usize(id);
                        }
                    }
                    self.write_usize_slice(&step.fields);
                }
            }
            BaseVar::EntryParam {
                param_idx,
                fields,
                leaf,
            } => {
                self.write_u8(4);
                self.write_usize(*param_idx);
                self.write_usize_slice(fields);
                self.write_var_leaf(*leaf);
            }
        }
    }

    fn write_state_term(&mut self, term: &StateTerm) {
        match term {
            StateTerm::Var(v) => {
                self.write_u8(0);
                self.write_base_var(v);
            }
            StateTerm::Prod(pair) => {
                self.write_u8(1);
                self.write_base_var(&pair.0);
                self.write_base_var(&pair.1);
            }
        }
    }

    fn write_state_ineq(&mut self, ineq: &StateIneq) {
        self.write_usize(ineq.terms.len());
        for (v, &c) in &ineq.terms {
            self.write_state_term(v);
            self.write_i128(c);
        }
        self.write_i128(ineq.rhs);
    }

    fn write_state_fact(&mut self, sf: &StateFact) {
        self.write_usize(sf.guards.len());
        for g in &sf.guards {
            self.write_state_ineq(g);
        }
        self.write_state_ineq(&sf.body);
        self.write_bool(sf.is_eq);
    }

    fn write_state_atom(&mut self, a: &StateAtom) {
        match a {
            StateAtom::Var(v) => {
                self.write_u8(0);
                self.write_base_var(v);
            }
            StateAtom::Const(c) => {
                self.write_u8(1);
                self.write_i128(*c);
            }
        }
    }

    fn write_state_ne(&mut self, ne: &StateNe) {
        self.write_usize(ne.guards.len());
        for g in &ne.guards {
            self.write_state_ineq(g);
        }
        self.write_state_atom(&ne.lhs);
        self.write_state_atom(&ne.rhs);
    }

    fn write_fact_ref(&mut self, r: FactRef) {
        match r {
            FactRef::Bank(i) => {
                self.write_u8(0);
                self.write_usize(i);
            }
            FactRef::Step(i) => {
                self.write_u8(1);
                self.write_usize(i);
            }
        }
    }

    fn write_step(&mut self, step: &Step) {
        match step {
            Step::Add(terms) => {
                self.write_u8(0);
                self.write_usize(terms.len());
                for &(r, w) in terms {
                    self.write_fact_ref(r);
                    self.write_i128(w);
                }
            }
            Step::Round(r) => {
                self.write_u8(1);
                self.write_fact_ref(*r);
            }
            Step::Use { fact, guard_proofs } => {
                self.write_u8(2);
                self.write_usize(*fact);
                self.write_usize(guard_proofs.len());
                for &g in guard_proofs {
                    self.write_fact_ref(g);
                }
            }
            Step::Mul(a, b) => {
                self.write_u8(3);
                self.write_fact_ref(*a);
                self.write_fact_ref(*b);
            }
        }
    }

    fn write_recipe(&mut self, r: &Recipe) {
        self.write_usize(r.steps.len());
        for step in &r.steps {
            self.write_step(step);
        }
        match r.result {
            None => self.write_u8(0),
            Some(fref) => {
                self.write_u8(1);
                self.write_fact_ref(fref);
            }
        }
    }

    fn write_fact_proof(&mut self, fp: &FactProof) {
        self.write_recipe(&fp.body);
        match &fp.neg_body {
            None => self.write_u8(0),
            Some(neg) => {
                self.write_u8(1);
                self.write_recipe(neg);
            }
        }
    }

    fn write_ne_proof(&mut self, np: &NeProof) {
        match np {
            NeProof::Contradiction(r) => {
                self.write_u8(0);
                self.write_recipe(r);
            }
            NeProof::Lt(r) => {
                self.write_u8(1);
                self.write_recipe(r);
            }
            NeProof::Gt(r) => {
                self.write_u8(2);
                self.write_recipe(r);
            }
            NeProof::FromBank {
                ne_idx,
                guard_proofs,
                negated,
                eq_proof,
            } => {
                self.write_u8(3);
                self.write_usize(*ne_idx);
                self.write_usize(guard_proofs.len());
                for g in guard_proofs {
                    self.write_recipe(g);
                }
                self.write_bool(*negated);
                match eq_proof {
                    None => self.write_u8(0),
                    Some(fp) => {
                        self.write_u8(1);
                        self.write_fact_proof(fp);
                    }
                }
            }
        }
    }

    fn write_edge_cert(&mut self, edge: &EdgeCert) {
        match &edge.dead_proof {
            None => self.write_u8(0),
            Some(r) => {
                self.write_u8(1);
                self.write_recipe(r);
            }
        }
        self.write_usize(edge.fact_proofs.len());
        for fp in &edge.fact_proofs {
            self.write_fact_proof(fp);
        }
        self.write_usize(edge.ne_proofs.len());
        for np in &edge.ne_proofs {
            self.write_ne_proof(np);
        }
    }

    fn write_check_cert(&mut self, cc: &CheckCert) {
        self.write_usize(cc.branch);
        self.write_usize(cc.recipes.len());
        for r in &cc.recipes {
            self.write_recipe(r);
        }
        match &cc.ne_proof {
            None => self.write_u8(0),
            Some(np) => {
                self.write_u8(1);
                self.write_ne_proof(np);
            }
        }
    }

    fn write_summary_var(&mut self, sv: &SummaryVar) {
        match sv {
            SummaryVar::MaxInt => self.write_u8(0),
            SummaryVar::MinInt => self.write_u8(1),
            SummaryVar::ParamPre {
                param_idx,
                fields,
                leaf,
            } => {
                self.write_u8(2);
                self.write_usize(*param_idx);
                self.write_usize_slice(fields);
                self.write_var_leaf(*leaf);
            }
            SummaryVar::ParamPost {
                param_idx,
                fields,
                leaf,
            } => {
                self.write_u8(3);
                self.write_usize(*param_idx);
                self.write_usize_slice(fields);
                self.write_var_leaf(*leaf);
            }
            SummaryVar::Ret { fields, leaf } => {
                self.write_u8(4);
                self.write_usize_slice(fields);
                self.write_var_leaf(*leaf);
            }
            SummaryVar::RetPayload {
                tag,
                field_idx,
                subfields,
                leaf,
            } => {
                self.write_u8(5);
                self.write_i128(*tag);
                self.write_usize(*field_idx);
                self.write_usize_slice(subfields);
                self.write_var_leaf(*leaf);
            }
        }
    }

    fn write_summary_ineq(&mut self, si: &SummaryIneq) {
        self.write_usize(si.terms.len());
        for (v, &c) in &si.terms {
            self.write_summary_var(v);
            self.write_i128(c);
        }
        self.write_i128(si.rhs);
    }

    fn write_summary_fact(&mut self, sf: &SummaryFact) {
        self.write_usize(sf.guards.len());
        for g in &sf.guards {
            self.write_summary_ineq(g);
        }
        self.write_summary_ineq(&sf.body);
        self.write_bool(sf.is_eq);
    }

    fn write_write_effect(&mut self, we: &WriteEffect) {
        self.write_bool(we.full);
        self.write_usize(we.fields.len());
        for path in &we.fields {
            self.write_usize_slice(path);
        }
        self.write_bool(we.len_or_tag);
    }

    fn write_summary(&mut self, sum: &LinearSummary) {
        match sum {
            LinearSummary::Dead => self.write_u8(0),
            LinearSummary::Live { writes, post } => {
                self.write_u8(1);
                self.write_usize(writes.len());
                for w in writes {
                    self.write_write_effect(w);
                }
                self.write_usize(post.len());
                for p in post {
                    self.write_summary_fact(p);
                }
            }
        }
    }

    fn write_return_cert(&mut self, rc: &ReturnCert) {
        match &rc.dead_proof {
            None => self.write_u8(0),
            Some(r) => {
                self.write_u8(1);
                self.write_recipe(r);
            }
        }
        self.write_usize(rc.post_proofs.len());
        for fp in &rc.post_proofs {
            self.write_fact_proof(fp);
        }
    }

    fn write_block_cert(&mut self, bc: &LinearBlockCert) {
        match bc {
            LinearBlockCert::Dead => self.write_u8(0),
            LinearBlockCert::Live(facts) => {
                self.write_u8(1);
                self.write_usize(facts.len());
                for f in facts {
                    self.write_state_fact(f);
                }
            }
        }
    }

    fn write_fn_cert(&mut self, fc: &LinearFnCert) {
        self.write_usize(fc.blocks.len());
        for b in &fc.blocks {
            self.write_block_cert(b);
        }
        self.write_usize(fc.block_ne.len());
        for (&bb, nes) in &fc.block_ne {
            self.write_usize(bb);
            self.write_usize(nes.len());
            for ne in nes {
                self.write_state_ne(ne);
            }
        }
        self.write_edge_cert(&fc.entry_edge);
        self.write_usize(fc.edges.len());
        for (&(src, dst), ec) in &fc.edges {
            self.write_usize(src);
            self.write_usize(dst);
            self.write_edge_cert(ec);
        }
        self.write_usize(fc.unreachable_proofs.len());
        for (&bb, r) in &fc.unreachable_proofs {
            self.write_usize(bb);
            self.write_recipe(r);
        }
        self.write_usize(fc.checks.len());
        for (&(bb, si), cc) in &fc.checks {
            self.write_usize(bb);
            self.write_usize(si);
            self.write_check_cert(cc);
        }
        self.write_usize(fc.returns.len());
        for (&bb, rc) in &fc.returns {
            self.write_usize(bb);
            self.write_return_cert(rc);
        }
        match &fc.summary {
            None => self.write_u8(0),
            Some(sum) => {
                self.write_u8(1);
                self.write_summary(sum);
            }
        }
    }
}

struct Decoder<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Decoder<'a> {
    fn read_exact<const N: usize>(&mut self) -> Option<[u8; N]> {
        let end = self.pos.checked_add(N)?;
        let slice = self.bytes.get(self.pos..end)?;
        self.pos = end;
        slice.try_into().ok()
    }

    fn read_u8(&mut self) -> Option<u8> {
        Some(self.read_exact::<1>()?[0])
    }

    fn read_bool(&mut self) -> Option<bool> {
        match self.read_u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn read_u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.read_exact::<4>()?))
    }

    fn read_u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.read_exact::<8>()?))
    }

    fn read_usize(&mut self) -> Option<usize> {
        usize::try_from(self.read_u64()?).ok()
    }

    fn read_len(&mut self) -> Option<usize> {
        let n = self.read_usize()?;
        (n <= MAX_DECODE_LEN).then_some(n)
    }

    fn read_i128(&mut self) -> Option<i128> {
        Some(i128::from_le_bytes(self.read_exact::<16>()?))
    }

    fn read_usize_vec(&mut self) -> Option<Vec<usize>> {
        let len = self.read_len()?;
        let mut out = Vec::with_capacity(len.min(64));
        for _ in 0..len {
            out.push(self.read_usize()?);
        }
        Some(out)
    }

    fn read_var_leaf(&mut self) -> Option<VarLeaf> {
        match self.read_u8()? {
            0 => Some(VarLeaf::Value),
            1 => Some(VarLeaf::Len),
            2 => Some(VarLeaf::Tag),
            _ => None,
        }
    }

    fn read_place_path(&mut self) -> Option<PlacePath> {
        let deref = self.read_bool()?;
        let local = self.read_usize()?;
        let fields = self.read_usize_vec()?;
        Some(PlacePath {
            deref,
            local,
            fields,
        })
    }

    fn read_base_var(&mut self) -> Option<BaseVar> {
        match self.read_u8()? {
            0 => Some(BaseVar::MaxInt),
            1 => Some(BaseVar::MinInt),
            2 => Some(BaseVar::Place {
                path: self.read_place_path()?,
                leaf: self.read_var_leaf()?,
            }),
            3 => Some(BaseVar::Payload {
                path: self.read_place_path()?,
                tag: self.read_i128()?,
                field_idx: self.read_usize()?,
                subfields: self.read_usize_vec()?,
                leaf: self.read_var_leaf()?,
            }),
            4 => Some(BaseVar::EntryParam {
                param_idx: self.read_usize()?,
                fields: self.read_usize_vec()?,
                leaf: self.read_var_leaf()?,
            }),
            5 => {
                let root = self.read_place_path()?;
                let len = self.read_len()?;
                let mut steps = Vec::with_capacity(len.min(16));
                for _ in 0..len {
                    let index = if self.read_bool()? {
                        ElemIndex::Const(self.read_i128()?)
                    } else {
                        ElemIndex::Local(self.read_usize()?)
                    };
                    let fields = self.read_usize_vec()?;
                    steps.push(ElemStep { index, fields });
                }
                Some(BaseVar::ElemLen { root, steps })
            }
            _ => None,
        }
    }

    fn read_state_term(&mut self) -> Option<StateTerm> {
        match self.read_u8()? {
            0 => Some(StateTerm::Var(self.read_base_var()?)),
            1 => {
                let a = self.read_base_var()?;
                let b = self.read_base_var()?;
                Some(StateTerm::prod(a, b))
            }
            _ => None,
        }
    }

    fn read_state_ineq(&mut self) -> Option<StateIneq> {
        let len = self.read_len()?;
        let mut terms = BTreeMap::new();
        for _ in 0..len {
            let v = self.read_state_term()?;
            let c = self.read_i128()?;
            terms.insert(v, c);
        }
        let rhs = self.read_i128()?;
        Some(StateIneq { terms, rhs })
    }

    fn read_state_fact(&mut self) -> Option<StateFact> {
        let glen = self.read_len()?;
        let mut guards = Vec::with_capacity(glen.min(16));
        for _ in 0..glen {
            guards.push(self.read_state_ineq()?);
        }
        let body = self.read_state_ineq()?;
        let is_eq = self.read_bool()?;
        Some(StateFact {
            guards,
            body,
            is_eq,
        })
    }

    fn read_state_atom(&mut self) -> Option<StateAtom> {
        match self.read_u8()? {
            0 => Some(StateAtom::Var(self.read_base_var()?)),
            1 => Some(StateAtom::Const(self.read_i128()?)),
            _ => None,
        }
    }

    fn read_state_ne(&mut self) -> Option<StateNe> {
        let glen = self.read_len()?;
        let mut guards = Vec::with_capacity(glen.min(16));
        for _ in 0..glen {
            guards.push(self.read_state_ineq()?);
        }
        let lhs = self.read_state_atom()?;
        let rhs = self.read_state_atom()?;
        Some(StateNe { guards, lhs, rhs })
    }

    fn read_fact_ref(&mut self) -> Option<FactRef> {
        match self.read_u8()? {
            0 => Some(FactRef::Bank(self.read_usize()?)),
            1 => Some(FactRef::Step(self.read_usize()?)),
            _ => None,
        }
    }

    fn read_step(&mut self) -> Option<Step> {
        match self.read_u8()? {
            0 => {
                let len = self.read_len()?;
                let mut terms = Vec::with_capacity(len.min(32));
                for _ in 0..len {
                    terms.push((self.read_fact_ref()?, self.read_i128()?));
                }
                Some(Step::Add(terms))
            }
            1 => Some(Step::Round(self.read_fact_ref()?)),
            2 => {
                let fact = self.read_usize()?;
                let glen = self.read_len()?;
                let mut guard_proofs = Vec::with_capacity(glen.min(16));
                for _ in 0..glen {
                    guard_proofs.push(self.read_fact_ref()?);
                }
                Some(Step::Use { fact, guard_proofs })
            }
            3 => Some(Step::Mul(self.read_fact_ref()?, self.read_fact_ref()?)),
            _ => None,
        }
    }

    fn read_recipe(&mut self) -> Option<Recipe> {
        let slen = self.read_len()?;
        let mut steps = Vec::with_capacity(slen.min(32));
        for _ in 0..slen {
            steps.push(self.read_step()?);
        }
        let result = match self.read_u8()? {
            0 => None,
            1 => Some(self.read_fact_ref()?),
            _ => return None,
        };
        Some(Recipe { steps, result })
    }

    fn read_fact_proof(&mut self) -> Option<FactProof> {
        let body = self.read_recipe()?;
        let neg_body = match self.read_u8()? {
            0 => None,
            1 => Some(self.read_recipe()?),
            _ => return None,
        };
        Some(FactProof { body, neg_body })
    }

    fn read_ne_proof(&mut self) -> Option<NeProof> {
        match self.read_u8()? {
            0 => Some(NeProof::Contradiction(self.read_recipe()?)),
            1 => Some(NeProof::Lt(self.read_recipe()?)),
            2 => Some(NeProof::Gt(self.read_recipe()?)),
            3 => {
                let ne_idx = self.read_usize()?;
                let glen = self.read_len()?;
                let mut guard_proofs = Vec::with_capacity(glen.min(16));
                for _ in 0..glen {
                    guard_proofs.push(self.read_recipe()?);
                }
                let negated = self.read_bool()?;
                let eq_proof = match self.read_u8()? {
                    0 => None,
                    1 => Some(self.read_fact_proof()?),
                    _ => return None,
                };
                Some(NeProof::FromBank {
                    ne_idx,
                    guard_proofs,
                    negated,
                    eq_proof,
                })
            }
            _ => None,
        }
    }

    fn read_edge_cert(&mut self) -> Option<EdgeCert> {
        let dead_proof = match self.read_u8()? {
            0 => None,
            1 => Some(self.read_recipe()?),
            _ => return None,
        };
        let flen = self.read_len()?;
        let mut fact_proofs = Vec::with_capacity(flen.min(64));
        for _ in 0..flen {
            fact_proofs.push(self.read_fact_proof()?);
        }
        let nlen = self.read_len()?;
        let mut ne_proofs = Vec::with_capacity(nlen.min(32));
        for _ in 0..nlen {
            ne_proofs.push(self.read_ne_proof()?);
        }
        Some(EdgeCert {
            dead_proof,
            fact_proofs,
            ne_proofs,
        })
    }

    fn read_check_cert(&mut self) -> Option<CheckCert> {
        let branch = self.read_usize()?;
        let rlen = self.read_len()?;
        let mut recipes = Vec::with_capacity(rlen.min(8));
        for _ in 0..rlen {
            recipes.push(self.read_recipe()?);
        }
        let ne_proof = match self.read_u8()? {
            0 => None,
            1 => Some(self.read_ne_proof()?),
            _ => return None,
        };
        Some(CheckCert {
            branch,
            recipes,
            ne_proof,
        })
    }

    fn read_summary_var(&mut self) -> Option<SummaryVar> {
        match self.read_u8()? {
            0 => Some(SummaryVar::MaxInt),
            1 => Some(SummaryVar::MinInt),
            2 => Some(SummaryVar::ParamPre {
                param_idx: self.read_usize()?,
                fields: self.read_usize_vec()?,
                leaf: self.read_var_leaf()?,
            }),
            3 => Some(SummaryVar::ParamPost {
                param_idx: self.read_usize()?,
                fields: self.read_usize_vec()?,
                leaf: self.read_var_leaf()?,
            }),
            4 => Some(SummaryVar::Ret {
                fields: self.read_usize_vec()?,
                leaf: self.read_var_leaf()?,
            }),
            5 => Some(SummaryVar::RetPayload {
                tag: self.read_i128()?,
                field_idx: self.read_usize()?,
                subfields: self.read_usize_vec()?,
                leaf: self.read_var_leaf()?,
            }),
            _ => None,
        }
    }

    fn read_summary_ineq(&mut self) -> Option<SummaryIneq> {
        let len = self.read_len()?;
        let mut terms = BTreeMap::new();
        for _ in 0..len {
            let v = self.read_summary_var()?;
            let c = self.read_i128()?;
            terms.insert(v, c);
        }
        let rhs = self.read_i128()?;
        Some(SummaryIneq { terms, rhs })
    }

    fn read_summary_fact(&mut self) -> Option<SummaryFact> {
        let glen = self.read_len()?;
        let mut guards = Vec::with_capacity(glen.min(16));
        for _ in 0..glen {
            guards.push(self.read_summary_ineq()?);
        }
        let body = self.read_summary_ineq()?;
        let is_eq = self.read_bool()?;
        Some(SummaryFact {
            guards,
            body,
            is_eq,
        })
    }

    fn read_write_effect(&mut self) -> Option<WriteEffect> {
        let full = self.read_bool()?;
        let flen = self.read_len()?;
        let mut fields = BTreeSet::new();
        for _ in 0..flen {
            fields.insert(self.read_usize_vec()?);
        }
        let len_or_tag = self.read_bool()?;
        Some(WriteEffect {
            full,
            fields,
            len_or_tag,
        })
    }

    fn read_summary(&mut self) -> Option<LinearSummary> {
        match self.read_u8()? {
            0 => Some(LinearSummary::Dead),
            1 => {
                let wlen = self.read_len()?;
                let mut writes = Vec::with_capacity(wlen.min(16));
                for _ in 0..wlen {
                    writes.push(self.read_write_effect()?);
                }
                let plen = self.read_len()?;
                let mut post = Vec::with_capacity(plen.min(32));
                for _ in 0..plen {
                    post.push(self.read_summary_fact()?);
                }
                Some(LinearSummary::Live { writes, post })
            }
            _ => None,
        }
    }

    fn read_return_cert(&mut self) -> Option<ReturnCert> {
        let dead_proof = match self.read_u8()? {
            0 => None,
            1 => Some(self.read_recipe()?),
            _ => return None,
        };
        let plen = self.read_len()?;
        let mut post_proofs = Vec::with_capacity(plen.min(32));
        for _ in 0..plen {
            post_proofs.push(self.read_fact_proof()?);
        }
        Some(ReturnCert {
            dead_proof,
            post_proofs,
        })
    }

    fn read_block_cert(&mut self) -> Option<LinearBlockCert> {
        match self.read_u8()? {
            0 => Some(LinearBlockCert::Dead),
            1 => {
                let flen = self.read_len()?;
                let mut facts = Vec::with_capacity(flen.min(64));
                for _ in 0..flen {
                    facts.push(self.read_state_fact()?);
                }
                Some(LinearBlockCert::Live(facts))
            }
            _ => None,
        }
    }

    fn read_fn_cert(&mut self) -> Option<LinearFnCert> {
        let blen = self.read_len()?;
        let mut blocks = Vec::with_capacity(blen.min(64));
        for _ in 0..blen {
            blocks.push(self.read_block_cert()?);
        }
        let bne_len = self.read_len()?;
        let mut block_ne = BTreeMap::new();
        for _ in 0..bne_len {
            let bb = self.read_usize()?;
            let nlen = self.read_len()?;
            let mut nes = Vec::with_capacity(nlen.min(32));
            for _ in 0..nlen {
                nes.push(self.read_state_ne()?);
            }
            block_ne.insert(bb, nes);
        }
        let entry_edge = self.read_edge_cert()?;
        let elen = self.read_len()?;
        let mut edges = BTreeMap::new();
        for _ in 0..elen {
            let src = self.read_usize()?;
            let dst = self.read_usize()?;
            edges.insert((src, dst), self.read_edge_cert()?);
        }
        let ulen = self.read_len()?;
        let mut unreachable_proofs = BTreeMap::new();
        for _ in 0..ulen {
            let bb = self.read_usize()?;
            unreachable_proofs.insert(bb, self.read_recipe()?);
        }
        let clen = self.read_len()?;
        let mut checks = BTreeMap::new();
        for _ in 0..clen {
            let bb = self.read_usize()?;
            let si = self.read_usize()?;
            checks.insert((bb, si), self.read_check_cert()?);
        }
        let rlen = self.read_len()?;
        let mut returns = BTreeMap::new();
        for _ in 0..rlen {
            let bb = self.read_usize()?;
            returns.insert(bb, self.read_return_cert()?);
        }
        let summary = match self.read_u8()? {
            0 => None,
            1 => Some(self.read_summary()?),
            _ => return None,
        };
        Some(LinearFnCert {
            blocks,
            block_ne,
            entry_edge,
            edges,
            unreachable_proofs,
            checks,
            returns,
            summary,
        })
    }
}
