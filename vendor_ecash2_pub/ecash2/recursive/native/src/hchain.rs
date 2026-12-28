use std::sync::Arc;

use p3_circuit_prover::{BatchStarkProof, CircuitVerifier, TablePacking};
use p3_recursion::artifact::{ArtifactLimits, CanonicalStatement, ExpectedVerifierArtifact, PortableArtifactExport,
                             PortableVerifier};
use p3_recursion::{BatchOnly, ProveNextLayerParams, TrustedPreparedAggregation, TrustedPreparedInput as I,
                   TrustedPreparedSource as Src};

use crate::chain::{Backend, backend};
use crate::pq::{HConfig, PqStep, as_setup, hiding_config, hiding_min_height};
use crate::selfchain::{next_statement, stage_for_n};
use crate::*;
use p3_field::PrimeField64;

pub type HMerger = TrustedPreparedAggregation<'static, 'static, HConfig, HConfig, BatchOnly, BatchOnly, Backend, 4>;
pub type HP = Arc<BatchStarkProof<HConfig>>;

#[derive(Clone)]
pub struct HChainProof {
    pub stage: Option<usize>,
    pub proof: HP,
    pub statement: Vec<F>,
}

struct HStage {
    m: Option<HMerger>,
    ver: CircuitVerifier<HConfig>,
    vk: Vec<F>,
    is_gen: bool,
    shape: Shape,
}

struct Shape {
    left_ver: CircuitVerifier<HConfig>,
    left: (HP, Vec<F>),
    right: (HP, Vec<F>),
    chain: Option<(Vec<F>, Vec<F>)>,
}

fn lean() -> bool { std::env::var_os("ECASH2_HCHAIN_LEAN").is_some() }

fn times(t0: std::time::Instant, t: std::time::Instant, what: &str) {
    if std::env::var_os("ECASH2_HCHAIN_TIMES").is_none() { return; }
    let hwm = std::fs::read_to_string("/proc/self/status").ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("VmHWM")).map(|l| l.split_whitespace().nth(1).unwrap_or("").to_string()))
        .unwrap_or_default();
    eprintln!("hchain_setup at {:.1} s: {what} {:.2} s, peak {hwm} kB", t0.elapsed().as_secs_f64(), t.elapsed().as_secs_f64());
}
fn now() -> std::time::Instant { std::time::Instant::now() }

pub struct HSelfChain {
    pub leaf: PqStep,
    lver: CircuitVerifier<HConfig>,
    stages: Vec<HStage>,
    vk_len: usize,
    pub tower_len: usize,
    queries: u32,
    log_blowup: u32,
    pow: u32,
    cache: std::sync::Mutex<Option<(usize, Arc<HMerger>)>>,
}

pub fn hvk_of(v: &CircuitVerifier<HConfig>) -> Vec<F> {
    let c = &v.common_data().preprocessed.as_ref().expect("preprocessed").commitment;
    c.roots().iter().flat_map(|r| r.iter().copied()).collect()
}

fn d2(a: u64) -> Digest { [e(a), e(a + 1)] }

fn setup_pay(old: &Head, amount: u64, r: u64) -> Payment {
    let new = Head { index: old.index + 1, epoch: old.epoch, balance: old.balance - amount, r_balance: bl(r),
                     fee_credit: old.fee_credit - 1, r_fee_credit: bl(r + 1), ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old: old.clone(), new, fee: 1, payee: d2(40 + r), amount,
                          r_out: bl(r + 2), folds: [(0, bl(r + 3)), (0, bl(r + 4))] };
    p.new.pay = p.pay_digest();
    p
}

fn err<E: std::fmt::Debug>(what: &str) -> impl FnOnce(E) -> String + '_ { move |e| format!("{what}: {e:?}") }

impl HSelfChain {
    pub fn setup(log_blowup: u32, queries: u32, pow: u32, cap: u64) -> Result<Self, String> {
        let cfg = || hiding_config(log_blowup, queries, pow).expect("hiding config");
        let params = || ProveNextLayerParams {
            table_packing: TablePacking::new(1, 4).with_min_trace_height(hiding_min_height(queries)),
            ..ProveNextLayerParams::default()
        };
        let t0 = now();
        let t = now();
        let leaf = PqStep::with(log_blowup, queries, pow, cap)?;
        times(t0, t, "leaf setup");
        let lver = leaf.prepared.verifier();
        let mut head = Head { account: test_account(), beacon: d2(9), index: 0, epoch: 3, balance: 1_000_000,
                              r_balance: bl(1), fee_credit: 1_000, r_fee_credit: bl(2), pay: [EF::ZERO; 2] };
        let mut next_leaf = || -> Result<(HP, Vec<F>), String> {
            let i = head.index;
            let p = setup_pay(&head, 100 + i, 1000 + 10 * i);
            let st = p.statement();
            let pr = Arc::new(leaf.prove(&p, &st)?);
            head = p.new.clone();
            Ok((pr, st))
        };
        let t = now();
        let l1 = next_leaf()?;
        times(t0, t, "leaf prove");
        let l2 = next_leaf()?;
        let mut stages: Vec<HStage> = vec![];
        let t = now();
        let m0 = as_setup(|| HMerger::ecash2_new_chain(
            Src::BatchStark { verifier: lver.clone(), proof: &l1.0, statement: &l1.1 },
            Src::BatchStark { verifier: lver.clone(), proof: &l2.0, statement: &l2.1 },
            cfg(), backend(), params(), layout(), None)).map_err(err("T_0"))?;
        times(t0, t, "T_0 setup");
        let t = now();
        let vk_len = m0.ecash2_info().ok_or("T_0: not a chain circuit")?.vk_len;
        let o = m0.ecash2_prove_chain(None, I::BatchStark { proof: &l1.0, statement: &l1.1 },
                                      I::BatchStark { proof: &l2.0, statement: &l2.1 }, false, &[])
            .map_err(err("T_0 prove"))?;
        times(t0, t, "T_0 prove");
        let mut st = next_statement(&l1.1, &l2.1, &vec![F::ZERO; vk_len]);
        let v0 = m0.verifier();
        v0.verify(&o.0, &st).map_err(err("T_0 verify"))?;
        let mut cur: HP = Arc::new(o.0);
        let shape = Shape { left_ver: lver.clone(), left: l1.clone(), right: l2.clone(), chain: None };
        stages.push(HStage { vk: hvk_of(&v0), ver: v0, m: Some(m0), is_gen: false, shape });
        loop {
            let r = next_leaf()?;
            let prev = stages.last().unwrap();
            let t = now();
            let m = as_setup(|| HMerger::ecash2_new_chain(
                Src::BatchStark { verifier: prev.ver.clone(), proof: &cur, statement: &st },
                Src::BatchStark { verifier: lver.clone(), proof: &r.0, statement: &r.1 },
                cfg(), backend(), params(), layout(), None)).map_err(err("T_j"))?;
            times(t0, t, &format!("T_{} setup", stages.len()));
            let t = now();
            let o = m.ecash2_prove_chain(None, I::BatchStark { proof: &cur, statement: &st },
                                         I::BatchStark { proof: &r.0, statement: &r.1 }, false, &[])
                .map_err(err("T_j prove"))?;
            times(t0, t, &format!("T_{} prove", stages.len()));
            let st2 = next_statement(&st, &r.1, &vec![F::ZERO; vk_len]);
            let v = m.verifier();
            v.verify(&o.0, &st2).map_err(err("T_j verify"))?;
            let same = o.0.proof.degree_bits == cur.proof.degree_bits;
            let shape = Shape { left_ver: prev.ver.clone(), left: (cur.clone(), st.clone()), right: r.clone(), chain: None };
            if lean() { if let Some(p) = stages.last_mut() { p.m = None; } }
            cur = Arc::new(o.0);
            st = st2;
            stages.push(HStage { vk: hvk_of(&v), ver: v, m: Some(m), is_gen: false, shape });
            if same || stages.len() >= 6 { break; }
        }
        let tower_len = stages.len();
        let mut claim = vec![F::ZERO; vk_len];
        let mut pending: Option<(HP, Vec<F>)> = None;
        loop {
            if stages.len() - tower_len >= 5 { return Err("no generation verified its own proof".into()); }
            let prev_ver = stages.last().unwrap().ver.clone();
            let vk_b = hvk_of(&prev_ver);
            let r = match pending.take() { Some(x) => x, None => next_leaf()? };
            let t = now();
            let m = as_setup(|| HMerger::ecash2_new_chain(
                Src::BatchStark { verifier: prev_ver.clone(), proof: &cur, statement: &st },
                Src::BatchStark { verifier: lver.clone(), proof: &r.0, statement: &r.1 },
                cfg(), backend(), params(), layout(), Some((vk_b.clone(), claim.clone())))).map_err(err("S_g"))?;
            let g = stages.len() - tower_len + 1;
            times(t0, t, &format!("S_{g} setup"));
            let sv = m.verifier();
            let vk_g = hvk_of(&sv);
            let t = now();
            let o = m.ecash2_prove_chain(Some(prev_ver.clone()), I::BatchStark { proof: &cur, statement: &st },
                                         I::BatchStark { proof: &r.0, statement: &r.1 }, true, &vk_g)
                .map_err(err("S_g f=1"))?;
            times(t0, t, &format!("S_{g} prove f=1"));
            let st1 = next_statement(&st, &r.1, &vk_g);
            sv.verify(&o.0, &st1).map_err(err("S_g verify"))?;
            let p1: HP = Arc::new(o.0);
            let r2 = next_leaf()?;
            let t = now();
            let self_ok = m.ecash2_prove_chain(Some(sv.clone()), I::BatchStark { proof: &p1, statement: &st1 },
                                               I::BatchStark { proof: &r2.0, statement: &r2.1 }, false, &vk_g)
                .map(|o2| sv.verify(&o2.0, &next_statement(&st1, &r2.1, &vk_g)).is_ok())
                .unwrap_or(false);
            times(t0, t, &format!("S_{g} over itself f=0 (ok {self_ok})"));
            let shape = Shape { left_ver: prev_ver.clone(), left: (cur.clone(), st.clone()), right: r.clone(),
                                chain: Some((vk_b.clone(), claim.clone())) };
            if lean() { if let Some(p) = stages.last_mut() { p.m = None; } }
            stages.push(HStage { m: Some(m), ver: sv, vk: vk_g.clone(), is_gen: true, shape });
            if self_ok { break; }
            pending = Some(r2);
            claim = vk_g;
            cur = p1;
            st = st1;
        }
        Ok(HSelfChain { leaf, lver, stages, vk_len, tower_len, queries, log_blowup, pow,
                        cache: std::sync::Mutex::new(None) })
    }

    fn merger(&self, i: usize) -> Result<Arc<HMerger>, String> {
        let st = &self.stages[i];
        let mut c = self.cache.lock().map_err(|_| "cache poisoned".to_string())?;
        if let Some((j, m)) = c.as_ref() { if *j == i { return Ok(m.clone()); } }
        *c = None;
        let sh = &st.shape;
        let params = ProveNextLayerParams {
            table_packing: TablePacking::new(1, 4).with_min_trace_height(hiding_min_height(self.queries)),
            ..ProveNextLayerParams::default()
        };
        let cfg = hiding_config(self.log_blowup, self.queries, self.pow)?;
        let m = as_setup(|| HMerger::ecash2_new_chain(
            Src::BatchStark { verifier: sh.left_ver.clone(), proof: &sh.left.0, statement: &sh.left.1 },
            Src::BatchStark { verifier: self.lver.clone(), proof: &sh.right.0, statement: &sh.right.1 },
            cfg, backend(), params, layout(), sh.chain.clone())).map_err(err("lean setup"))?;
        if hvk_of(&m.verifier()) != st.vk { return Err("lean setup gave another circuit".into()); }
        let m = Arc::new(m);
        *c = Some((i, m.clone()));
        Ok(m)
    }

    pub fn stages(&self) -> usize { self.stages.len() }
    pub fn s_index(&self) -> usize { self.stages.len() - 1 }
    pub fn queries(&self) -> u32 { self.queries }
    pub fn stage_vks(&self) -> Vec<Vec<F>> { self.stages.iter().map(|s| s.vk.clone()).collect()  }

    pub fn prove_leaf(&self, p: &Payment) -> Result<(HP, Vec<F>), String> {
        let st = p.statement();
        Ok((Arc::new(self.leaf.prove(p, &st)?), st))
    }

    pub fn first(&self, leaf: (HP, Vec<F>)) -> HChainProof {
        HChainProof { stage: None, proof: leaf.0, statement: leaf.1 }
    }

    pub fn step(&self, prev: &HChainProof, leaf: &(HP, Vec<F>)) -> Result<HChainProof, String> {
        let (next, lv, f) = match prev.stage {
            None => (0, self.lver.clone(), false),
            Some(i) if i == self.s_index() => (i, self.stages[i].ver.clone(), false),
            Some(i) if i < self.s_index() => (i + 1, self.stages[i].ver.clone(), true),
            Some(_) => return Err("no such stage".into()),
        };
        let st = &self.stages[next];
        let (left_ver, f, out_vk) = if st.is_gen { (Some(lv), f, st.vk.clone()) } else { (None, false, vec![]) };
        let held;
        let m: &HMerger = match &st.m { Some(m) => m, None => { held = self.merger(next)?; &held } };
        let o = m.ecash2_prove_chain(left_ver, I::BatchStark { proof: &prev.proof, statement: &prev.statement },
                                        I::BatchStark { proof: &leaf.0, statement: &leaf.1 }, f, &out_vk)
            .map_err(err("step"))?;
        let vk = if st.is_gen { st.vk.clone() } else { vec![F::ZERO; self.vk_len] };
        let s = next_statement(&prev.statement, &leaf.1, &vk);
        Ok(HChainProof { stage: Some(next), proof: Arc::new(o.0), statement: s })
    }

    pub fn stage_for(&self, count: u64) -> Option<usize> { stage_for_n(self.s_index(), count) }

    pub fn check(&self, c: &HChainProof, seed: &[F], end: &[F], count: u64) -> Result<(), String> {
        let s = &c.statement;
        if seed.len() != 8 || end.len() != 8 { return Err("seed and end have 8 values each".into()); }
        if c.stage != self.stage_for(count) { return Err("not the stage a passbook of this length has reached".into()); }
        match c.stage {
            None => {
                if s.len() != 17 { return Err("a leaf statement has 17 values".into()); }
                self.lver.verify(&c.proof, s).map_err(err("leaf"))?;
            }
            Some(i) if i < self.stages.len() => {
                let st = &self.stages[i];
                if s.len() != 17 + self.vk_len { return Err("a chain statement has 25 values".into()); }
                let want = if st.is_gen { st.vk.clone() } else { vec![F::ZERO; self.vk_len] };
                if s[17..] != want[..] { return Err("VK limbs are not the stage's".into()); }
                st.ver.verify(&c.proof, s).map_err(err("stage"))?;
            }
            Some(_) => return Err("no such stage".into()),
        }
        if s[..8] != seed[..8] { return Err("does not start at the seed".into()); }
        if s[8..16] != end[..8] { return Err("does not end at the head".into()); }
        if s[16] != F::from_u64(count % (1 << COUNT_BITS)) { return Err("count is not the head's index".into()); }
        Ok(())
    }

    pub fn verifier_bytes(&self) -> Result<Vec<Vec<u8>>, String> {
        let lim = ArtifactLimits::default();
        let mut out = vec![self.lver.encode_verifier_artifact(lim.clone()).map_err(err("leaf artifact"))?];
        for (i, st) in self.stages.iter().enumerate() {
            out.push(st.ver.encode_verifier_artifact(lim.clone()).map_err(|e| format!("stage {i} artifact: {e:?}"))?);
        }
        Ok(out)
    }

    pub fn stage_rules(&self) -> Vec<Vec<F>> {
        self.stages.iter().map(|s| if s.is_gen { s.vk.clone() } else { vec![F::ZERO; self.vk_len] }).collect()
    }

    pub fn encode(&self, c: &HChainProof) -> Result<Vec<u8>, String> {
        let lim = ArtifactLimits::default();
        match c.stage {
            None => self.lver.encode_proof_artifact(&c.proof, lim).map_err(err("encode leaf")),
            Some(i) if i < self.stages.len() =>
                self.stages[i].ver.encode_proof_artifact(&c.proof, lim).map_err(err("encode stage")),
            Some(_) => Err("no such stage".into()),
        }
    }
}

pub struct HChainChecker {
    leaf: PortableVerifier,
    stages: Vec<(PortableVerifier, Vec<F>)>,
}

impl HChainChecker {
    pub fn pin(verifiers: &[Vec<u8>], rules: &[Vec<F>]) -> Result<Self, String> {
        if verifiers.len() < 2 || verifiers.len() != rules.len() + 1 {
            return Err("one verifier for the leaf and one per stage, one rule per stage".into());
        }
        let lim = ArtifactLimits::default();
        let pin1 = |b: &Vec<u8>| PortableVerifier::decode(b, ExpectedVerifierArtifact::from_trusted_bytes(b), lim.clone())
            .map_err(|e| format!("pin: {e}"));
        let leaf = pin1(&verifiers[0])?;
        let mut stages = vec![];
        for (b, r) in verifiers[1..].iter().zip(rules) {
            stages.push((pin1(b)?, r.clone()));
        }
        Ok(HChainChecker { leaf, stages })
    }

    pub fn s_index(&self) -> usize { self.stages.len() - 1 }

    pub fn check(&self, stage: Option<usize>, proof: &[u8], statement: &[F], seed: &[F], end: &[F], count: u64)
        -> Result<(), String> {
        let s = statement;
        if seed.len() != 8 || end.len() != 8 { return Err("seed and end have 8 values each".into()); }
        if stage != stage_for_n(self.s_index(), count) {
            return Err("not the stage a passbook of this length has reached".into());
        }
        let v = match stage {
            None => {
                if s.len() != 17 { return Err("a leaf statement has 17 values".into()); }
                &self.leaf
            }
            Some(i) => {
                let (v, rule) = &self.stages[i];
                if s.len() != 17 + rule.len() { return Err("a chain statement has 25 values".into()); }
                if s[17..] != rule[..] { return Err("VK limbs are not the stage's".into()); }
                v
            }
        };
        if s[..8] != seed[..8] { return Err("does not start at the seed".into()); }
        if s[8..16] != end[..8] { return Err("does not end at the head".into()); }
        if s[16] != F::from_u64(count % (1 << COUNT_BITS)) { return Err("count is not the head's index".into()); }
        let b: Vec<u8> = s.iter().flat_map(|x| (x.as_canonical_u64() as u32).to_le_bytes()).collect();
        v.verify_encoded(proof, CanonicalStatement::new(&b, s.len())).map_err(|e| format!("check: {e}"))
    }
}
