use std::sync::Arc;

use p3_circuit_prover::{BatchStarkProof, CircuitVerifier};
use p3_recursion::artifact::{
    ArtifactLimits, CanonicalStatement, ExpectedVerifierArtifact, PortableArtifactExport, PortableVerifier,
};
use p3_recursion::{ProveNextLayerParams, TrustedPreparedInput as I, TrustedPreparedSource as Src};

use crate::chain::{Merger, backend};
use p3_field::PrimeField64;
use crate::*;

pub type P = Arc<BatchStarkProof<Config>>;

#[derive(Clone)]
pub struct ChainProof {
    pub stage: Option<usize>,
    pub proof: P,
    pub statement: Vec<F>,
}

struct Stage {
    m: Merger,
    ver: CircuitVerifier<Config>,
    vk: Vec<F>,
    is_gen: bool,
}

pub struct SelfChain {
    pub leaf: Leaf,
    lver: CircuitVerifier<Config>,
    stages: Vec<Stage>,
    vk_len: usize,
    pub tower_len: usize,
}

pub fn vk_of(v: &CircuitVerifier<Config>) -> Vec<F> {
    let c = &v.common_data().preprocessed.as_ref().expect("preprocessed").commitment;
    c.roots().iter().flat_map(|r| r.iter().copied()).collect()
}

pub fn next_statement(l: &[F], r: &[F], vk: &[F]) -> Vec<F> {
    let mut s = l[..8].to_vec();
    s.extend_from_slice(&r[8..16]);
    s.push(l[16] + r[16]);
    s.extend_from_slice(vk);
    s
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

impl SelfChain {
    pub fn setup(cfg: impl Fn() -> Config, cap: u64) -> Result<Self, String> {
        let leaf = build_leaf(cfg(), cap)?;
        let lver = leaf.prepared.verifier();
        let mut head = Head { account: test_account(), beacon: d2(9), index: 0, epoch: 3, balance: 1_000_000,
                              r_balance: bl(1), fee_credit: 1_000, r_fee_credit: bl(2), pay: [EF::ZERO; 2] };
        let mut leaves: Vec<(P, Vec<F>)> = vec![];
        let mut next_leaf = |leaves: &mut Vec<(P, Vec<F>)>| -> Result<(P, Vec<F>), String> {
            let i = leaves.len() as u64;
            let p = setup_pay(&head, 100 + i, 1000 + 10 * i);
            let st = p.statement();
            let pr = Arc::new(leaf.prove(&p, &st)?);
            head = p.new.clone();
            leaves.push((pr.clone(), st.clone()));
            Ok((pr, st))
        };
        let l1 = next_leaf(&mut leaves)?;
        let l2 = next_leaf(&mut leaves)?;
        let mut stages: Vec<Stage> = vec![];
        let m0 = Merger::ecash2_new_chain(
            Src::BatchStark { verifier: lver.clone(), proof: &l1.0, statement: &l1.1 },
            Src::BatchStark { verifier: lver.clone(), proof: &l2.0, statement: &l2.1 },
            cfg(), backend(), ProveNextLayerParams::default(), layout(), None).map_err(err("T_0"))?;
        let vk_len = m0.ecash2_info().ok_or("T_0: not a chain circuit")?.vk_len;
        let o = m0.ecash2_prove_chain(None, I::BatchStark { proof: &l1.0, statement: &l1.1 },
                                      I::BatchStark { proof: &l2.0, statement: &l2.1 }, false, &[]).map_err(err("T_0 prove"))?;
        let mut st = next_statement(&l1.1, &l2.1, &vec![F::ZERO; vk_len]);
        let v0 = m0.verifier();
        v0.verify(&o.0, &st).map_err(err("T_0 verify"))?;
        let mut cur: P = Arc::new(o.0);
        stages.push(Stage { vk: vk_of(&v0), ver: v0, m: m0, is_gen: false });
        loop {
            let r = next_leaf(&mut leaves)?;
            let prev = stages.last().unwrap();
            let m = Merger::ecash2_new_chain(
                Src::BatchStark { verifier: prev.ver.clone(), proof: &cur, statement: &st },
                Src::BatchStark { verifier: lver.clone(), proof: &r.0, statement: &r.1 },
                cfg(), backend(), ProveNextLayerParams::default(), layout(), None).map_err(err("T_j"))?;
            let o = m.ecash2_prove_chain(None, I::BatchStark { proof: &cur, statement: &st },
                                         I::BatchStark { proof: &r.0, statement: &r.1 }, false, &[]).map_err(err("T_j prove"))?;
            let st2 = next_statement(&st, &r.1, &vec![F::ZERO; vk_len]);
            let v = m.verifier();
            v.verify(&o.0, &st2).map_err(err("T_j verify"))?;
            let same = o.0.proof.degree_bits == cur.proof.degree_bits;
            cur = Arc::new(o.0);
            st = st2;
            stages.push(Stage { vk: vk_of(&v), ver: v, m, is_gen: false });
            if same || stages.len() >= 6 { break; }
        }
        let tower_len = stages.len();
        let mut claim = vec![F::ZERO; vk_len];
        let mut pending: Option<(P, Vec<F>)> = None;
        loop {
            if stages.len() - tower_len >= 5 { return Err("no generation verified its own proof".into()); }
            let prev_ver = stages.last().unwrap().ver.clone();
            let vk_b = vk_of(&prev_ver);
            let r = match pending.take() { Some(x) => x, None => next_leaf(&mut leaves)? };
            let m = Merger::ecash2_new_chain(
                Src::BatchStark { verifier: prev_ver.clone(), proof: &cur, statement: &st },
                Src::BatchStark { verifier: lver.clone(), proof: &r.0, statement: &r.1 },
                cfg(), backend(), ProveNextLayerParams::default(), layout(), Some((vk_b, claim.clone()))).map_err(err("S_g"))?;
            let sv = m.verifier();
            let vk_g = vk_of(&sv);
            let o = m.ecash2_prove_chain(Some(prev_ver), I::BatchStark { proof: &cur, statement: &st },
                                         I::BatchStark { proof: &r.0, statement: &r.1 }, true, &vk_g).map_err(err("S_g f=1"))?;
            let st1 = next_statement(&st, &r.1, &vk_g);
            sv.verify(&o.0, &st1).map_err(err("S_g verify"))?;
            let p1: P = Arc::new(o.0);
            let r2 = next_leaf(&mut leaves)?;
            let self_ok = m.ecash2_prove_chain(Some(sv.clone()), I::BatchStark { proof: &p1, statement: &st1 },
                                               I::BatchStark { proof: &r2.0, statement: &r2.1 }, false, &vk_g)
                .map(|o2| sv.verify(&o2.0, &next_statement(&st1, &r2.1, &vk_g)).is_ok())
                .unwrap_or(false);
            stages.push(Stage { m, ver: sv, vk: vk_g.clone(), is_gen: true });
            if self_ok { break; }
            pending = Some(r2);
            claim = vk_g;
            cur = p1;
            st = st1;
        }
        Ok(SelfChain { leaf, lver, stages, vk_len, tower_len })
    }

    pub fn stages(&self) -> usize { self.stages.len() }
    pub fn s_index(&self) -> usize { self.stages.len() - 1 }
    pub fn stage_vks(&self) -> Vec<Vec<F>> { self.stages.iter().map(|s| s.vk.clone()).collect() }
    pub fn s_verifier(&self) -> CircuitVerifier<Config> { self.stages.last().unwrap().ver.clone() }

    pub fn prove_leaf(&self, p: &Payment) -> Result<(P, Vec<F>), String> {
        let st = p.statement();
        Ok((Arc::new(self.leaf.prove(p, &st)?), st))
    }

    pub fn first(&self, leaf: (P, Vec<F>)) -> ChainProof {
        ChainProof { stage: None, proof: leaf.0, statement: leaf.1 }
    }

    pub fn step(&self, prev: &ChainProof, leaf: &(P, Vec<F>)) -> Result<ChainProof, String> {
        let (next, lv, f) = match prev.stage {
            None => (0, self.lver.clone(), false),
            Some(i) if i == self.s_index() => (i, self.stages[i].ver.clone(), false),
            Some(i) if i < self.s_index() => (i + 1, self.stages[i].ver.clone(), true),
            Some(_) => return Err("no such stage".into()),
        };
        let st = &self.stages[next];
        let (left_ver, f, out_vk) = if st.is_gen { (Some(lv), f, st.vk.clone()) } else { (None, false, vec![]) };
        let o = st.m.ecash2_prove_chain(left_ver, I::BatchStark { proof: &prev.proof, statement: &prev.statement },
                                        I::BatchStark { proof: &leaf.0, statement: &leaf.1 }, f, &out_vk)
            .map_err(err("step"))?;
        let vk = if st.is_gen { st.vk.clone() } else { vec![F::ZERO; self.vk_len] };
        let s = next_statement(&prev.statement, &leaf.1, &vk);
        Ok(ChainProof { stage: Some(next), proof: Arc::new(o.0), statement: s })
    }

    pub fn check(&self, c: &ChainProof, seed: &[F], end: &[F], count: u64) -> Result<(), String> {
        let s = &c.statement;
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

    pub fn stage_for(&self, count: u64) -> Option<usize> {
        if count <= 1 { None } else { Some(((count - 2) as usize).min(self.s_index())) }
    }
}

pub fn stage_for_n(s_index: usize, count: u64) -> Option<usize> {
    if count <= 1 { None } else { Some(((count - 2) as usize).min(s_index)) }
}

fn statement_le(s: &[F]) -> Vec<u8> {
    s.iter().flat_map(|x| (x.as_canonical_u64() as u32).to_le_bytes()).collect()
}

impl SelfChain {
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

    pub fn encode(&self, c: &ChainProof) -> Result<Vec<u8>, String> {
        let lim = ArtifactLimits::default();
        match c.stage {
            None => self.lver.encode_proof_artifact(&c.proof, lim).map_err(err("encode leaf")),
            Some(i) if i < self.stages.len() =>
                self.stages[i].ver.encode_proof_artifact(&c.proof, lim).map_err(err("encode stage")),
            Some(_) => Err("no such stage".into()),
        }
    }
}

pub struct ChainChecker {
    leaf: PortableVerifier,
    stages: Vec<(PortableVerifier, Vec<F>)>,
}

impl ChainChecker {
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
        Ok(ChainChecker { leaf, stages })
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
        let b = statement_le(s);
        v.verify_encoded(proof, CanonicalStatement::new(&b, s.len())).map_err(|e| format!("check: {e}"))
    }
}

pub struct Blocks {
    ups: Vec<Stage>,
    gens: Vec<Stage>,
    pair_vk: Vec<F>,
}

#[derive(Clone)]
pub struct BlockProof {
    pub q: usize,
    pub proof: P,
    pub statement: Vec<F>,
}

impl SelfChain {
    pub fn pair(&self, a: &(P, Vec<F>), b: &(P, Vec<F>)) -> Result<(P, Vec<F>), String> {
        let t0 = &self.stages[0];
        let o = t0.m.ecash2_prove_chain(None, I::BatchStark { proof: &a.0, statement: &a.1 },
                                        I::BatchStark { proof: &b.0, statement: &b.1 }, false, &[])
            .map_err(err("pair"))?;
        Ok((Arc::new(o.0), next_statement(&a.1, &b.1, &vec![F::ZERO; self.vk_len])))
    }

    fn tree(&self, ups: &[Stage], leaves: &[(P, Vec<F>)]) -> Result<(P, Vec<F>), String> {
        if leaves.len() != 1 << (ups.len() + 1) { return Err("a block is 2**(levels) leaves".into()); }
        let mut row: Vec<(P, Vec<F>)> = leaves.chunks(2).map(|c| self.pair(&c[0], &c[1])).collect::<Result<_, _>>()?;
        for up in ups {
            row = row.chunks(2).map(|c| -> Result<(P, Vec<F>), String> {
                let o = up.m.ecash2_prove_chain(None, I::BatchStark { proof: &c[0].0, statement: &c[0].1 },
                                                I::BatchStark { proof: &c[1].0, statement: &c[1].1 }, false, &[])
                    .map_err(err("block level"))?;
                Ok((Arc::new(o.0), next_statement(&c[0].1, &c[1].1, &vec![F::ZERO; self.vk_len])))
            }).collect::<Result<_, _>>()?;
        }
        Ok(row.pop().unwrap())
    }

    pub fn block(&self, bl_: &Blocks, leaves: &[(P, Vec<F>)]) -> Result<(P, Vec<F>), String> {
        self.tree(&bl_.ups, leaves)
    }

    pub fn setup_blocks(&self, cfg: impl Fn() -> Config) -> Result<Blocks, String> { self.setup_blocks_of(cfg, 1) }

    pub fn setup_blocks_of(&self, cfg: impl Fn() -> Config, levels: usize) -> Result<Blocks, String> {
        if levels == 0 || levels > 6 { return Err("levels from 1 to 6".into()); }
        let mut head = Head { account: test_account(), beacon: d2(19), index: 0, epoch: 5, balance: 2_000_000,
                              r_balance: bl(3), fee_credit: 2_000, r_fee_credit: bl(4), pay: [EF::ZERO; 2] };
        let mut i = 0u64;
        let mut next_leaf = |head: &mut Head| -> Result<(P, Vec<F>), String> {
            let p = setup_pay(head, 200 + i, 5000 + 10 * i);
            i += 1;
            *head = p.new.clone();
            self.prove_leaf(&p)
        };
        let mut ups: Vec<Stage> = vec![];
        let mut top_ver = self.stages[0].ver.clone();
        for _ in 1..levels {
            let n = 1usize << (ups.len() + 1);
            let a: Vec<_> = (0..n).map(|_| next_leaf(&mut head)).collect::<Result<_, _>>()?;
            let b: Vec<_> = (0..n).map(|_| next_leaf(&mut head)).collect::<Result<_, _>>()?;
            let (pa, pb) = (self.tree(&ups, &a)?, self.tree(&ups, &b)?);
            let m = Merger::ecash2_new_chain(
                Src::BatchStark { verifier: top_ver.clone(), proof: &pa.0, statement: &pa.1 },
                Src::BatchStark { verifier: top_ver.clone(), proof: &pb.0, statement: &pb.1 },
                cfg(), backend(), ProveNextLayerParams::default(), layout(), None).map_err(err("U_j"))?;
            let v = m.verifier();
            top_ver = v.clone();
            ups.push(Stage { vk: vk_of(&v), ver: v, m, is_gen: false });
        }
        let size = 1usize << levels;
        let mut c = self.first(next_leaf(&mut head)?);
        while c.stage != Some(self.s_index()) { let l = next_leaf(&mut head)?; c = self.step(&c, &l)?; }
        let s = &self.stages[self.s_index()];
        let t0v = top_ver;
        let mut prev_ver = s.ver.clone();
        let mut claim = s.vk.clone();
        let (mut cur, mut st) = (c.proof, c.statement);
        let mut gens: Vec<Stage> = vec![];
        let mut pending: Option<(P, Vec<F>)> = None;
        loop {
            if gens.len() >= 5 { return Err("no block generation verified its own proof".into()); }
            let pr = match pending.take() {
                Some(x) => x,
                None => { let l: Vec<_> = (0..size).map(|_| next_leaf(&mut head)).collect::<Result<_, _>>()?;
                          self.tree(&ups, &l)? }
            };
            let m = Merger::ecash2_new_chain(
                Src::BatchStark { verifier: prev_ver.clone(), proof: &cur, statement: &st },
                Src::BatchStark { verifier: t0v.clone(), proof: &pr.0, statement: &pr.1 },
                cfg(), backend(), ProveNextLayerParams::default(), layout(), Some((vk_of(&prev_ver), claim.clone())))
                .map_err(err("Q_g"))?;
            let qv = m.verifier();
            let vk_g = vk_of(&qv);
            let o = m.ecash2_prove_chain(Some(prev_ver.clone()), I::BatchStark { proof: &cur, statement: &st },
                                         I::BatchStark { proof: &pr.0, statement: &pr.1 }, true, &vk_g)
                .map_err(err("Q_g f=1"))?;
            let st1 = next_statement(&st, &pr.1, &vk_g);
            qv.verify(&o.0, &st1).map_err(err("Q_g verify"))?;
            let p1: P = Arc::new(o.0);
            let l2: Vec<_> = (0..size).map(|_| next_leaf(&mut head)).collect::<Result<_, _>>()?;
            let pr2 = self.tree(&ups, &l2)?;
            let self_ok = m.ecash2_prove_chain(Some(qv.clone()), I::BatchStark { proof: &p1, statement: &st1 },
                                               I::BatchStark { proof: &pr2.0, statement: &pr2.1 }, false, &vk_g)
                .map(|o2| qv.verify(&o2.0, &next_statement(&st1, &pr2.1, &vk_g)).is_ok())
                .unwrap_or(false);
            gens.push(Stage { m, ver: qv.clone(), vk: vk_g.clone(), is_gen: true });
            if self_ok { break; }
            pending = Some(pr2);
            prev_ver = qv;
            claim = vk_g;
            cur = p1;
            st = st1;
        }
        Ok(Blocks { ups, gens, pair_vk: vec![F::ZERO; self.vk_len] })
    }

    pub fn step_block(&self, bl_: &Blocks, prev: &Result<&ChainProof, &BlockProof>, pair: &(P, Vec<F>))
        -> Result<BlockProof, String> {
        let last = bl_.gens.len() - 1;
        let (q, lv, f, lp, ls) = match prev {
            Ok(c) if c.stage == Some(self.s_index()) => (0, self.stages[self.s_index()].ver.clone(), true, &c.proof, &c.statement),
            Ok(_) => return Err("blocks start from S".into()),
            Err(b) if b.q == last => (last, bl_.gens[last].ver.clone(), false, &b.proof, &b.statement),
            Err(b) if b.q < last => (b.q + 1, bl_.gens[b.q].ver.clone(), true, &b.proof, &b.statement),
            Err(_) => return Err("no such block generation".into()),
        };
        let g = &bl_.gens[q];
        let o = g.m.ecash2_prove_chain(Some(lv), I::BatchStark { proof: lp, statement: ls },
                                       I::BatchStark { proof: &pair.0, statement: &pair.1 }, f, &g.vk)
            .map_err(err("block step"))?;
        Ok(BlockProof { q, proof: Arc::new(o.0), statement: next_statement(ls, &pair.1, &g.vk) })
    }

    pub fn check_block(&self, bl_: &Blocks, b: &BlockProof, seed: &[F], end: &[F], count: u64) -> Result<(), String> {
        let s = &b.statement;
        let g = bl_.gens.get(b.q).ok_or("no such block generation")?;
        if s.len() != 17 + self.vk_len { return Err("a chain statement has 25 values".into()); }
        if s[17..] != g.vk[..] { return Err("VK limbs are not the generation's".into()); }
        g.ver.verify(&b.proof, s).map_err(err("block"))?;
        if s[..8] != seed[..8] { return Err("does not start at the seed".into()); }
        if s[8..16] != end[..8] { return Err("does not end at the head".into()); }
        if s[16] != F::from_u64(count % (1 << COUNT_BITS)) { return Err("count is not the head's index".into()); }
        Ok(())
    }
}

impl Blocks {
    pub fn gens(&self) -> usize { self.gens.len() }
    pub fn size(&self) -> usize { 1 << (self.ups.len() + 1) }
    pub fn gen_vks(&self) -> Vec<Vec<F>> { self.gens.iter().map(|g| g.vk.clone()).collect() }
    pub fn pair_rule(&self) -> &[F] { &self.pair_vk }
}
