
use std::sync::Arc;

use p3_circuit_prover::{BatchStarkProof, CircuitVerifier};
use p3_recursion::{
    BatchOnly, FriRecursionBackend, FriRecursionBackendForExt, Poseidon2Config, ProveNextLayerParams,
    TrustedPreparedAggregation, TrustedPreparedInput, TrustedPreparedSource,
};

use crate::*;

pub type Backend = FriRecursionBackendForExt<4, 16, 8, Poseidon2Config>;
pub type Merger = TrustedPreparedAggregation<'static, 'static, Config, Config, BatchOnly, BatchOnly, Backend, 4>;

pub fn backend() -> Backend {
    FriRecursionBackend::<16, 8, _>::new(Poseidon2Config::KOALA_BEAR_D4_W16).for_extension_degree::<4>()
}

pub fn statement(start: &Digest, end: &Digest, count: u64) -> Vec<F> {
    let mut s = Vec::with_capacity(17);
    for x in start.iter().chain(end.iter()) {
        s.extend_from_slice(x.as_basis_coefficients_slice());
    }
    s.push(F::from_u64(count));
    s
}

fn start_of(s: &[F]) -> &[F] {
    &s[0..8]
}
fn end_of(s: &[F]) -> &[F] {
    &s[8..16]
}

#[derive(Clone)]
pub struct Range {
    pub level: usize,
    pub proof: Arc<BatchStarkProof<Config>>,
    pub statement: Vec<F>,
}

pub struct Levels {
    pub leaf: Leaf,
    pub cfg: (u32, u32, u32),
    pub mergers: Vec<Merger>,
}

impl Levels {
    pub fn new(log_blowup: u32, queries: u32, pow: u32, cap: u64) -> Result<Self, String> {
        let leaf = build_leaf(config_rate(log_blowup, queries, pow)?, cap)?;
        Ok(Levels { leaf, cfg: (log_blowup, queries, pow), mergers: Vec::new() })
    }

    pub fn verifier(&self, level: usize) -> Option<CircuitVerifier<Config>> {
        if level == 0 {
            Some(self.leaf.prepared.verifier())
        } else {
            self.mergers.get(level - 1).map(|m| m.verifier())
        }
    }

    fn ensure(&mut self, level: usize, a: &Range, b: &Range) -> Result<(), String> {
        while self.mergers.len() <= level {
            let j = self.mergers.len();
            if j != level {
                return Err(format!("level {j} merger missing below level {level}"));
            }
            let ver = self.verifier(j).ok_or("no verifier")?;
            let (lb, q, pw) = self.cfg;
            let m = Merger::new_state_transition(
                TrustedPreparedSource::BatchStark { verifier: ver.clone(), proof: &a.proof, statement: &a.statement },
                TrustedPreparedSource::BatchStark { verifier: ver, proof: &b.proof, statement: &b.statement },
                config_rate(lb, q, pw)?,
                backend(),
                ProveNextLayerParams::default(),
                layout(),
            )
            .map_err(|e| format!("merger level {j}: {e}"))?;
            self.mergers.push(m);
        }
        Ok(())
    }

    pub fn merge(&mut self, a: &Range, b: &Range) -> Result<Range, String> {
        if a.level != b.level {
            return Err("levels differ".into());
        }
        if !statement_ok(&a.statement) || !statement_ok(&b.statement) {
            return Err("statement must have 17 field values".into());
        }
        self.ensure(a.level, a, b)?;
        let m = &self.mergers[a.level];
        let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            m.prove(
                TrustedPreparedInput::BatchStark { proof: &a.proof, statement: &a.statement },
                TrustedPreparedInput::BatchStark { proof: &b.proof, statement: &b.statement },
            )
        }))
        .map_err(|_| "merge panicked".to_string())?
        .map_err(|e| format!("merge: {e}"))?;
        let count = a.statement[16].as_canonical_u64() + b.statement[16].as_canonical_u64();
        let mut st = start_of(&a.statement).to_vec();
        st.extend_from_slice(end_of(&b.statement));
        st.push(F::from_u64(count));
        Ok(Range { level: a.level + 1, proof: Arc::new(out.0), statement: st })
    }

    pub fn verify_range(&self, r: &Range) -> Result<(), String> {
        if r.level >= 64 {
            return Err("no verifier for this level".into());
        }
        let v = self.verifier(r.level).ok_or("no verifier for this level")?;
        if !statement_ok(&r.statement) || r.statement[16].as_canonical_u64() != 1u64 << r.level {
            return Err("count does not match level".into());
        }
        v.verify(&r.proof, &r.statement).map_err(|e| format!("verify level {}: {e}", r.level))
    }
}

#[derive(Clone, Default)]
pub struct Passbook {
    pub ranges: Vec<Range>,
}

impl Passbook {
    pub fn count(&self) -> u64 {
        self.ranges.iter().map(|r| if r.level < 64 { 1u64 << r.level } else { u64::MAX }).fold(0u64, |a, x| a.saturating_add(x))
    }

    pub fn push(&mut self, lv: &mut Levels, leaf_proof: Arc<BatchStarkProof<Config>>, leaf_statement: Vec<F>)
        -> Result<usize, String> {
        if !statement_ok(&leaf_statement) || leaf_statement[16] != F::ONE {
            return Err("a leaf statement has 17 field values and count 1".into());
        }
        if let Some(last) = self.ranges.last() {
            if end_of(&last.statement) != start_of(&leaf_statement) {
                return Err("payment does not start at the passbook's head".into());
            }
        }
        self.ranges.push(Range { level: 0, proof: leaf_proof, statement: leaf_statement });
        let mut merges = 0;
        while self.ranges.len() >= 2 {
            let n = self.ranges.len();
            if self.ranges[n - 1].level != self.ranges[n - 2].level {
                break;
            }
            let b = self.ranges.pop().unwrap();
            let a = self.ranges.pop().unwrap();
            let m = lv.merge(&a, &b)?;
            self.ranges.push(m);
            merges += 1;
        }
        Ok(merges)
    }
}

pub fn verify_passbook(lv: &Levels, pb: &Passbook, d0: &Digest, dk: &Digest, k: u64) -> Result<(), String> {
    if pb.ranges.is_empty() {
        return Err("empty passbook".into());
    }
    for r in &pb.ranges {
        if !statement_ok(&r.statement) {
            return Err("statement must have 17 field values".into());
        }
        if r.level >= 64 || lv.verifier(r.level).is_none() {
            return Err("no verifier for this level".into());
        }
    }
    let s0 = statement(d0, dk, k);
    if start_of(&pb.ranges[0].statement) != start_of(&s0) {
        return Err("does not start at the seed".into());
    }
    if end_of(&pb.ranges.last().unwrap().statement) != end_of(&s0) {
        return Err("does not end at the head".into());
    }
    for w in pb.ranges.windows(2) {
        if w[0].level <= w[1].level {
            return Err("levels must fall".into());
        }
        if end_of(&w[0].statement) != start_of(&w[1].statement) {
            return Err("gap between ranges".into());
        }
    }
    if pb.count() != k {
        return Err("count differs from the head's index".into());
    }
    for r in &pb.ranges {
        lv.verify_range(r)?;
    }
    Ok(())
}
