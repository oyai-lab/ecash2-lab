
use p3_circuit::{Circuit, CircuitBuilder, StatementExport};
use p3_circuit_prover::{BatchStarkProof, PreparedCircuitProver};
use p3_recursion::artifact::{
    ArtifactLimits, CanonicalStatement, ExpectedVerifierArtifact, PortableArtifactExport, PortableVerifier,
};
use p3_recursion::builtin_config::{FriConfigV1, KoalaBearD4Poseidon2SaltedConfig, SuiteIdV1, koala_bear_d4_poseidon2_salted};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use std::convert::Infallible;
use std::sync::atomic::{AtomicBool, Ordering};

use crate::*;
use p3_field::PrimeField64;

pub type HConfig = KoalaBearD4Poseidon2SaltedConfig<SetupRng>;

static SETUP: AtomicBool = AtomicBool::new(false);
static GATE: std::sync::RwLock<()> = std::sync::RwLock::new(());

pub fn as_setup<T>(f: impl FnOnce() -> T) -> T {
    let g = GATE.write().unwrap_or_else(|e| e.into_inner());
    SETUP.store(true, Ordering::SeqCst);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(f));
    SETUP.store(false, Ordering::SeqCst);
    drop(g);
    match r { Ok(x) => x, Err(e) => std::panic::resume_unwind(e) }
}

pub struct SetupRng {
    fixed: StdRng,
    live: StdRng,
}

impl SetupRng {
    pub fn public(tag: u8) -> Self {
        let mut seed = [0u8; 32];
        for (i, b) in b"ecash2 pq_step_proof setup v1".iter().enumerate() {
            seed[i] = *b;
        }
        seed[31] = tag;
        Self::from_seed(seed)
    }
}

impl rand::TryRng for SetupRng {
    type Error = Infallible;
    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(if SETUP.load(Ordering::SeqCst) { self.fixed.next_u32() } else { self.live.next_u32() })
    }
    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(if SETUP.load(Ordering::SeqCst) { self.fixed.next_u64() } else { self.live.next_u64() })
    }
    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        if SETUP.load(Ordering::SeqCst) { self.fixed.fill_bytes(dst) } else { self.live.fill_bytes(dst) }
        Ok(())
    }
}

impl rand::TryCryptoRng for SetupRng {}

impl SeedableRng for SetupRng {
    type Seed = [u8; 32];
    fn from_seed(seed: [u8; 32]) -> Self {
        SetupRng { fixed: StdRng::from_seed(seed), live: rand::make_rng::<StdRng>() }
    }
}

pub const LOG_BLOWUP: u32 = 2;
pub const QUERIES: u32 = 100;
pub const POW: u32 = 0;
pub const RANDOM_CODEWORDS: u32 = 4;
pub const SALT: u32 = 4;

pub fn hiding_descriptor(log_blowup: u32, queries: u32, pow: u32) -> FriConfigV1 {
    FriConfigV1::new(
        SuiteIdV1::KoalaBearD4Poseidon2SaltedFri, log_blowup, 0, 2, queries, 0, pow, 0, 0, RANDOM_CODEWORDS, SALT,
    )
}

pub fn hiding_config(log_blowup: u32, queries: u32, pow: u32) -> Result<HConfig, String> {
    koala_bear_d4_poseidon2_salted(
        &hiding_descriptor(log_blowup, queries, pow),
        &ArtifactLimits::default().verifier,
        SetupRng::public(1),
        SetupRng::public(2),
        SetupRng::public(3),
    )
    .map_err(|e| format!("hiding config: {e}"))
}

pub fn hiding_min_height(queries: u32) -> usize {
    (2 * (4 * 2 + queries as usize)).next_power_of_two()
}

pub fn prepare_hiding(cfg: HConfig, b: CircuitBuilder<EF>, exports: &[StatementExport], queries: u32)
    -> Result<(Circuit<EF>, PreparedCircuitProver<HConfig>), String> {
    crate::prepare_with!(HConfig, cfg, b, exports, hiding_min_height(queries))
}

pub struct PqStep {
    pub circuit: Circuit<EF>,
    pub prepared: PreparedCircuitProver<HConfig>,
    pub cap: u64,
    pub rule: Option<TierRule>,
}

pub fn step_witness(p: &Payment, cap: u64, rule: Option<&TierRule>, tier: u64) -> Result<Vec<EF>, String> {
    let opening = p.old.index == 0;
    let z = !opening && p.amount == 0 && p.payee == [EF::ZERO; 2];
    match rule {
        None if tier == 0 => Ok(witness_flags(p, cap, opening, z)),
        None => Err("this step has no tier rule; a tier was given".into()),
        Some(r) if tier as usize <= r.rows.len() => Ok(witness_tier(p, cap, opening, z, r, tier)),
        Some(_) => Err("tier outside the rule".into()),
    }
}

impl PqStep {
    pub fn new(cap: u64) -> Result<Self, String> {
        Self::with(LOG_BLOWUP, QUERIES, POW, cap)
    }

    pub fn with(log_blowup: u32, queries: u32, pow: u32, cap: u64) -> Result<Self, String> {
        Self::with_rule(log_blowup, queries, pow, cap, None)
    }

    pub fn with_rule(log_blowup: u32, queries: u32, pow: u32, cap: u64, rule: Option<TierRule>) -> Result<Self, String> {
        if let Some(r) = &rule {
            r.check()?;
        }
        let (b, exports) = leaf_builder_tier(cap, rule.as_ref());
        let g = GATE.write().unwrap_or_else(|e| e.into_inner());
        SETUP.store(true, Ordering::SeqCst);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            hiding_config(log_blowup, queries, pow).and_then(|c| prepare_hiding(c, b, &exports, queries))
        }));
        SETUP.store(false, Ordering::SeqCst);
        drop(g);
        let r = r.map_err(|_| "setup panicked".to_string())?;
        let (circuit, prepared) = r?;
        Ok(PqStep { circuit, prepared, cap, rule })
    }

    pub fn prove(&self, p: &Payment, statement: &[F]) -> Result<BatchStarkProof<HConfig>, String> {
        self.prove_tier(p, statement, 0)
    }

    pub fn prove_tier(&self, p: &Payment, statement: &[F], tier: u64) -> Result<BatchStarkProof<HConfig>, String> {
        let w = step_witness(p, self.cap, self.rule.as_ref(), tier)?;
        let traces = leaf_traces_w(&self.circuit, w, statement)?;
        let _g = GATE.read().unwrap_or_else(|e| e.into_inner());
        if SETUP.load(Ordering::SeqCst) {
            return Err("prove during setup refused".into());
        }
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.prepared.prove(&traces)))
            .map_err(|_| "prove panicked".to_string())?
            .map_err(|e| format!("prove: {e}"))
    }

    pub fn verify(&self, proof: &BatchStarkProof<HConfig>, statement: &[F]) -> Result<(), String> {
        if !statement_ok(statement) {
            return Err("statement must have 17 field values".into());
        }
        self.prepared.verifier().verify(proof, statement).map_err(|e| format!("verify: {e}"))
    }

    pub fn encode(&self, proof: &BatchStarkProof<HConfig>) -> Result<Vec<u8>, String> {
        self.prepared.verifier().encode_proof_artifact(proof, ArtifactLimits::default()).map_err(|e| format!("encode: {e}"))
    }

    pub fn verifier_bytes(&self) -> Result<Vec<u8>, String> {
        self.prepared.verifier().encode_verifier_artifact(ArtifactLimits::default()).map_err(|e| format!("verifier: {e}"))
    }
}

pub struct PqChecker {
    v: PortableVerifier,
}

pub fn statement_bytes(s: &[F]) -> Vec<u8> {
    s.iter().flat_map(|x| (x.as_canonical_u64() as u32).to_le_bytes()).collect()
}

impl PqChecker {
    pub fn pin(verifier_bytes: &[u8]) -> Result<Self, String> {
        let lim = ArtifactLimits::default();
        let v = PortableVerifier::decode(verifier_bytes, ExpectedVerifierArtifact::from_trusted_bytes(verifier_bytes), lim)
            .map_err(|e| format!("pin: {e}"))?;
        Ok(PqChecker { v })
    }

    pub fn check(&self, proof: &[u8], statement: &[F]) -> Result<(), String> {
        if !statement_ok(statement) {
            return Err("statement must have 17 field values".into());
        }
        let b = statement_bytes(statement);
        self.v.verify_encoded(proof, CanonicalStatement::new(&b, statement.len())).map_err(|e| format!("check: {e}"))
    }
}

use p3_blake3::Blake3;
use p3_challenger::{HashChallenger, SerializingChallenger32};
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_fri::{FriParameters, HidingFriPcs};
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_symmetric::{CompressionFunctionFromHasher, SerializingHasher};
use p3_uni_stark::StarkConfig;

pub type B3Mmcs = MerkleTreeHidingMmcs<F, u8, SerializingHasher<Blake3>, CompressionFunctionFromHasher<Blake3, 2, 32>,
    SetupRng, 2, 32, 4>;
pub type B3Pcs = HidingFriPcs<F, Radix2DitParallel<F>, B3Mmcs, ExtensionMmcs<F, EF, B3Mmcs>, SetupRng>;
pub type B3Config = StarkConfig<B3Pcs, EF, SerializingChallenger32<F, HashChallenger<u8, Blake3, 32>>>;

pub const B3_MAX_PROOF: usize = 4 << 20;

pub fn b3_config(log_blowup: u32, queries: u32, pow: u32) -> B3Config {
    let fri = |mmcs| FriParameters { log_blowup: log_blowup as usize, log_final_poly_len: 0, max_log_arity: 2,
        num_queries: queries as usize, batch_proof_of_work_bits: 0, commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: pow as usize, mmcs };
    let mk = |t| B3Mmcs::new(SerializingHasher::new(Blake3 {}), CompressionFunctionFromHasher::new(Blake3 {}), 0,
                             SetupRng::public(t));
    let pcs = B3Pcs::new(Radix2DitParallel::default(), mk(1), fri(ExtensionMmcs::new(mk(2))), RANDOM_CODEWORDS as usize,
                         SetupRng::public(3));
    StarkConfig::new(pcs, SerializingChallenger32::from_hasher(vec![], Blake3 {}))
}

pub struct PqStepB3 {
    pub circuit: Circuit<EF>,
    pub prepared: PreparedCircuitProver<B3Config>,
    pub cap: u64,
    pub rule: Option<TierRule>,
}

impl PqStepB3 {
    pub fn new(cap: u64) -> Result<Self, String> {
        Self::with(LOG_BLOWUP, QUERIES, POW, cap)
    }

    pub fn with(log_blowup: u32, queries: u32, pow: u32, cap: u64) -> Result<Self, String> {
        Self::with_rule(log_blowup, queries, pow, cap, None)
    }

    pub fn with_rule(log_blowup: u32, queries: u32, pow: u32, cap: u64, rule: Option<TierRule>) -> Result<Self, String> {
        if let Some(r) = &rule {
            r.check()?;
        }
        let (b, exports) = leaf_builder_tier(cap, rule.as_ref());
        let g = GATE.write().unwrap_or_else(|e| e.into_inner());
        SETUP.store(true, Ordering::SeqCst);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<_, String> {
            crate::prepare_with!(B3Config, b3_config(log_blowup, queries, pow), b, &exports, hiding_min_height(queries))
        }));
        SETUP.store(false, Ordering::SeqCst);
        drop(g);
        let (circuit, prepared) = r.map_err(|_| "setup panicked".to_string())??;
        Ok(PqStepB3 { circuit, prepared, cap, rule })
    }

    pub fn prove(&self, p: &Payment, statement: &[F]) -> Result<BatchStarkProof<B3Config>, String> {
        self.prove_tier(p, statement, 0)
    }

    pub fn prove_tier(&self, p: &Payment, statement: &[F], tier: u64) -> Result<BatchStarkProof<B3Config>, String> {
        let w = step_witness(p, self.cap, self.rule.as_ref(), tier)?;
        let traces = leaf_traces_w(&self.circuit, w, statement)?;
        let _g = GATE.read().unwrap_or_else(|e| e.into_inner());
        if SETUP.load(Ordering::SeqCst) {
            return Err("prove during setup refused".into());
        }
        let mut pr = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.prepared.prove(&traces)))
            .map_err(|_| "prove panicked".to_string())?
            .map_err(|e| format!("prove: {e}"))?;
        pr.stark_common.preprocessed = None;
        pr.stark_common.lookups.clear();
        Ok(pr)
    }

    pub fn verify(&self, proof: &BatchStarkProof<B3Config>, statement: &[F]) -> Result<(), String> {
        if !statement_ok(statement) {
            return Err("statement must have 17 field values".into());
        }
        let v = self.prepared.verifier();
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| v.verify(proof, statement)))
            .map_err(|_| "verify panicked".to_string())?
            .map_err(|e| format!("verify: {e}"))
    }

    pub fn encode(&self, proof: &BatchStarkProof<B3Config>) -> Result<Vec<u8>, String> {
        if proof.stark_common.preprocessed.is_some() || !proof.stark_common.lookups.is_empty() {
            return Err("encode: proof carries a copy of the common data (D22)".into());
        }
        postcard::to_allocvec(proof).map_err(|e| format!("encode: {e}"))
    }

    pub fn check(&self, proof: &[u8], statement: &[F]) -> Result<(), String> {
        if proof.len() > B3_MAX_PROOF {
            return Err("proof too large".into());
        }
        let (pr, rest): (BatchStarkProof<B3Config>, &[u8]) =
            std::panic::catch_unwind(|| postcard::take_from_bytes(proof)).map_err(|_| "decode panicked".to_string())?
                .map_err(|e| format!("decode: {e}"))?;
        if !rest.is_empty() {
            return Err("decode: bytes after the proof".into());
        }
        if pr.stark_common.preprocessed.is_some() || !pr.stark_common.lookups.is_empty() {
            return Err("decode: proof carries a copy of the common data (D22)".into());
        }
        let again = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| postcard::to_allocvec(&pr)))
            .map_err(|_| "re-encode panicked".to_string())?
            .map_err(|e| format!("re-encode: {e}"))?;
        if again.as_slice() != proof {
            return Err("decode: not the proof's one wire form".into());
        }
        self.verify(&pr, statement)
    }
}
