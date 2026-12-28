
pub mod chain;
pub mod hchain;
pub mod pinfile;
pub mod pq;
pub mod selfchain;

use p3_circuit::ops::{Poseidon2Config, Poseidon2PermCall, generate_poseidon2_trace, generate_recompose_trace};
use p3_circuit::{Circuit, CircuitBuilder, ExprId, StateTransitionLayout, StatementExport};
use p3_circuit::{StatementField, StatementSchema};
use p3_circuit_prover::{BatchStarkProof, PreparedCircuitProver};
use p3_field::extension::BinomialExtensionField;
use p3_field::{Field, PrimeField64};
use p3_koala_bear::{KoalaBear, default_koalabear_poseidon2_16};
use p3_recursion::builtin_config::{
    FriConfigV1, KoalaBearD4Poseidon2BinaryConfig, SuiteIdV1, koala_bear_d4_poseidon2_binary,
};
use p3_recursion::artifact::ArtifactLimits;
use p3_symmetric::Permutation;

pub use p3_field::{BasedVectorSpace, PrimeCharacteristicRing};
pub type F = KoalaBear;
pub type EF = BinomialExtensionField<F, 4>;
pub type Config = KoalaBearD4Poseidon2BinaryConfig;

pub const LIMB_BITS: usize = 24;
pub const LIMB_MASK: u64 = (1 << LIMB_BITS) - 1;
pub const TOP_BITS: usize = 15;
pub const COUNT_BITS: u8 = 24;
pub const CARRY_OFF: u64 = 16;
pub const FOLDS: usize = 2;

pub const TAG_BAL: u32 = 1;
pub const TAG_FC: u32 = 2;
pub const TAG_NOTE: u32 = 3;
pub const TAG_PAY: u32 = 4;
pub const TAG_HEAD: u32 = 5;
pub const TAG_ACCT: u32 = 6;
pub const TAG_KEY: u32 = 7;
pub const TAG_FTAG: u32 = 8;
pub const TAG_PAY_TIER: u32 = 9;

pub fn fri_descriptor(queries: u32, pow: u32) -> FriConfigV1 {
    fri_descriptor_rate(2, queries, pow)
}

pub fn fri_descriptor_rate(log_blowup: u32, queries: u32, pow: u32) -> FriConfigV1 {
    FriConfigV1::new(SuiteIdV1::KoalaBearD4Poseidon2BinaryFri, log_blowup as _, 0, 2, queries, 0, pow, 0, 0, 0, 0)
}

pub fn config(queries: u32, pow: u32) -> Result<Config, String> {
    config_rate(2, queries, pow)
}

pub fn config_rate(log_blowup: u32, queries: u32, pow: u32) -> Result<Config, String> {
    koala_bear_d4_poseidon2_binary(&fri_descriptor_rate(log_blowup, queries, pow), &ArtifactLimits::default().verifier)
        .map_err(|e| format!("config: {e}"))
}

pub fn fri_bits(log_blowup: u32, queries: u32, pow: u32) -> (f64, f64) {
    let proven = queries as f64 * (log_blowup as f64 / 2.0) + pow as f64;
    let conj = queries as f64 * log_blowup as f64 + pow as f64;
    (proven, conj)
}

pub fn e(x: u64) -> EF {
    EF::from(F::from_u64(x))
}

pub type Digest = [EF; 2];

pub type Blind = [EF; 2];

pub fn bl(x: u64) -> Blind {
    [e(x), e(x.wrapping_mul(2_654_435_761) % 2_000_000_000 + 1)]
}

pub fn perm_pub(a: [EF; 4]) -> Digest { perm4(a) }

fn perm4(a: [EF; 4]) -> Digest {
    let mut st = [F::ZERO; 16];
    for (i, x) in a.iter().enumerate() {
        st[i * 4..i * 4 + 4].copy_from_slice(x.as_basis_coefficients_slice());
    }
    let out = default_koalabear_poseidon2_16().permute(st);
    [
        EF::from_basis_coefficients_slice(&out[0..4]).unwrap(),
        EF::from_basis_coefficients_slice(&out[4..8]).unwrap(),
    ]
}

pub fn pay_native(fee: u64, out: Digest, notes: [Digest; FOLDS], tags: [Digest; FOLDS]) -> Digest {
    let l = limbs(fee);
    let mut items = vec![e(l[0]), e(l[1]), e(l[2]), out[0], out[1]];
    for f in notes.iter().chain(tags.iter()) {
        items.extend_from_slice(f);
    }
    hash_native(TAG_PAY, &items)
}

pub fn pay_native_tier(fee: u64, out: Digest, notes: [Digest; FOLDS], tags: [Digest; FOLDS], tier: u64) -> Digest {
    let l = limbs(fee);
    let mut items = vec![e(l[0]), e(l[1]), e(l[2]), out[0], out[1]];
    for f in notes.iter().chain(tags.iter()) {
        items.extend_from_slice(f);
    }
    items.push(e(tier));
    hash_native(TAG_PAY_TIER, &items)
}

#[derive(Clone, Debug, PartialEq)]
pub struct TierRow {
    pub lo: u64,
    pub hi: u64,
    pub floor: u64,
    pub num: u64,
    pub den: u64,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TierRule {
    pub rows: Vec<TierRow>,
    pub window: u64,
}

pub const OUT_F_BITS: usize = 32;
pub const Q_BITS: usize = 22;
pub const REM_BITS: usize = 20;

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

impl TierRule {
    pub fn lab() -> TierRule {
        TierRule::new(
            &[(1, 10_000_000), (10_000_000, 99_999_999), (100_000_000, 1_000_000_000)],
            10, 20, 10_000, 30,
        )
    }

    pub fn new(bands: &[(u64, u64)], floor: u64, num: u64, den: u64, bits: u32) -> TierRule {
        let g = gcd(num, den).max(1);
        let (num, den) = (num / g, den / g);
        let window = if den == 0 || bits >= 63 { 0 } else { (1u64 << bits) / (den * g) };
        TierRule { rows: bands.iter().map(|&(lo, hi)| TierRow { lo, hi, floor, num, den }).collect(), window }
    }

    pub fn base(r: &TierRow) -> u64 {
        (r.lo / r.den) * r.den
    }

    pub fn check(&self) -> Result<(), String> {
        let p = F::ORDER_U64;
        if self.rows.is_empty() || self.window == 0 || self.window >= 1 << 30 {
            return Err("tier rule: no rows, or a window outside (0, 2**30)".into());
        }
        for r in &self.rows {
            if !(1 <= r.lo && r.lo <= r.hi && r.hi < 1 << OUT_F_BITS) {
                return Err(format!("tier rule: band ({}, {}) outside [1, 2**32)", r.lo, r.hi));
            }
            if r.den == 0 || r.den >= 1 << REM_BITS {
                return Err("tier rule: den outside [1, 2**20)".into());
            }
            let base = TierRule::base(r);
            let width = r.hi - base;
            if r.num.checked_mul(width).map_or(true, |v| v + r.den >= p) || r.den << Q_BITS >= p {
                return Err("tier rule: rate would wrap in the field".into());
            }
            let qrel = (r.num * width).div_ceil(r.den);
            let qmax = r.num * (base / r.den) + qrel;
            if qrel >= 1 << Q_BITS || r.floor + qmax >= 1 << (LIMB_BITS - 1) {
                return Err("tier rule: toll too wide for one limb".into());
            }
            if (r.floor, r.num, r.den) != (self.rows[0].floor, self.rows[0].num, self.rows[0].den) {
                return Err("tier rule: rows with different schedules need a window each".into());
            }
        }
        Ok(())
    }

    pub fn top(&self) -> u64 {
        self.rows.iter().map(|r| r.hi).max().unwrap_or(0)
    }

    pub fn least_toll(&self, tier: u64, amount: u64) -> u64 {
        let r = &self.rows[tier as usize - 1];
        r.floor + (r.num * amount).div_ceil(r.den)
    }
}

pub fn hash_native(tag: u32, items: &[EF]) -> Digest {
    let mut h = [e(tag as u64), EF::ZERO];
    for ch in items.chunks(2) {
        let y = if ch.len() == 2 { ch[1] } else { EF::ZERO };
        h = perm4([ch[0], y, h[0], h[1]]);
    }
    h
}

pub fn limbs(v: u64) -> [u64; 3] {
    assert!(v < 1u64 << 63);
    [v & 0xff_ffff, (v >> 24) & 0xff_ffff, v >> 48]
}

pub fn commit_native(tag: u32, v: u64, r: Blind) -> Digest {
    let l = limbs(v);
    hash_native(tag, &[e(l[0]), e(l[1]), e(l[2]), r[0], r[1]])
}

pub fn key_c(k: Blind) -> Digest {
    hash_native(TAG_KEY, &[k[0], k[1]])
}

pub fn account_kc(name: Digest, kc: Digest) -> Digest {
    hash_native(TAG_ACCT, &[name[0], name[1], kc[0], kc[1]])
}

pub fn account_of(name: Digest, k: Blind) -> Digest {
    account_kc(name, key_c(k))
}

pub fn ftag_native(note: Digest, k: Blind) -> Digest {
    hash_native(TAG_FTAG, &[note[0], note[1], k[0], k[1]])
}

pub fn test_name() -> Digest {
    [e(7), e(8)]
}
pub fn test_key() -> Blind {
    bl(4242)
}
pub fn test_account() -> Digest {
    account_of(test_name(), test_key())
}

pub fn note_native(payee: Digest, v: u64, r: Blind) -> Digest {
    let l = limbs(v);
    hash_native(TAG_NOTE, &[payee[0], payee[1], e(l[0]), e(l[1]), e(l[2]), r[0], r[1]])
}

#[derive(Clone, Debug, PartialEq)]
pub struct Head {
    pub account: Digest,
    pub beacon: Digest,
    pub index: u64,
    pub epoch: u64,
    pub balance: u64,
    pub r_balance: Blind,
    pub fee_credit: u64,
    pub r_fee_credit: Blind,
    pub pay: Digest,
}

impl Head {
    pub fn bal_c(&self) -> Digest {
        commit_native(TAG_BAL, self.balance, self.r_balance)
    }
    pub fn fc_c(&self) -> Digest {
        commit_native(TAG_FC, self.fee_credit, self.r_fee_credit)
    }
    pub fn digest(&self) -> Digest {
        let (b, f) = (self.bal_c(), self.fc_c());
        hash_native(
            TAG_HEAD,
            &[
                self.account[0], self.account[1], self.beacon[0], self.beacon[1], e(self.index), e(self.epoch),
                b[0], b[1], f[0], f[1], self.pay[0], self.pay[1],
            ],
        )
    }
}

#[derive(Clone, Debug)]
pub struct Payment {
    pub old: Head,
    pub new: Head,
    pub fee: u64,
    pub payee: Digest,
    pub amount: u64,
    pub r_out: Blind,
    pub folds: [(u64, Blind); FOLDS],
    pub name: Digest,
    pub key: Blind,
}

impl Payment {
    pub fn out_note(&self) -> Digest {
        note_native(self.payee, self.amount, self.r_out)
    }
    pub fn fold_notes(&self) -> [Digest; FOLDS] {
        core::array::from_fn(|i| note_native(self.old.account, self.folds[i].0, self.folds[i].1))
    }
    pub fn fold_tags(&self) -> [Digest; FOLDS] {
        let fs = self.fold_notes();
        core::array::from_fn(|i| ftag_native(fs[i], self.key))
    }
    pub fn pay_digest(&self) -> Digest {
        pay_native(self.fee, self.out_note(), self.fold_notes(), self.fold_tags())
    }
    pub fn pay_digest_tier(&self, tier: u64) -> Digest {
        pay_native_tier(self.fee, self.out_note(), self.fold_notes(), self.fold_tags(), tier)
    }
    pub fn statement(&self) -> Vec<F> {
        let mut s = Vec::new();
        for d in [self.old.digest(), self.new.digest()] {
            for x in d {
                s.extend_from_slice(x.as_basis_coefficients_slice());
            }
        }
        s.push(F::ONE);
        s
    }
}

struct G<'a> {
    b: &'a mut CircuitBuilder<EF>,
}

impl G<'_> {
    fn perm(&mut self, a: [ExprId; 4]) -> [ExprId; 2] {
        let (_, out) = self
            .b
            .add_poseidon2_perm(&Poseidon2PermCall {
                config: Poseidon2Config::KOALA_BEAR_D4_W16,
                new_start: true,
                merkle_path: false,
                mmcs_bit: None,
                mmcs_bit2: None,
                inputs: a.iter().map(|x| Some(*x)).collect(),
                out_ctl: vec![true, true],
                return_all_outputs: false,
                absorb_len: 0,
            })
            .expect("poseidon2 call");
        [out[0].unwrap(), out[1].unwrap()]
    }
    fn hash(&mut self, tag: u32, items: &[ExprId]) -> [ExprId; 2] {
        let zero = self.b.define_const(EF::ZERO);
        let mut h = [self.b.define_const(e(tag as u64)), zero];
        for ch in items.chunks(2) {
            let y = if ch.len() == 2 { ch[1] } else { zero };
            h = self.perm([ch[0], y, h[0], h[1]]);
        }
        h
    }
    fn bits(&mut self, x: ExprId, n: usize) {
        if dbg() & 8 == 0 { self.b.decompose_to_bits::<F>(x, n).expect("range check"); }
    }
    fn amount(&mut self) -> [ExprId; 3] {
        let l = [self.priv_in(), self.priv_in(), self.priv_in()];
        self.bits(l[0], LIMB_BITS);
        self.bits(l[1], LIMB_BITS);
        self.bits(l[2], TOP_BITS);
        l
    }
    fn blind(&mut self) -> [ExprId; 2] {
        [self.priv_in(), self.priv_in()]
    }
    fn digest_in(&mut self) -> [ExprId; 2] {
        [self.priv_in(), self.priv_in()]
    }
    fn priv_in(&mut self) -> ExprId {
        let x = self.b.alloc_private_input("p");
        let one = self.b.define_const(EF::ONE);
        let _ = self.b.add(x, one);
        x
    }
    fn sum_eq(&mut self, lhs: &[[ExprId; 3]], rhs: &[[ExprId; 3]]) {
        assert!(lhs.len() <= 6 && rhs.len() <= 6);
        let off = self.b.define_const(e(CARRY_OFF));
        let base = self.b.define_const(e(1 << LIMB_BITS));
        let mut carry_in: Option<ExprId> = None;
        for j in 0..3 {
            let mut acc = self.b.define_const(EF::ZERO);
            for x in lhs {
                acc = self.b.add(acc, x[j]);
            }
            for x in rhs {
                acc = self.b.sub(acc, x[j]);
            }
            if let Some(c) = carry_in {
                acc = self.b.add(acc, c);
            }
            if j < 2 {
                let c_raw = self.priv_in();
                self.bits(c_raw, 5);
                let c = self.b.sub(c_raw, off);
                let shifted = self.b.mul(c, base);
                if dbg() & 1 == 0 { self.b.connect(acc, shifted); }
                carry_in = Some(c);
            } else if dbg() & 1 == 0 {
                self.b.assert_zero(acc);
            }
        }
    }
    fn consts(&mut self, v: u64) -> [ExprId; 3] {
        let l = limbs(v);
        [self.b.define_const(e(l[0])), self.b.define_const(e(l[1])), self.b.define_const(e(l[2]))]
    }
}

pub struct Leaf {
    pub circuit: Circuit<EF>,
    pub prepared: PreparedCircuitProver<Config>,
    pub layout: StateTransitionLayout,
    pub cap: u64,
    pub rule: Option<TierRule>,
}

pub fn layout() -> StateTransitionLayout {
    let schema = StatementSchema::try_new(vec![StatementField::Extension { degree: 4 }; 2]).unwrap();
    StateTransitionLayout::try_new(schema, COUNT_BITS).unwrap()
}

pub fn build_leaf(cfg: Config, cap: u64) -> Result<Leaf, String> {
    let (b, exports) = leaf_builder(cap);
    let (circuit, prepared) = prepare(cfg, b, &exports)?;
    Ok(Leaf { circuit, prepared, layout: layout(), cap, rule: None })
}

pub fn build_leaf_tier(cfg: Config, cap: u64, rule: TierRule) -> Result<Leaf, String> {
    rule.check()?;
    let (b, exports) = leaf_builder_tier(cap, Some(&rule));
    let (circuit, prepared) = prepare(cfg, b, &exports)?;
    Ok(Leaf { circuit, prepared, layout: layout(), cap, rule: Some(rule) })
}

pub fn leaf_builder(cap: u64) -> (CircuitBuilder<EF>, Vec<StatementExport>) {
    leaf_builder_tier(cap, None)
}

pub fn leaf_builder_tier(cap: u64, rule: Option<&TierRule>) -> (CircuitBuilder<EF>, Vec<StatementExport>) {
    let mut b = CircuitBuilder::<EF>::new();
    b.enable_poseidon2_perm::<p3_poseidon2_circuit_air::KoalaBearD4Width16, _>(
        generate_poseidon2_trace::<EF, p3_poseidon2_circuit_air::KoalaBearD4Width16>,
        default_koalabear_poseidon2_16(),
    );
    b.enable_recompose::<F>(generate_recompose_trace::<F, EF>);
    let pub_old = [b.public_input(), b.public_input()];
    let pub_new = [b.public_input(), b.public_input()];
    let count = b.public_input();
    let one = b.define_const(EF::ONE);
    let mut g = G { b: &mut b };
    let name = g.digest_in();
    let key = g.blind();
    let kc = g.hash(TAG_KEY, &[key[0], key[1]]);
    let acct = g.hash(TAG_ACCT, &[name[0], name[1], kc[0], kc[1]]);
    let beacon = g.digest_in();
    let idx_old = g.priv_in();
    let ep_old = g.priv_in();
    let ep_new = g.priv_in();
    g.bits(idx_old, COUNT_BITS as usize);
    g.bits(ep_old, 30);
    g.bits(ep_new, 30);
    let ep_gap = g.b.sub(ep_new, ep_old);
    g.bits(ep_gap, 30);
    let bal_old = g.amount();
    let r_bal_old = g.blind();
    let fc_old = g.amount();
    let r_fc_old = g.blind();
    let pay_old = g.digest_in();
    let bal_new = g.amount();
    let r_bal_new = g.blind();
    let fc_new = g.amount();
    let r_fc_new = g.blind();
    let fee = g.amount();
    let payee = g.digest_in();
    let out = g.amount();
    let r_out = g.blind();
    let mut folds = Vec::new();
    for _ in 0..FOLDS {
        let a = g.amount();
        let r = g.blind();
        folds.push((a, r));
    }
    let used = g.amount();
    let extra = g.amount();
    let slack = g.amount();
    let rise = g.amount();
    let o = g.priv_in();
    let inv = g.priv_in();
    let z = g.priv_in();
    let zz = g.b.mul(z, z);
    let zb = g.b.sub(zz, z);
    g.b.assert_zero(zb);
    let oz = g.b.mul(o, z);
    g.b.assert_zero(oz);
    for l in out {
        let t = g.b.mul(z, l);
        g.b.assert_zero(t);
    }
    for x in payee {
        let t = g.b.mul(z, x);
        g.b.assert_zero(t);
    }
    let oo = g.b.mul(o, o);
    let ob = g.b.sub(oo, o);
    g.b.assert_zero(ob);
    let oi = g.b.mul(o, idx_old);
    g.b.assert_zero(oi);
    let not_o = g.b.sub(one, o);
    for l in rise {
        let z = g.b.mul(not_o, l);
        g.b.assert_zero(z);
    }
    let s01 = g.b.add(out[0], out[1]);
    let s = g.b.add(s01, out[2]);
    let si = g.b.mul(s, inv);
    let not_oz = g.b.sub(not_o, z);
    if dbg() & 2 == 0 { g.b.connect(si, not_oz); }
    let capc = g.consts(cap);
    g.sum_eq(&[capc], &[out, slack]);
    let mut lhs = vec![bal_old, fc_old];
    lhs.extend(folds.iter().map(|f| f.0));
    g.sum_eq(&lhs, &[out, bal_new, fc_new, fee]);
    g.sum_eq(&[fc_old, rise], &[fc_new, used]);
    g.sum_eq(&[fee], &[used, extra]);
    let tier_id = match rule {
        None => None,
        Some(rule) => {
            let k = rule.rows.len() + 1;
            let sel: Vec<ExprId> = (0..k).map(|_| g.priv_in()).collect();
            let mut ssum = g.b.define_const(EF::ZERO);
            let mut tid = g.b.define_const(EF::ZERO);
            let (mut lo0, mut lo1, mut hi0, mut hi1) = (ssum, ssum, ssum, ssum);
            let (mut fl, mut nu, mut de) = (ssum, ssum, ssum);
            let (mut dlo, mut qbase) = (ssum, ssum);
            for (i, &x) in sel.iter().enumerate() {
                let xx = g.b.mul(x, x);
                let xb = g.b.sub(xx, x);
                g.b.assert_zero(xb);
                ssum = g.b.add(ssum, x);
                if i == 0 {
                    continue;
                }
                let r = &rule.rows[i - 1];
                let mut addc = |acc: ExprId, v: u64, g: &mut G| {
                    let c = g.b.define_const(e(v));
                    let t = g.b.mul(x, c);
                    g.b.add(acc, t)
                };
                tid = addc(tid, i as u64, &mut g);
                lo0 = addc(lo0, r.lo & LIMB_MASK, &mut g);
                lo1 = addc(lo1, r.lo >> LIMB_BITS, &mut g);
                hi0 = addc(hi0, r.hi & LIMB_MASK, &mut g);
                hi1 = addc(hi1, r.hi >> LIMB_BITS, &mut g);
                fl = addc(fl, r.floor, &mut g);
                nu = addc(nu, r.num, &mut g);
                de = addc(de, r.den, &mut g);
                let base = TierRule::base(r);
                dlo = addc(dlo, r.lo - base, &mut g);
                qbase = addc(qbase, r.num * (base / r.den), &mut g);
            }
            g.b.connect(ssum, one);
            let on = g.b.sub(one, sel[0]);
            let q = g.priv_in();
            let rem = g.priv_in();
            let t = g.amount();
            let o2 = g.b.mul(on, out[2]);
            g.b.assert_zero(o2);
            let o1 = g.b.mul(on, out[1]);
            g.bits(o1, OUT_F_BITS - LIMB_BITS);
            g.bits(q, Q_BITS);
            g.bits(rem, REM_BITS);
            let dr0 = g.b.sub(de, rem);
            let dr = g.b.sub(dr0, one);
            let drg = g.b.mul(on, dr);
            g.bits(drg, REM_BITS);
            let qg = g.b.mul(on, q);
            let fq0 = g.b.add(fl, qbase);
            let fq = g.b.add(fq0, qg);
            let zero = g.b.define_const(EF::ZERO);
            g.sum_eq(&[fee], &[[fq, zero, zero], t]);
            for l in [t[1], t[2]] {
                let z = g.b.mul(on, l);
                g.b.assert_zero(z);
            }
            let wc = g.b.define_const(e(rule.window - 1));
            let w0 = g.b.sub(wc, t[0]);
            let w = g.b.mul(on, w0);
            g.bits(w, 30);
            let bsh = g.b.define_const(e(1 << LIMB_BITS));
            let le = |x0: ExprId, x1: ExprId, y0: ExprId, y1: ExprId, g: &mut G| -> (ExprId, ExprId) {
                let c = g.priv_in();
                let cc = g.b.mul(c, c);
                let cb = g.b.sub(cc, c);
                g.b.assert_zero(cb);
                let d0 = g.b.sub(y0, x0);
                let cs = g.b.mul(c, bsh);
                let r0 = g.b.add(d0, cs);
                let r0g = g.b.mul(on, r0);
                g.bits(r0g, LIMB_BITS);
                let d1 = g.b.sub(y1, x1);
                let r1 = g.b.sub(d1, c);
                let r1g = g.b.mul(on, r1);
                g.bits(r1g, OUT_F_BITS - LIMB_BITS);
                (r0, r1)
            };
            let (u0, u1) = le(lo0, lo1, out[0], out[1], &mut g);
            le(out[0], out[1], hi0, hi1, &mut g);
            let u1s = g.b.mul(u1, bsh);
            let u = g.b.add(u0, u1s);
            let rel = g.b.add(u, dlo);
            let no = g.b.mul(nu, rel);
            let lhs_q = g.b.add(no, rem);
            let rhs_q = g.b.mul(de, q);
            g.b.connect(lhs_q, rhs_q);
            let e0 = g.priv_in();
            let a = g.priv_in();
            for f in [e0, a] {
                let ff = g.b.mul(f, f);
                let fb = g.b.sub(ff, f);
                g.b.assert_zero(fb);
            }
            for l in out {
                let t = g.b.mul(e0, l);
                g.b.assert_zero(t);
            }
            let ea = g.b.add(e0, a);
            let nea = g.b.sub(one, ea);
            let s0 = g.b.mul(sel[0], nea);
            g.b.assert_zero(s0);
            let m = limbs(rule.top() + 1);
            let mc: Vec<ExprId> = m.iter().map(|&v| g.b.define_const(e(v))).collect();
            let c0 = g.priv_in();
            let c1 = g.priv_in();
            for c in [c0, c1] {
                let cc = g.b.mul(c, c);
                let cb = g.b.sub(cc, c);
                g.b.assert_zero(cb);
            }
            let x0 = g.b.sub(out[0], mc[0]);
            let c0s = g.b.mul(c0, bsh);
            let d0 = g.b.add(x0, c0s);
            let x1 = g.b.sub(out[1], mc[1]);
            let x1b = g.b.sub(x1, c0);
            let c1s = g.b.mul(c1, bsh);
            let d1 = g.b.add(x1b, c1s);
            let x2 = g.b.sub(out[2], mc[2]);
            let d2 = g.b.sub(x2, c1);
            for (dv, n) in [(d0, LIMB_BITS), (d1, LIMB_BITS), (d2, TOP_BITS)] {
                let dg = g.b.mul(a, dv);
                g.bits(dg, n);
            }
            Some(tid)
        }
    };
    let bc_old = g.hash(TAG_BAL, &[bal_old[0], bal_old[1], bal_old[2], r_bal_old[0], r_bal_old[1]]);
    let fcc_old = g.hash(TAG_FC, &[fc_old[0], fc_old[1], fc_old[2], r_fc_old[0], r_fc_old[1]]);
    let bc_new = g.hash(TAG_BAL, &[bal_new[0], bal_new[1], bal_new[2], r_bal_new[0], r_bal_new[1]]);
    let fcc_new = g.hash(TAG_FC, &[fc_new[0], fc_new[1], fc_new[2], r_fc_new[0], r_fc_new[1]]);
    let note_out = g.hash(TAG_NOTE, &[payee[0], payee[1], out[0], out[1], out[2], r_out[0], r_out[1]]);
    let mut pay_items = vec![fee[0], fee[1], fee[2], note_out[0], note_out[1]];
    let mut tags = Vec::new();
    for (a, r) in &folds {
        let n = g.hash(TAG_NOTE, &[acct[0], acct[1], a[0], a[1], a[2], r[0], r[1]]);
        pay_items.extend_from_slice(&n);
        tags.push(g.hash(TAG_FTAG, &[n[0], n[1], key[0], key[1]]));
    }
    for t in &tags {
        pay_items.extend_from_slice(t);
    }
    if let Some(tid) = tier_id {
        pay_items.push(tid);
    }
    let pay_new = g.hash(if tier_id.is_some() { TAG_PAY_TIER } else { TAG_PAY }, &pay_items);
    let idx_new = g.b.add(idx_old, one);
    let step = g.b.sub(idx_new, idx_old);
    g.b.connect(count, step);
    let d_old = g.hash(
        TAG_HEAD,
        &[acct[0], acct[1], beacon[0], beacon[1], idx_old, ep_old, bc_old[0], bc_old[1], fcc_old[0], fcc_old[1],
          pay_old[0], pay_old[1]],
    );
    let d_new = g.hash(
        TAG_HEAD,
        &[acct[0], acct[1], beacon[0], beacon[1], idx_new, ep_new, bc_new[0], bc_new[1], fcc_new[0], fcc_new[1],
          pay_new[0], pay_new[1]],
    );
    if dbg() & 4 == 0 {
        for i in 0..2 {
            b.connect(d_old[i], pub_old[i]);
            b.connect(d_new[i], pub_new[i]);
        }
    }
    let exports = [
        StatementExport::Extension(pub_old[0]),
        StatementExport::Extension(pub_old[1]),
        StatementExport::Extension(pub_new[0]),
        StatementExport::Extension(pub_new[1]),
        StatementExport::Base(count),
    ];
    (b, exports.to_vec())
}

#[macro_export]
macro_rules! prepare_with {
    ($C:ty, $cfg:expr, $b:expr, $exports:expr) => {{ $crate::prepare_with!($C, $cfg, $b, $exports, 0) }};
    ($C:ty, $cfg:expr, $b:expr, $exports:expr, $min_height:expr) => {{
        $crate::prepare_with!($C, $cfg, $b, $exports, $min_height, 4, 4)
    }};
    ($C:ty, $cfg:expr, $b:expr, $exports:expr, $min_height:expr, $pub_lanes:expr, $alu_lanes:expr) => {{
        use std::boxed::Box;
        use p3_circuit_prover::batch_stark_prover::{poseidon2_air_builders, recompose_air_builders};
        use p3_circuit_prover::common::{NpoAirBuilder, NpoPreprocessor};
        use p3_circuit_prover::{BatchStarkProver, ConstraintProfile, Poseidon2Preprocessor, RecomposePreprocessor,
            StatementAirBuilder, StatementPreprocessor, StatementProver, TablePacking};
        let mut b = $b;
        let schema = b.set_statement_exports::<$crate::F>($exports).map_err(|e| format!("schema: {e}"))?;
        let circuit = b.build().map_err(|e| format!("build: {e}"))?;
        let preprocessors: Vec<Box<dyn NpoPreprocessor<$crate::F>>> = vec![
            Box::new(Poseidon2Preprocessor),
            Box::new(RecomposePreprocessor::new(true)),
            Box::new(StatementPreprocessor::new(schema.clone())),
        ];
        let mut air_builders: Vec<Box<dyn NpoAirBuilder<$C, 4>>> = poseidon2_air_builders::<$C, 4>();
        air_builders.extend(recompose_air_builders(1, true));
        air_builders.push(Box::new(StatementAirBuilder::<4>::new(schema.clone())));
        let packing = if $min_height > 0 { TablePacking::new($pub_lanes, $alu_lanes).with_min_trace_height($min_height) }
                      else { TablePacking::new($pub_lanes, $alu_lanes) };
        let mut prover = BatchStarkProver::new($cfg).with_table_packing(packing);
        prover.register_poseidon2_table::<4>(p3_circuit::ops::Poseidon2Config::KOALA_BEAR_D4_W16);
        prover.register_recompose_table::<4>(true);
        prover.register_table_prover(Box::new(StatementProver::<4>::new(schema)));
        let prepared = prover
            .prepare_circuit::<$crate::EF, 4>(&circuit, &preprocessors, &air_builders, ConstraintProfile::Standard)
            .map_err(|e| format!("prepare: {e}"))?;
        Ok((circuit, prepared))
    }};
}

pub fn prepare(cfg: Config, b: CircuitBuilder<EF>, exports: &[StatementExport])
    -> Result<(Circuit<EF>, PreparedCircuitProver<Config>), String> {
    prepare_with!(Config, cfg, b, exports)
}

pub fn leaf_traces(circuit: &Circuit<EF>, p: &Payment, statement: &[F], cap: u64)
    -> Result<p3_circuit::Traces<EF>, String> {
    leaf_traces_w(circuit, witness(p, cap), statement)
}

pub fn leaf_traces_w(circuit: &Circuit<EF>, w: Vec<EF>, statement: &[F])
    -> Result<p3_circuit::Traces<EF>, String> {
    if !statement_ok(statement) {
        return Err("statement must have 17 field values".into());
    }
    let mut runner = circuit.runner();
    let mut pubs = Vec::new();
    for k in 0..4 {
        pubs.push(EF::from_basis_coefficients_slice(&statement[k * 4..k * 4 + 4]).unwrap());
    }
    pubs.push(EF::from(statement[16]));
    runner.set_public_inputs(&pubs).map_err(|e| format!("public inputs: {e}"))?;
    runner.set_private_inputs(&w).map_err(|e| format!("private inputs: {e}"))?;
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| runner.run()))
        .map_err(|_| "run panicked".to_string())?
        .map_err(|e| format!("run: {e}"))
}

pub fn new_builder() -> CircuitBuilder<EF> {
    let mut b = CircuitBuilder::<EF>::new();
    b.enable_poseidon2_perm::<p3_poseidon2_circuit_air::KoalaBearD4Width16, _>(
        generate_poseidon2_trace::<EF, p3_poseidon2_circuit_air::KoalaBearD4Width16>,
        default_koalabear_poseidon2_16(),
    );
    b.enable_recompose::<F>(generate_recompose_trace::<F, EF>);
    b
}

#[cfg(feature = "bisect")]
fn dbg() -> u32 {
    std::env::var("ECASH2_RDBG").ok().and_then(|v| v.parse().ok()).unwrap_or(0)
}

#[cfg(not(feature = "bisect"))]
#[inline(always)]
fn dbg() -> u32 {
    0
}

fn signed_carries(lhs: &[u64], rhs: &[u64]) -> [u64; 2] {
    let l: Vec<[u64; 3]> = lhs.iter().map(|v| limbs(*v)).collect();
    let r: Vec<[u64; 3]> = rhs.iter().map(|v| limbs(*v)).collect();
    let mut out = [0u64; 2];
    let mut c: i128 = 0;
    for (j, o) in out.iter_mut().enumerate() {
        let mut acc: i128 = c;
        for x in &l {
            acc += x[j] as i128;
        }
        for x in &r {
            acc -= x[j] as i128;
        }
        c = acc.div_euclid(1 << LIMB_BITS);
        *o = (c + CARRY_OFF as i128).clamp(0, 31) as u64;
    }
    out
}

pub fn witness(p: &Payment, cap: u64) -> Vec<EF> {
    witness_with(p, cap, p.old.index == 0)
}

pub fn witness_with(p: &Payment, cap: u64, opening: bool) -> Vec<EF> {
    witness_flags(p, cap, opening, !opening && p.amount == 0 && p.payee == [EF::ZERO; 2])
}

pub fn witness_flags(p: &Payment, cap: u64, opening: bool, z: bool) -> Vec<EF> {
    let mut w = Vec::new();
    let am = |w: &mut Vec<EF>, v: u64| {
        let v = v & ((1u64 << 63) - 1);
        for l in limbs(v) {
            w.push(e(l));
        }
    };
    w.extend_from_slice(&p.name);
    w.extend_from_slice(&p.key);
    w.extend_from_slice(&p.old.beacon);
    w.push(e(p.old.index));
    w.push(e(p.old.epoch));
    w.push(e(p.new.epoch));
    am(&mut w, p.old.balance);
    w.extend_from_slice(&p.old.r_balance);
    am(&mut w, p.old.fee_credit);
    w.extend_from_slice(&p.old.r_fee_credit);
    w.extend_from_slice(&p.old.pay);
    am(&mut w, p.new.balance);
    w.extend_from_slice(&p.new.r_balance);
    am(&mut w, p.new.fee_credit);
    w.extend_from_slice(&p.new.r_fee_credit);
    am(&mut w, p.fee);
    w.extend_from_slice(&p.payee);
    am(&mut w, p.amount);
    w.extend_from_slice(&p.r_out);
    for (a, r) in p.folds {
        am(&mut w, a);
        w.extend_from_slice(&r);
    }
    let rise = if opening { p.new.fee_credit.saturating_sub(p.old.fee_credit) } else { 0 };
    let used = p.old.fee_credit.wrapping_add(rise).wrapping_sub(p.new.fee_credit) & ((1u64 << 63) - 1);
    let extra = p.fee.wrapping_sub(used) & ((1u64 << 63) - 1);
    let slack = cap.wrapping_sub(p.amount) & ((1u64 << 63) - 1);
    am(&mut w, used);
    am(&mut w, extra);
    am(&mut w, slack);
    am(&mut w, rise);
    w.push(if opening { EF::ONE } else { EF::ZERO });
    let sl = limbs(p.amount & ((1u64 << 63) - 1));
    let ssum = e(sl[0]) + e(sl[1]) + e(sl[2]);
    w.push(if opening || ssum == EF::ZERO { EF::ZERO } else { ssum.inverse() });
    w.push(if z { EF::ONE } else { EF::ZERO });
    let mut lhs = vec![p.old.balance, p.old.fee_credit];
    lhs.extend(p.folds.iter().map(|f| f.0));
    for (l, r) in [
        (vec![cap], vec![p.amount, slack]),
        (lhs, vec![p.amount, p.new.balance, p.new.fee_credit, p.fee]),
        (vec![p.old.fee_credit, rise], vec![p.new.fee_credit, used]),
        (vec![p.fee], vec![used, extra]),
    ] {
        for c in signed_carries(&l, &r) {
            w.push(e(c));
        }
    }
    w
}

pub fn witness_tier(p: &Payment, cap: u64, opening: bool, z: bool, rule: &TierRule, tier: u64) -> Vec<EF> {
    let mut w = witness_flags(p, cap, opening, z);
    let k = rule.rows.len() as u64 + 1;
    for i in 0..k {
        w.push(if i == tier { EF::ONE } else { EF::ZERO });
    }
    let (q, rem, fq) = if tier >= 1 && tier < k {
        let r = &rule.rows[tier as usize - 1];
        let base = TierRule::base(r);
        let rel = p.amount.saturating_sub(base);
        let q = (r.num * rel).div_ceil(r.den);
        (q, r.den * q - r.num * rel, r.floor + r.num * (base / r.den) + q)
    } else {
        (0, 0, 0)
    };
    let t = p.fee.wrapping_sub(fq) & ((1u64 << 63) - 1);
    w.push(e(q));
    w.push(e(rem));
    for l in limbs(t) {
        w.push(e(l));
    }
    for c in signed_carries(&[p.fee], &[fq, t]) {
        w.push(e(c));
    }
    let on = tier >= 1 && tier < k;
    let o = limbs(p.amount);
    let (bl, bh) = if on {
        let r = &rule.rows[tier as usize - 1];
        ((o[0] < (r.lo & LIMB_MASK)) as u64, ((r.hi & LIMB_MASK) < o[0]) as u64)
    } else {
        (0, 0)
    };
    w.push(e(bl));
    w.push(e(bh));
    let m = limbs(rule.top() + 1);
    let above = !on && p.amount > rule.top();
    let none = !on && p.amount == 0;
    w.push(e(none as u64));
    w.push(e(above as u64));
    let c0 = (o[0] < m[0]) as u64;
    let c1 = ((o[1] as i64) - (m[1] as i64) - (c0 as i64) < 0) as u64;
    w.push(e(c0));
    w.push(e(c1));
    w
}

impl Leaf {
    pub fn prove_tier(&self, p: &Payment, statement: &[F], tier: u64) -> Result<BatchStarkProof<Config>, String> {
        let opening = p.old.index == 0;
        let z = !opening && p.amount == 0 && p.payee == [EF::ZERO; 2];
        self.prove_w(self.wit(p, opening, z, tier), statement)
    }

    fn wit(&self, p: &Payment, opening: bool, z: bool, tier: u64) -> Vec<EF> {
        match &self.rule {
            None => witness_flags(p, self.cap, opening, z),
            Some(r) => witness_tier(p, self.cap, opening, z, r, tier),
        }
    }

    pub fn prove_w(&self, w: Vec<EF>, statement: &[F]) -> Result<BatchStarkProof<Config>, String> {
        let traces = leaf_traces_w(&self.circuit, w, statement)?;
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.prepared.prove(&traces)))
            .map_err(|_| "prove panicked".to_string())?
            .map_err(|e| format!("prove: {e}"))
    }

    pub fn prove(&self, p: &Payment, statement: &[F]) -> Result<BatchStarkProof<Config>, String> {
        if self.rule.is_some() {
            return self.prove_tier(p, statement, 0);
        }
        let traces = leaf_traces(&self.circuit, p, statement, self.cap)?;
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.prepared.prove(&traces)))
            .map_err(|_| "prove panicked".to_string())?
            .map_err(|e| format!("prove: {e}"))
    }

    pub fn prove_with_opening(&self, p: &Payment, statement: &[F], opening: bool)
        -> Result<BatchStarkProof<Config>, String> {
        let z = !opening && p.amount == 0 && p.payee == [EF::ZERO; 2];
        let traces = leaf_traces_w(&self.circuit, self.wit(p, opening, z, 0), statement)?;
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.prepared.prove(&traces)))
            .map_err(|_| "prove panicked".to_string())?
            .map_err(|e| format!("prove: {e}"))
    }

    pub fn prove_with_flags(&self, p: &Payment, statement: &[F], opening: bool, z: bool)
        -> Result<BatchStarkProof<Config>, String> {
        let traces = leaf_traces_w(&self.circuit, self.wit(p, opening, z, 0), statement)?;
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.prepared.prove(&traces)))
            .map_err(|_| "prove panicked".to_string())?
            .map_err(|e| format!("prove: {e}"))
    }

    pub fn verify(&self, proof: &BatchStarkProof<Config>, statement: &[F]) -> Result<(), String> {
        if !statement_ok(statement) {
            return Err("statement must have 17 field values".into());
        }
        self.prepared.verifier().verify(proof, statement).map_err(|e| format!("verify: {e}"))
    }
}

pub fn statement_ok(s: &[F]) -> bool {
    s.len() == 17 && s.iter().all(|x| x.as_canonical_u64() < F::ORDER_U64)
}
