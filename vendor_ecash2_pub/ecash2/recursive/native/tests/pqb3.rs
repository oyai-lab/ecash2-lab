use ecash2_recursive::pq::*;
use ecash2_recursive::*;
use p3_field::PrimeField64;
use std::sync::OnceLock;

const CAP: u64 = 2_800_000_000;

fn step() -> &'static PqStepB3 {
    static S: OnceLock<PqStepB3> = OnceLock::new();
    S.get_or_init(|| PqStepB3::with(2, 8, 0, CAP).unwrap())
}

fn p2() -> &'static PqStep {
    static S: OnceLock<PqStep> = OnceLock::new();
    S.get_or_init(|| PqStep::with(2, 8, 0, CAP).unwrap())
}

fn checker() -> &'static PqStepB3 {
    static C: OnceLock<PqStepB3> = OnceLock::new();
    C.get_or_init(|| PqStepB3::with(2, 8, 0, CAP).unwrap())
}

fn d(a: u64) -> Digest {
    [e(a), e(a + 1)]
}

fn seed() -> Head {
    Head { account: test_account(), beacon: d(9), index: 0, epoch: 3, balance: 0, r_balance: [EF::ZERO; 2], fee_credit: 0,
           r_fee_credit: [EF::ZERO; 2], pay: [EF::ZERO; 2] }
}

fn head(prev: &Head, balance: u64, fee_credit: u64, r: u64) -> Head {
    Head { index: prev.index + 1, epoch: prev.epoch + 1, balance, r_balance: bl(r), fee_credit,
           r_fee_credit: bl(r + 1), ..prev.clone() }
}

fn pay(amount: u64, payee: u64, r: u64) -> Payment {
    let old = head(&seed(), 50_000, 100, 11);
    let new = head(&old, 50_000 + 250 - amount - 2, 99, r);
    let mut p = Payment { name: test_name(), key: test_key(), old, new, fee: 3, payee: d(payee), amount, r_out: bl(r + 7),
                          folds: [(250, bl(5)), (0, bl(6))] };
    p.new.pay = p.pay_digest();
    p
}

fn fixup(mut p: Payment) -> Payment {
    p.new.pay = p.pay_digest();
    p
}

fn refused(p: &Payment, st: &[F]) -> bool {
    match step().prove(p, st) {
        Err(_) => true,
        Ok(pr) => checker().check(&step().encode(&pr).unwrap(), st).is_err(),
    }
}

fn wire(p: &Payment) -> Vec<u8> {
    let pr = step().prove(p, &p.statement()).expect("GUARD: a valid payment must prove");
    step().verify(&pr, &p.statement()).expect("GUARD: a valid payment must verify");
    step().encode(&pr).unwrap()
}

#[test]
fn valid_payment_passes_from_wire_bytes() {
    let p = pay(1_200, 40, 21);
    let b = wire(&p);
    checker().check(&b, &p.statement()).expect("a separate checker setup accepts");
    eprintln!("b3 pq proof bytes (8 queries) {}", b.len());
}

#[test]
fn faults_fail() {
    let _ = wire(&pay(1_200, 40, 21));
    let mut p = pay(1_200, 40, 21);
    p.amount = CAP + 1;
    p.old.balance = 2 * CAP;
    p.new.balance = 2 * CAP + 250 - (CAP + 1) - 2;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()), "over the cap");
    let mut p = pay(1_200, 40, 21);
    p.new.balance += 1;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()), "not adding up");
    let mut p = pay(1_200, 40, 21);
    p.new.balance = (1u64 << 63) - 1;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()), "out of range");
    let p = pay(1_200, 40, 21);
    let mut other = p.old.clone();
    other.balance += 1_000;
    let mut st = p.statement();
    for (k, x) in other.digest().iter().enumerate() {
        st[k * 4..k * 4 + 4].copy_from_slice(x.as_basis_coefficients_slice());
    }
    assert!(refused(&p, &st), "wrong previous head");
}

#[test]
fn forged_bytes_and_lifted_proofs_fail() {
    let p = pay(1_200, 40, 21);
    let b = wire(&p);
    let q = pay(1_201, 40, 21);
    assert!(checker().check(&b, &q.statement()).is_err(), "lifted to another statement");
    let mut st = p.statement();
    st[16] = F::from_u64(2);
    assert!(checker().check(&b, &st).is_err(), "count 2");
    assert!(checker().check(&b, &st[..3]).is_err(), "short statement");
    let n = b.len();
    let mut accepted = 0;
    for i in 0..200 {
        let mut f = b.clone();
        let pos = (i * 7_919 + 13) % n;
        f[pos] ^= 1 << (i % 8);
        if checker().check(&f, &p.statement()).is_ok() {
            accepted += 1;
        }
    }
    assert_eq!(accepted, 0, "a flipped proof was accepted");
    assert!(checker().check(&b[..n - 1], &p.statement()).is_err(), "truncated");
    assert!(checker().check(&[], &p.statement()).is_err(), "empty");
    assert!(checker().check(&vec![0u8; B3_MAX_PROOF + 1], &p.statement()).is_err(), "oversize");
}

#[test]
fn cross_suite_refused() {
    let p = pay(1_200, 40, 21);
    let st = p.statement();
    let b3 = wire(&p);
    let pr2 = p2().prove(&p, &st).unwrap();
    let b2 = p2().encode(&pr2).unwrap();
    let c2 = PqChecker::pin(&p2().verifier_bytes().unwrap()).unwrap();
    c2.check(&b2, &st).expect("GUARD: p2 proof checks under p2");
    assert!(checker().check(&b2, &st).is_err(), "p2 bytes under b3");
    assert!(c2.check(&b3, &st).is_err(), "b3 bytes under p2");
}

fn varint(mut w: u32) -> Vec<u8> {
    let mut v = vec![];
    loop {
        let b = (w & 0x7f) as u8;
        w >>= 7;
        if w == 0 { v.push(b); break; }
        v.push(b | 0x80);
    }
    v
}

#[test]
fn hiding_mode() {
    let p = pay(1_234, 4_000_017, 31);
    let a = wire(&p);
    let a2 = wire(&p);
    assert_ne!(a, a2, "two proofs of one payment must differ (fresh randomness)");
    let q = pay(48_765, 5_100_023, 41);
    let b = wire(&q);
    eprintln!("b3 lengths: a {} a2 {} b {}", a.len(), a2.len(), b.len());
    for (pp, bytes) in [(&p, &a), (&q, &b)] {
        let l = limbs(pp.amount);
        let mut words: Vec<u32> = vec![l[0] as u32];
        for x in pp.payee {
            for c in <EF as BasedVectorSpace<F>>::as_basis_coefficients_slice(&x) {
                words.push(c.as_canonical_u64() as u32);
            }
        }
        for w in words.into_iter().filter(|w| *w != 0) {
            let wb = w.to_le_bytes();
            assert!(!bytes.windows(4).any(|x| x == wb), "witness word {w} appears in the proof (le)");
            let vb = varint(w);
            if vb.len() >= 4 {
                assert!(!bytes.windows(vb.len()).any(|x| x == vb.as_slice()), "witness word {w} appears (varint)");
            }
        }
    }
}

#[test]
fn d22_one_wire_form() {
    let p = pay(1_200, 40, 21);
    let st = p.statement();
    let pr = step().prove(&p, &st).expect("GUARD: a valid payment must prove");
    assert!(pr.stark_common.preprocessed.is_none() && pr.stark_common.lookups.is_empty(), "copy left the proof");
    let b = step().encode(&pr).unwrap();
    checker().check(&b, &st).expect("GUARD: the one wire form checks");
    assert_eq!(*b.last().unwrap(), 0u8, "the copy's place is postcard's None");
    for extra in [&[0u8][..], &[1u8], &[0u8; 64]] {
        let mut f = b.clone();
        f.extend_from_slice(extra);
        assert!(checker().check(&f, &st).is_err(), "bytes after the proof accepted");
    }
    let gp = checker().prepared.verifier().common_data().preprocessed.as_ref().map(|g| p3_batch_stark::common::GlobalPreprocessed {
        commitment: g.commitment.clone(), instances: g.instances.clone(), matrix_to_instance: g.matrix_to_instance.clone() });
    assert!(gp.is_some(), "GUARD: the leaf has preprocessed columns");
    let mut with = pr;
    with.stark_common.preprocessed = gp;
    assert!(step().encode(&with).is_err(), "encode refuses a proof carrying the copy");
    let wb = postcard::to_allocvec(&with).unwrap();
    assert!(wb.len() > b.len(), "GUARD: the copy adds bytes");
    eprintln!("d22: wire {} bytes, with the copy {} bytes", b.len(), wb.len());
    step().verify(&with, &st).expect("GUARD: in memory the copy is not read");
    assert!(checker().check(&wb, &st).is_err(), "the copy on the wire accepted");
    let n = b.len();
    let mut pos: Vec<usize> = (n.saturating_sub(256)..n).collect();
    let mut x: u64 = 0x9e37_79b9_7f4a_7c15;
    for _ in 0..1_500 {
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        pos.push((x % n as u64) as usize);
    }
    let mut accepted = vec![];
    for &i in &pos {
        let mut f = b.clone();
        f[i] ^= 0x5a;
        if checker().check(&f, &st).is_ok() {
            accepted.push(i);
        }
    }
    eprintln!("d22: {} changed proofs tried, {} accepted", pos.len(), accepted.len());
    assert!(accepted.is_empty(), "changed bytes accepted at {accepted:?}");
}
