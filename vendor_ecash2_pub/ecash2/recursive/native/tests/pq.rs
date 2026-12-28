use ecash2_recursive::pq::*;
use ecash2_recursive::*;
use p3_field::PrimeField64;
use std::sync::OnceLock;

const CAP: u64 = 2_800_000_000;

fn step() -> &'static PqStep {
    static S: OnceLock<PqStep> = OnceLock::new();
    S.get_or_init(|| PqStep::with(2, 8, 0, CAP).unwrap())
}

fn checker() -> PqChecker {
    static V: OnceLock<Vec<u8>> = OnceLock::new();
    PqChecker::pin(V.get_or_init(|| step().verifier_bytes().unwrap())).unwrap()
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
    checker().check(&b, &p.statement()).expect("pinned checker accepts");
    eprintln!("pq proof bytes (8 queries) {}", b.len());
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
    let c = checker();
    for i in 0..200 {
        let mut f = b.clone();
        let pos = (i * 7_919 + 13) % n;
        f[pos] ^= 1 << (i % 8);
        if c.check(&f, &p.statement()).is_ok() {
            accepted += 1;
        }
    }
    assert_eq!(accepted, 0, "a flipped proof was accepted");
    assert!(checker().check(&b[..n - 1], &p.statement()).is_err(), "truncated");
}

#[test]
fn hiding_mode() {
    let p = pay(1_234, 4_000_017, 31);
    let a = wire(&p);
    let a2 = wire(&p);
    assert_ne!(a, a2, "two proofs of one payment must differ (fresh randomness)");
    let q = pay(48_765, 5_100_023, 41);
    let b = wire(&q);
    let same: Vec<usize> = (0..6).map(|_| wire(&p).len()).collect();
    let mean = same.iter().sum::<usize>() as f64 / same.len() as f64;
    eprintln!("lengths, one payment: {same:?}; a {} a2 {} b {}", a.len(), a2.len(), b.len());
    assert!(same.iter().any(|n| *n != same[0]), "lengths of one payment's proofs should vary (random positions)");
    for n in [a.len(), a2.len(), b.len()] {
        assert!((n as f64 - mean).abs() <= 0.05 * mean, "a length far from one payment's mean");
    }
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
            assert!(!bytes.windows(4).any(|x| x == wb), "witness word {w} appears in the proof");
        }
    }
}
