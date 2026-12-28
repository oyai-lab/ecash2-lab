use ecash2_recursive::*;

use p3_recursion::{
    BatchOnly, FriRecursionBackend, Poseidon2Config, ProveNextLayerParams, TrustedPreparedAggregation,
    TrustedPreparedInput, TrustedPreparedSource,
};

const CAP: u64 = 1_000_000_00;

fn d(a: u64) -> Digest {
    [e(a), e(a + 1)]
}

fn seed() -> Head {
    Head { account: test_account(), beacon: d(9), index: 0, epoch: 3, balance: 0, r_balance: [EF::ZERO; 2], fee_credit: 0,
           r_fee_credit: [EF::ZERO; 2], pay: [EF::ZERO; 2] }
}

fn pay(old: &Head, amount: u64, fold: u64, r: u64) -> Payment {
    let new = Head { index: old.index + 1, epoch: old.epoch, balance: old.balance + fold - amount,
                     r_balance: bl(r), fee_credit: old.fee_credit - 1, r_fee_credit: bl(r + 1), ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old: old.clone(), new, fee: 1, payee: d(40 + r), amount, r_out: bl(r + 2),
                          folds: [(fold, bl(r + 3)), (0, bl(r + 4))] };
    p.new.pay = p.pay_digest();
    p
}

fn st3(a: &Digest, b: &Digest, n: u64) -> Vec<F> {
    let mut s = Vec::new();
    for x in a.iter().chain(b.iter()) {
        s.extend_from_slice(x.as_basis_coefficients_slice());
    }
    s.push(F::from_u64(n));
    s
}

#[test]
fn two_payments_aggregate_and_faults_fail() {
    let leaf = build_leaf(config(8, 0).unwrap(), CAP).unwrap();
    let mut h0 = seed();
    h0.balance = 10_000;
    h0.fee_credit = 10;
    let p1 = pay(&h0, 1_000, 0, 100);
    let p2 = pay(&p1.new, 500, 300, 200);
    let s1 = p1.statement();
    let s2 = p2.statement();
    let pr1 = leaf.prove(&p1, &s1).unwrap();
    let pr2 = leaf.prove(&p2, &s2).unwrap();
    let ver = leaf.prepared.verifier();
    let backend = FriRecursionBackend::<16, 8, _>::new(Poseidon2Config::KOALA_BEAR_D4_W16).for_extension_degree::<4>();
    let t = std::time::Instant::now();
    let owner = TrustedPreparedAggregation::<Config, Config, BatchOnly, BatchOnly, _, 4>::new_state_transition(
        TrustedPreparedSource::BatchStark { verifier: ver.clone(), proof: &pr1, statement: &s1 },
        TrustedPreparedSource::BatchStark { verifier: ver.clone(), proof: &pr2, statement: &s2 },
        config(8, 0).unwrap(), backend, ProveNextLayerParams::default(), layout(),
    ).unwrap();
    eprintln!("prepare aggregate: {:?}", t.elapsed());
    let t = std::time::Instant::now();
    let out = owner.prove(TrustedPreparedInput::BatchStark { proof: &pr1, statement: &s1 },
                          TrustedPreparedInput::BatchStark { proof: &pr2, statement: &s2 }).unwrap();
    eprintln!("prove aggregate: {:?}", t.elapsed());
    let parent = owner.verifier();
    let good = st3(&h0.digest(), &p2.new.digest(), 2);
    parent.verify(&out.0, &good).expect("aggregate verifies from the seed to head 2");
    let other = pay(&p1.new, 600, 300, 300);
    assert!(parent.verify(&out.0, &st3(&h0.digest(), &other.new.digest(), 2)).is_err());
    assert!(parent.verify(&out.0, &st3(&seed().digest(), &p2.new.digest(), 2)).is_err());
    assert!(parent.verify(&out.0, &good[..16].iter().copied().chain([F::from_u64(3)]).collect::<Vec<_>>()).is_err());
    let mut h0b = h0.clone();
    h0b.balance += 1;
    let p2x = pay(&h0b, 500, 0, 400);
    let s2x = p2x.statement();
    let pr2x = leaf.prove(&p2x, &s2x).unwrap();
    let r = owner.prove(TrustedPreparedInput::BatchStark { proof: &pr1, statement: &s1 },
                        TrustedPreparedInput::BatchStark { proof: &pr2x, statement: &s2x });
    assert!(r.is_err(), "discontinuous children must not aggregate");
    let r = owner.prove(TrustedPreparedInput::BatchStark { proof: &pr1, statement: &s1 },
                        TrustedPreparedInput::BatchStark { proof: &pr2, statement: &other.statement() });
    assert!(r.is_err(), "an inner proof for another statement must not aggregate");
}
