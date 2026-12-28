use ecash2_recursive::selfchain::*;
use ecash2_recursive::*;

fn d2(a: u64) -> Digest { [e(a), e(a + 1)] }
fn flat(d: &Digest) -> Vec<F> {
    d.iter().flat_map(|x| x.as_basis_coefficients_slice().to_vec()).collect()
}

fn pay(name: Digest, key: Blind, old: &Head, amount: u64, r: u64) -> Payment {
    let new = Head { index: old.index + 1, epoch: old.epoch, balance: old.balance - amount, r_balance: bl(r),
                     fee_credit: old.fee_credit - 2, r_fee_credit: bl(r + 1), ..old.clone() };
    let mut p = Payment { name, key, old: old.clone(), new, fee: 2, payee: d2(700 + r), amount, r_out: bl(r + 2),
                          folds: [(0, bl(r + 3)), (0, bl(r + 4))] };
    p.new.pay = p.pay_digest();
    p
}

#[test]
fn chain_proofs_check_from_wire_bytes_and_faults_fail() {
    let cfg = || config_rate(2, 8, 0).unwrap();
    let sc = SelfChain::setup(cfg, 1_000_000_00).expect("setup");
    let vb = sc.verifier_bytes().expect("artifacts");
    let sc2 = SelfChain::setup(cfg, 1_000_000_00).expect("setup 2");
    assert!(sc2.verifier_bytes().unwrap() == vb, "two setups gave different verifier artifacts");
    assert!(sc2.stage_rules() == sc.stage_rules(), "two setups gave different stage rules");
    drop(sc2);
    let ck = ChainChecker::pin(&vb, &sc.stage_rules()).expect("pin");
    println!("stages {}, verifier artifact bytes {:?}", sc.stages(), vb.iter().map(|b| b.len()).collect::<Vec<_>>());

    let (name, key) = (d2(6001), bl(88_888));
    let seed = Head { account: account_of(name, key), beacon: d2(515), index: 0, epoch: 4, balance: 5_000_000,
                      r_balance: bl(41), fee_credit: 900, r_fee_credit: bl(42), pay: [EF::ZERO; 2] };
    let sd = flat(&seed.digest());
    let mut head = seed.clone();
    let mut chain: Option<ChainProof> = None;
    let mut wires: Vec<(Option<usize>, Vec<u8>, Vec<F>, Vec<F>, u64)> = vec![];
    let n = sc.stages() as u64 + 2;
    for i in 0..n {
        let p = pay(name, key, &head, 500 + 11 * i, 3_000 + 10 * i);
        let leaf = sc.prove_leaf(&p).expect("leaf");
        let c = match &chain { None => sc.first(leaf), Some(prev) => sc.step(prev, &leaf).expect("step") };
        head = p.new.clone();
        let b = sc.encode(&c).expect("encode");
        let end = flat(&head.digest());
        ck.check(c.stage, &b, &c.statement, &sd, &end, head.index).expect("wire check");
        println!("payment {}: stage {:?}, proof {} bytes", head.index, c.stage, b.len());
        wires.push((c.stage, b, c.statement.clone(), end, head.index));
        chain = Some(c);
    }
    let (stage, b, s, end, k) = wires.last().unwrap().clone();
    assert_eq!(stage, Some(sc.s_index()));
    let mut refused: Vec<(&str, bool)> = vec![];
    let mut bad = b.clone();
    let m = bad.len() / 2;
    bad[m] ^= 1;
    refused.push(("a byte changed", ck.check(stage, &bad, &s, &sd, &end, k).is_err()));
    refused.push(("cut short", ck.check(stage, &b[..b.len() - 1], &s, &sd, &end, k).is_err()));
    let other = flat(&Head { beacon: d2(516), ..seed.clone() }.digest());
    refused.push(("another seed", ck.check(stage, &b, &s, &other, &end, k).is_err()));
    refused.push(("wrong count", ck.check(stage, &b, &s, &sd, &end, k + 1).is_err()));
    let mut s5 = s.clone();
    s5[8] += F::ONE;
    let mut e5 = end.clone();
    e5[0] += F::ONE;
    refused.push(("end edited", ck.check(stage, &b, &s5, &sd, &e5, k).is_err()));
    let mut s6 = s.clone();
    s6[20] += F::ONE;
    refused.push(("VK limbs edited", ck.check(stage, &b, &s6, &sd, &end, k).is_err()));
    let (st7, b7, s7, e7, _) = wires[wires.len() - 3].clone();
    refused.push(("earlier proof, this count", ck.check(st7, &b7, &s7, &sd, &e7, k).is_err()));
    refused.push(("earlier proof under this statement", ck.check(stage, &b7, &s, &sd, &end, k).is_err()));
    let (_, b9, s9, e9, _) = wires[0].clone();
    refused.push(("leaf proof claimed as S", ck.check(stage, &b9, &s9, &sd, &e9, k).is_err()));
    refused.push(("S proof claimed as leaf", ck.check(None, &b, &s[..17], &sd, &end, 1).is_err()));
    let (st11, b11, s11, e11, k11) = wires[1].clone();
    assert_eq!(st11, Some(0));
    let mut s11v = s11.clone();
    for (i, x) in sc.stage_rules()[sc.s_index()].iter().enumerate() { s11v[17 + i] = *x; }
    refused.push(("tower proof under S's rule", ck.check(Some(sc.s_index()), &b11, &s11v, &sd, &e11, k).is_err()));
    let _ = k11;
    for (what, ok) in &refused { println!("refused {what}: {ok}"); }
    let n_ok = refused.iter().filter(|(_, ok)| *ok).count();
    assert_eq!(n_ok, refused.len(), "every fault must be refused");
    println!("refused {} of {}", n_ok, refused.len());
}
