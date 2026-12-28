use std::sync::Arc;

use ecash2_recursive::hchain::*;
use ecash2_recursive::*;

fn d2(a: u64) -> Digest { [e(a), e(a + 1)] }
fn flat(d: &Digest) -> Vec<F> {
    d.iter().flat_map(|x| x.as_basis_coefficients_slice().to_vec()).collect()
}

struct Acct { name: Digest, key: Blind }

fn pay(a: &Acct, old: &Head, amount: u64, r: u64, fold: u64) -> Payment {
    let new = Head { index: old.index + 1, epoch: old.epoch + (r % 2), balance: old.balance - amount + fold,
                     r_balance: bl(r), fee_credit: old.fee_credit - 3, r_fee_credit: bl(r + 1), ..old.clone() };
    let mut p = Payment { name: a.name, key: a.key, old: old.clone(), new, fee: 3,
                          payee: if amount == 0 { [EF::ZERO; 2] } else { d2(900 + r) }, amount,
                          r_out: bl(r + 2), folds: [(fold, bl(r + 3)), (0, bl(r + 4))] };
    p.new.pay = p.pay_digest();
    p
}

#[test]
fn any_account_steps_through_the_hiding_stages_and_faults_fail() {
    let t0 = std::time::Instant::now();
    let sc = HSelfChain::setup(2, 8, 0, 1_000_000_00).expect("setup");
    println!("{{\"what\":\"setup\",\"stages\":{},\"tower\":{},\"s\":{:.1}}}", sc.stages(), sc.tower_len, t0.elapsed().as_secs_f64());
    let checker = HChainChecker::pin(&sc.verifier_bytes().expect("artifacts"), &sc.stage_rules()).expect("pin");
    let n = sc.stages() as u64 + 3;
    let b = Acct { name: d2(5001), key: bl(77_777) };
    let seed = Head { account: account_of(b.name, b.key), beacon: d2(313), index: 0, epoch: 11, balance: 7_654_321,
                      r_balance: bl(31), fee_credit: 5_000, r_fee_credit: bl(32), pay: [EF::ZERO; 2] };
    let seed_d = flat(&seed.digest());
    let mut head = seed.clone();
    let mut chain: Option<HChainProof> = None;
    let mut payments = vec![];
    for i in 0..n {
        let p = if i % 4 == 1 { pay(&b, &head, 0, 2_000 + 10 * i, 250) }
                else { pay(&b, &head, 1_000 + 37 * i, 2_000 + 10 * i, if i % 3 == 1 { 250 } else { 0 }) };
        let leaf = sc.prove_leaf(&p).expect("leaf");
        let t = std::time::Instant::now();
        let c = match &chain { None => sc.first(leaf), Some(prev) => sc.step(prev, &leaf).expect("step") };
        let step_s = t.elapsed().as_secs_f64();
        head = p.new.clone();
        sc.check(&c, &seed_d, &flat(&head.digest()), head.index).expect("check");
        let wire = sc.encode(&c).expect("encode");
        let t = std::time::Instant::now();
        checker.check(c.stage, &wire, &c.statement, &seed_d, &flat(&head.digest()), head.index).expect("wire check");
        println!("{{\"what\":\"step\",\"count\":{},\"stage\":{:?},\"step_s\":{step_s:.2},\"wire_check_ms\":{:.1},\"bytes\":{},\"basis\":\"MEASURED, 2 cores, 8 q test setting\"}}",
                 head.index, c.stage, t.elapsed().as_secs_f64() * 1e3, wire.len());
        assert_eq!(c.stage, sc.stage_for(head.index));
        payments.push(p);
        chain = Some(c);
    }
    let last = chain.unwrap();
    assert_eq!(last.stage, Some(sc.s_index()));
    let end = flat(&head.digest());
    let k = head.index;
    let mut refused = vec![];
    let other_seed = flat(&Head { beacon: d2(314), ..seed.clone() }.digest());
    refused.push(("another seed", sc.check(&last, &other_seed, &end, k).is_err()));
    refused.push(("wrong count", sc.check(&last, &seed_d, &end, k + 1).is_err()));
    let mut s = last.clone();
    s.statement[8] += F::ONE;
    refused.push(("end edited", sc.check(&s, &seed_d, &s.statement[8..16].to_vec(), k).is_err()));
    let mut s = last.clone();
    s.statement[17] += F::ONE;
    refused.push(("VK limbs edited", sc.check(&s, &seed_d, &end, k).is_err()));
    let mut s = last.clone();
    s.stage = Some(sc.s_index() - 1);
    refused.push(("another stage claimed", sc.check(&s, &seed_d, &end, k).is_err()));
    let p = pay(&b, &head, 4_444, 9_000, 0);
    let leaf = sc.prove_leaf(&p).unwrap();
    let good = sc.step(&last, &leaf).expect("next step");
    sc.check(&good, &seed_d, &flat(&p.new.digest()), k + 1).expect("next check");
    let p2 = pay(&b, &p.new, 10, 9_100, 0);
    let leaf2 = sc.prove_leaf(&p2).unwrap();
    let r6 = match sc.step(&last, &leaf2) {
        Err(_) => true,
        Ok(c) => sc.check(&c, &seed_d, &flat(&p2.new.digest()), k + 1).is_err()
                 && sc.check(&c, &seed_d, &flat(&p2.new.digest()), k + 2).is_err(),
    };
    refused.push(("skipped head", r6));
    let a2 = Acct { name: d2(6001), key: bl(88_888) };
    let h2 = Head { account: account_of(a2.name, a2.key), ..head.clone() };
    let p3 = pay(&a2, &h2, 10, 9_200, 0);
    let leaf3 = sc.prove_leaf(&p3).unwrap();
    let r7 = match sc.step(&last, &leaf3) {
        Err(_) => true,
        Ok(c) => sc.check(&c, &seed_d, &flat(&p3.new.digest()), k + 1).is_err(),
    };
    refused.push(("another account's leaf", r7));
    let mut f = last.clone();
    f.statement[0] += F::ONE;
    let r8 = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| sc.step(&f, &leaf))) {
        Ok(Ok(c)) => sc.check(&c, &f.statement[..8].to_vec(), &flat(&p.new.digest()), k + 1).is_err(),
        _ => true,
    };
    refused.push(("forged inner proof", r8));
    let mut g = good.clone();
    g.proof = Arc::clone(&last.proof);
    refused.push(("another proof under the statement", sc.check(&g, &seed_d, &flat(&p.new.digest()), k + 1).is_err()));
    let mut w = sc.encode(&good).unwrap();
    let mid = w.len() / 2;
    w[mid] ^= 1;
    refused.push(("one wire byte changed", checker.check(good.stage, &w, &good.statement, &seed_d, &flat(&p.new.digest()), k + 1).is_err()));
    for (name, ok) in &refused {
        println!("{{\"what\":\"fault\",\"case\":\"{name}\",\"refused\":{ok}}}");
    }
    println!("{{\"what\":\"summary\",\"stages\":{},\"tower\":{},\"payments\":{}}}", sc.stages(), sc.tower_len, k + 1);
    assert!(refused.iter().all(|x| x.1), "{refused:?}");
}
