use ecash2_recursive::chain::*;
use ecash2_recursive::*;

const CAP: u64 = 1_000_000_00;

fn d(a: u64) -> Digest {
    [e(a), e(a + 1)]
}

fn seed() -> Head {
    Head { account: test_account(), beacon: d(9), index: 0, epoch: 3, balance: 10_000, r_balance: bl(1), fee_credit: 20,
           r_fee_credit: bl(2), pay: [EF::ZERO; 2] }
}

fn pay(old: &Head, amount: u64, fold: u64, r: u64) -> Payment {
    let new = Head { index: old.index + 1, epoch: old.epoch, balance: old.balance + fold - amount,
                     r_balance: bl(r), fee_credit: old.fee_credit - 1, r_fee_credit: bl(r + 1), ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old: old.clone(), new, fee: 1, payee: d(40 + r), amount, r_out: bl(r + 2),
                          folds: [(fold, bl(r + 3)), (0, bl(r + 4))] };
    p.new.pay = p.pay_digest();
    p
}

#[test]
fn eight_payments_chain_to_the_seed_and_faults_fail() {
    let mut lv = Levels::new(2, 8, 0, CAP).unwrap();
    let h0 = seed();
    let d0 = h0.digest();
    let mut head = h0.clone();
    let mut pb = Passbook::default();
    let mut heads = vec![h0.clone()];
    let mut leaves = vec![];
    for k in 1..=8u64 {
        let p = pay(&head, 100 + k, if k % 3 == 0 { 50 } else { 0 }, 1000 + 10 * k);
        let st = p.statement();
        let pr = std::sync::Arc::new(lv.leaf.prove(&p, &st).unwrap());
        leaves.push((pr.clone(), st.clone(), p.clone()));
        let t = std::time::Instant::now();
        let merges = pb.push(&mut lv, pr, st).unwrap();
        eprintln!("k={k} merges={merges} {:?} ranges={:?}", t.elapsed(),
                  pb.ranges.iter().map(|r| r.level).collect::<Vec<_>>());
        head = p.new.clone();
        heads.push(head.clone());
        verify_passbook(&lv, &pb, &d0, &head.digest(), k).expect("passbook verifies back to the seed");
        if k == 3 || k == 7 {
            assert!(verify_passbook(&lv, &pb, &d0, &head.digest(), k + 1).is_err());
            assert!(verify_passbook(&lv, &pb, &d0, &head.digest(), k - 1).is_err());
            let mut short = pb.clone();
            short.ranges.remove(0);
            assert!(verify_passbook(&lv, &short, &d0, &head.digest(), k).is_err());
        }
    }
    assert_eq!(pb.ranges.len(), 1);
    assert_eq!(pb.ranges[0].level, 3);
    let dk = head.digest();
    assert!(verify_passbook(&lv, &pb, &seed_other().digest(), &dk, 8).is_err());
    let other = pay(&heads[7], 999, 0, 7777);
    assert!(verify_passbook(&lv, &pb, &d0, &other.new.digest(), 8).is_err());
    let mut forged = pb.clone();
    let alt = statement(&d0, &other.new.digest(), 8);
    forged.ranges[0].statement = alt;
    assert!(verify_passbook(&lv, &forged, &d0, &other.new.digest(), 8).is_err());
    let (pr5, _st5, _) = &leaves[4];
    let (_pr6, st6, _) = &leaves[5];
    let a = Range { level: 0, proof: leaves[3].0.clone(), statement: leaves[3].1.clone() };
    let b = Range { level: 0, proof: pr5.clone(), statement: st6.clone() };
    assert!(lv.merge(&a, &b).is_err(), "a child proof for another statement must not merge");
    let b2 = Range { level: 0, proof: leaves[5].0.clone(), statement: leaves[5].1.clone() };
    assert!(lv.merge(&a, &b2).is_err(), "children that do not meet must not merge");
    let mut pb2 = Passbook::default();
    for (pr, st, _) in leaves.iter().take(2) {
        pb2.push(&mut lv, pr.clone(), st.clone()).unwrap();
    }
    let mut wrong = pb2.ranges[0].clone();
    wrong.level = 2;
    assert!(lv.verify_range(&wrong).is_err());
    let mut pb3 = pb2.clone();
    assert!(pb3.push(&mut lv, leaves[3].0.clone(), leaves[3].1.clone()).is_err());
}

fn seed_other() -> Head {
    let mut h = seed();
    h.account = d(8);
    h
}
