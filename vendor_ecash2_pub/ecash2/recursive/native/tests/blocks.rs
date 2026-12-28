use std::sync::Arc;
use std::time::Instant;

use ecash2_recursive::selfchain::*;
use ecash2_recursive::*;

fn d2(a: u64) -> Digest { [e(a), e(a + 1)] }
fn flat(d: &Digest) -> Vec<F> {
    d.iter().flat_map(|x| x.as_basis_coefficients_slice().to_vec()).collect()
}

struct Acct { name: Digest, key: Blind }

fn pay(a: &Acct, old: &Head, amount: u64, r: u64, fold: u64) -> Payment {
    let new = Head { index: old.index + 1, epoch: old.epoch + (r % 2), balance: old.balance - amount + fold,
                     r_balance: bl(r), fee_credit: old.fee_credit - 3, r_fee_credit: bl(r + 1), ..old.clone() };
    let mut p = Payment { name: a.name, key: a.key, old: old.clone(), new, fee: 3, payee: d2(900 + r), amount,
                          r_out: bl(r + 2), folds: [(fold, bl(r + 3)), (0, bl(r + 4))] };
    p.new.pay = p.pay_digest();
    p
}

fn med(v: &mut Vec<f64>) -> f64 { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); if v.is_empty() { 0.0 } else { v[v.len() / 2] } }

#[test]
fn chain_steps_by_pairs_after_s_and_faults_fail() {
    let q: u32 = std::env::var("ECASH2_CHAIN_Q").ok().and_then(|s| s.parse().ok()).unwrap_or(8);
    let cfg = || config_rate(2, q, 0).unwrap();
    let t = Instant::now();
    let sc = SelfChain::setup(cfg, 1_000_000_00).expect("setup");
    let t_setup = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let levels: usize = std::env::var("ECASH2_BLOCK_LEVELS").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let blk = sc.setup_blocks_of(cfg, levels).expect("setup_blocks");
    let size = blk.size() as u64;
    let t_blocks = t.elapsed().as_secs_f64();
    let b = Acct { name: d2(5001), key: bl(77_777) };
    let seed = Head { account: account_of(b.name, b.key), beacon: d2(313), index: 0, epoch: 11, balance: 7_654_321,
                      r_balance: bl(31), fee_credit: 5_000, r_fee_credit: bl(32), pay: [EF::ZERO; 2] };
    let seed_d = flat(&seed.digest());
    let mut head = seed.clone();
    let mut r = 2_000u64;
    let mut next = |head: &mut Head, i: u64| -> (Payment, (P, Vec<F>)) {
        let p = pay(&b, head, 1_000 + 37 * i, r, if i % 3 == 1 { 250 } else { 0 });
        r += 10;
        *head = p.new.clone();
        let l = sc.prove_leaf(&p).expect("leaf");
        (p, l)
    };
    let mut s_steps = vec![];
    let (_, l) = next(&mut head, 0);
    let mut c = sc.first(l);
    let mut i = 1;
    while c.stage != Some(sc.s_index()) || s_steps.len() < 2 {
        let (_, l) = next(&mut head, i);
        i += 1;
        let t = Instant::now();
        c = sc.step(&c, &l).expect("step");
        if c.stage == Some(sc.s_index()) { s_steps.push(t.elapsed().as_secs_f64()); }
        sc.check(&c, &seed_d, &flat(&head.digest()), head.index).expect("check");
    }
    let (mut pair_t, mut block_t) = (vec![], vec![]);
    let mut last: Option<BlockProof> = None;
    let n = blk.gens() + 2;
    for _ in 0..n {
        let ls: Vec<_> = (0..size).map(|j| next(&mut head, i + j).1).collect();
        i += size;
        let t = Instant::now();
        let pr = sc.block(&blk, &ls).expect("block");
        pair_t.push(t.elapsed().as_secs_f64());
        let t = Instant::now();
        let bp = match &last { None => sc.step_block(&blk, &Ok(&c), &pr), Some(x) => sc.step_block(&blk, &Err(x), &pr) }
            .expect("block step");
        block_t.push(t.elapsed().as_secs_f64());
        sc.check_block(&blk, &bp, &seed_d, &flat(&head.digest()), head.index).expect("block check");
        last = Some(bp);
    }
    let last = last.unwrap();
    assert_eq!(last.q, blk.gens() - 1);
    let end = flat(&head.digest());
    let k = head.index;
    let mut refused = vec![];
    refused.push(("another seed", sc.check_block(&blk, &last, &flat(&Head { beacon: d2(314), ..seed.clone() }.digest()), &end, k).is_err()));
    refused.push(("wrong count", sc.check_block(&blk, &last, &seed_d, &end, k + 1).is_err()));
    refused.push(("count one short", sc.check_block(&blk, &last, &seed_d, &end, k - 1).is_err()));
    let mut s = last.clone();
    s.statement[8] += F::ONE;
    refused.push(("end edited", sc.check_block(&blk, &s, &seed_d, &s.statement[8..16].to_vec(), k).is_err()));
    let mut s = last.clone();
    s.statement[17] += F::ONE;
    refused.push(("VK limbs edited", sc.check_block(&blk, &s, &seed_d, &end, k).is_err()));
    if blk.gens() > 1 {
        let mut s = last.clone();
        s.q = 0;
        refused.push(("another generation claimed", sc.check_block(&blk, &s, &seed_d, &end, k).is_err()));
    }
    let as_s = ChainProof { stage: Some(sc.s_index()), proof: Arc::clone(&last.proof), statement: last.statement.clone() };
    refused.push(("block proof claimed as S", sc.check(&as_s, &seed_d, &end, k).is_err()));
    let lx: Vec<_> = (0..=size).map(|j| next(&mut head, i + j).1).collect();
    let gap = sc.block(&blk, &lx[1..]).expect("block");
    let rgap = match sc.step_block(&blk, &Err(&last), &gap) {
        Err(_) => true,
        Ok(x) => sc.check_block(&blk, &x, &seed_d, &flat(&head.digest()), k + size + 1).is_err()
                 && sc.check_block(&blk, &x, &seed_d, &flat(&head.digest()), k + size).is_err(),
    };
    refused.push(("skipped head (block after one)", rgap));
    let mut holed = vec![lx[0].clone()];
    holed.extend_from_slice(&lx[2..]);
    let bad = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| sc.block(&blk, &holed)));
    refused.push(("block with a gap inside", !matches!(bad, Ok(Ok(_)))));
    let a2 = Acct { name: d2(6001), key: bl(88_888) };
    let h0 = Head { account: account_of(a2.name, a2.key), ..seed.clone() };
    let mut h = Head { index: k, ..h0 };
    let mut ol = vec![];
    for j in 0..size { let p = pay(&a2, &h, 10, 9_200 + 10 * j, 0); h = p.new.clone(); ol.push(sc.prove_leaf(&p).unwrap()); }
    let opair = sc.block(&blk, &ol).expect("block");
    let rother = match sc.step_block(&blk, &Err(&last), &opair) {
        Err(_) => true,
        Ok(x) => sc.check_block(&blk, &x, &seed_d, &flat(&h.digest()), k + size).is_err(),
    };
    refused.push(("another account's block", rother));
    let mut f = last.clone();
    f.statement[0] += F::ONE;
    let good_pair = sc.block(&blk, &lx[..size as usize]).expect("block");
    let rf = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| sc.step_block(&blk, &Err(&f), &good_pair))) {
        Ok(Ok(x)) => sc.check_block(&blk, &x, &f.statement[..8].to_vec(), &x.statement[8..16].to_vec(), k + size).is_err(),
        _ => true,
    };
    refused.push(("forged inner proof", rf));
    let g = sc.step_block(&blk, &Err(&last), &good_pair).expect("next block");
    sc.check_block(&blk, &g, &seed_d, &g.statement[8..16].to_vec(), k + size).expect("next block check");
    refused.push(("another proof under the statement", {
        let mut x = g.clone(); x.proof = Arc::clone(&last.proof);
        sc.check_block(&blk, &x, &seed_d, &x.statement[8..16].to_vec(), k + size).is_err()
    }));
    for (name, ok) in &refused {
        println!("{{\"what\":\"fault\",\"case\":\"{name}\",\"refused\":{ok}}}");
    }
    println!("{{\"what\":\"MEASURED\",\"q\":{q},\"setup_s\":{t_setup:.1},\"setup_blocks_s\":{t_blocks:.1},\"stages\":{},\"block_gens\":{},\
\"block_size\":{size},\"s_step_med_s\":{:.3},\"block_proof_med_s\":{:.3},\"block_step_med_s\":{:.3},\"payments\":{}}}",
             sc.stages(), blk.gens(), med(&mut s_steps), med(&mut pair_t), med(&mut block_t), k + size + 1);
    assert!(refused.iter().all(|x| x.1), "{refused:?}");
}
