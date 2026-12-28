use std::time::Instant;

use ecash2_recursive::*;
use p3_recursion::artifact::{ArtifactLimits, PortableArtifactExport};

const WIDE: u64 = (1u64 << 63) - 1;

fn d(a: u64) -> Digest {
    [e(a), e(a + 1)]
}

fn med(v: &mut [f64], p: f64) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[((v.len() as f64 - 1.0) * p).round() as usize]
}

fn line(amount: u64, fee: u64, tier: u64, i: u64) -> Payment {
    let start = 5_000_000_000;
    let old = Head { account: test_account(), beacon: d(9), index: 1 + i, epoch: 3, balance: start, r_balance: bl(11 + i),
                     fee_credit: 0, r_fee_credit: bl(12 + i), pay: [EF::ZERO; 2] };
    let new = Head { index: old.index + 1, epoch: 4, balance: start - amount - fee, r_balance: bl(21 + i), fee_credit: 0,
                     r_fee_credit: bl(22 + i), ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old, new, fee, payee: d(40 + i), amount, r_out: bl(77 + i),
                          folds: [(0, bl(5 + i)), (0, bl(6 + i))] };
    p.new.pay = if tier == u64::MAX { p.pay_digest() } else { p.pay_digest_tier(tier) };
    p
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let rounds: u64 = a.get(1).and_then(|x| x.parse().ok()).unwrap_or(20);
    let q: u32 = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(8);
    let rule = TierRule::lab();
    let off = build_leaf(config(q, 0).unwrap(), WIDE).unwrap();
    let on = build_leaf_tier(config(q, 0).unwrap(), WIDE, rule.clone()).unwrap();
    let (mut po, mut pn, mut co, mut cn, mut ratio_p, mut ratio_c) = (vec![], vec![], vec![], vec![], vec![], vec![]);
    let (mut bo, mut bn) = (0usize, 0usize);
    for i in 0..rounds + 2 {
        let amt = 50_000_000 + i * 1_001;
        let p_off = line(amt, rule.least_toll(2, amt), u64::MAX, i);
        let p_on = line(amt, rule.least_toll(2, amt), 2, i);
        let one = |leaf: &Leaf, p: &Payment, tier: Option<u64>| -> (f64, f64, usize) {
            let st = p.statement();
            let t = Instant::now();
            let pr = match tier {
                Some(t) => leaf.prove_tier(p, &st, t).unwrap(),
                None => leaf.prove(p, &st).unwrap(),
            };
            let tp = t.elapsed().as_secs_f64() * 1e3;
            let t = Instant::now();
            leaf.verify(&pr, &st).unwrap();
            let tc = t.elapsed().as_secs_f64() * 1e3;
            let nb = leaf.prepared.verifier().encode_proof_artifact(&pr, ArtifactLimits::default()).map(|b| b.len()).unwrap_or(0);
            (tp, tc, nb)
        };
        let (x, y) = if i % 2 == 0 {
            let x = one(&off, &p_off, None);
            (x, one(&on, &p_on, Some(2)))
        } else {
            let y = one(&on, &p_on, Some(2));
            (one(&off, &p_off, None), y)
        };
        if i < 2 {
            continue;
        }
        po.push(x.0);
        pn.push(y.0);
        co.push(x.1);
        cn.push(y.1);
        ratio_p.push(y.0 / x.0);
        ratio_c.push(y.1 / x.1);
        bo = x.2;
        bn = y.2;
    }
    println!(
        "{{\"rounds\":{rounds},\"queries\":{q},\"prove_ms_off_med\":{:.2},\"prove_ms_on_med\":{:.2},\"prove_ratio_med\":{:.3},\"prove_ratio_p90\":{:.3},\"check_ms_off_med\":{:.3},\"check_ms_on_med\":{:.3},\"check_ratio_med\":{:.3},\"check_ratio_p90\":{:.3},\"bytes_off\":{bo},\"bytes_on\":{bn}}}",
        med(&mut po, 0.5), med(&mut pn, 0.5), med(&mut ratio_p.clone(), 0.5), med(&mut ratio_p, 0.9),
        med(&mut co, 0.5), med(&mut cn, 0.5), med(&mut ratio_c.clone(), 0.5), med(&mut ratio_c, 0.9)
    );
}
