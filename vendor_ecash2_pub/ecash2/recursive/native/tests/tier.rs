use ecash2_recursive::*;
use std::sync::OnceLock;

const WIDE: u64 = (1u64 << 63) - 1;

fn leaf() -> &'static Leaf {
    static L: OnceLock<Leaf> = OnceLock::new();
    L.get_or_init(|| build_leaf_tier(config(8, 0).unwrap(), WIDE, TierRule::lab()).unwrap())
}

fn rule() -> TierRule {
    TierRule::lab()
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

const START: u64 = 5_000_000_000;

fn line(amount: u64, fee: u64, tier: u64) -> Payment {
    let old = head(&seed(), START, 0, 11);
    let new = head(&old, START - amount - fee, 0, 21);
    let mut p = Payment { name: test_name(), key: test_key(), old, new, fee, payee: d(40), amount, r_out: bl(77),
                          folds: [(0, bl(5)), (0, bl(6))] };
    p.new.pay = p.pay_digest_tier(tier);
    p
}

fn passes(p: &Payment, tier: u64) -> bool {
    let st = p.statement();
    match leaf().prove_tier(p, &st, tier) {
        Err(_) => false,
        Ok(proof) => leaf().verify(&proof, &st).is_ok(),
    }
}

fn refused_w(w: Vec<EF>, st: &[F]) -> bool {
    match leaf().prove_w(w, st) {
        Err(_) => true,
        Ok(proof) => leaf().verify(&proof, st).is_err(),
    }
}

#[test]
fn rule_figures() {
    let r = rule();
    r.check().unwrap();
    assert_eq!(r.rows[0].num, 1);
    assert_eq!(r.rows[0].den, 500);
    assert_eq!(r.window, (1 << 30) / 10_000);
    assert_eq!(r.least_toll(1, 2_000_000), 10 + 4_000);
    assert_eq!(r.least_toll(3, 1_000_000_000), 10 + 2_000_000);
    assert_eq!(r.least_toll(1, 1), 11);
}

#[test]
fn coin_at_its_least_toll_passes() {
    let r = rule();
    let p = line(2_000_000, r.least_toll(1, 2_000_000), 1);
    assert!(passes(&p, 1));
}

#[test]
fn each_band_at_both_ends_passes() {
    let r = rule();
    for (tier, a) in [(1, 1), (1, 10_000_000), (2, 10_000_000), (2, 99_999_999), (3, 100_000_000),
                      (3, 1_000_000_000)] {
        let p = line(a, r.least_toll(tier, a), tier);
        assert!(passes(&p, tier), "tier {tier} amount {a}");
    }
}

#[test]
fn fee_at_the_top_of_the_window_passes() {
    let r = rule();
    let a = 500_000_000;
    let p = line(a, r.least_toll(3, a) + r.window - 1, 3);
    assert!(passes(&p, 3));
}

#[test]
fn above_its_tier_is_refused() {
    let r = rule();
    for (tier, a) in [(1, 10_000_001), (2, 100_000_000), (3, 1_000_000_001), (1, 600_000_000)] {
        let p = line(a, r.least_toll(3, a.min(1_000_000_000)) + 10, tier);
        assert!(!passes(&p, tier), "tier {tier} amount {a}");
    }
}

#[test]
fn below_its_band_is_refused() {
    let r = rule();
    for (tier, a) in [(2, 9_999_999), (3, 99_999_999), (3, 1_000_000)] {
        let p = line(a, r.least_toll(tier, a), tier);
        assert!(!passes(&p, tier), "tier {tier} amount {a}");
    }
}

#[test]
fn too_small_a_toll_is_refused() {
    let r = rule();
    for (tier, a) in [(1, 2_000_000), (2, 50_000_000), (3, 900_000_000), (1, 1)] {
        let p = line(a, r.least_toll(tier, a) - 1, tier);
        assert!(!passes(&p, tier), "tier {tier} amount {a}");
    }
}

#[test]
fn too_large_a_toll_is_refused() {
    let r = rule();
    let a = 50_000_000;
    let p = line(a, r.least_toll(2, a) + r.window, 2);
    assert!(!passes(&p, 2));
}

#[test]
fn another_tier_than_the_body_states_is_refused() {
    let r = rule();
    let a = 50_000_000;
    let p = line(a, r.least_toll(2, a), 2);
    let st = p.statement();
    for t in [0, 3, 1] {
        let w = witness_tier(&p, WIDE, false, false, &r, t);
        assert!(refused_w(w, &st), "claimed tier {t}");
    }
}

#[test]
fn tier_zero_line_checks_nothing_here_and_passes() {
    let p = line(2_000_000_000, 7, 0);
    assert!(passes(&p, 0));
}

#[test]
fn fold_line_on_tier_zero_passes_and_on_a_tier_is_refused() {
    let r = rule();
    let old = head(&seed(), START, 0, 11);
    let new = head(&old, START + 300 - 10, 0, 21);
    let mut p = Payment { name: test_name(), key: test_key(), old, new, fee: 10, payee: [EF::ZERO; 2], amount: 0,
                          r_out: [EF::ZERO; 2], folds: [(300, bl(5)), (0, bl(6))] };
    p.new.pay = p.pay_digest_tier(0);
    assert!(passes(&p, 0));
    p.new.pay = p.pay_digest_tier(1);
    assert!(!passes(&p, 1));
    let _ = r;
}

fn forge(p: &Payment, tier: u64, f: impl Fn(&mut Vec<EF>, usize)) -> bool {
    let r = rule();
    let base = witness_flags(p, WIDE, false, false).len();
    let mut w = witness_tier(p, WIDE, false, false, &r, tier);
    f(&mut w, base);
    refused_w(w, &p.statement())
}

#[test]
fn forged_selectors_are_refused() {
    let r = rule();
    let a = 50_000_000;
    let p = line(a, r.least_toll(2, a), 2);
    let k = r.rows.len() + 1;
    assert!(forge(&p, 2, |w, b| w[b] = EF::ONE));
    assert!(forge(&p, 2, |w, b| w[b + 2] = EF::ZERO));
    assert!(forge(&p, 2, |w, b| {
        w[b] = EF::ZERO - EF::ONE;
        w[b + 2] = e(2);
    }));
    let _ = k;
}

#[test]
fn forged_least_toll_is_refused() {
    let r = rule();
    let a = 50_000_000;
    let p = line(a, 10, 2);
    let k = r.rows.len() + 1;
    assert!(forge(&p, 2, |w, b| {
        w[b + k] = EF::ZERO;
        w[b + k + 1] = EF::ZERO;
        for i in 0..3 {
            w[b + k + 2 + i] = EF::ZERO;
        }
        w[b + k + 5] = e(CARRY_OFF);
        w[b + k + 6] = e(CARRY_OFF);
    }));
}

#[test]
fn the_leaf_without_a_rule_is_unchanged() {
    let old_leaf = build_leaf(config(8, 0).unwrap(), WIDE).unwrap();
    assert!(old_leaf.rule.is_none());
    let old = head(&seed(), START, 0, 11);
    let new = head(&old, START - 1_000 - 3, 0, 21);
    let mut p = Payment { name: test_name(), key: test_key(), old, new, fee: 3, payee: d(40), amount: 1_000,
                          r_out: bl(77), folds: [(0, bl(5)), (0, bl(6))] };
    p.new.pay = p.pay_digest();
    let st = p.statement();
    let proof = old_leaf.prove(&p, &st).expect("prove");
    old_leaf.verify(&proof, &st).expect("verify");
    assert_ne!(p.pay_digest(), p.pay_digest_tier(0));
    assert_ne!(p.pay_digest(), p.pay_digest_tier(1));
    assert!(!passes(&p, 0));
}

#[test]
fn flat_toll_rule_with_rate_zero_builds_and_checks() {
    let r = TierRule::new(&[(1, 10_000_000), (10_000_000, 99_999_999), (100_000_000, 1_000_000_000)], 10, 0, 10_000, 30);
    r.check().unwrap();
    assert_eq!((r.rows[0].num, r.rows[0].den), (0, 1));
    let flat = build_leaf_tier(config(8, 0).unwrap(), WIDE, r.clone()).unwrap();
    let ok = |fee: u64| {
        let p = line(50_000_000, fee, 2);
        let st = p.statement();
        match flat.prove_tier(&p, &st, 2) {
            Err(_) => false,
            Ok(pr) => flat.verify(&pr, &st).is_ok(),
        }
    };
    assert!(ok(10));
    assert!(!ok(9));
    assert!(!ok(10 + r.window));
}


#[test]
fn d20_small_payment_stating_tier_zero_is_refused() {
    assert!(!passes(&line(2_000_000, 0, 0), 0));
    assert!(!passes(&line(2_000_000, 10, 0), 0));
    let top = rule().top();
    assert_eq!(top, 1_000_000_000);
    assert!(!passes(&line(top, 7, 0), 0));
    assert!(passes(&line(top + 1, 7, 0), 0));
    assert!(passes(&line(top, rule().least_toll(3, top), 3), 3));
    assert!(passes(&line(top + (1 << 24), 7, 0), 0));
    assert!(passes(&line((top & !LIMB_MASK) + (1 << 24), 7, 0), 0));
}

#[test]
fn tier_zero_forged_kind_flags_are_refused() {
    let p = line(2_000_000, 0, 0);
    let k = rule().rows.len() + 1;
    let e0 = k + 7 + 2;
    assert!(forge(&p, 0, |w, b| w[b + e0] = EF::ONE));
    assert!(forge(&p, 0, |w, b| w[b + e0 + 1] = EF::ONE));
    for c0 in [0u64, 1] {
        for c1 in [0u64, 1] {
            assert!(forge(&p, 0, |w, b| {
                w[b + e0 + 1] = EF::ONE;
                w[b + e0 + 2] = e(c0);
                w[b + e0 + 3] = e(c1);
            }));
        }
    }
}

#[test]
fn inflated_quotient_past_the_window_is_refused() {
    let r = rule();
    assert_eq!(r.least_toll(1, 1) + r.window, 107_385);
    let fee = 107_385;
    let p = line(1, fee, 1);
    let k = r.rows.len() + 1;
    let (q, rem) = (2u64, 999u64);
    let fq = r.rows[0].floor + q;
    let t = fee - fq;
    assert_eq!((r.rows[0].num * 1 + rem, r.rows[0].den * q), (1_000, 1_000));
    assert!(t < r.window);
    assert!(forge(&p, 1, |w, b| {
        w[b + k] = e(q);
        w[b + k + 1] = e(rem);
        let tl = limbs(t);
        for i in 0..3 {
            w[b + k + 2 + i] = e(tl[i]);
        }
        w[b + k + 5] = e(CARRY_OFF);
        w[b + k + 6] = e(CARRY_OFF);
    }));
    let a = 5_000;
    let p = line(a, r.least_toll(1, a), 1);
    let q0 = (r.rows[0].num * a).div_ceil(r.rows[0].den);
    let rem0 = r.rows[0].den * q0 - r.rows[0].num * a;
    assert!(forge(&p, 1, |w, b| {
        w[b + k] = e(q0 + 1);
        w[b + k + 1] = e(rem0 + r.rows[0].den);
    }));
    assert!(passes(&p, 1));
}

#[test]
fn wrapped_band_comparison_is_refused() {
    let r = TierRule::new(&[(1, 10_000_000)], 10, 1, 500, 30);
    r.check().unwrap();
    let wide = build_leaf_tier(config(8, 0).unwrap(), WIDE, r.clone()).unwrap();
    let p_f: u64 = 2_130_706_433;
    let out = 1_066_964_610u64;
    assert!(out < 1 << 30);
    assert_eq!(p_f - (out - 10_000_000), (1 << 30) - 1);
    let fee = r.least_toll(1, out);
    let try_ = |amount: u64, fee: u64| {
        let p = line(amount, fee, 1);
        let st = p.statement();
        match wide.prove_tier(&p, &st, 1) {
            Err(_) => false,
            Ok(pr) => wide.verify(&pr, &st).is_ok(),
        }
    };
    assert!(!try_(out, fee));
    let k = 2;
    for bl in [0u64, 1] {
        for bh in [0u64, 1] {
            let p = line(out, fee, 1);
            let mut w = witness_tier(&p, WIDE, false, false, &r, 1);
            let base = witness_flags(&p, WIDE, false, false).len();
            w[base + k + 7] = e(bl);
            w[base + k + 8] = e(bh);
            let st = p.statement();
            let refused = match wide.prove_w(w, &st) {
                Err(_) => true,
                Ok(pr) => wide.verify(&pr, &st).is_err(),
            };
            assert!(refused, "borrows {bl} {bh}");
        }
    }
    assert!(try_(1, r.least_toll(1, 1)));
    assert!(try_(10_000_000, r.least_toll(1, 10_000_000)));
    assert!(!try_(10_000_001, r.least_toll(1, 10_000_001)));
}

#[test]
fn rows_with_different_schedules_are_refused_at_build() {
    let mut r = rule();
    r.rows[1].num = 3;
    assert!(r.check().is_err());
}
