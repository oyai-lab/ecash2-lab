use ecash2_recursive::*;
use std::sync::OnceLock;

const WIDE: u64 = (1u64 << 63) - 1;

fn rule() -> TierRule {
    TierRule::new(&[(1, 9_999_999), (10_000_000, 99_999_999), (100_000_000, 999_999_999), (1_000_000_000, 2_800_000_000)],
                  10, 20, 10_000, 30)
}

fn leaf() -> &'static Leaf {
    static L: OnceLock<Leaf> = OnceLock::new();
    L.get_or_init(|| build_leaf_tier(config(8, 0).unwrap(), WIDE, rule()).unwrap())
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
fn rule_checks_and_old_limit_gone() {
    let r = rule();
    r.check().unwrap();
    assert_eq!(r.top(), 2_800_000_000);
    assert_eq!(TierRule::base(&r.rows[3]), 1_000_000_000);
    assert_eq!(TierRule::base(&r.rows[0]), 0);
    assert_eq!(r.least_toll(4, 2_800_000_000), 10 + 5_600_000);
    assert_eq!(r.least_toll(4, 1_000_000_001), 10 + 2_000_001);
    assert!(TierRule::new(&[(1, 1u64 << 32)], 10, 20, 10_000, 30).check().is_err());
    assert!(TierRule::new(&[(1, 10_000_000)], 10, 1, 1_000, 30).check().is_err());
    TierRule::lab().check().unwrap();
    assert!(TierRule::new(&[(1, 10_000_000)], 10, 20, 0, 30).check().is_err());
    assert!(TierRule::new(&[(1, 10_000_000)], 10, 0, 0, 30).check().is_err());
    assert!(TierRule::new(&[(1, 10_000_000)], 10, 20, 10_000, 64).check().is_err());
}

#[test]
fn third_band_lines_pass() {
    let r = rule();
    for (amount, tier, extra) in [
        (2_000_000u64, 1u64, 0u64), (50_000_000, 2, 0), (500_000_000, 3, 0),
        (1_000_000_000, 4, 0), (1_000_000_001, 4, 0), (1_500_000_000, 4, 99), (2_800_000_000, 4, 0),
        (2_147_483_647, 4, 0), (2_130_706_433, 4, 0),
        (2_800_000_000, 4, r.window - 1),
    ] {
        let p = line(amount, r.least_toll(tier, amount) + extra, tier);
        assert!(passes(&p, tier), "tier {tier} amount {amount} extra {extra}");
    }
    assert!(passes(&line(2_800_000_001, 0, 0), 0));
}

#[test]
fn third_band_faults_refused() {
    let r = rule();
    for (amount, tier) in [(2_800_000_001u64, 4u64), (999_999_999, 4), (1_000_000_000, 3)] {
        let fee = r.least_toll(4, amount.min(2_800_000_000)).max(r.least_toll(3, amount.min(999_999_999)));
        assert!(!passes(&line(amount, fee, tier), tier), "band: tier {tier} amount {amount}");
    }
    for amount in [1_000_000_000u64, 1_000_000_001, 2_800_000_000, 2_147_483_647] {
        assert!(!passes(&line(amount, r.least_toll(4, amount) - 1, 4), 4), "toll: {amount}");
    }
    assert!(!passes(&line(2_800_000_000, r.least_toll(4, 2_800_000_000) + r.window, 4), 4));
    assert!(!passes(&line(2_000_000_000, 0, 0), 0));
    assert!(!passes(&line(2_000_000_000, r.least_toll(4, 2_000_000_000), 0), 0));
}

#[test]
fn forged_toll_refused() {
    let r = rule();
    let amount = 2_000_000_000u64;
    let p = line(amount, r.least_toll(4, amount), 4);
    let st = p.statement();
    let opening = p.old.index == 0;
    let base = witness_flags(&p, WIDE, opening, false).len();
    let honest = witness_tier(&p, WIDE, opening, false, &r, 4);
    assert!(!refused_w(honest.clone(), &st));
    let qi = base + r.rows.len() + 1;
    for (dq, drem) in [(1i64, 0i64), (-1, 0), (1, 500), (-1, -500), (0, 1)] {
        let mut w = honest.clone();
        w[qi] = if dq >= 0 { w[qi] + e(dq as u64) } else { w[qi] - e((-dq) as u64) };
        w[qi + 1] = if drem >= 0 { w[qi + 1] + e(drem as u64) } else { w[qi + 1] - e((-drem) as u64) };
        assert!(refused_w(w, &st), "forged q {dq} rem {drem}");
    }
}
