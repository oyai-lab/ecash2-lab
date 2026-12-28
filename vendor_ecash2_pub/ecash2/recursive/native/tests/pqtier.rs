use ecash2_recursive::pq::*;
use ecash2_recursive::*;
use std::sync::OnceLock;

const WIDE: u64 = (1u64 << 63) - 1;
const Q: u32 = 8;

fn p2_tier() -> &'static PqStep {
    static S: OnceLock<PqStep> = OnceLock::new();
    S.get_or_init(|| PqStep::with_rule(LOG_BLOWUP, Q, POW, WIDE, Some(TierRule::lab())).unwrap())
}

fn p2_plain() -> &'static PqStep {
    static S: OnceLock<PqStep> = OnceLock::new();
    S.get_or_init(|| PqStep::with(LOG_BLOWUP, Q, POW, WIDE).unwrap())
}

fn b3_tier() -> &'static PqStepB3 {
    static S: OnceLock<PqStepB3> = OnceLock::new();
    S.get_or_init(|| PqStepB3::with_rule(LOG_BLOWUP, Q, POW, WIDE, Some(TierRule::lab())).unwrap())
}

fn b3_plain() -> &'static PqStepB3 {
    static S: OnceLock<PqStepB3> = OnceLock::new();
    S.get_or_init(|| PqStepB3::with(LOG_BLOWUP, Q, POW, WIDE).unwrap())
}

fn p2_checker(step: &PqStep) -> PqChecker {
    PqChecker::pin(&step.verifier_bytes().unwrap()).unwrap()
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

fn line(amount: u64, fee: u64, stated: Option<u64>) -> Payment {
    let old = head(&seed(), START, 0, 11);
    let new = head(&old, START - amount - fee, 0, 21);
    let mut p = Payment { name: test_name(), key: test_key(), old, new, fee, payee: d(40), amount, r_out: bl(77),
                          folds: [(0, bl(5)), (0, bl(6))] };
    p.new.pay = match stated {
        Some(t) => p.pay_digest_tier(t),
        None => p.pay_digest(),
    };
    p
}

fn p2_passes(step: &PqStep, p: &Payment, tier: u64) -> bool {
    let st = p.statement();
    match step.prove_tier(p, &st, tier) {
        Err(_) => false,
        Ok(pr) => p2_checker(step).check(&step.encode(&pr).unwrap(), &st).is_ok(),
    }
}

fn b3_passes(step: &PqStepB3, p: &Payment, tier: u64) -> bool {
    let st = p.statement();
    match step.prove_tier(p, &st, tier) {
        Err(_) => false,
        Ok(pr) => step.check(&step.encode(&pr).unwrap(), &st).is_ok(),
    }
}

#[test]
fn tier_lines_pass_from_bytes_both_suites() {
    let r = TierRule::lab();
    for (amount, tier, extra) in [(2_000_000u64, 1u64, 0u64), (50_000_000, 2, 0), (500_000_000, 3, 0), (5_000_000, 1, 99)] {
        let p = line(amount, r.least_toll(tier, amount) + extra, Some(tier));
        assert!(p2_passes(p2_tier(), &p, tier), "p2 tier {tier} amount {amount}");
        assert!(b3_passes(b3_tier(), &p, tier), "b3 tier {tier} amount {amount}");
    }
    let p = line(r.top() + 1, 0, Some(0));
    assert!(p2_passes(p2_tier(), &p, 0));
    assert!(b3_passes(b3_tier(), &p, 0));
}

#[test]
fn stated_tier_other_than_proved_is_refused() {
    let r = TierRule::lab();
    let amount = 50_000_000;
    let fee = r.least_toll(2, amount);
    let proved = line(amount, fee, Some(2));
    let st = proved.statement();
    let stated3 = line(amount, fee, Some(3)).statement();
    assert_ne!(st, stated3);
    let pr = p2_tier().prove_tier(&proved, &st, 2).unwrap();
    let bytes = p2_tier().encode(&pr).unwrap();
    assert!(p2_checker(p2_tier()).check(&bytes, &st).is_ok());
    assert!(p2_checker(p2_tier()).check(&bytes, &stated3).is_err());
    let pr = b3_tier().prove_tier(&proved, &st, 2).unwrap();
    let bytes = b3_tier().encode(&pr).unwrap();
    assert!(b3_tier().check(&bytes, &st).is_ok());
    assert!(b3_tier().check(&bytes, &stated3).is_err());
    let p = line(amount, fee, Some(3));
    assert!(!p2_passes(p2_tier(), &p, 2));
    assert!(!p2_passes(p2_tier(), &p, 3));
    assert!(!b3_passes(b3_tier(), &p, 2));
    assert!(!b3_passes(b3_tier(), &p, 3));
}

#[test]
fn legacy_digest_and_legacy_proof_are_refused() {
    let r = TierRule::lab();
    let amount = 2_000_000;
    let fee = r.least_toll(1, amount);
    let legacy = line(amount, fee, None);
    for t in 0..=3 {
        assert!(!p2_passes(p2_tier(), &legacy, t), "p2 legacy digest on tier {t}");
        assert!(!b3_passes(b3_tier(), &legacy, t), "b3 legacy digest on tier {t}");
    }
    let st = legacy.statement();
    let pr = p2_plain().prove(&legacy, &st).unwrap();
    let bytes = p2_plain().encode(&pr).unwrap();
    assert!(p2_checker(p2_plain()).check(&bytes, &st).is_ok());
    assert!(p2_checker(p2_tier()).check(&bytes, &st).is_err());
    assert_ne!(p2_plain().verifier_bytes().unwrap(), p2_tier().verifier_bytes().unwrap());
    let pr = b3_plain().prove(&legacy, &st).unwrap();
    let bytes = b3_plain().encode(&pr).unwrap();
    assert!(b3_plain().check(&bytes, &st).is_ok());
    assert!(b3_tier().check(&bytes, &st).is_err());
    let p = line(amount, fee, Some(1));
    let st = p.statement();
    let bytes = p2_tier().encode(&p2_tier().prove_tier(&p, &st, 1).unwrap()).unwrap();
    assert!(p2_checker(p2_plain()).check(&bytes, &st).is_err());
    let bytes = b3_tier().encode(&b3_tier().prove_tier(&p, &st, 1).unwrap()).unwrap();
    assert!(b3_plain().check(&bytes, &st).is_err());
}

#[test]
fn d20_small_line_on_tier_zero_is_refused() {
    for fee in [0u64, 10] {
        let p = line(2_000_000, fee, Some(0));
        assert!(!p2_passes(p2_tier(), &p, 0), "p2 fee {fee}");
        assert!(!b3_passes(b3_tier(), &p, 0), "b3 fee {fee}");
    }
    let r = TierRule::lab();
    let p = line(2_000_000, r.least_toll(1, 2_000_000) - 1, Some(1));
    assert!(!p2_passes(p2_tier(), &p, 1));
    assert!(!b3_passes(b3_tier(), &p, 1));
}

#[test]
fn tier_for_a_step_with_no_rule_or_outside_the_rule_is_refused() {
    let p = line(2_000_000, 4_010, Some(1));
    let st = p.statement();
    assert!(p2_plain().prove_tier(&p, &st, 1).is_err());
    assert!(b3_plain().prove_tier(&p, &st, 1).is_err());
    assert!(p2_tier().prove_tier(&p, &st, 4).is_err());
    assert!(b3_tier().prove_tier(&p, &st, 4).is_err());
}

#[test]
fn d23_tier_digest_apart_from_legacy() {
    let r = TierRule::lab();
    let p = line(r.top() + 1, 0, Some(0));
    assert_ne!(p.pay_digest_tier(0), p.pay_digest(), "F1: tier 0 digest equals the legacy digest");
    for t in 0..=3 {
        assert_ne!(p.pay_digest_tier(t), p.pay_digest());
    }
    let legacy = line(r.top() + 1, 0, None);
    assert!(!p2_passes(p2_tier(), &legacy, 0), "F2 p2: legacy digest accepted on tier 0");
    assert!(!b3_passes(b3_tier(), &legacy, 0), "F2 b3: legacy digest accepted on tier 0");
    assert!(p2_passes(p2_plain(), &legacy, 0));
}
