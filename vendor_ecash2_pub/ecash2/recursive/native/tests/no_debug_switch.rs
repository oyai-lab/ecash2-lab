use ecash2_recursive::*;

#[test]
fn rdbg_has_no_effect_without_the_bisect_feature() {
    unsafe { std::env::set_var("ECASH2_RDBG", "31") };
    let leaf = build_leaf(config(8, 0).unwrap(), 280_000).unwrap();
    let d = |a: u64| -> Digest { [e(a), e(a + 1)] };
    let old = Head { account: test_account(), beacon: d(9), index: 4, epoch: 3, balance: 100, r_balance: bl(1), fee_credit: 5,
                     r_fee_credit: bl(2), pay: [EF::ZERO; 2] };
    let mut new = Head { index: 5, balance: 1_000_000, r_balance: bl(3), fee_credit: 4, r_fee_credit: bl(4), ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old, new: new.clone(), fee: 1, payee: d(40), amount: 50, r_out: bl(5),
                          folds: [(0, bl(6)), (0, bl(7))] };
    new.pay = p.pay_digest();
    p.new = new;
    let st = p.statement();
    assert!(leaf.prove(&p, &st).is_err(), "money from nothing must not prove, whatever ECASH2_RDBG says");
}
