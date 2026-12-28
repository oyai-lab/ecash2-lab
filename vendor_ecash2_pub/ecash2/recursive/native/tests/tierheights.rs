use ecash2_recursive::pq::*;
use ecash2_recursive::*;
use p3_circuit::tables::NonPrimitiveTrace;

fn rows(t: &p3_circuit::Traces<EF>) -> Vec<(String, usize)> {
    let mut v = vec![("witness".to_string(), t.witness_trace.index.len()), ("const".into(), t.const_trace.values.len()),
                     ("public".into(), t.public_trace.index.len()), ("alu".into(), t.alu_trace.values.len())];
    let mut np: Vec<(String, usize)> = t.non_primitive_traces.iter().map(|(k, x)| (format!("{k:?}"), x.rows())).collect();
    np.sort();
    v.extend(np);
    v
}

#[test]
fn print_table_rows() {
    let wide = (1u64 << 63) - 1;
    let r = TierRule::lab();
    let amount = 2_000_000u64;
    let fee = r.least_toll(1, amount);
    let d = |a: u64| [e(a), e(a + 1)];
    let old = Head { account: test_account(), beacon: d(9), index: 1, epoch: 4, balance: 5_000_000_000, r_balance: bl(11),
                     fee_credit: 0, r_fee_credit: bl(12), pay: [EF::ZERO; 2] };
    let new = Head { index: 2, epoch: 5, balance: 5_000_000_000 - amount - fee, r_balance: bl(21), r_fee_credit: bl(22),
                     ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old, new, fee, payee: d(40), amount, r_out: bl(77),
                          folds: [(0, bl(5)), (0, bl(6))] };
    for (name, rule, tier) in [("plain", None, 0u64), ("tier", Some(r.clone()), 1)] {
        let s = PqStep::with_rule(LOG_BLOWUP, 8, POW, wide, rule.clone()).unwrap();
        p.new.pay = if rule.is_some() { p.pay_digest_tier(tier) } else { p.pay_digest() };
        let w = step_witness(&p, wide, rule.as_ref(), tier).unwrap();
        let t = leaf_traces_w(&s.circuit, w, &p.statement()).unwrap();
        for (k, n) in rows(&t) {
            println!("{name} {k} rows {n} padded {}", n.max(1).next_power_of_two());
        }
    }
    let r4 = TierRule::new(&[(1, 9_999_999), (10_000_000, 99_999_999), (100_000_000, 999_999_999),
                             (1_000_000_000, 2_800_000_000)], 10, 20, 10_000, 30);
    let amount = 2_000_000_000u64;
    let fee = r4.least_toll(4, amount);
    p.amount = amount;
    p.fee = fee;
    p.new.balance = 5_000_000_000 - amount - fee;
    let s = PqStep::with_rule(LOG_BLOWUP, 8, POW, wide, Some(r4.clone())).unwrap();
    p.new.pay = p.pay_digest_tier(4);
    let w = step_witness(&p, wide, Some(&r4), 4).unwrap();
    let t = leaf_traces_w(&s.circuit, w, &p.statement()).unwrap();
    for (k, n) in rows(&t) {
        println!("t2800 {k} rows {n} padded {}", n.max(1).next_power_of_two());
    }
}
