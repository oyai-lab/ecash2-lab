use ecash2_recursive::*;
use std::sync::OnceLock;

const CAP: u64 = 1_000_000_00;

fn leaf() -> &'static Leaf {
    static L: OnceLock<Leaf> = OnceLock::new();
    L.get_or_init(|| build_leaf(config(8, 0).unwrap(), CAP).unwrap())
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

fn good() -> Payment {
    let old = head(&seed(), 5_000, 100, 11);
    let mut new = head(&old, 5_000 + 250 - 1_200 - 2, 99, 21);
    let mut p = Payment { name: test_name(), key: test_key(), old, new: new.clone(), fee: 3, payee: d(40), amount: 1_200, r_out: bl(77),
                          folds: [(250, bl(5)), (0, bl(6))] };
    new.pay = p.pay_digest();
    p.new = new;
    p
}

fn fixup(mut p: Payment) -> Payment {
    p.new.pay = p.pay_digest();
    p
}

fn refused(p: &Payment, st: &[F]) -> bool {
    match leaf().prove(p, st) {
        Err(_) => true,
        Ok(proof) => leaf().verify(&proof, st).is_err(),
    }
}

#[test]
fn valid_payment_passes() {
    let p = good();
    let st = p.statement();
    let proof = leaf().prove(&p, &st).expect("prove");
    leaf().verify(&proof, &st).expect("verify");
}

#[test]
fn over_the_cap_fails() {
    let mut p = good();
    p.old.balance = 2 * CAP;
    p.amount = CAP + 1;
    p.new.balance = 2 * CAP + 250 - (CAP + 1) - 2;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn not_adding_up_fails() {
    let mut p = good();
    p.new.balance += 1;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn zero_output_fails() {
    let mut p = good();
    p.new.balance += p.amount;
    p.amount = 0;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn fee_credit_growing_fails() {
    let mut p = good();
    p.new.fee_credit = 150;
    p.new.balance -= 51;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn amount_out_of_range_fails() {
    let mut p = good();
    p.new.balance = (1u64 << 63) - 1;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn wrong_previous_head_fails() {
    let p = good();
    let mut other = p.old.clone();
    other.balance += 1_000;
    let mut st = p.statement();
    let od = other.digest();
    for (k, x) in od.iter().enumerate() {

        st[k * 4..k * 4 + 4].copy_from_slice(x.as_basis_coefficients_slice());
    }
    assert!(refused(&p, &st));
}

#[test]
fn skipped_index_fails() {
    let mut p = good();
    p.new.index += 1;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn earlier_epoch_fails() {
    let mut p = good();
    p.new.epoch = p.old.epoch - 1;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn proof_for_another_statement_fails() {
    let p = good();
    let proof = leaf().prove(&p, &p.statement()).unwrap();
    let mut q = good();
    q.amount += 1;
    q.new.balance -= 1;
    let q = fixup(q);
    assert!(leaf().verify(&proof, &q.statement()).is_err());
    let mut st = p.statement();
    st[16] = F::from_u64(2);
    assert!(leaf().verify(&proof, &st).is_err());
}

#[test]
fn fold_tag_with_another_key_fails() {
    let p0 = good();
    let st = p0.statement();
    let mut p = good();
    p.key = bl(9999);
    let p = fixup(p);
    assert!(refused(&p, &st));
    assert!(refused(&p, &p.statement()));
    assert_ne!(p.statement()[8..16], st[8..16]);
}

#[test]
fn fold_tag_is_fixed_by_note_and_key() {
    let a = good();
    let mut b = good();
    b.old = head(&a.new, a.new.balance, a.new.fee_credit, 31);
    b.new = head(&b.old, b.old.balance + 250 - 1_200 - 3, b.old.fee_credit, 41);
    let b = fixup(b);
    assert_eq!(a.fold_tags()[0], b.fold_tags()[0]);
    let proof = leaf().prove(&b, &b.statement()).expect("prove");
    leaf().verify(&proof, &b.statement()).expect("verify");
    assert_ne!(a.fold_tags()[0], a.fold_tags()[1]);
}

fn opening() -> Payment {
    let old = seed();
    let mut new = head(&old, 10_000 - 1_000 - 5, 1_000, 51);
    let mut p = Payment { name: test_name(), key: test_key(), old, new: new.clone(), fee: 5, payee: [EF::ZERO; 2],
                          amount: 0, r_out: bl(78), folds: [(10_000, bl(7)), (0, bl(8))] };
    new.pay = p.pay_digest();
    p.new = new;
    p
}

#[test]
fn opening_passes() {
    let p = opening();
    let st = p.statement();
    let proof = leaf().prove(&p, &st).expect("prove");
    leaf().verify(&proof, &st).expect("verify");
}

#[test]
fn opening_shape_off_the_seed_fails() {
    let mut p = opening();
    p.old = head(&seed(), 0, 0, 61);
    p.new = head(&p.old, 10_000 - 1_000 - 5, 1_000, 71);
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn opening_with_money_from_nothing_fails() {
    let mut p = opening();
    p.new.balance += 1;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn forged_opening_flag_off_the_seed_fails() {
    let mut p = opening();
    p.old = head(&seed(), 0, 0, 61);
    p.new = head(&p.old, 10_000 - 1_000 - 5, 1_000, 71);
    let p = fixup(p);
    let st = p.statement();
    let r = match leaf().prove_with_opening(&p, &st, true) {
        Err(_) => true,
        Ok(proof) => leaf().verify(&proof, &st).is_err(),
    };
    assert!(r);
    let q = opening();
    let sq = q.statement();
    let r0 = match leaf().prove_with_opening(&q, &sq, false) {
        Err(_) => true,
        Ok(proof) => leaf().verify(&proof, &sq).is_err(),
    };
    assert!(r0);
}

fn fold_only() -> Payment {
    let mut p = good();
    p.payee = [EF::ZERO; 2];
    p.amount = 0;
    p.new.balance = 5_000 + 250 - 2;
    fixup(p)
}

fn refused_flags(p: &Payment, st: &[F], opening: bool, z: bool) -> bool {
    match leaf().prove_with_flags(p, st, opening, z) {
        Err(_) => true,
        Ok(proof) => leaf().verify(&proof, st).is_err(),
    }
}

#[test]
fn fold_only_passes() {
    let p = fold_only();
    let st = p.statement();
    let proof = leaf().prove(&p, &st).expect("prove");
    leaf().verify(&proof, &st).expect("verify");
    let mut q = fold_only();
    q.folds[1] = (40, bl(66));
    q.new.balance += 40;
    let q = fixup(q);
    let proof = leaf().prove(&q, &q.statement()).expect("prove");
    leaf().verify(&proof, &q.statement()).expect("verify");
}

#[test]
fn fold_only_with_money_from_nothing_fails() {
    let mut p = fold_only();
    p.new.balance += 1;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn fold_only_fee_credit_rise_fails() {
    let mut p = fold_only();
    p.new.fee_credit = 150;
    p.new.balance -= 51;
    let p = fixup(p);
    assert!(refused(&p, &p.statement()));
}

#[test]
fn forged_no_output_flag_fails() {
    let p = good();
    assert!(refused_flags(&p, &p.statement(), false, true));
    let mut q = good();
    q.new.balance += q.amount;
    q.amount = 0;
    let q = fixup(q);
    assert!(refused_flags(&q, &q.statement(), false, true));
    let r = fold_only();
    assert!(refused_flags(&r, &r.statement(), false, false));
    let s = opening();
    assert!(refused_flags(&s, &s.statement(), true, true));
}
