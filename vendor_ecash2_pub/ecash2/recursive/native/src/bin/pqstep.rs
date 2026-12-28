use std::io::{BufRead, Write};

use ecash2_recursive::pq::*;
use ecash2_recursive::*;
use p3_field::PrimeField64;

fn ef8(v: &[u64]) -> Result<[EF; 2], String> {
    let mut out = [EF::ZERO; 2];
    for k in 0..2 {
        let mut c = [F::ZERO; 4];
        for i in 0..4 {
            let x = v[k * 4 + i];
            if x >= F::ORDER_U64 {
                return Err("field value out of range".into());
            }
            c[i] = F::from_u64(x);
        }
        out[k] = EF::from_basis_coefficients_slice(&c).unwrap();
    }
    Ok(out)
}

fn tier_rule(spec: &str) -> Result<TierRule, String> {
    if spec == "lab" {
        return Ok(TierRule::lab());
    }
    let parts: Vec<&str> = spec.split(':').collect();
    if parts.len() != 5 {
        return Err("tier=<lo>-<hi>,..:<floor>:<num>:<den>:<bits>".into());
    }
    let num = |x: &str| x.parse::<u64>().map_err(|_| format!("not a number: {x}"));
    let mut bands = Vec::new();
    for b in parts[0].split(',') {
        let (lo, hi) = b.split_once('-').ok_or("a band is <lo>-<hi>")?;
        bands.push((num(lo)?, num(hi)?));
    }
    let bits = num(parts[4])?;
    if bits == 0 || bits > 40 {
        return Err("bits outside [1, 40]".into());
    }
    let r = TierRule::new(&bands, num(parts[1])?, num(parts[2])?, num(parts[3])?, bits as u32);
    r.check()?;
    Ok(r)
}

fn split_tier(n: &[u64], base: usize, tiers: Option<u64>) -> Result<(Vec<u64>, u64), String> {
    let want = base + tiers.is_some() as usize;
    if n.len() != want {
        return Err(format!("this request takes {want} numbers, got {}", n.len()));
    }
    match tiers {
        Some(k) if n[base] > k => Err(format!("tier {} outside the rule (0 to {k})", n[base])),
        Some(_) => Ok((n[..base].to_vec(), n[base])),
        None => Ok((n.to_vec(), 0)),
    }
}

fn payment_tier(n: &[u64], tiers: Option<u64>) -> Result<(Payment, u64), String> {
    let tiered = tiers.is_some();
    let (n, tier) = split_tier(n, 107, tiers)?;
    let n = &n[..];
    let mut i = 0;
    let mut take = |k: usize| {
        let s = &n[i..i + k];
        i += k;
        s.to_vec()
    };
    let name = ef8(&take(8))?;
    let key = ef8(&take(8))?;
    let account = account_of(name, key);
    let beacon = ef8(&take(8))?;
    let index = take(1)[0];
    let epoch_old = take(1)[0];
    let bal_old = take(1)[0];
    let r_bal_old = ef8(&take(8))?;
    let fc_old = take(1)[0];
    let r_fc_old = ef8(&take(8))?;
    let pay_old = ef8(&take(8))?;
    let epoch_new = take(1)[0];
    let bal_new = take(1)[0];
    let r_bal_new = ef8(&take(8))?;
    let fc_new = take(1)[0];
    let r_fc_new = ef8(&take(8))?;
    let fee = take(1)[0];
    let payee = ef8(&take(8))?;
    let amount = take(1)[0];
    let r_out = ef8(&take(8))?;
    let f0 = take(1)[0];
    let r_f0 = ef8(&take(8))?;
    let f1 = take(1)[0];
    let r_f1 = ef8(&take(8))?;
    for v in [index, epoch_old, bal_old, fc_old, epoch_new, bal_new, fc_new, fee, amount, f0, f1] {
        if v >= 1u64 << 63 {
            return Err("an integer outside [0, 2**63)".into());
        }
    }
    let old = Head { account, beacon, index, epoch: epoch_old, balance: bal_old, r_balance: r_bal_old,
                     fee_credit: fc_old, r_fee_credit: r_fc_old, pay: pay_old };
    let new = Head { index: index + 1, epoch: epoch_new, balance: bal_new, r_balance: r_bal_new, fee_credit: fc_new,
                     r_fee_credit: r_fc_new, ..old.clone() };
    let mut p = Payment { name, key, old, new, fee, payee, amount, r_out, folds: [(f0, r_f0), (f1, r_f1)] };
    p.new.pay = if tiered { p.pay_digest_tier(tier) } else { p.pay_digest() };
    Ok((p, tier))
}

fn flat(d: &Digest) -> Vec<u64> {
    d.iter().flat_map(|x| {
        let c: &[F] = x.as_basis_coefficients_slice();
        c.iter().map(|y| y.as_canonical_u64()).collect::<Vec<_>>()
    }).collect()
}

fn nums(t: &[&str]) -> Result<Vec<u64>, String> {
    t.iter().map(|x| x.parse::<u64>().map_err(|_| format!("not a number: {x}"))).collect()
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 || s.len() > 16 << 20 {
        return Err("bad hex".into());
    }
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|_| "bad hex".to_string())).collect()
}

fn statement_of(n: &[u64]) -> Result<Vec<F>, String> {
    if n.len() != 17 || n.iter().any(|x| *x >= F::ORDER_U64) {
        return Err("statement must have 17 field values".into());
    }
    Ok(n.iter().map(|x| F::from_u64(*x)).collect())
}

enum Suite {
    P2 { step: PqStep, checker: PqChecker, vb: Vec<u8> },
    B3(PqStepB3),
}

impl Suite {
    fn tiers(&self) -> Option<u64> {
        let rule = match self {
            Suite::P2 { step, .. } => &step.rule,
            Suite::B3(step) => &step.rule,
        };
        rule.as_ref().map(|r| r.rows.len() as u64)
    }
    fn verifier(&self) -> Vec<u8> {
        match self {
            Suite::P2 { vb, .. } => vb.clone(),
            Suite::B3(step) if step.rule.is_some() => b"ecash2 pq_step b3 tier v1".to_vec(),
            Suite::B3(_) => b"ecash2 pq_step b3 v1".to_vec(),
        }
    }
    fn prove(&self, p: &Payment, st: &[F], tier: u64) -> Result<Vec<u8>, String> {
        match self {
            Suite::P2 { step, .. } => step.encode(&step.prove_tier(p, st, tier)?),
            Suite::B3(step) => step.encode(&step.prove_tier(p, st, tier)?),
        }
    }
    fn check(&self, proof: &[u8], st: &[F]) -> Result<(), String> {
        match self {
            Suite::P2 { checker, .. } => checker.check(proof, st),
            Suite::B3(step) => step.check(proof, st),
        }
    }
}

fn answer(suite: &Suite, line: &str) -> String {
    let t: Vec<&str> = line.split_whitespace().collect();
    let tiers = suite.tiers();
    let tiered = tiers.is_some();
    let r: Result<String, String> = match t.first().copied() {
        Some("verifier") => Ok(hex(&suite.verifier())),
        Some("prove") => (|| {
            let (p, tier) = payment_tier(&nums(&t[1..])?, tiers)?;
            let st = p.statement();
            let b = suite.prove(&p, &st, tier)?;
            let s: Vec<String> = st.iter().map(|x| x.as_canonical_u64().to_string()).collect();
            Ok(format!("{} {}", s.join(" "), hex(&b)))
        })(),
        Some("statement") => (|| {
            let (p, _) = payment_tier(&nums(&t[1..])?, tiers)?;
            let mut s: Vec<String> = p.statement().iter().map(|x| x.as_canonical_u64().to_string()).collect();
            let fs = p.fold_notes();
            let ts = p.fold_tags();
            for d in [p.new.pay, p.new.bal_c(), p.new.fc_c(), p.out_note(), fs[0], fs[1], ts[0], ts[1]] {
                s.extend(flat(&d).iter().map(|y| y.to_string()));
            }
            Ok(s.join(" "))
        })(),
        Some("opendigest") => (|| {
            let n = nums(&t[1..])?;
            if n.len() != 20 || n[16..].iter().any(|v| *v >= 1u64 << 63) {
                return Err("opendigest takes 20 numbers, integers in [0, 2**63)".into());
            }
            let z = [EF::ZERO; 2];
            let h = Head { account: ef8(&n[0..8])?, beacon: ef8(&n[8..16])?, index: n[16], epoch: n[17],
                           balance: n[18], r_balance: z, fee_credit: n[19], r_fee_credit: z, pay: z };
            Ok(flat(&h.digest()).iter().map(|y| y.to_string()).collect::<Vec<_>>().join(" "))
        })(),
        Some("opennew") => (|| {
            let (n, tier) = split_tier(&nums(&t[1..])?, 88, tiers)?;
            if [16, 17, 18, 27, 36, 45, 54, 63].iter().any(|i| n[*i] >= 1u64 << 63) {
                return Err("an integer outside [0, 2**63)".into());
            }
            let h = Head { account: ef8(&n[0..8])?, beacon: ef8(&n[8..16])?, index: n[16], epoch: n[17],
                           balance: n[18], r_balance: ef8(&n[19..27])?, fee_credit: n[27],
                           r_fee_credit: ef8(&n[28..36])?, pay: [EF::ZERO; 2] };
            let mut p = Payment { name: [EF::ZERO; 2], key: [EF::ZERO; 2], old: h.clone(), new: h, fee: n[36],
                                  payee: ef8(&n[37..45])?, amount: n[45], r_out: ef8(&n[46..54])?,
                                  folds: [(n[54], ef8(&n[55..63])?), (n[63], ef8(&n[64..72])?)] };
            let tags = [ef8(&n[72..80])?, ef8(&n[80..88])?];
            p.new.pay = if tiered { pay_native_tier(p.fee, p.out_note(), p.fold_notes(), tags, tier) }
                        else { pay_native(p.fee, p.out_note(), p.fold_notes(), tags) };
            Ok(flat(&p.new.digest()).iter().map(|y| y.to_string()).collect::<Vec<_>>().join(" "))
        })(),
        Some("headdigest") => (|| {
            let (n, tier) = split_tier(&nums(&t[1..])?, 75, tiers)?;
            let account = ef8(&n[0..8])?;
            let beacon = ef8(&n[8..16])?;
            let (index, epoch) = (n[16], n[17]);
            let bal_c = ef8(&n[18..26])?;
            let fc_c = ef8(&n[26..34])?;
            let fee = n[34];
            let out = ef8(&n[35..43])?;
            let f0 = ef8(&n[43..51])?;
            let f1 = ef8(&n[51..59])?;
            if index >= 1u64 << 63 || epoch >= 1u64 << 63 || fee >= 1u64 << 63 {
                return Err("an integer outside [0, 2**63)".into());
            }
            let tags = [ef8(&n[59..67])?, ef8(&n[67..75])?];
            let pay = if tiered { pay_native_tier(fee, out, [f0, f1], tags, tier) } else { pay_native(fee, out, [f0, f1], tags) };
            let d = hash_native(TAG_HEAD, &[account[0], account[1], beacon[0], beacon[1], e(index), e(epoch),
                                           bal_c[0], bal_c[1], fc_c[0], fc_c[1], pay[0], pay[1]]);
            Ok(flat(&d).iter().map(|y| y.to_string()).collect::<Vec<_>>().join(" "))
        })(),
        Some("note") => (|| {
            let n = nums(&t[1..])?;
            if n.len() != 17 || n[8] >= 1u64 << 63 {
                return Err("note takes 17 numbers: payee 8, an amount in [0, 2**63), blinder 8".into());
            }
            Ok(flat(&note_native(ef8(&n[0..8])?, n[8], ef8(&n[9..17])?)).iter().map(|y| y.to_string()).collect::<Vec<_>>().join(" "))
        })(),
        Some("accountkc") => (|| {
            let n = nums(&t[1..])?;
            if n.len() != 16 {
                return Err("accountkc takes 16 numbers: name 8, key commitment 8".into());
            }
            Ok(flat(&account_kc(ef8(&n[0..8])?, ef8(&n[8..16])?)).iter().map(|y| y.to_string()).collect::<Vec<_>>().join(" "))
        })(),
        Some("keyc") => (|| {
            let n = nums(&t[1..])?;
            if n.len() != 8 {
                return Err("keyc takes 8 numbers".into());
            }
            Ok(flat(&key_c(ef8(&n)?)).iter().map(|y| y.to_string()).collect::<Vec<_>>().join(" "))
        })(),
        Some("check") if t.len() == 19 => (|| {
            let st = statement_of(&nums(&t[1..18])?)?;
            suite.check(&unhex(t[18])?, &st)?;
            Ok(String::new())
        })(),
        Some("check") => Err("check takes 17 numbers and a proof".into()),
        _ => Err("unknown request".into()),
    };
    match r {
        Ok(s) if s.is_empty() => "ok".into(),
        Ok(s) => format!("ok {s}"),
        Err(e) => format!("err {}", e.replace('\n', " ")),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cap: u64 = args.get(1).and_then(|x| x.parse().ok()).expect("usage: pqstep <cap> [queries]");
    let q: u32 = args.get(2).and_then(|x| x.parse().ok()).filter(|q| *q > 0).unwrap_or(QUERIES);
    let rule = match args.get(4) {
        None => None,
        Some(a) => Some(tier_rule(a.strip_prefix("tier=").expect("fourth argument: tier=...")).expect("tier rule")),
    };
    let suite = match args.get(3).map(|s| s.as_str()).unwrap_or("p2") {
        "p2" => {
            let step = PqStep::with_rule(LOG_BLOWUP, q, POW, cap, rule).expect("setup");
            let vb = step.verifier_bytes().expect("verifier artifact");
            let checker = PqChecker::pin(&vb).expect("pin");
            Suite::P2 { step, checker, vb }
        }
        "b3" => Suite::B3(PqStepB3::with_rule(LOG_BLOWUP, q, POW, cap, rule).expect("setup")),
        other => panic!("unknown suite {other}: p2 or b3"),
    };
    let stdin = std::io::stdin();
    let mut out = std::io::stdout().lock();
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        if line.trim() == "quit" {
            break;
        }
        let a = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| answer(&suite, &line)))
            .unwrap_or_else(|_| "err panicked".into());
        if writeln!(out, "{a}").and_then(|_| out.flush()).is_err() {
            break;
        }
    }
}
