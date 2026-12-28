use std::time::Instant;

use ecash2_recursive::pq::*;
use ecash2_recursive::*;

fn d(a: u64) -> Digest {
    [e(a), e(a + 1)]
}

fn pct(v: &mut [f64], p: f64) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[((v.len() as f64 - 1.0) * p).round() as usize]
}

fn pay(i: u64) -> Payment {
    let old = Head { account: test_account(), beacon: d(9), index: i, epoch: 3, balance: 50_000, r_balance: bl(11 + i),
                     fee_credit: 100, r_fee_credit: bl(12 + i), pay: [EF::ZERO; 2] };
    let amount = 1_000 + i * 37;
    let new = Head { index: i + 1, balance: 50_000 + 250 - amount - 2, r_balance: bl(21 + i), fee_credit: 99,
                     r_fee_credit: bl(22 + i), ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old, new, fee: 3, payee: d(40 + i), amount, r_out: bl(77 + i),
                          folds: [(250, bl(5 + i)), (0, bl(6 + i))] };
    p.new.pay = p.pay_digest();
    p
}

struct Arm { name: &'static str, setup: f64, pv: Vec<f64>, cv: Vec<f64>, bytes: usize, refused: bool }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let runs: usize = a.get(1).and_then(|x| x.parse().ok()).unwrap_or(30);
    let q: u32 = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(QUERIES);
    let lb: u32 = a.get(3).and_then(|x| x.parse().ok()).unwrap_or(LOG_BLOWUP);
    let which = a.get(4).cloned().unwrap_or("p2".into());
    let cap = 280_000;
    let mk = |name| Arm { name, setup: 0.0, pv: vec![], cv: vec![], bytes: 0, refused: true };
    let (mut p2, mut b3) = (mk("p2_poseidon2"), mk("b3_blake3"));
    let t0 = Instant::now();
    let s2 = if which != "b3" { Some(PqStep::with(lb, q, 0, cap).unwrap()) } else { None };
    p2.setup = t0.elapsed().as_secs_f64() * 1e3;
    let c2 = s2.as_ref().map(|s| PqChecker::pin(&s.verifier_bytes().unwrap()).unwrap());
    let t0 = Instant::now();
    let s3 = if which != "p2" { Some(PqStepB3::with(lb, q, 0, cap).unwrap()) } else { None };
    b3.setup = t0.elapsed().as_secs_f64() * 1e3;
    for i in 0..runs as u64 {
        let p = pay(i);
        let st = p.statement();
        let wrong = pay(i + 1000).statement();
        for k in 0..2 {
            let first_b3 = (i % 2 == 1) == (k == 0);
            if !first_b3 { if let (Some(s), Some(c)) = (&s2, &c2) {
                let t = Instant::now();
                let b = s.encode(&s.prove(&p, &st).unwrap()).unwrap();
                p2.pv.push(t.elapsed().as_secs_f64() * 1e3);
                let t = Instant::now();
                c.check(&b, &st).unwrap();
                p2.cv.push(t.elapsed().as_secs_f64() * 1e3);
                p2.bytes = b.len();
                if c.check(&b, &wrong).is_ok() { p2.refused = false; }
            } } else if let Some(s) = &s3 {
                let t = Instant::now();
                let b = s.encode(&s.prove(&p, &st).unwrap()).unwrap();
                b3.pv.push(t.elapsed().as_secs_f64() * 1e3);
                let t = Instant::now();
                s.check(&b, &st).unwrap();
                b3.cv.push(t.elapsed().as_secs_f64() * 1e3);
                b3.bytes = b.len();
                if s.check(&b, &wrong).is_ok() { b3.refused = false; }
            }
        }
    }
    let (proven, conj) = fri_bits(lb, q, 0);
    for arm in [&mut p2, &mut b3] {
        if arm.pv.is_empty() { continue; }
        let (pv, cv) = (&mut arm.pv, &mut arm.cv);
        println!(
            "{{\"what\":\"pq_step hiding (salted FRI)\",\"suite\":\"{}\",\"log_blowup\":{lb},\"queries\":{q},\"pow\":0,\"bits_proven\":{proven},\"bits_conj\":{conj},\"runs\":{runs},\"setup_ms\":{:.0},\"prove_ms_median\":{:.1},\"prove_ms_p90\":{:.1},\"prove_ms_p99\":{:.1},\"check_ms_median\":{:.2},\"check_ms_p99\":{:.2},\"proof_bytes\":{},\"wrong_statement_refused\":{},\"threads\":\"{}\",\"basis\":\"MEASURED, 2 cores\"}}",
            arm.name, arm.setup, pct(&mut pv.clone(), 0.5), pct(&mut pv.clone(), 0.9), pct(pv, 0.99),
            pct(&mut cv.clone(), 0.5), pct(cv, 0.99), arm.bytes, arm.refused,
            std::env::var("RAYON_NUM_THREADS").unwrap_or("default".into())
        );
    }
}
