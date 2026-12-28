use std::collections::HashMap;
use std::io::{BufRead, Write};

use ecash2_recursive::pq::{LOG_BLOWUP, POW, QUERIES};
use ecash2_recursive::hchain::*;
use ecash2_recursive::*;
use ecash2_recursive::pinfile;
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

fn payment(n: &[u64]) -> Result<Payment, String> {
    if n.len() != 107 {
        return Err(format!("a payment has 107 numbers, got {}", n.len()));
    }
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
    p.new.pay = p.pay_digest();
    Ok(p)
}

fn nums(t: &[&str]) -> Result<Vec<u64>, String> {
    t.iter().map(|x| x.parse::<u64>().map_err(|_| format!("not a number: {x}"))).collect()
}

fn felts(n: &[u64]) -> Result<Vec<F>, String> {
    if n.iter().any(|x| *x >= F::ORDER_U64) {
        return Err("field value out of range".into());
    }
    Ok(n.iter().map(|x| F::from_u64(*x)).collect())
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 || s.len() > 32 << 20 {
        return Err("bad hex".into());
    }
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|_| "bad hex".to_string())).collect()
}

fn st_handle(h: &str) -> Result<String, String> {
    if h.is_empty() || h.len() > 128 { return Err("a handle is one short word".into()); }
    Ok(h.to_string())
}

fn stage_num(s: Option<usize>) -> String {
    s.map(|i| i.to_string()).unwrap_or_else(|| "-1".into())
}

fn shown(sc: &HSelfChain, c: &HChainProof) -> Result<String, String> {
    let b = sc.encode(c)?;
    let s: Vec<String> = c.statement.iter().map(|x| x.as_canonical_u64().to_string()).collect();
    Ok(format!("{} {} {} {}", stage_num(c.stage), s.len(), s.join(" "), hex(&b)))
}

struct State {
    sc: Option<HSelfChain>,
    checker: HChainChecker,
    vb: Vec<Vec<u8>>,
    held: HashMap<String, HChainProof>,
}

impl State {
    fn sc(&self) -> Result<&HSelfChain, String> {
        self.sc.as_ref().ok_or_else(|| "checker only: this process has no prover (pinned from a pin file)".to_string())
    }
}

fn answer(st: &mut State, line: &str) -> String {
    let t: Vec<&str> = line.split_whitespace().collect();
    let r: Result<String, String> = match t.first().copied() {
        Some("verifiers") => {
            let hs: Vec<String> = st.vb.iter().map(|b| hex(b)).collect();
            Ok(format!("{} {}", hs.len(), hs.join(" ")))
        }
        Some(cmd @ ("open" | "next")) if t.len() == 109 => (|| {
            let h = t[1].to_string();
            let p = payment(&nums(&t[2..])?)?;
            let leaf = st.sc()?.prove_leaf(&p)?;
            let c = if cmd == "open" {
                st.sc()?.first(leaf)
            } else {
                let prev = st.held.get(&h).ok_or("no chain proof held for this account")?;
                st.sc()?.step(prev, &leaf)?
            };
            let out = shown(st.sc()?, &c)?;
            st.held.insert(h, c);
            Ok(out)
        })(),
        Some("open" | "next") => Err("open and next take a handle and 107 numbers".into()),
        Some("check") => (|| {
            if t.len() < 22 {
                return Err("check takes stage, count, seed 8, end 8, len, the statement and a proof".into());
            }
            let stage: i64 = t[1].parse().map_err(|_| "bad stage")?;
            let stage = if stage < 0 { None } else { Some(stage as usize) };
            let count: u64 = t[2].parse().map_err(|_| "bad count")?;
            let seed = felts(&nums(&t[3..11])?)?;
            let end = felts(&nums(&t[11..19])?)?;
            let len: usize = t[19].parse().map_err(|_| "bad length")?;
            if t.len() != 21 + len {
                return Err("statement length does not match".into());
            }
            let s = felts(&nums(&t[20..20 + len])?)?;
            st.checker.check(stage, &unhex(t[20 + len])?, &s, &seed, &end, count)?;
            Ok(String::new())
        })(),
        Some("pay") => (|| {
            let p = payment(&nums(&t[1..])?)?;
            let v: Vec<String> = p.new.pay.iter().flat_map(|x| {
                let c: &[F] = x.as_basis_coefficients_slice();
                c.iter().map(|y| y.as_canonical_u64().to_string()).collect::<Vec<_>>()
            }).collect();
            Ok(v.join(" "))
        })(),
        Some("save") if t.len() == 2 => (|| {
            let c = st.held.get(t[1]).ok_or("no chain proof held for this account")?;
            let b = postcard::to_allocvec(&*c.proof).map_err(|e| format!("save: {e}"))?;
            let s: Vec<String> = c.statement.iter().map(|x| x.as_canonical_u64().to_string()).collect();
            Ok(format!("{} {} {} {}", stage_num(c.stage), s.len(), s.join(" "), hex(&b)))
        })(),
        Some("load") => (|| {
            if t.len() < 23 {
                return Err("load takes a handle, stage, count, seed 8, end 8, len, the statement and a saved proof".into());
            }
            let h = st_handle(t[1])?;
            let stage: i64 = t[2].parse().map_err(|_| "bad stage")?;
            let stage = if stage < 0 { None } else { Some(stage as usize) };
            let count: u64 = t[3].parse().map_err(|_| "bad count")?;
            let seed = felts(&nums(&t[4..12])?)?;
            let end = felts(&nums(&t[12..20])?)?;
            let len: usize = t[20].parse().map_err(|_| "bad length")?;
            if t.len() != 22 + len {
                return Err("statement length does not match".into());
            }
            let statement = felts(&nums(&t[21..21 + len])?)?;
            let proof: HP = std::sync::Arc::new(postcard::from_bytes(&unhex(t[21 + len])?)
                .map_err(|e| format!("load: {e}"))?);
            let c = HChainProof { stage, proof, statement };
            st.sc()?.check(&c, &seed, &end, count)?;
            st.held.insert(h, c);
            Ok(String::new())
        })(),
        Some("drop") if t.len() == 2 => {
            st.held.remove(t[1]);
            Ok(String::new())
        }
        _ => Err("unknown request".into()),
    };
    match r {
        Ok(s) if s.is_empty() => "ok".into(),
        Ok(s) => format!("ok {s}"),
        Err(e) => format!("err {}", e.replace('\n', " ")),
    }
}

fn main() {
    let all: Vec<String> = std::env::args().collect();
    let pinned = all.iter().position(|x| x == "--pinned").map(|i| all.get(i + 1).expect("--pinned <file>").clone());
    let args: Vec<String> = match all.iter().position(|x| x == "--pinned") {
        Some(i) => all[..i].iter().chain(all[i + 2..].iter()).cloned().collect(),
        None => all.clone(),
    };
    let cap: u64 = args.get(1).and_then(|x| x.parse().ok()).expect("usage: hchainstep <cap> [queries]");
    let q: u32 = args.get(2).and_then(|x| x.parse().ok()).unwrap_or(QUERIES);
    let lb: u32 = std::env::var("ECASH2_HCHAIN_LOG_BLOWUP").ok().and_then(|x| x.parse().ok()).unwrap_or(LOG_BLOWUP);
    let head = pinfile::header("hchainstep", cap, q, lb);
    let mut st = if let Some(path) = pinned {
        let pin = pinfile::read(&path, &head).unwrap_or_else(|e| { eprintln!("hchainstep: {e}"); std::process::exit(2) });
        let checker = HChainChecker::pin(&pin.verifiers, &pin.rules).expect("pin");
        State { sc: None, checker, vb: pin.verifiers, held: HashMap::new() }
    } else {
        let sc = HSelfChain::setup(lb, q, POW, cap).expect("setup");
        let vb = sc.verifier_bytes().expect("verifier artifacts");
        let checker = HChainChecker::pin(&vb, &sc.stage_rules()).expect("pin");
        if let Ok(out) = std::env::var("ECASH2_CHAIN_PIN_OUT") {
            pinfile::write(&out, &head, &vb, &sc.stage_rules()).expect("pin file");
        }
        State { sc: Some(sc), checker, vb, held: HashMap::new() }
    };
    let stdin = std::io::stdin();
    let mut out = std::io::stdout().lock();
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        if line.trim() == "quit" {
            break;
        }
        let a = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| answer(&mut st, &line)))
            .unwrap_or_else(|_| "err panicked".into());
        if writeln!(out, "{a}").and_then(|_| out.flush()).is_err() {
            break;
        }
    }
}
