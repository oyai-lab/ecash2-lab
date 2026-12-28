use std::time::Instant;

use ecash2_recursive::pq::*;
use ecash2_recursive::*;
use p3_recursion::artifact::PortableArtifactExport;

fn d(a: u64) -> Digest {
    [e(a), e(a + 1)]
}

fn med(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn payment(i: u64) -> Payment {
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

macro_rules! run {
    ($name:expr, $circuit:expr, $prepared:expr, $runs:expr) => {{
        let (mut tv, mut pv, mut ev, mut n) = (Vec::new(), Vec::new(), Vec::new(), 0usize);
        for i in 0..$runs as u64 {
            let p = payment(i);
            let st = p.statement();
            let t = Instant::now();
            let tr = leaf_traces(&$circuit, &p, &st, 280_000).unwrap();
            tv.push(t.elapsed().as_secs_f64() * 1e3);
            let t = Instant::now();
            let pr = $prepared.prove(&tr).unwrap();
            pv.push(t.elapsed().as_secs_f64() * 1e3);
            let t = Instant::now();
            let b = $prepared.verifier().encode_proof_artifact(&pr, p3_recursion::artifact::ArtifactLimits::default()).unwrap();
            ev.push(t.elapsed().as_secs_f64() * 1e3);
            n = b.len();
        }
        println!("{{\"setting\":\"{}\",\"runs\":{},\"traces_ms\":{:.1},\"prove_ms\":{:.1},\"encode_ms\":{:.1},\"bytes\":{},\"threads\":{},\"basis\":\"MEASURED\"}}",
                 $name, $runs, med(tv), med(pv), med(ev), n, std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1));
    }};
}

fn main() {
    let runs: usize = std::env::args().nth(1).and_then(|x| x.parse().ok()).unwrap_or(10);
    let which: String = std::env::args().nth(2).unwrap_or_else(|| "all".into());
    let (lb, q) = (LOG_BLOWUP, QUERIES);
    if which == "all" || which == "plain" {
        let (b, ex) = leaf_builder(280_000);
        let (c, pp) = (|| -> Result<_, String> { prepare_with!(Config, config_rate(lb, q, 0)?, b, &ex) })().unwrap();
        run!("plain", c, pp, runs);
    }
    if which == "all" || which == "plain256" {
        let (b, ex) = leaf_builder(280_000);
        let (c, pp) = (|| -> Result<_, String> { prepare_with!(Config, config_rate(lb, q, 0)?, b, &ex, hiding_min_height(q)) })().unwrap();
        run!("plain_min256", c, pp, runs);
    }
    if which == "all" || which == "hiding" {
        let (b, ex) = leaf_builder(280_000);
        let (c, pp) = prepare_hiding(hiding_config(lb, q, 0).unwrap(), b, &ex, q).unwrap();
        run!("hiding", c, pp, runs);
    }
    for (pl, al) in [(1usize, 1usize), (1, 2), (2, 2), (1, 4), (2, 8), (4, 8), (2, 16), (4, 16), (8, 16)] {
        if which != "all" && which != "pack" { break; }
        let (b, ex) = leaf_builder(280_000);
        let r = (|| -> Result<_, String> {
            prepare_with!(HConfig, hiding_config(lb, q, 0)?, b, &ex, hiding_min_height(q), pl, al)
        })();
        match r {
            Ok((c, pp)) => run!(format!("hiding_pack_{pl}_{al}"), c, pp, runs),
            Err(e) => println!("{{\"setting\":\"hiding_pack_{pl}_{al}\",\"error\":\"{e}\"}}"),
        }
    }
}
