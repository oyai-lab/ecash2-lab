use std::sync::Arc;
use std::time::Instant;

use ecash2_recursive::chain::backend;
use ecash2_recursive::chain::Backend;
use ecash2_recursive::pq::{hiding_config, hiding_min_height, HConfig, PqStep};
use p3_circuit_prover::TablePacking;
use p3_recursion::{BatchOnly, TrustedPreparedAggregation};
type Merger = TrustedPreparedAggregation<'static, 'static, HConfig, HConfig, BatchOnly, BatchOnly, Backend, 4>;
use ecash2_recursive::*;
use p3_circuit_prover::{BatchStarkProof, CircuitVerifier};
use p3_recursion::artifact::{ArtifactLimits, PortableArtifactExport};
use p3_field::PrimeCharacteristicRing;
use p3_recursion::{ProveNextLayerParams, TrustedPreparedInput as I, TrustedPreparedSource as S};

fn d(a: u64) -> Digest { [e(a), e(a + 1)] }

fn pay(old: &Head, amount: u64, r: u64) -> Payment {
    let new = Head { index: old.index + 1, epoch: old.epoch, balance: old.balance - amount,
                     r_balance: bl(r), fee_credit: old.fee_credit - 1, r_fee_credit: bl(r + 1), ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old: old.clone(), new, fee: 1, payee: d(40 + r), amount,
                          r_out: bl(r + 2), folds: [(0, bl(r + 3)), (0, bl(r + 4))] };
    p.new.pay = p.pay_digest();
    p
}

type P = Arc<BatchStarkProof<HConfig>>;

fn vk_of(v: &CircuitVerifier<HConfig>) -> Vec<F> {
    let c = &v.common_data().preprocessed.as_ref().expect("preprocessed").commitment;
    c.roots().iter().flat_map(|r| r.iter().copied()).collect()
}

fn refused<T, E: std::fmt::Debug>(r: std::thread::Result<Result<T, E>>) -> bool {
    !matches!(r, Ok(Ok(_)))
}

fn main() {
    #[cfg(feature = "prof")]
    if std::env::var_os("ECASH2_PROF").is_some() {
        tracing_subscriber::fmt().with_span_events(tracing_subscriber::fmt::format::FmtSpan::CLOSE)
            .with_max_level(tracing_subscriber::filter::LevelFilter::DEBUG).with_ansi(false).with_writer(std::io::stderr).init();
    }
    let a: Vec<String> = std::env::args().collect();
    let steps: usize = a.get(1).and_then(|x| x.parse().ok()).unwrap_or(4);
    let q: u32 = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(8);
    let pow: u32 = a.get(3).and_then(|x| x.parse().ok()).unwrap_or(0);
    let lb: u32 = a.get(4).and_then(|x| x.parse().ok()).unwrap_or(2);
    let cfg = || hiding_config(lb, q, pow).unwrap();
    let params = || ProveNextLayerParams { table_packing: TablePacking::new(1, 4).with_min_trace_height(hiding_min_height(q)), ..ProveNextLayerParams::default() };
    let limits = ArtifactLimits::default();
    let leaf = PqStep::with(lb, q, pow, 1_000_000_00).unwrap();
    let lver = leaf.prepared.verifier();
    let mut head = Head { account: test_account(), beacon: d(9), index: 0, epoch: 3, balance: 1_000_000, r_balance: bl(1),
                          fee_credit: 1_000, r_fee_credit: bl(2), pay: [EF::ZERO; 2] };
    let n = steps + 12;
    let mut leaves: Vec<(P, Vec<F>)> = vec![];
    for i in 0..n {
        let p = pay(&head, 100 + i as u64, 1000 + 10 * i as u64);
        let st = p.statement();
        leaves.push((Arc::new(leaf.prove(&p, &st).unwrap()), st));
        head = p.new.clone();
    }
    let other = {
        let mut h = head.clone();
        h.beacon = d(77);
        let p = pay(&h, 5, 9000);
        let st = p.statement();
        (Arc::new(leaf.prove(&p, &st).unwrap()), st)
    };
    let next_stmt = |l: &[F], r: &[F], vk: &[F]| -> Vec<F> {
        let mut s = l[..8].to_vec();
        s.extend_from_slice(&r[8..16]);
        s.push(l[16] + r[16]);
        s.extend_from_slice(vk);
        s
    };
    let mut used;
    let t = Instant::now();
    let b0 = Merger::ecash2_new_chain(
        S::BatchStark { verifier: lver.clone(), proof: &leaves[0].0, statement: &leaves[0].1 },
        S::BatchStark { verifier: lver.clone(), proof: &leaves[1].0, statement: &leaves[1].1 },
        cfg(), backend(), params(), layout(), None).expect("B0");
    let out = b0.ecash2_prove_chain(None, I::BatchStark { proof: &leaves[0].0, statement: &leaves[0].1 },
                                    I::BatchStark { proof: &leaves[1].0, statement: &leaves[1].1 }, false, &[]).expect("B0 prove");
    let vk_len = b0.ecash2_info().unwrap().vk_len;
    let mut st = next_stmt(&leaves[0].1, &leaves[1].1, &vec![F::ZERO; vk_len]);
    let mut ver = b0.verifier();
    ver.verify(&out.0, &st).expect("B0 verify");
    let mut cur: P = Arc::new(out.0);
    used = 2;
    println!("{{\"what\":\"tower\",\"j\":0,\"degree_bits\":{:?},\"s\":{:.2},\"vk_len\":{vk_len}}}", cur.proof.degree_bits, t.elapsed().as_secs_f64());
    let mut tower = 0usize;
    loop {
        let t = Instant::now();
        let r = &leaves[used];
        let m = Merger::ecash2_new_chain(
            S::BatchStark { verifier: ver.clone(), proof: &cur, statement: &st },
            S::BatchStark { verifier: lver.clone(), proof: &r.0, statement: &r.1 },
            cfg(), backend(), params(), layout(), None).expect("T");
        let o = m.ecash2_prove_chain(None, I::BatchStark { proof: &cur, statement: &st },
                                     I::BatchStark { proof: &r.0, statement: &r.1 }, false, &[]).expect("T prove");
        let st2 = next_stmt(&st, &r.1, &vec![F::ZERO; vk_len]);
        let v2 = m.verifier();
        v2.verify(&o.0, &st2).expect("T verify");
        tower += 1;
        used += 1;
        let same = o.0.proof.degree_bits == cur.proof.degree_bits;
        println!("{{\"what\":\"tower\",\"j\":{tower},\"degree_bits\":{:?},\"same_as_previous\":{same},\"s\":{:.2}}}",
                 o.0.proof.degree_bits, t.elapsed().as_secs_f64());
        cur = Arc::new(o.0);
        st = st2;
        ver = v2;
        if same || tower >= 5 { break; }
    }
    let mut claim = vec![F::ZERO; vk_len];
    let mut g_n = 0usize;
    let (s_m, s_ver, vk_s, mut sc, ver, tower_proof) = loop {
        g_n += 1;
        let vk_b = vk_of(&ver);
        let t = Instant::now();
        let r = leaves[used].clone();
        let m = Merger::ecash2_new_chain(
            S::BatchStark { verifier: ver.clone(), proof: &cur, statement: &st },
            S::BatchStark { verifier: lver.clone(), proof: &r.0, statement: &r.1 },
            cfg(), backend(), params(), layout(), Some((vk_b.clone(), claim.clone()))).expect("S_g");
        let sv = m.verifier();
        let vk_g = vk_of(&sv);
        let setup = t.elapsed().as_secs_f64();
        let t = Instant::now();
        let o = m.ecash2_prove_chain(Some(ver.clone()), I::BatchStark { proof: &cur, statement: &st },
                                     I::BatchStark { proof: &r.0, statement: &r.1 }, true, &vk_g).expect("S_g over base (f=1)");
        let prove_ms = t.elapsed().as_secs_f64() * 1e3;
        let st1 = next_stmt(&st, &r.1, &vk_g);
        let ok1 = st1[17..] == vk_g[..] && sv.verify(&o.0, &st1).is_ok();
        println!("{{\"what\":\"S_g step\",\"g_n\":{g_n},\"f\":1,\"count\":{},\"setup_s\":{setup:.2},\"degree_bits\":{:?},\"rows\":{:?},\"base_rows\":{:?},\"prove_ms\":{prove_ms:.0},\"checks\":{ok1}}}",
                 st1[16], o.0.proof.degree_bits, o.0.rows, cur.rows);
        assert!(ok1, "S_g over its base must check");
        used += 1;
        let p1: P = Arc::new(o.0);
        let r2 = leaves[used].clone();
        let t = Instant::now();
        let res = m.ecash2_prove_chain(Some(sv.clone()), I::BatchStark { proof: &p1, statement: &st1 },
                                       I::BatchStark { proof: &r2.0, statement: &r2.1 }, false, &vk_g);
        let prove_ms = t.elapsed().as_secs_f64() * 1e3;
        match res {
            Ok(o2) => {
                let st2 = next_stmt(&st1, &r2.1, &vk_g);
                let ok = st2[17..] == vk_g[..] && sv.verify(&o2.0, &st2).is_ok();
                println!("{{\"what\":\"S_g step\",\"g_n\":{g_n},\"f\":0,\"count\":{},\"prove_ms\":{prove_ms:.0},\"checks\":{ok},\"self_verifying\":true}}", st2[16]);
                assert!(ok);
                used += 1;
                break (m, sv, vk_g, (Arc::new(o2.0), st2), ver.clone(), (cur.clone(), st.clone()));
            }
            Err(e) => {
                println!("{{\"what\":\"S_g step\",\"g_n\":{g_n},\"f\":0,\"self_verifying\":false,\"why\":\"{}\"}}", format!("{e:?}").replace('"', "'"));
                if g_n >= 5 { std::process::exit(2); }
                claim = vk_g.clone();
                cur = p1;
                st = st1;
                ver = sv;
            }
        }
    };
    let check = |p: &BatchStarkProof<HConfig>, s: &[F]| -> bool { s[17..] == vk_s[..] && s_ver.verify(p, s).is_ok() };
    for k in 0..steps {
        let r = leaves[used].clone();
        let t = Instant::now();
        let res = s_m.ecash2_prove_chain(Some(s_ver.clone()), I::BatchStark { proof: &sc.0, statement: &sc.1 },
                                         I::BatchStark { proof: &r.0, statement: &r.1 }, false, &vk_s);
        let prove_ms = t.elapsed().as_secs_f64() * 1e3;
        match res {
            Ok(o) => {
                let st2 = next_stmt(&sc.1, &r.1, &vk_s);
                let t = Instant::now();
                let ok = check(&o.0, &st2);
                let check_ms = t.elapsed().as_secs_f64() * 1e3;
                let bytes = s_ver.encode_proof_artifact(&o.0, limits).map(|b| b.len()).unwrap_or(0);
                println!("{{\"what\":\"S step\",\"f\":0,\"k\":{k},\"count\":{},\"degree_bits\":{:?},\"prove_ms\":{prove_ms:.0},\"check_ms\":{check_ms:.1},\"bytes\":{bytes},\"checks\":{ok},\"queries\":{q},\"pow\":{pow},\"log_blowup\":{lb},\"hiding\":true,\"basis\":\"MEASURED, 2 cores\"}}",
                         st2[16], o.0.proof.degree_bits);
                assert!(ok);
                sc = (Arc::new(o.0), st2);
                used += 1;
            }
            Err(e) => {
                println!("{{\"what\":\"S step\",\"f\":0,\"k\":{k},\"error\":\"{}\"}}", format!("{e:?}").replace('"', "'"));
                std::process::exit(2);
            }
        }
    }
    let r = leaves[used].clone();
    let try_prove = |lv: CircuitVerifier<HConfig>, l: &(P, Vec<F>), rr: &(P, Vec<F>), f: bool, vk: &[F]| {
        let l = l.clone(); let rr = rr.clone(); let vk = vk.to_vec();
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let o = s_m.ecash2_prove_chain(Some(lv), I::BatchStark { proof: &l.0, statement: &l.1 },
                                           I::BatchStark { proof: &rr.0, statement: &rr.1 }, f, &vk)?;
            let st2 = next_stmt(&l.1, &rr.1, &vk_s);
            let mut st_claim = next_stmt(&l.1, &rr.1, &vk);
            if st_claim.len() != st2.len() { st_claim = st2; }
            if check(&o.0, &st_claim) { Ok(()) } else { Err(p3_recursion::VerificationError::InvalidProofShape("checker refused".into())) }
        }))
    };
    let mut wrong_vk = vk_s.clone();
    wrong_vk[0] += F::ONE;
    let mut forged_st = sc.1.clone();
    forged_st[0] += F::ONE;
    let cases: Vec<(&str, bool)> = vec![
        ("out.VK not S's commitment", refused(try_prove(s_ver.clone(), &sc, &r, false, &wrong_vk))),
        ("f = 0 over the base (left is T, posing as S)", refused(try_prove(ver.clone(), &tower_proof, &r, false, &vk_s))),
        ("f = 1 over S (S posing as the base)", refused(try_prove(s_ver.clone(), &sc, &r, true, &vk_s))),
        ("a skipped head (right leaf does not start at left end)", refused(try_prove(s_ver.clone(), &sc, &leaves[used + 1].clone(), false, &vk_s))),
        ("the leaf of another account", refused(try_prove(s_ver.clone(), &sc, &other, false, &vk_s))),
        ("forged inner proof (S proof offered for another start)", refused(try_prove(s_ver.clone(), &(sc.0.clone(), forged_st.clone()), &r, false, &vk_s))),
        ("statement with a wrong count", {
            let mut s2 = sc.1.clone(); s2[16] += F::ONE; !check(&sc.0, &s2)
        }),
        ("statement with a wrong seed", {
            let mut s2 = sc.1.clone(); s2[0] += F::ONE; !check(&sc.0, &s2)
        }),
    ];
    let mut all = true;
    for (name, ok) in &cases {
        println!("{{\"what\":\"fault\",\"case\":\"{name}\",\"refused\":{ok}}}");
        all &= *ok;
    }
    println!("{{\"what\":\"summary\",\"faults_refused\":{all},\"steps\":{steps}}}");
    if !all { std::process::exit(1); }
}
