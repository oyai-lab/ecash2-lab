use ecash2_recursive::chain::{backend, Merger};
use ecash2_recursive::*;
use p3_recursion::artifact::{ArtifactLimits, PortableArtifactExport};
use p3_recursion::{ProveNextLayerParams, TrustedPreparedInput, TrustedPreparedSource};
use std::time::Instant;

fn d(a: u64) -> Digest { [e(a), e(a + 1)] }

fn pay(old: &Head, amount: u64, r: u64) -> Payment {
    let new = Head { index: old.index + 1, epoch: old.epoch, balance: old.balance - amount,
                     r_balance: bl(r), fee_credit: old.fee_credit - 1, r_fee_credit: bl(r + 1), ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old: old.clone(), new, fee: 1, payee: d(40 + r), amount,
                          r_out: bl(r + 2), folds: [(0, bl(r + 3)), (0, bl(r + 4))] };
    p.new.pay = p.pay_digest();
    p
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let depth: usize = a.get(1).and_then(|x| x.parse().ok()).unwrap_or(5);
    let q: u32 = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(8);
    let pow: u32 = a.get(3).and_then(|x| x.parse().ok()).unwrap_or(0);
    let lb: u32 = a.get(4).and_then(|x| x.parse().ok()).unwrap_or(2);
    let limits = ArtifactLimits::default();
    let leaf = build_leaf(config_rate(lb, q, pow).unwrap(), 1_000_000_00).unwrap();
    let lver = leaf.prepared.verifier();
    let mut head = Head { account: test_account(), beacon: d(9), index: 0, epoch: 3, balance: 1_000_000, r_balance: bl(1),
                          fee_credit: 1_000, r_fee_credit: bl(2), pay: [EF::ZERO; 2] };
    let mut leaves = vec![];
    for i in 0..=depth {
        let p = pay(&head, 100 + i as u64, 1000 + 10 * i as u64);
        let st = p.statement();
        let pr = leaf.prove(&p, &st).unwrap();
        head = p.new.clone();
        leaves.push((std::sync::Arc::new(pr), st));
    }
    let l0 = &leaves[0];
    println!("{{\"what\":\"leaf\",\"degree_bits\":{:?},\"rows\":{:?},\"bytes\":{}}}", l0.0.proof.degree_bits, l0.0.rows,
             lver.encode_proof_artifact(&l0.0, limits).map(|b| b.len()).unwrap_or(0));
    let mut cur = (l0.0.clone(), l0.1.clone(), lver.clone());
    let mut prev_bits: Option<Vec<usize>> = None;
    for j in 1..=depth {
        let r = &leaves[j];
        let t = Instant::now();
        let m = Merger::new_state_transition(
            TrustedPreparedSource::BatchStark { verifier: cur.2.clone(), proof: &cur.0, statement: &cur.1 },
            TrustedPreparedSource::BatchStark { verifier: lver.clone(), proof: &r.0, statement: &r.1 },
            config_rate(lb, q, pow).unwrap(), backend(), ProveNextLayerParams::default(), layout(),
        ).expect("merger");
        let setup = t.elapsed().as_secs_f64();
        let t = Instant::now();
        let out = m.prove(TrustedPreparedInput::BatchStark { proof: &cur.0, statement: &cur.1 },
                          TrustedPreparedInput::BatchStark { proof: &r.0, statement: &r.1 }).expect("prove");
        let prove_ms = t.elapsed().as_secs_f64() * 1e3;
        let mut st = cur.1[..8].to_vec();
        st.extend_from_slice(&r.1[8..16]);
        st.push(F::from_u64(j as u64 + 1));
        let ver = m.verifier();
        let t = Instant::now();
        ver.verify(&out.0, &st).expect("verify");
        let check_ms = t.elapsed().as_secs_f64() * 1e3;
        let bytes = ver.encode_proof_artifact(&out.0, limits).map(|b| b.len()).unwrap_or(0);
        let bits = out.0.proof.degree_bits.clone();
        let same = prev_bits.as_ref() == Some(&bits);
        println!("{{\"what\":\"chain\",\"depth\":{j},\"count\":{},\"degree_bits\":{:?},\"rows\":{:?},\"same_shape_as_previous\":{same},\"setup_s\":{setup:.2},\"prove_ms\":{prove_ms:.0},\"check_ms\":{check_ms:.1},\"bytes\":{bytes},\"queries\":{q},\"pow\":{pow},\"log_blowup\":{lb},\"basis\":\"MEASURED, 2 cores\"}}",
                 j + 1, bits, out.0.rows);
        prev_bits = Some(bits);
        cur = (std::sync::Arc::new(out.0), st, ver);
    }
}
