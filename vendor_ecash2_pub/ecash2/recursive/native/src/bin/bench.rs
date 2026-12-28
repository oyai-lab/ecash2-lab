use ecash2_recursive::*;
use p3_recursion::artifact::{ArtifactLimits, PortableArtifactExport};
use p3_recursion::{
    BatchOnly, FriRecursionBackend, Poseidon2Config, ProveNextLayerParams, TrustedPreparedAggregation,
    TrustedPreparedInput, TrustedPreparedSource,
};
use std::time::Instant;

fn d(a: u64) -> Digest { [e(a), e(a + 1)] }

fn pay(old: &Head, amount: u64, fold: u64, r: u64) -> Payment {
    let new = Head { index: old.index + 1, epoch: old.epoch, balance: old.balance + fold - amount,
                     r_balance: bl(r), fee_credit: old.fee_credit - 1, r_fee_credit: bl(r + 1), ..old.clone() };
    let mut p = Payment { name: test_name(), key: test_key(), old: old.clone(), new, fee: 1, payee: d(40 + r), amount, r_out: bl(r + 2),
                          folds: [(fold, bl(r + 3)), (0, bl(r + 4))] };
    p.new.pay = p.pay_digest();
    p
}

fn med(mut v: Vec<f64>) -> f64 { v.sort_by(|a, b| a.partial_cmp(b).unwrap()); v[v.len() / 2] }

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let runs: usize = a.get(1).and_then(|x| x.parse().ok()).unwrap_or(10);
    let q: u32 = a.get(2).and_then(|x| x.parse().ok()).unwrap_or(42);
    let pow: u32 = a.get(3).and_then(|x| x.parse().ok()).unwrap_or(16);
    let lb: u32 = a.get(4).and_then(|x| x.parse().ok()).unwrap_or(2);
    let chain_k: u64 = a.get(5).and_then(|x| x.parse().ok()).unwrap_or(0);
    let (bp, bc) = fri_bits(lb, q, pow);
    println!("{{\"log_blowup\":{lb},\"queries\":{q},\"pow_bits\":{pow},\"bits_proven\":{bp},\"bits_conjectured\":{bc},\"basis\":\"DERIVED\"}}");
    let limits = ArtifactLimits::default();
    let t = Instant::now();
    let leaf = build_leaf(config_rate(lb, q, pow).unwrap(), 1_000_000_00).unwrap();
    let setup_leaf = t.elapsed().as_secs_f64();
    let ver = leaf.prepared.verifier();
    let mut head = Head { account: test_account(), beacon: d(9), index: 0, epoch: 3, balance: 1_000_000, r_balance: bl(1),
                          fee_credit: 1_000, r_fee_credit: bl(2), pay: [EF::ZERO; 2] };
    let (mut tp, mut tv, mut sz) = (vec![], vec![], 0usize);
    let mut proofs = vec![];
    for i in 0..runs.max(2) {
        let p = pay(&head, 100 + i as u64, 50, 1000 + 10 * i as u64);
        let st = p.statement();
        let t = Instant::now();
        let pr = leaf.prove(&p, &st).unwrap();
        tp.push(t.elapsed().as_secs_f64() * 1e3);
        let t = Instant::now();
        leaf.verify(&pr, &st).unwrap();
        tv.push(t.elapsed().as_secs_f64() * 1e3);
        sz = ver.encode_proof_artifact(&pr, limits).map(|b| b.len()).unwrap_or(0);
        head = p.new.clone();
        proofs.push((pr, st));
    }
    println!("{{\"what\":\"leaf\",\"queries\":{q},\"pow_bits\":{pow},\"runs\":{},\"setup_s\":{setup_leaf:.2},\"prove_ms_median\":{:.1},\"verify_ms_median\":{:.2},\"proof_bytes\":{sz}}}", tp.len(), med(tp.clone()), med(tv.clone()));
    let backend = FriRecursionBackend::<16, 8, _>::new(Poseidon2Config::KOALA_BEAR_D4_W16).for_extension_degree::<4>();
    let t = Instant::now();
    let owner = TrustedPreparedAggregation::<Config, Config, BatchOnly, BatchOnly, _, 4>::new_state_transition(
        TrustedPreparedSource::BatchStark { verifier: ver.clone(), proof: &proofs[0].0, statement: &proofs[0].1 },
        TrustedPreparedSource::BatchStark { verifier: ver.clone(), proof: &proofs[1].0, statement: &proofs[1].1 },
        config_rate(lb, q, pow).unwrap(), backend, ProveNextLayerParams::default(), layout(),
    ).unwrap();
    let setup_agg = t.elapsed().as_secs_f64();
    let parent = owner.verifier();
    let (mut ap, mut av, mut asz) = (vec![], vec![], 0usize);
    for k in 0..(proofs.len() / 2).min(5) {
        let (l, r) = (&proofs[2 * k], &proofs[2 * k + 1]);
        let t = Instant::now();
        let out = owner.prove(TrustedPreparedInput::BatchStark { proof: &l.0, statement: &l.1 },
                              TrustedPreparedInput::BatchStark { proof: &r.0, statement: &r.1 }).unwrap();
        ap.push(t.elapsed().as_secs_f64() * 1e3);
        let mut st = l.1[..8].to_vec();
        st.extend_from_slice(&r.1[8..16]);
        st.push(F::from_u64(2));
        let t = Instant::now();
        parent.verify(&out.0, &st).unwrap();
        av.push(t.elapsed().as_secs_f64() * 1e3);
        asz = parent.encode_proof_artifact(&out.0, limits).map(|b| b.len()).unwrap_or(0);
    }
    println!("{{\"what\":\"aggregate_1_level\",\"queries\":{q},\"pow_bits\":{pow},\"runs\":{},\"setup_s\":{setup_agg:.2},\"prove_ms_median\":{:.1},\"verify_ms_median\":{:.2},\"proof_bytes\":{asz}}}", ap.len(), med(ap), med(av));
    if chain_k > 0 {
        let mut lv = ecash2_recursive::chain::Levels::new(lb, q, pow, 1_000_000_00).unwrap();
        let mut pb = ecash2_recursive::chain::Passbook::default();
        let mut head = Head { account: test_account(), beacon: d(9), index: 0, epoch: 3, balance: 1_000_000, r_balance: bl(1),
                              fee_credit: 1_000, r_fee_credit: bl(2), pay: [EF::ZERO; 2] };
        let d0 = head.digest();
        let mut per_level: Vec<Vec<f64>> = vec![];
        for k in 1..=chain_k {
            let p = pay(&head, 100 + k, 50, 5000 + 10 * k);
            let st = p.statement();
            let pr = std::sync::Arc::new(lv.leaf.prove(&p, &st).unwrap());
            let before: Vec<usize> = pb.ranges.iter().map(|r| r.level).collect();
            let t = Instant::now();
            let m = pb.push(&mut lv, pr, st).unwrap();
            let dt = t.elapsed().as_secs_f64() * 1e3;
            let _ = before;
            if m > 0 {
                let top = pb.ranges.last().unwrap().level;
                while per_level.len() < top { per_level.push(vec![]); }
                per_level[top - 1].push(dt / m as f64);
            }
            head = p.new.clone();
            let t = Instant::now();
            ecash2_recursive::chain::verify_passbook(&lv, &pb, &d0, &head.digest(), k).unwrap();
            let vt = t.elapsed().as_secs_f64() * 1e3;
            let bytes: usize = pb.ranges.iter().map(|r| lv.verifier(r.level).unwrap()
                .encode_proof_artifact(&r.proof, limits).map(|b| b.len()).unwrap_or(0)).sum();
            println!("{{\"what\":\"chain\",\"k\":{k},\"merges\":{m},\"push_ms\":{dt:.1},\"ranges\":{},\"verify_passbook_ms\":{vt:.2},\"passbook_bytes\":{bytes}}}", pb.ranges.len());
        }
        for (j, v) in per_level.iter().enumerate() {
            if !v.is_empty() {
                println!("{{\"what\":\"merge_level\",\"level\":{},\"runs\":{},\"merge_ms_median_incl_first_setup\":{:.1}}}", j + 1, v.len(), med(v.clone()));
            }
        }
    }
}
