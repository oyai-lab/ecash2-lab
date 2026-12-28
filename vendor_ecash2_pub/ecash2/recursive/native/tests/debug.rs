use ecash2_recursive::*;
use p3_circuit::StatementExport;
use p3_circuit::ops::{Poseidon2Config, Poseidon2PermCall};

fn run(name: &str, f: impl Fn(&mut p3_circuit::CircuitBuilder<EF>) -> (Vec<StatementExport>, usize, usize)) {
    let mut b = new_builder();
    let (ex, npub, npriv) = f(&mut b);
    let (c, p) = prepare(config(8, 0).unwrap(), b, &ex).unwrap();
    let mut r = c.runner();
    let pubs: Vec<EF> = (0..npub).map(|i| e(i as u64 + 3)).collect();
    r.set_public_inputs(&pubs).unwrap();
    r.set_private_inputs(&(0..npriv).map(|i| e(i as u64 + 5)).collect::<Vec<_>>()).unwrap();
    let t = r.run().unwrap();
    let pr = p.prove(&t).unwrap();
    let mut st = vec![];
    for x in &pubs[..1] { st.extend_from_slice(x.as_basis_coefficients_slice()); }
    eprintln!("{name}: {:?}", p.verifier().verify(&pr, &st));
}

#[test]
fn bisect() {
    run("ext export only", |b| { let x = b.public_input(); (vec![StatementExport::Extension(x)], 1, 0) });
    run("ext export + private add", |b| { let x = b.public_input(); let y = b.alloc_private_input("y"); let _ = b.add(y, y);
        (vec![StatementExport::Extension(x)], 1, 1) });
    run("const connect", |b| { let x = b.public_input(); let c = b.public_input(); let one = b.define_const(e(4)); b.connect(c, one);
        (vec![StatementExport::Extension(x), StatementExport::Base(c)], 2, 0) });
    run("bits", |b| { let x = b.public_input(); let y = b.alloc_private_input("y"); b.decompose_to_bits::<F>(y, 8).unwrap();
        (vec![StatementExport::Extension(x)], 1, 1) });
    run("div", |b| { let x = b.public_input(); let y = b.alloc_private_input("y"); let one = b.define_const(EF::ONE); let _ = b.div(one, y);
        (vec![StatementExport::Extension(x)], 1, 1) });
    run("mul sub connect", |b| { let x = b.public_input(); let y = b.alloc_private_input("y"); let k = b.define_const(e(16));
        let z = b.sub(y, k); let m = b.mul(z, k); let n = b.mul(y, k); let c256 = b.define_const(e(256)); let n2 = b.sub(n, c256); b.connect(m, n2);
        (vec![StatementExport::Extension(x)], 1, 1) });
    run("poseidon chained", |b| { let x = b.public_input();
        let k = b.define_const(e(1));
        let call = |i: Vec<Option<p3_circuit::ExprId>>| Poseidon2PermCall { config: Poseidon2Config::KOALA_BEAR_D4_W16, new_start: true,
            merkle_path: false, mmcs_bit: None, mmcs_bit2: None, inputs: i,
            out_ctl: vec![true, true], return_all_outputs: false, absorb_len: 0 };
        let (_, o) = b.add_poseidon2_perm(&call(vec![Some(k), Some(k), Some(k), Some(k)])).unwrap();
        let (_, o2) = b.add_poseidon2_perm(&call(vec![Some(k), Some(k), o[0], o[1]])).unwrap();
        let _ = b.add(o2[0].unwrap(), o2[1].unwrap());
        (vec![StatementExport::Extension(x)], 1, 0) });
    run("poseidon private in", |b| { let x = b.public_input();
        let y = b.alloc_private_input("y"); let _ = b.add(y, y);
        let k = b.define_const(e(1));
        let (_, o) = b.add_poseidon2_perm(&Poseidon2PermCall { config: Poseidon2Config::KOALA_BEAR_D4_W16, new_start: true,
            merkle_path: false, mmcs_bit: None, mmcs_bit2: None, inputs: vec![Some(y), Some(k), Some(k), Some(k)],
            out_ctl: vec![true, true], return_all_outputs: false, absorb_len: 0 }).unwrap();
        let _ = b.add(o[0].unwrap(), o[1].unwrap());
        (vec![StatementExport::Extension(x)], 1, 1) });
    run("poseidon private in, y+k", |b| { let x = b.public_input();
        let y = b.alloc_private_input("y"); let k = b.define_const(e(1)); let _ = b.add(y, k);
        let (_, o) = b.add_poseidon2_perm(&Poseidon2PermCall { config: Poseidon2Config::KOALA_BEAR_D4_W16, new_start: true,
            merkle_path: false, mmcs_bit: None, mmcs_bit2: None, inputs: vec![Some(y), Some(k), Some(k), Some(k)],
            out_ctl: vec![true, true], return_all_outputs: false, absorb_len: 0 }).unwrap();
        let _ = b.add(o[0].unwrap(), o[1].unwrap());
        (vec![StatementExport::Extension(x)], 1, 1) });
    run("poseidon private in, y*y", |b| { let x = b.public_input();
        let y = b.alloc_private_input("y"); let _ = b.mul(y, y);
        let k = b.define_const(e(1));
        let (_, o) = b.add_poseidon2_perm(&Poseidon2PermCall { config: Poseidon2Config::KOALA_BEAR_D4_W16, new_start: true,
            merkle_path: false, mmcs_bit: None, mmcs_bit2: None, inputs: vec![Some(y), Some(k), Some(k), Some(k)],
            out_ctl: vec![true, true], return_all_outputs: false, absorb_len: 0 }).unwrap();
        let _ = b.add(o[0].unwrap(), o[1].unwrap());
        (vec![StatementExport::Extension(x)], 1, 1) });
    run("poseidon private in via z=y+0 input", |b| { let x = b.public_input();
        let y = b.alloc_private_input("y"); let k = b.define_const(e(1)); let z0 = b.define_const(EF::ZERO); let y2 = b.add(y, z0); let y = y2;
        let (_, o) = b.add_poseidon2_perm(&Poseidon2PermCall { config: Poseidon2Config::KOALA_BEAR_D4_W16, new_start: true,
            merkle_path: false, mmcs_bit: None, mmcs_bit2: None, inputs: vec![Some(y), Some(k), Some(k), Some(k)],
            out_ctl: vec![true, true], return_all_outputs: false, absorb_len: 0 }).unwrap();
        let _ = b.add(o[0].unwrap(), o[1].unwrap());
        (vec![StatementExport::Extension(x)], 1, 1) });
    run("poseidon unused out", |b| { let x = b.public_input();
        let k = b.define_const(e(1));
        let _ = b.add_poseidon2_perm(&Poseidon2PermCall { config: Poseidon2Config::KOALA_BEAR_D4_W16, new_start: true,
            merkle_path: false, mmcs_bit: None, mmcs_bit2: None, inputs: vec![Some(x), Some(k), Some(k), Some(k)],
            out_ctl: vec![true, true], return_all_outputs: false, absorb_len: 0 }).unwrap();
        (vec![StatementExport::Extension(x)], 1, 0) });
    run("poseidon", |b| { let x = b.public_input();
        let k = b.define_const(e(1));
        let (_, o) = b.add_poseidon2_perm(&Poseidon2PermCall { config: Poseidon2Config::KOALA_BEAR_D4_W16, new_start: true,
            merkle_path: false, mmcs_bit: None, mmcs_bit2: None, inputs: vec![Some(x), Some(k), Some(k), Some(k)],
            out_ctl: vec![true, true], return_all_outputs: false, absorb_len: 0 }).unwrap();
        let _ = b.add(o[0].unwrap(), o[1].unwrap());
        (vec![StatementExport::Extension(x)], 1, 0) });
}
