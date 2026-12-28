use ecash2_recursive::*;
use p3_circuit::StatementExport;
use p3_circuit::ops::{Poseidon2Config, Poseidon2PermCall};

fn call(i: Vec<Option<p3_circuit::ExprId>>) -> Poseidon2PermCall {
    Poseidon2PermCall { config: Poseidon2Config::KOALA_BEAR_D4_W16, new_start: true, merkle_path: false, mmcs_bit: None,
        mmcs_bit2: None, inputs: i, out_ctl: vec![true, true], return_all_outputs: false, absorb_len: 0 }
}

#[test]
fn poseidon_out_to_public() {
    for variant in 0..3 {
        let mut b = new_builder();
        let x = b.public_input();
        let k = b.define_const(e(1));
        let (_, o) = b.add_poseidon2_perm(&call(vec![Some(k), Some(k), Some(k), Some(k)])).unwrap();
        match variant {
            0 => b.connect(o[0].unwrap(), x),
            1 => { let z = b.sub(o[0].unwrap(), x); b.assert_zero(z) }
            _ => { let one = b.define_const(EF::ONE); let z = b.mul(o[0].unwrap(), one); b.connect(z, x) }
        }
        let (c, p) = prepare(config(8, 0).unwrap(), b, &[StatementExport::Extension(x)]).unwrap();
        let want = hash_native(1, &[e(1), e(1)]);
        let _ = want;
        let mut r = c.runner();
        let v = { let h = [e(1), e(1)]; let _ = h; ecash2_recursive::perm_pub([e(1), e(1), e(1), e(1)])[0] };
        r.set_public_inputs(&[v]).unwrap();
        r.set_private_inputs(&[]).unwrap();
        let t = r.run().unwrap();
        let pr = p.prove(&t).unwrap();
        eprintln!("variant {variant}: {:?}", p.verifier().verify(&pr, v.as_basis_coefficients_slice()));
    }
}

#[test]
fn private_bits_into_poseidon() {
    for variant in 0..4 {
        let mut b = new_builder();
        let x = b.public_input();
        let y = b.alloc_private_input("y");
        let one = b.define_const(EF::ONE);
        let _ = b.add(y, one);
        if variant >= 1 { b.decompose_to_bits::<F>(y, 8).unwrap(); }
        let k = b.define_const(e(1));
        let ins = if variant >= 2 { vec![Some(y), Some(k), Some(k), Some(k)] } else { vec![Some(k), Some(k), Some(k), Some(k)] };
        let (_, o) = b.add_poseidon2_perm(&call(ins)).unwrap();
        if variant == 3 { let o2 = b.add_poseidon2_perm(&call(vec![Some(y), Some(k), o[0], o[1]])).unwrap().1; let _ = b.add(o2[0].unwrap(), one); }
        let _ = b.add(o[0].unwrap(), one);
        let (c, p) = prepare(config(8, 0).unwrap(), b, &[StatementExport::Extension(x)]).unwrap();
        let mut r = c.runner();
        r.set_public_inputs(&[e(3)]).unwrap();
        r.set_private_inputs(&[e(5)]).unwrap();
        let t = r.run().unwrap();
        let pr = p.prove(&t).unwrap();
        eprintln!("bits variant {variant}: {:?}", p.verifier().verify(&pr, e(3).as_basis_coefficients_slice()));
    }
}
