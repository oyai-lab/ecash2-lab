use p3_field::PrimeField64;

use crate::{F, PrimeCharacteristicRing};

pub struct Pin {
    pub verifiers: Vec<Vec<u8>>,
    pub rules: Vec<Vec<F>>,
}

pub fn header(kind: &str, cap: u64, queries: u32, log_blowup: u32) -> String {
    format!("ecash2-pin 1 {kind} {cap} {queries} {log_blowup}")
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn unhex(s: &str) -> Result<Vec<u8>, String> {
    if s.len() % 2 != 0 {
        return Err("pin file: odd hex".into());
    }
    (0..s.len()).step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).map_err(|_| "pin file: bad hex".to_string()))
        .collect()
}

pub fn write(path: &str, head: &str, verifiers: &[Vec<u8>], rules: &[Vec<F>]) -> Result<(), String> {
    let mut s = String::new();
    s.push_str(head);
    s.push('\n');
    for v in verifiers {
        s.push_str("v ");
        s.push_str(&hex(v));
        s.push('\n');
    }
    for r in rules {
        let n: Vec<String> = r.iter().map(|x| x.as_canonical_u64().to_string()).collect();
        s.push_str(&format!("r {} {}\n", n.len(), n.join(" ")));
    }
    let tmp = format!("{path}.tmp{}", std::process::id());
    std::fs::write(&tmp, s).map_err(|e| format!("pin file: {e}"))?;
    std::fs::rename(&tmp, path).map_err(|e| format!("pin file: {e}"))
}

pub fn read(path: &str, head: &str) -> Result<Pin, String> {
    let s = std::fs::read_to_string(path).map_err(|e| format!("pin file: {e}"))?;
    let mut lines = s.lines();
    if lines.next() != Some(head) {
        return Err(format!("pin file is not for this process (wants \"{head}\")"));
    }
    let (mut verifiers, mut rules) = (vec![], vec![]);
    for l in lines {
        let t: Vec<&str> = l.split_whitespace().collect();
        match t.first().copied() {
            Some("v") if t.len() == 2 && rules.is_empty() => verifiers.push(unhex(t[1])?),
            Some("r") if t.len() >= 2 => {
                let n: usize = t[1].parse().map_err(|_| "pin file: bad rule length")?;
                if t.len() != 2 + n {
                    return Err("pin file: rule length does not match".into());
                }
                let mut r = Vec::with_capacity(n);
                for x in &t[2..] {
                    let v: u64 = x.parse().map_err(|_| "pin file: bad number")?;
                    if v >= F::ORDER_U64 {
                        return Err("pin file: field value out of range".into());
                    }
                    r.push(F::from_u64(v));
                }
                rules.push(r);
            }
            Some(_) => return Err("pin file: bad line".into()),
            None => {}
        }
    }
    if verifiers.len() < 2 || verifiers.len() != rules.len() + 1 {
        return Err("pin file: one verifier for the leaf and one per stage, one rule per stage".into());
    }
    Ok(Pin { verifiers, rules })
}
