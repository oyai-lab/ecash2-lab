#[test]
fn hiding_self_verifying_chain_checks_and_faults_fail() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_hselfchain")).args(["1", "8", "0", "2"]).output().unwrap();
    let s = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "{s}");
    assert!(s.contains("\"self_verifying\":true"), "{s}");
    assert!(s.contains("\"hiding\":true"), "{s}");
    assert_eq!(s.matches("\"refused\":true").count(), 8, "{s}");
}
