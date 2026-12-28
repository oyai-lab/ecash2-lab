# p3-recursion, vendored

Copy of `recursion/` from https://github.com/Plonky3/Plonky3-recursion at 3a69ba61f713c8400b14eb3d8f0e52caa13512c7
(MIT OR Apache-2.0, licenses beside this file). Only `src/` is copied; Cargo.toml is rewritten with the workspace's
dependency versions (siblings stay on git at the same commit). Changes, each marked ECASH2-PATCH:

1. `src/backend/mod.rs`: `CheckedVerifierResult::ecash2_inner()`, read access to the raw verifier result (the child's
   preprocessing-commitment targets), for the chain that verifies its own kind (ecash2/recursive/PLAN.md section 11).
2. `src/prepared/mod.rs`, `src/backend/fri.rs`, `src/prepared/trusted.rs`: the chain circuit of way (i) (PLAN.md
   section 22). `TrustedPcsRecursionBackend::ecash2_raw_child_targets` (default refuses; the FRI backends give the
   child's checked statement ids and its preprocessing-commitment limbs, unpinned); `ecash2_checked_statement_ids`
   (the same checks as `checked_statement_targets`, raw ids); `TrustedPreparedAggregation::ecash2_new_chain` (base B:
   both children pinned, VK limbs zero; S: left commitment as targets, private f and out.VK, L = f*VK_B +
   (1-f)*out.VK, (1-f)*(left.VK - out.VK) = 0) and `ecash2_prove_chain` (the left child's verifier per call).
   Nothing else in the library changes; `new`, `new_state_transition` and `prove` are as before.
3. `src/prepared/trusted.rs`: three `tracing::info_span!` timing spans in `ecash2_prove_chain` (preflight, witness,
   prove), for PLAN.md section 25's split of the hiding S step. No behavior change; silent unless a subscriber is set
   (only the `prof` feature of ecash2-recursive sets one, and only with ECASH2_PROF in the environment).
4. `src/prepared/trusted.rs`, `ecash2_new_chain`: the right child (always pinned) may be a pinned block stage, whose
   statement is core + VK limbs, all base (its VK limbs ignored, as B's pinned left already allows), as well as a
   leaf; for the block steps of PLAN.md section 30. With a leaf on the right the circuit is the same as before.
