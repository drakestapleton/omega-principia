---
audit_metadata:
  stem: flag_k7_matrix_lifting
  date: "2026-12-01"
  author: "Stapleton, M. Drake"
  orcid: "0009-0002-6890-7111"
  scope: "CPU-only pure seeded OM-2 + standalone Lean 4.36.0 (zero Mathlib, zero Wolfram, zero GPU claimed)"
  lean4:
    toolchain: "leanprover/lean4:v4.36.0"
    files: 11
    public_theorems: 220
    private_theorems: 31
    sorry_count: 0
    native_decide_count: 0
    warnings: 0
    axioms:
      - propext
      - Classical.choice
      - Quot.sound
    broken_model_controls:
      - name: "FlagAlgebra.neg_ctrl_1_indefinite_matrix_not_psd"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "FlagAlgebra.neg_ctrl_2_broken_sdd_fails_dominance"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "FlagAlgebra.neg_ctrl_3_neg_def_matrix_fails_psd"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "FlagAlgebra.neg_ctrl_4_k5_free_graph8_zero_k5"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "FlagAlgebra.neg_ctrl_5_complete_k8_has_56_k5"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "FlagAlgebra.neg_ctrl_6_non_isomorphic_graphs_distinguished"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
  capsule:
    path: "paper/flag_k7_matrix_lifting.omp"
    bytes: 672
    omh08_x0: "0xbe18933d31b70729"
    root_digest: "0x90dffe7d13642eb7"
    sha256: "dfd751f6b9c2e4544cf59261c989a9bc60128ab7049a5f8a7e9c7f66f84df6ea"
    nodes_bit_exact:
      - "Apple Silicon MacBook (Darwin/arm64)"
      - "DGX Spark Grace (Linux/aarch64)"
      - "Raspberry Pi 5 hub (Linux/aarch64)"
    x86linux_cross_compile: "PASS"
---

# Verification Receipt — `flag_k7_matrix_lifting`

- **Lean 4.36.0:** `11/11` standalone zero-Mathlib files (`437,906` B), `220` public + `31` private = `251` theorems, `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `0` warnings.
- `broken_model_controls`: `6/6` executed Lean 4.36.0 negative controls (`neg_ctrl_1..6` in `FlagAlgebraMatNegCtrl.lean`) — `REFUTED_AS_EXPECTED` (`refuted: true`).
- **Pure-`OM-2` Engine & Publisher:** `src/omsci_flag_k7_matrix_lifting.om` (`omega-inspector scan --strict --json`: `rc=0, CLEAN`) + `src/omsci_flag_k7_matrix_lifting_publish.om` (`rc=0, CLEAN`, `rc=61` on 1-bit tamper) + `src/omsci_flag8_mat_cert.om` (`86`-block `6,178`-class `128`-bit SDD-Cholesky `PASS`, `min_slack=998`, `4/4` runtime tamper controls).
- **3-Node Bit-Exact Capsule:** `dfd751f6b9c2e4544cf59261c989a9bc60128ab7049a5f8a7e9c7f66f84df6ea` across MacBook (`Darwin/arm64`), Spark (`Linux/aarch64`), and Pi 5 `hub` (`Linux/aarch64`).
- **Typesetting:** `tectonic` `OVERFULL_HBOX: 0`, strict solo-author `I`/`my`/`me` voice.
