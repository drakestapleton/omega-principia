# Receipt — Paper #343: Width-5 Transfer-Matrix Separator Forgetting (`transfer_matrix_width5_order_gated_law`)

- **Paper:** `#343` (Owl Library `338/338`)
- **DOI:** `10.5281/zenodo.24851578` (https://zenodo.org/records/24851578, Concept `24851577`, HTTP `200 OK`, `preprint`, Zenodo-only, Zero-Wolfram)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo author; `PLURAL_HITS=0`, `OVERFULL_HBOX=0`)
- **3-Node Bit-Exact `OMSC01` Capsule:** `paper/transfer_matrix_width5_order_gated_law.omp` (`672` bytes)
  - SHA-256: `2b7dd75ca1f0abc2859f2ce872342a71dae143c11d6ca8d19173a9240698ead1` (identical across Apple Silicon MacBook `a64macos`, DGX Spark Grace `aarch64`, Raspberry Pi 5 `hub` `aarch64`)
  - `omh08_x0`: `0xd95c9815de32f150` | `root_digest`: `0xcbd25deb78c4bd38`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; 1-bit tamper: `rc=61`
- **Formal Lean 4.36.0 Proof:** `proofs/TransferMatrixWidth5OrderGatedLaw.lean`
  - `17` theorems, `broken_model_controls`: `5/5` refuted (`neg_ctrl_ungated_twisted_cycle`, `neg_ctrl_k2_cap_misses_k3`, `neg_ctrl_k1_cap_omits_300_states`, `neg_ctrl_b5_mirror_redundancy`, `neg_ctrl_u64_wrap_vs_crt384`), `0 sorry`, `0 native_decide`, `0` warnings, `#print axioms: [propext, Classical.choice, Quot.sound]`
- **Pure-`OM-2` Audit (`omega-inspector --strict`):**
  - `experiments/ham_tour_discovery/merge_quotient/tm5_sep_bench.om`: `rc=0 CLEAN`
  - `src/omsci_transfer_matrix_width5_order_gated_law.om`: `rc=0 CLEAN`
  - `src/omsci_transfer_matrix_width5_order_gated_law_publish.om`: `rc=0 CLEAN`
- **Empirical Verification:**
  - `TM5_SEP_SELF_TEST: PASS mm=0` on both MacBook and DGX Spark.
  - `SEP5_VERIFY` (`40` maps, `37` YES / `3` NO): `0/40` mismatches vs independent exact Held–Karp (`11,782,786` total tours), `verify_large` `40/40 PASS`; broken-model ablations: `tm5_ungated` = `12,479,155` (`+696,369` overcount on `36/40` maps + `0->1` false positive on 11-vertex `G_twist`), `tm5_k2_only` = `11,091,031` (`-691,755` missed on `36/40` maps + `1->0` false negative on 11-vertex `G_w5`), `tm5_k1_only` = `3,447,971` (`-8,334,815` missed on `37/40` maps).
  - DGX Spark `SEP5_SCALE` (`20` maps, `n=20..60`, `chain_m=2..10`, `18` YES / `2` NO): `verify_large` `20/20 PASS`, max exact count `1,801,477,118,450,665,542,600,863` (`25` digits, `6/20` 64-bit wraps, `0/20` CRT384 wraps); 7-core parallel prime sharding `130,932 ms -> 28,403 ms` (`4.61x` speedup, `0/20` CRT mismatches, `20/20` 7th-prime sentinel `p_6` pass).
  - `experiments/ham_tour_discovery/merge_quotient/replay_merge.sh`: all `24` stages `REPLAY_MERGE_QUOTIENT: PASS` with bit-exact MacBook == Spark SHA-256 parity.
