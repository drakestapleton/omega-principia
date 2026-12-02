---
standard: "2026-11-28"
paper_stem: "holon_external_audit"
subject_repo: "https://github.com/CIRISAI/CIRISHolon"
subject_commit: "4e0f4b425e77f1b8080b643431e61c3044510b2c"
subject_license: "GNU AGPL-3.0 (quarantined read-only in /tmp/ciris_holon_audit_ro; zero AGPL code copied)"
first_party_license: "Apache-2.0 WITH LLVM-exception"
capsule_path: "paper/holon_external_audit.omp"
capsule_bytes: 672
capsule_sha256: "25b1dc54051674baf71fc9861b532ad7b17d856560012a316324d7b3c5658818"
omh08_x0: "0x49921018f5da8062"
root_digest: "0xc47ee631f2572bad"
lean4_file: "proofs/HolonExternalAuditLaw.lean"
lean4_version: "4.36.0"
lean4_theorems: 10
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: ["neg_ctrl_broken_audit_admits_sorry", "neg_ctrl_broken_audit_admits_agpl_leak", "neg_ctrl_broken_conflates_lean_and_float", "neg_ctrl_broken_band_accepts_v246"]
subject_lean4_version: "4.14.0"
subject_lake_jobs: 2540
subject_lean_files: 37
subject_lean_lines: 7517
subject_swept_declarations: 1257
zenodo_doi: "10.5281/zenodo.24754050"
zenodo_concept_doi: "10.5281/zenodo.24754049"
zenodo_url: "https://zenodo.org/records/24754050"
---

# Independent OMSC01 External Audit Receipt: `CIRISAI/CIRISHolon`

- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`)
- **Date:** 2026-12-02
- **Subject Repository:** https://github.com/CIRISAI/CIRISHolon (commit `4e0f4b425e77f1b8080b643431e61c3044510b2c`, GNU AGPL-3.0)
- **AGPL Quarantine:** Cloned strictly read-only into `/tmp/ciris_holon_audit_ro` on Apple Silicon macOS and DGX Spark; zero AGPL lines copied into any first-party file. All first-party sources carry `SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`.

## 1. Subject Repository Lean 4.14.0 Kernel Verification (DGX Spark)

- **Command:** `cd /tmp/ciris_holon_audit_ro/lean && lake exe cache get && lake build && lake env lean Audit/AxiomAudit.lean`
- **Build:** `2540/2540` Lake jobs succeeded (`5685/5685` prebuilt Mathlib oleans fetched, revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`).
- **AxiomAudit Verbatim Output:**
  `AUDIT: 1257 declarations under CIRISHolon are sorry-free and use only propext / Classical.choice / Quot.sound`
- **Static Scan:** `36` library `.lean` files (`37` total with `Audit/AxiomAudit.lean`), `7,517` total lines, `0` non-self-test `sorry`, `0` `admit`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` custom `axiom`.
- **Formal Scope Boundary:** Lean 4 proves abstract `Factors v q` / `Closed v T`, $K \le 1$ linear budget composition, 1-rebit stabilizer closure, sharded `Multiset` merge law, and scene-certificate section laws. Zero Lean 4 theorems cover `FRAME-JOIN-1` cosmology, leptogenesis, 2-loop MSSM running, 5D orbifold proton decay, or `LORENTZ-1/2` (all unproved floating-point Rust).

## 2. Live ARM64 Execution & Cross-OS Floating-Point Drift

| Suite / Target | Platform | Result |
|---|---|---|
| `node docs/workbench/smoke.mjs` | macOS ARM64 (`Node.js v22.18.0`) | **PASS** (`583/583` checks) |
| `engine/kernel/gate{2,3,3n,4}.mjs` (`kernel.wasm`, 105,253 B) | macOS ARM64 | **PASS** (`32/32` gates; `Y2`: 131,072 bit-exact; `A2`: `exp_k` $\le 1$ ULP) |
| `cargo build --release -p holon-kernel-cmp --target wasm32-unknown-unknown` | macOS ARM64 (`rustc 1.95.0`) | **PASS** (`exit 0`) |
| `cargo test --release -p holon-closure` | macOS ARM64 | **PASS** (`80/80`, 3 ignored) |
| `cargo test --release -p holon-unify` | macOS ARM64 | **PASS** (`226/226`, 16 ignored) |
| `cargo test --release -p holon-kernel-ref` | macOS ARM64 | **PASS** (`34/34`) |
| `cargo test --release -p holon-baryo --test instrument` | DGX Spark Linux ARM64 vs. macOS ARM64 | **Spark: 15/15 PASS** / **macOS: 14/15 FAIL** (`drafts_t_ours_and_t_trace_hold_on_the_staked_rule_at_stiff_points` at $\kappa=0, K=1000$) |
| `cargo test --release -p ciris-sim-core --features alloc` | DGX Spark Linux ARM64 vs. macOS ARM64 | **Spark: galaxy PASS** / **macOS: 220/221 FAIL** (`galaxy::tests::energy_and_the_angular_momentum_hold_without_the_wave`: `-63.362` vs `-63.217`) |

## 3. Clean-Room Pure-`OM-2` Witnesses, `omega-inspector`, & Bit-Exact `.omp` Parity

- `omega-inspector scan src/omsci_holon_external_audit.om --strict --json`: `rc=0`, `verdict=CLEAN`, `max_regs=11`, `0` hazards.
- `omega-inspector scan src/omsci_holon_external_audit_publish.om --strict --json`: `rc=0`, `verdict=CLEAN`, `max_regs=11`, `0` hazards.
- `paper/holon_external_audit.omp` (`672` bytes):
  - macOS ARM64 SHA-256: `25b1dc54051674baf71fc9861b532ad7b17d856560012a316324d7b3c5658818`
  - DGX Spark Linux ARM64 SHA-256: `25b1dc54051674baf71fc9861b532ad7b17d856560012a316324d7b3c5658818`
  - `omega-inspector verify-capsule paper/holon_external_audit.omp`: `rc=0`, `verdict=PASS`, `omh08_x0=0x49921018f5da8062`, `root_digest=0xc47ee631f2572bad`.
  - 1-bit tamper negative control: `rc=61` (`ERR_TAMPER`).
  - `sorry=1` injection negative control: `rc=64` (`ERR_LEAN_HYGIENE`).

## 4. Companion Lean 4.36.0 Proofs (`proofs/HolonExternalAuditLaw.lean`)

- **Verified on DGX Spark (`lean 4.36.0`):** `10/10` theorems proved, `0 sorry`, `0 native_decide`, `#print axioms`: `[propext, Classical.choice, Quot.sound]` (`9/10` axiom-free `[]`), `4/4` broken-model negative controls (`broken_model_controls`: `neg_ctrl_broken_audit_admits_sorry`, `neg_ctrl_broken_audit_admits_agpl_leak`, `neg_ctrl_broken_conflates_lean_and_float`, `neg_ctrl_broken_band_accepts_v246`, refuted in Lean 4).

## 5. Reference URLs

- Subject repository: https://github.com/CIRISAI/CIRISHolon
- Public review call: https://ciris.ai/holon/
- Omega Principia repository: https://github.com/drakestapleton/omega-principia
- OMSC01 foundational record: https://zenodo.org/records/24656943
- Live Zenodo preprint (this audit): https://zenodo.org/records/24754050 (DOI `10.5281/zenodo.24754050`, Concept DOI `10.5281/zenodo.24754049`)
