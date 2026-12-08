---
audit_metadata:
  stem: quantum_info_cloning_entropy
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/QuantumInfoCloningMonogamyLaw.lean
  lean_version: "4.32.2 (MacBook) + 4.36.0 (DGX Spark) Standalone Zero-Mathlib"
  lean_theorems: 99
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_01_no_cloning_3_5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_02_no_cloning_complex_half
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_03_perturbed_bh_norm
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_04_nonorthogonal_bh
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_05_exceed_bh_5_6
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_06_exceed_bloch_2_3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_07_exceed_bh_1to3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_08_teleport_omit_X
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_09_teleport_omit_Z
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_10_teleport_omit_Z_on_11
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_11_superdense_broken_gate
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_12_werner_half_fails_ppt
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_13_werner_two_fifths_fails_ppt
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_14_horodecki_2x3_one_third_fails_ppt
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_15_double_max_entanglement_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_16_w_state_nonzero_tau3_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_17_ghz_positive_pairwise_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumInfoCloningMonogamyLaw.neg_ctrl_18_helstrom_exceed_9_10
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `quantum_info_cloning_entropy` (Paper #534)

- **Title:** Exact Zero-Float Quantum Information Theory: Universal No-Cloning, Optimal 5/6 Buzek-Hillery Cloning, Teleportation, Bareiss PPT, CKW 3-Tangle Monogamy, Helstrom Discrimination, and 99-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`, `PHYSICAL_QPU_NOT_RUN`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** General $N$-qubit entanglement monogamy (Osborne–Verstraete) and the existence of NPT bound entanglement (open problem in quantum information theory) remain **outside this finite-dimensional exact algebraic scope** and are **explicitly NOT claimed**. All six finite-dimensional exact algebraic pillars (No-Cloning, Bužek–Hillery $1\to 2$ & $1\to M$, $8\times 8$ Teleportation & Superdense Coding, Bareiss all-principal-minors PPT on $2\times 2$/$2\times 3$/$3\times 3$, CKW 3-qubit monogamy & 5-parameter Acín canonical form, and Helstrom optimal POVM on Pythagorean overlap pairs), all `317` live `OM-2` checks, and all `99` public Lean 4 theorems are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_quantum_info_cloning_entropy.om` | `CLEAN` | `0` | `116` | `11` | `0` | `0` | `0` | `0` | `PASS` (3-node bit-exact) | `28d27eb1b1369ef1718d5cf2ef058b2a4fde6fb026d7c143a9374a012c8ab165` |
| `src/omsci_quantum_info_cloning_entropy_publish.om` | `CLEAN` | `0` | `24` | `9` | `0` | `0` | `0` | `0` | `PASS` (`29948` B) | `ed40732baf126d1b8c8d7f4aed4659140f08388bec193dfc660606677e4947da` |
| `experiments/quantum_info_cloning_entropy/qinfo_cloning_entropy_cert.om` | `CLEAN` | `0` | `85` | `11` | `0` | `0` | `0` | `0` | `PASS` (`36252` B) | `660f3fba173ad19dd14405ee9c4762900c25d99d98e14b3a13502180837aefe3` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/quantum_info_cloning_entropy.omp` (`672` bytes, SHA-256 `13f24bc4a3e5030f762328f00a93a30acf0049152d7213cd4d072569501ad611`)
- **`omh08_x0`:** `0x90f574602b392659`
- **`root_digest`:** `0xe7efc6f7835c4640`
- **Emission & 3-node parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`), and live 3-node bit-exact `.omp` parity is verified across Apple Silicon MacBook (`a64macos`), DGX Spark (`a64linux`), and Raspberry Pi 5 (`a64linux`): `13f24bc4a3e5030f762328f00a93a30acf0049152d7213cd4d072569501ad611`.
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x90f574602b392659` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_quantum_info_cloning_entropy.om` (`317` live checks, `0` fails):**
  - Suite 1 — Bužek–Hillery $1\to 2$ universal cloner & $1\to M$ (`81` checks): $U^\dagger U = 6I$, `8` Bloch states exact `F = 5/6`, `eta = 2/3`, clone symmetry $\rho_A = \rho_B$, and `M = 1..16` optimal $F_{1\to M} = (2M+1)/(3M) > 2/3$ strictly decreasing.
  - Suite 2 — Teleportation & Superdense Coding (`30` checks): explicit $8\times 8$ unitary $M^T M = 2I$, `6` amplitude pairs $\times$ `4` Bell branches = `24/24` exact recoveries, `4/4` orthogonal Bell states and deterministic superdense decodes.
  - Suite 3 — Exact Bareiss all-principal-minors Peres–Horodecki PPT (`56` checks): $2\times 2$ Werner (`9` cases, threshold $p \le 1/3$, exact $\det$ and eigenvalues), $2\times 3$ isotropic (`6` cases, threshold $p \le 1/4$), and $3\times 3$ Horodecki bound-entangled state at $(3/5, 4/5)$ (`511` principal minors $\ge 0$ on $\rho_H$ AND `511` principal minors $\ge 0$ on $\rho_H^\Gamma$).
  - Suite 4 — CKW 3-qubit monogamy & Cayley hyperdeterminant 3-tangle (`60` checks): GHZ, W-state saturation (`8/9 = 4/9 + 4/9`, $\tau_3 = 0$), generalized GHZ `(3,4)`, biseparable, product, and 5-parameter Acín `(2,1,3,4,5)`.
  - Suite 5 — Helstrom optimal minimum-error POVM (`90` checks): `6` Pythagorean overlap pairs (`(0,1,1), (3,4,5), (4,3,5), (5,12,13), (12,5,13), (1,0,1)`), POVM completeness, idempotency, orthogonality, and exact $P_{\mathrm{succ}} = (c+b)/(2c)$.
  - Suite 6 — `18/18` runtime negative controls (`NC01..NC18`) PASS + `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/quantum_info_cloning_entropy/verify_qinfo_exact.py` (SHA-256 `b0ae121763c792548463ba620ef3cdb9f9de1a75e61479d7c27e5bf193367fb3`): `ORACLE_PASS bh_states=8 bh_1toM=16 tel_amps=6 sd_msgs=4 werner=9 iso23=6 horodecki3x3_ppt=1 ckw_states=6 helstrom=6 om_crosscheck=True om_lines_matched=46`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/QuantumInfoCloningMonogamyLaw.lean` (SHA-256 `5e7cbf0b7a5eec5da6cf049f500768e38f4b22e2457ba581616a354482768490`)
- **Command:** `lean -DwarningAsError=true proofs/QuantumInfoCloningMonogamyLaw.lean` -> `rc=0`, `0` errors, `0` warnings on BOTH MacBook (`Lean 4.32.2`) AND DGX Spark (`Lean 4.36.0`).
- **Counts:** `99/99` verified public theorems (`81` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS, plus `19` private helper lemmas = `118` total `theorem` declarations), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`99/99` public theorems, standard core axioms only: `4` use `[propext, Classical.choice, Quot.sound]`, `62` use `[propext, Quot.sound]`, `25` use `[propext]`, and `8` are completely axiom-free `[]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/quantum_info_cloning_entropy.omp` | `672` B, `verify-capsule rc=0` | `13f24bc4a3e5030f762328f00a93a30acf0049152d7213cd4d072569501ad611` |
| `paper/quantum_info_cloning_entropy.tex` | `PLURAL_PRONOUN_COUNT=0` | `6d24f7baefa09d83e58943724ea389bca558f935b6ae53290b39cb520eccd014` |
| `paper/quantum_info_cloning_entropy.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `2098c32dae3b3eb379a45fb017329b0648e7c4f2abdeca9cef45a75f6b47b11f` |
| `paper/quantum_info_cloning_entropy.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `a48ebacd812d065edb84c19be192472bc3bfaf982298e1bf2f7d296edb5176d5` |
| `paper/quantum_info_cloning_entropy.cff` | `PLURAL_PRONOUN_COUNT=0` | `3e4dc661fbfcdfc393e4d08de3ffa7b2e9dd3ecf9eb406c37b9ab917e51000c4` |
