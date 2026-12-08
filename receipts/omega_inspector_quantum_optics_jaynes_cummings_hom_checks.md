---
audit_metadata:
  stem: quantum_optics_jaynes_cummings_hom
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/QuantumOpticsJaynesCummingsHOMLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 113
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_01_nonunitary_bs
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_02_classical_hom_dip_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_03_fermion_bunching_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_04_unbalanced_hom_zero_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_05_multiphoton_odd_nonzero_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_06_sql_beats_heisenberg_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_07_super_heisenberg_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_08_non_rwa_breaks_commutator
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_09_jc_level_crossing_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_10_jc_linear_ladder_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_11_broken_bogoliubov_comm
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_12_heisenberg_uncertainty_violation
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_13_classical_subpoissonian_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_14_fock_classical_g2_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_15_thermal_antibunching_false
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: QuantumOpticsJaynesCummingsHOM.neg_ctrl_16_coherent_nonzero_mandel_q
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `quantum_optics_jaynes_cummings_hom`

- **Title:** Exact Zero-Float Quantum Optics and Cavity QED: Universal Multi-Photon Hong–Ou–Mandel Parity Cancellation, Heisenberg-Limit NOON Interferometry, Infinite-Dimensional Jaynes–Cummings Conservation, Bogoliubov Squeezing, and Non-Classical $g^{(2)}(0) < 1$ Separation
- **Date:** 2026-12-08
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **License:** `Apache-2.0 WITH LLVM-exception` (source code & `.cff`), `CC-BY-4.0` (Zenodo preprint text)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + stock Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Open-system Lindblad decoherence and cavity/atomic dissipation (`kappa > 0`, `gamma > 0`), ultra-strong-coupling quantum Rabi Hamiltonians beyond the rotating-wave approximation (which retain counter-rotating terms `a sigma_- + a^dag sigma_+` and intentionally break `[H, N_exc] = 0`, explicitly witnessed by `NC08`), continuous-variable multi-mode Gaussian cluster states and infinite-dimensional Hilbert-space self-adjointness topology, and physical photodetector inefficiency/dark-count noise models remain **strictly outside** this exact algebraic scope. All `113` Lean 4 theorems (core integer algebra, universal bosonic/classical/fermionic HOM conservation and tripartite hierarchy, universal all-`N` multi-photon `|N,N>` odd-parity cancellation, universal all-`N` binomial SQL moments and single-pass Heisenberg bound, infinite-dimensional Fock-spin commutator `[H_JC, N_exc] = 0` for all `i, j : Nat`, universal `2x2` JC doublet spectrum/avoided-crossing/Cayley-Hamilton/dispersive cavity-shift/photon-blockade anharmonicity, universal Bogoliubov squeezing/saturation/simultaneous-squeezing no-go/`SO^+(1,1)` closure, universal Glauber-Sudarshan classical Cauchy-Schwarz `g^(2)(0) >= 1` via Lagrange pair-sum vs Fock `g^(2)(0) = (n-1)/n < 1`, and `16` formal broken-model refutations) and all `5` live pure-`OM-2` verification pillars are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_quantum_optics_jaynes_cummings_hom.om` | `CLEAN` | `0` | `87` | `10` | `0` | `0` | `0` | `0` | `PASS` (`33956` B) | `f0e07f8b5bf42776757efbce3e57bef776c99de771b8479d4f648b1bbe9094f8` |
| `src/omsci_quantum_optics_jaynes_cummings_hom_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`33364` B) | `7541cb6aa460cc91c96b9a7083dae227388cded0ab164a85098541cda84f3cbc` |
| `experiments/quantum_optics_jaynes_cummings_hom/quantum_optics_cert.om` | `CLEAN` | `0` | `52` | `10` | `0` | `0` | `0` | `0` | `PASS` (`19720` B) | `3a29e9937b36236721f566b46149ba67e3ec53597631312242e1384c472929f3` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/quantum_optics_jaynes_cummings_hom.omp` (`672` bytes, SHA-256 `2a521bf26aea1a4b9433823bfe5ad5dcc77afd82661d7f30dffdb8af1a31fee4`)
- **`omh08_x0`:** `0x3877c42159f9d510`
- **`root_digest`:** `0xbf373747f47aa426`
- **`cert_hash_mod`:** `987756854`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x3877c42159f9d510` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes on both `TEX1` and `ZENO`.
- **Runtime suites verified inside `src/omsci_quantum_optics_jaynes_cummings_hom.om`:**
  - **Pillar 1 (Exact HOM Interference & Multi-Photon `|N,N>` Parity Cancellation):** `12` primitive Pythagorean beamsplitters + `50:50` beamsplitter (`13/13` exact probability conservation, strict tripartite exchange hierarchy `P_bos(1,1) < P_cl(1,1) < P_ferm(1,1) = 1` with equal `2RT` spacing, and complete `50:50` dip `P_bos(1,1) = 0`), plus multi-photon `|N,N>` parity cancellation for `N=1..4` (`10` odd-output zeros and `4` exact unit normalizations).
  - **Pillar 2 (Exact Heisenberg-Limit NOON States, SQL Binomial QFI & MZI Fringes):** `N=1..20` exact binomial SQL moments (`F_Q(SQL_N) = N`) vs NOON (`F_Q(NOON_N) = N^2`, `ratio_N20 = 20`, `sum_fq_noon = 2870`), plus `12` Pythagorean MZI fringes and `6` NOON super-resolution harmonics on `(3,4,5)` (`18/18` norm/visibility checks).
  - **Pillar 3 (Exact Jaynes-Cummings Cavity QED):** `20x20` similarity-transformed Fock-spin commutator `[H_JC, N_exc] = 0` across `8` parameter sets (`3200/3200` zero entries), `16` doublet blocks (`n=0..15`, trace/det/discriminant `> 0`), `5` resonant perfect-square shells (`k=1..5`, `n=k^2-1`, `Omega = 2*k*g`), and `12` exact off-resonant Pythagorean/Diophantine detuned doublets.
  - **Pillar 4 (Exact Bogoliubov Squeezing & `g^(2)(0)` / Mandel `Q` Witness):** `10` rational hyperbolic squeezing pairs (`u^2 - v^2 = 1`, sub-vacuum squeezing, exact minimum-uncertainty saturation, squeezed-vacuum super-bunching `g^(2)(0) > 3`), plus `16` Fock (`g^(2)(0) = (n-1)/n < 1`, `Q_M = -1`), `16` coherent (`g^(2)(0) = 1`, `Q_M = 0`), `16` thermal (`g^(2)(0) = 2`, `Q_M = n > 0`), and `4` classical intensity mixtures satisfying exact Lagrange pair-sum Cauchy-Schwarz `g^(2)(0) >= 1`.
  - **Pillar 5 (Controls & Guards):** `16/16` runtime negative controls PASS (`nc_mask = 65535`) and `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/quantum_optics_jaynes_cummings_hom/verify_quantum_optics_exact.py` (SHA-256 `7b359c5c95f4d770cbb3777893f93dea58969eb97dfd58c3ed66ea142c2196b0`): `PYTHON_EXACT_ORACLE=ALL_PASS` (`PILLAR1_OK bs=13 multiphoton_N=1..4 odd_zeros=10`, `PILLAR2_OK N=1..20 ratio_N20=20 pyth_mzi=12 noon_superres=6`, `PILLAR3_OK comm_sets=8 doublets=16 shells=5 detuned=12`, `PILLAR4_OK bogoliubov=10 fock=16 coherent=16 thermal=16 mixtures=4`, `PILLAR5_OK neg_controls=16/16`, `OM2_BINARY_CROSSCHECK_OK pass=24 fail=0`).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/QuantumOpticsJaynesCummingsHOMLaw.lean` (SHA-256 `cbc5f5ad82f42e5aece59752d30d6388bab9f8cbce8f79801b823b999d81ae1c`)
- **Command:** `lean -DwarningAsError=true proofs/QuantumOpticsJaynesCummingsHOMLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `113/113` verified public theorems (`97` core, universal, and certificate theorems + `16` `neg_ctrl_*` broken-model negative controls refuted and PASS; `0` private helper theorems), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg` calls.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`113/113` public theorems, standard core axioms only: `8` completely axiom-free `[]`, `6` `[propext]`, `83` `[propext, Quot.sound]`, and `16` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/quantum_optics_jaynes_cummings_hom.omp` | `672` B, `verify-capsule rc=0` | `2a521bf26aea1a4b9433823bfe5ad5dcc77afd82661d7f30dffdb8af1a31fee4` |
| `paper/quantum_optics_jaynes_cummings_hom.tex` | `PLURAL_PRONOUN_COUNT=0` | `e06f34b1d108311287d62af1d845c5c17cc101d3999b517f392a7cd4b84d200a` |
| `paper/quantum_optics_jaynes_cummings_hom.pdf` | `4` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `004abf60e321a4b3e1119e5663829c8c634b5a4585645e2a3273d696af806410` |
| `paper/quantum_optics_jaynes_cummings_hom.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `8399dccf3ccb0fbfea5d14751ffd6506a9f4f54410759c94c22ce1b41f533612` |
| `paper/quantum_optics_jaynes_cummings_hom.cff` | `PLURAL_PRONOUN_COUNT=0`, `Apache-2.0 WITH LLVM-exception` | `a40447696cf9a175db4195e4c425d7797df0a549ebde132cc43b43a67e36fca8` |
