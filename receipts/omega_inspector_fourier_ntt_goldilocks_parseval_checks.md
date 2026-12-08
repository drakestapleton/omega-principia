---
audit_metadata:
  stem: fourier_ntt_goldilocks_parseval
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/FourierNTTGoldilocksLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 148
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: FourierNTTGoldilocks.neg_ctrl_01_trivial_root_not_prim
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_02_half_order_root_not_prim
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_03_goldilocks_w32_pow30_not_neg1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_04_goldilocks_w32_pow31_not_one
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_05_unscaled_idft_fails_inversion
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_06_tampered_dft_breaks_parseval
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_07_wrong_conv_index_fails
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_08_unpadded_poly_aliases
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_09_unscaled_wht_not_id
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_10_tampered_wht_breaks_parseval
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_11_xor_conv_neq_cyclic_conv
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_12_const_not_bent
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_13_dictator_not_bent
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_14_and4_not_bent
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_15_odd_dim_n1_no_bent
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_16_odd_dim_n3_no_bent
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_17_donoho_stark_strict_lt_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: FourierNTTGoldilocks.neg_ctrl_18_donoho_stark_two_sparse_n3_impossible
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `fourier_ntt_goldilocks_parseval` (Paper #547)

- **Title:** Exact Zero-Float Harmonic Analysis over Finite Abelian Groups: Omega Goldilocks-Prime Cooley-Tukey NTT, Universal Parseval-Plancherel, Boolean Influence, Rothaus Bent Functions, `Donoho_Stark` Uncertainty, and 148-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Continuous $L^2(\mathbb{R})$ Fourier inversion, Hardy/Heisenberg continuous uncertainty, and the open classification of all nonlinear bent functions for $n \ge 10$ remain **strictly outside** this finite-Abelian algebraic scope. All finite-ring DFT/NTT laws, Goldilocks prime $p = 2^{64} - 2^{32} + 1$ exact 128-bit arithmetic and Cooley-Tukey NTT/INTT verifications ($N = 8..1024$), BigInt polynomial multiplication ($\deg 127 \times \deg 127$), arbitrary-$n$ Walsh-Hadamard Transform laws, Total Boolean Influence identities, infinite Rothaus bent family and odd-dimension non-existence, and universal `Donoho_Stark` discrete uncertainty with exact subgroup/subspace saturations are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_fourier_ntt_goldilocks_parseval.om` | `CLEAN` | `0` | `121` | `10` | `0` | `0` | `0` | `0` | `PASS` (`46388` B) | `9069ce63af666982e3ceda3756bd3599ab50f62df9cf76caed470586d1e6d90b` |
| `src/omsci_fourier_ntt_goldilocks_parseval_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30556` B) | `40dc135f4942ddc030daeb2113b68d3c9ec7e71b69f8c7651a0191e7365ab9cf` |
| `experiments/fourier_ntt_goldilocks_parseval/fourier_ntt_cert.om` | `CLEAN` | `0` | `87` | `10` | `0` | `0` | `0` | `0` | `PASS` (`31924` B) | `5838638fbdce4e8421a7c83aa874720f745859a62d284524851c055bf88d5f46` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/fourier_ntt_goldilocks_parseval.omp` (`672` bytes, SHA-256 `f170b2b290632145af6a1555f40c34ca674d07b53b5a3b0d5cdab1f6675e1aad`)
- **`omh08_x0`:** `0x8a94c8ec04947ab4`
- **`root_digest`:** `0x8ba4e7c3a9a0fb34`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x8a94c8ec04947ab4` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_fourier_ntt_goldilocks_parseval.om`:**
  - Pillar 1 (Goldilocks NTT & BigInt Poly Mul):
    - Goldilocks prime `p = 2^64 - 2^32 + 1 = 18446744069414584321`, generator `g = 7`, primitive `2^32`-th root `w32 = 1753635133440165772` (`w32^(2^31) = p - 1`, `w32^(2^32) = 1`, `inv2 = 9223372034707292161`).
    - Exact 128-bit modular Cooley-Tukey Radix-2 NTT/INTT across 8 dyadic sizes `N = 8, 16, 32, 64, 128, 256, 512, 1024`: `8/8` bit-exact inversion, `8/8` Parseval-Plancherel, `8/8` cyclic convolution vs `O(N^2)` schoolbook (`0` mismatches).
    - Exact BigInt polynomial multiplication (`deg 127 x deg 127` via `N=256` Goldilocks NTT vs `O(N^2)` schoolbook): `256/256` exact coefficients, `0` mismatches.
  - Pillar 2 (Exact Integer WHT, Boolean Influence & Rothaus Bent Functions):
    - Exact integer Walsh-Hadamard Transform across `n = 2..6` (`N = 4..64`): `5/5` involution (`H_n^2 = 2^n I`), `5/5` Parseval, `5/5` XOR convolution.
    - Total Boolean Influence spectral-combinatorial identity across `6/6` canonical families: `Parity_4` (`I=4`), `Dictator_4` (`I=1`), `AND_4` (`I=1/2`), `OR_4` (`I=1/2`), `Tribes_{2x2}` (`I=3/2`), `Majority_5` (`I=15/8`).
    - Rothaus quadratic bent functions for `n = 2, 4, 6`: `3/3` flat Walsh spectra (`W_f(s)^2 = 2^n` for all `s`, `|W_f| = 2, 4, 8`) and `3/3` exhaustive maximum affine nonlinearity (`nl = 1, 6, 28`).
  - Pillar 3 (`Donoho_Stark` Discrete Uncertainty & Exact Saturations):
    - `64/64` structured/sparse signals (`32` NTT + `32` WHT across `N = 8, 16, 32, 64`) satisfy `|supp(f)| * |supp(f_hat)| >= N`.
    - `44/44` exact equality saturations (`|supp(f)| * |supp(f_hat)| = N`): `22/22` cyclic subgroup combs under NTT + `22/22` linear subspace indicators under WHT.
  - Pillar 4 (Controls & Guards):
    - `16/16` runtime negative controls PASS (`nc_mask = 65535`).
    - `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/fourier_ntt_goldilocks_parseval/verify_fourier_ntt_exact.py` (SHA-256 `8da24692df51992129fee1faeefd23197add8cb6582d1ad50ea4b4571fdff980`): `ORACLE_CROSSCHECK=PASS fields_matched=20/20 fnv1a_digest=14306687782284916046` (bit-exact parity with `src/omsci_fourier_ntt_goldilocks_parseval.om` and `experiments/fourier_ntt_goldilocks_parseval/fourier_ntt_cert.om`).

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/FourierNTTGoldilocksLaw.lean` (SHA-256 `fa6d53224503c1051c5a70806c00ddfe39b5405a1c00f4a3730fe7544c3a6a51`)
- **Command:** `lean -DwarningAsError=true proofs/FourierNTTGoldilocksLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `148/148` verified theorems (`130` universal/structural/certificate theorems in Sections 1-6 + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS in Section 7), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations, `0` `if_pos`/`if_neg`, `0` recursive `unfold`.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`148/148` theorems, standard core axioms only: `34` completely axiom-free `[]`, `37` `[propext]`, `66` `[propext, Quot.sound]`, `11` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/fourier_ntt_goldilocks_parseval.omp` | `672` B, `verify-capsule rc=0` | `f170b2b290632145af6a1555f40c34ca674d07b53b5a3b0d5cdab1f6675e1aad` |
| `paper/fourier_ntt_goldilocks_parseval.tex` | `PLURAL_PRONOUN_COUNT=0` | `2db3b24c37c2635f55c3219ea3d45f24ece9e85e422b5698110d63afd22834c1` |
| `paper/fourier_ntt_goldilocks_parseval.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `dfee5728bd74b47107342731dfeb4a952da405b45d5a3d57923dfdf7bc5e28d2` |
| `paper/fourier_ntt_goldilocks_parseval.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `41a97f9ddca6ed137c58e135f9a39a1778df212989f36d5424e1151da354b5e8` |
| `paper/fourier_ntt_goldilocks_parseval.cff` | `PLURAL_PRONOUN_COUNT=0` | `4fb0c79bfbd3d8c019f6369af39719a1220eea761102165cb4e73eb8eb63dd75` |
