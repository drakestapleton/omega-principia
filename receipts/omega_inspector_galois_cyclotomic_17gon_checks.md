---
audit_metadata:
  stem: galois_cyclotomic_17gon
  hardware_scope: CPU_ONLY
  claims_gpu: false
  gpu_verdict: NOT_RUN
  xid_delta: N/A
  lean_file: proofs/GaloisCyclotomic17GonLaw.lean
  lean_version: "4.32.2 (Standalone Zero-Mathlib)"
  lean_theorems: 168
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_cube_two_has_rat_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_cube_two_in_gauss17_tower
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_trisect_60_has_rat_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_heptagon_has_rat_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_nonagon_has_rat_root
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_fermat5_is_prime
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_fermat5_wrong_factor
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_all_cyclotomic_flat
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_phi17_perturbed_c0
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_phi12_perturbed_c2
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_phi20_wrong_deg
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_phi16_wrong_eval1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_phi15_wrong_eval1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_p17_perturbed_c4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_p17_perturbed_c1
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_17_is_rat_square
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_5_is_rat_square
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: GaloisCyclotomic17GonLaw.neg_ctrl_gauss17_collapses_deg2
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# `omega-inspector` & Standalone Lean 4 Verification Receipt — `galois_cyclotomic_17gon` (Paper #542)

- **Title:** Exact Zero-Float Galois Theory, Cyclotomic Factorization, Wantzel's 1837 Impossibility Theorems, and Gauss's 1796 Construction of the Regular 17-gon: A 168-Theorem Zero-Sorry Lean 4 Formalization
- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, solo human author; AI tooling disclosed; `PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`)
- **Hardware Scope:** `CPU_HOST_VERIFIED` / `CPU_ONLY` (Apple Silicon MacBook `a64macos` runtime + default Linux AArch64 `omc` compilation verified; `gpu_verdict: NOT_RUN`, `XID_DELTA=N/A`; zero GPU claims, zero CUDA, zero C, zero `gcc`, zero `libc`, zero Wolfram)
- **Honest Claim-to-Proof Boundary:** Squaring the circle (transcendence of $\pi$, Lindemann 1882), the general insolvability of the quintic by radicals (Abel-Ruffini), and the open question of whether infinitely many Fermat primes exist remain strictly outside this algebraic quadratic-tower and cyclotomic scope. All finite cyclotomic factorizations ($\Phi_1..\Phi_{60}$ and non-flat $\Phi_{105}$), Gauss 1796 period-tower and depth-3 quadratic-tower certificates, maximal real subfield $\Psi_{5,7,9,13,17}$ identities, Fermat number $F_0..F_5$ primality/composite/coprimality proofs, and Wantzel 1837 arbitrary-depth cubic-tower obstructions are `100%` unconditional.

## 1. Static `omega-inspector scan --strict` & Cross-Target `omc` Audits

| File | Verdict | `rc` | Functions | `max_regs` | `reg_warn` | `reg_over` | `spill_regs` | `param_over6` | Linux AArch64 `omc` | SHA-256 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| `src/omsci_galois_cyclotomic_17gon.om` | `CLEAN` | `0` | `101` | `11` | `0` | `0` | `0` | `0` | `PASS` (`48176` B) | `4de271b6a04dcd18fce04f71314d3dd4ec27679255965c9bf68e37bf6812693f` |
| `src/omsci_galois_cyclotomic_17gon_publish.om` | `CLEAN` | `0` | `25` | `8` | `0` | `0` | `0` | `0` | `PASS` (`30388` B) | `570865f8756c8144b74745a43b99a053f9941424224515f5458038ba605a7f4e` |
| `experiments/galois_cyclotomic_17gon/galois_cyclotomic_cert.om` | `CLEAN` | `0` | `63` | `11` | `0` | `0` | `0` | `0` | `PASS` (`38656` B) | `6705d9a6a41401eda9ed34e0b44952c0871f7285877b13a2291595758b27a0dd` |

## 2. `OMSC01` Capsule Integrity, Tamper Controls & Independent Oracle Parity

- **Capsule:** `paper/galois_cyclotomic_17gon.omp` (`672` bytes, SHA-256 `28d4f91fa4552563a9091142e21c5a195e917cc78cbf5720d32abb483992e406`)
- **`omh08_x0`:** `0x895de58905ae9fe8`
- **`root_digest`:** `0x4b7d6bcc92eaa685`
- **Emission parity:** `argv[1]` file output and stdin `CAPS` output are bit-exact (`cmp` `rc=0`).
- **Verification & Tamper:**
  - `VERI` on valid capsule: `VERI_PASS omh08_x0=0x895de58905ae9fe8` (`rc=0`).
  - `omega-inspector verify-capsule`: `rc=0 PASS`.
  - 1-bit tamper (`byte[64] ^= 1`): witness `VERI` returns `rc=61`, `omega-inspector verify-capsule` returns `rc=61`, fail-closed publisher returns `rc=61` and emits `0` bytes.
- **Runtime suites verified inside `src/omsci_galois_cyclotomic_17gon.om` (`83/83` exact checks + `18/18` runtime NCs):**
  - Pillar 1 (`65/65`): all `60` flat cyclotomic polynomials `Phi_1..Phi_60` (`prod_{d|n} Phi_d = x^n - 1`, `deg = phi(n)`, palindromicity, `Phi_n(1)`, `max|c_k| = 1`), non-flat `Phi_105` (`deg = 48`, `c_7 = c_41 = -2`, `height = 2`, `Phi_105(1) = 1`), and `4/4` primitive pseudo-division `Z[x]` GCDs (`gcd(x^12-1, x^18-1) = x^6-1`, `gcd(x^15-1, x^25-1) = x^5-1`, `gcd(Phi_15, Phi_21) = 1`, `gcd(Phi_17, Phi_17') = 1`).
  - Pillar 2 (`2/2`): Gauss 1796 17-gon period tower mod `Phi_17` (`eta_0 + eta_1 = -1`, `eta_0 * eta_1 = -4`, `(eta_0 - eta_1)^2 = 17`, `u_0 + u_2 = eta_0`, `u_0 * u_2 = -1`, `u_1 + u_3 = eta_1`, `u_1 * u_3 = -1`, `2*u_1 = (eta_0 + 1)*u_0 - eta_0 - 3`, `v_j + v_{j+4} = u_j`, `v_j * v_{j+4} = u_{(j+1) mod 4}`, `P_17(v_j) = 0` for `8/8` conjugates, exact `prod(T - v_j) = P_17(T)`) + zero-float `10^9` nested-radical bracket `2*cos(2*pi/17)*10^9 in [1864944456, 1864944460]` (center `1864944458`).
  - Pillar 3 (`16/16`): maximal real subfield reciprocal identities `x^(phi(n)/2) * Psi_n(x + x^-1) = Phi_n(x)` for `n = 5, 7, 9, 13, 17` (`5/5`), Fermat primes `F_0..F_4` (`3, 5, 17, 257, 65537` with Pepin residues) + Euler composite `F_5 = 4294967297 = 641 * 6700417` + `15/15` pairwise coprime pairs (`7/7`), and Wantzel 1837 cubic non-root rational + modular obstructions for `x^3 - 2` (`4` cands, mod `7`), `8x^3 - 6x - 1` (`8` cands, mod `2`), `x^3 + x^2 - 2x - 1` (`2` cands, mod `2`), and `x^3 - 3x + 1` (`2` cands, mod `2`) (`4/4`).
  - Pillar 4: `18/18` runtime negative controls PASS (`nc_mask = 262143 = 0x3ffff`), `6/6` `OMSC01` capsule guards (`rc=61..66`) PASS.
- **Independent Python Cross-Check:** `experiments/galois_cyclotomic_17gon/verify_galois_exact.py` (SHA-256 `931bbe9357424b54db8025d1f4ea199ba6eb6e5ab6090e5fbc6326f5967e0c77`): `PYTHON_EXACT_ORACLE_CROSSCHECK PASS: phi_1_60_and_105=61/61 gauss17_exact=PASS real_1e9=1864944458.809 om2_checks=83/83 om2_neg_ctrls=18/18`.

## 3. Standalone Zero-Mathlib Lean 4 Verification

- **File:** `proofs/GaloisCyclotomic17GonLaw.lean` (SHA-256 `b14bcd4c7e7db8e51e6ea017be50e866159ab7303a66b5216f36489af09a2747`)
- **Command:** `lean -DwarningAsError=true proofs/GaloisCyclotomic17GonLaw.lean` -> `rc=0`, `0` errors, `0` warnings (`Lean 4.32.2`).
- **Counts:** `168/168` verified theorems (`150` universal/structural/certificate theorems + `18` `neg_ctrl_*` broken-model negative controls refuted and PASS), `sorry_count: 0`, `native_decide_count: 0`, `0` custom `axiom` declarations.
- `#print axioms: [propext, Classical.choice, Quot.sound]` (`168/168` theorems, standard core axioms only: `64` completely axiom-free `[]`, `6` `[propext]`, `1` `[Quot.sound]`, `50` `[propext, Quot.sound]`, `47` `[propext, Classical.choice, Quot.sound]`).

## 4. Published Bundle Artifacts & Typography Gate

| Artifact | Gate / Check | SHA-256 |
|---|---|---|
| `paper/galois_cyclotomic_17gon.omp` | `672` B, `verify-capsule rc=0` | `28d4f91fa4552563a9091142e21c5a195e917cc78cbf5720d32abb483992e406` |
| `paper/galois_cyclotomic_17gon.tex` | `PLURAL_PRONOUN_COUNT=0` | `fe6c9d8d933e6eb37132caf41277942250dc10ec058689dde93d91d8a9d627e8` |
| `paper/galois_cyclotomic_17gon.pdf` | `3` pp., `OVERFULL_HBOX=0`, `MISSING_CHAR=0` | `3dd21c7ef0723f2435def9f1ea79204d644fe70e2242d68501cbfc6b44edf1ec` |
| `paper/galois_cyclotomic_17gon.zenodo.json` | `jq .` valid, `ZENO == ZEN1`, `PLURAL_PRONOUN_COUNT=0` | `a193566cda0b930f277a59c7f98320ae1143d206cf21d398e30854238b13301f` |
| `paper/galois_cyclotomic_17gon.cff` | `PLURAL_PRONOUN_COUNT=0` | `5addac87649376dff7050fa2154e32f3b78de0b9ebd44d5ea3539a5884c2c06e` |
