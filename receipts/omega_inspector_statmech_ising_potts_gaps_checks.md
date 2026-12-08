---
audit_metadata:
  paper_id: paper521_statmech_ising_potts_gaps
  stem: statmech_ising_potts_gaps
  hardware_scope: CPU_HOST_VERIFIED
  claims_gpu: false
  lean_file: proofs/StatMechIsingPottsLaw.lean
  lean_version: "4.32.2"
  lean_theorems: 86
  sorry_count: 0
  native_decide_count: 0
  axioms:
    - propext
    - Classical.choice
    - Quot.sound
  broken_model_controls:
    - name: neg_ctrl_1_false_ising_xc_rational
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_2_broken_kw_involution
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_3_inverted_ising_pell_lo
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_4_inverted_ising_pell_hi
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_5_baxter_q4_not_first_order
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_6_baxter_q5_not_continuous
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_7_false_highT_onsager_zero
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_8_false_lowT_onsager_pos
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_9_classic_peierls_fails_at_x4
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_10_peierls_diverges_at_x3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_11_dobrushin_2d_fails_at_5_3
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_12_dobrushin_3d_fails_at_7_5
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_13_inverted_potts3_pell_lo
      refuted: true
      status: REFUTED_AS_EXPECTED
    - name: neg_ctrl_14_false_cw_eigenvalue_outside
      refuted: true
      status: REFUTED_AS_EXPECTED
---

# Receipt: Paper #521 — `statmech_ising_potts_gaps`

- **Title:** Exact Zero-Float Algebraic and Interval Certification of 2D Ising and 3-State Potts Phase Transitions, Fourier-Dual Collatz-Wielandt Spectral Gaps, Peierls and Dobrushin Bounds, and 86-Theorem Zero-Sorry Lean 4 Formalization
- **Author:** M. Drake Stapleton (`Stapleton, M. Drake`, ORCID `0009-0002-6890-7111`, AIEN) — solo-author voice (`PLURAL_PRONOUN_COUNT=0` across `.tex`, `.zenodo.json`, `.cff`).
- **Date:** 2026-12-07
- **Hardware Scope:** `CPU_HOST_VERIFIED` (Apple Silicon MacBook `a64macos`; zero GPU claims; zero C/GCC/libc/CUDA/Wolfram).

## 1. Formal Lean 4 Verification (`proofs/StatMechIsingPottsLaw.lean`)

- **Command:** `lean -DwarningAsError=true proofs/StatMechIsingPottsLaw.lean`
- **Result:** `rc=0`, `0` errors, `0` warnings (Lean `4.32.2`, standalone zero-Mathlib).
- **Counts:** `86/86` theorems verified (`72` positive + `14/14` broken-model `neg_ctrl_1..14` refuted), `sorry_count: 0`, `native_decide_count: 0`, `#print axioms: [propext, Classical.choice, Quot.sound]` (`13/14` `neg_ctrl_*` and all concrete Pell/Peierls/Dobrushin/separation certificates depend on `[]` — zero axioms).
- **SHA-256 (`proofs/StatMechIsingPottsLaw.lean`):** `f79dacaca232b65dd99964760a42425c9e5ab43232acdf88813b51ee7c3b852d` (byte-identical copy of `experiments/statmech_ising_potts_gaps/StatMechIsingPottsLaw.lean`).

## 2. Verbatim `omega-inspector` Static & Capsule Audit (Zero Wolfram)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":121,"edges":218,"max_regs":13,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_statmech_ising_potts_gaps.om` — Linux AArch64 default `omc` ELF compile: `PASS`, 51 KB; Darwin `a64macos` Mach-O compile + ad-hoc codesign: `PASS`)

```text
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":21,"edges":33,"max_regs":11,"reg_warn":0,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```
(`src/omsci_statmech_ising_potts_gaps_publish.om` — Linux AArch64 default `omc` ELF compile: `PASS`, 31 KB; Darwin `a64macos` Mach-O compile + ad-hoc codesign: `PASS`)

```text
{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x46659329ed34881f","root_digest":"0xf35485155d34355b"}
```
(`paper/statmech_ising_potts_gaps.omp`)

- **1-Bit Tamper Refusal (bit 0 flipped at byte 64):**
  - `omega-inspector verify-capsule`: `rc=61`, `verdict=FAIL`
  - Witness engine (`VERI` on tampered capsule): `rc=61`, `VERI_FAIL rc=61`
  - Publisher (`TEX1` on tampered capsule): `rc=61`, `0` bytes emitted

## 3. Witness Engine Output (`./build/omsci_statmech_ising_potts_gaps < /dev/null`)

```text
OMSC01_STATMECH_ISING_POTTS_GAPS_WITNESS
  pillar1_kw_rings_pell_baxter PASS zsqrt2=1+sqrt2 zsqrt3=1+sqrt3 pell=9/9 baxter=4_vs_5 nc=6/6
  pillar2_ising_cw_gaps PASS enclosures=61/61(L2..8_rat=56,L2..6_xc=5) sep_L8>2500x nc=2/2
  pillar3_potts3_cw_gaps PASS enclosures=31/31(L2..5_rat=28,L2..4_yc=3) sep_L5>58x nc=2/2
  pillar4_peierls_dobrushin_lean4 PASS peierls_uncond=4/4 saw_param=1/1 dob=Z2,Z3 lean4=86/86(14_NC) nc_runtime=14/14 guards=6/6
  sealed_capsule PASS bytes=672 omh08_x0=0x46659329ed34881f root_digest=0xf35485155d34355b
OMSC01_STATMECH_ISING_POTTS_GAPS_WITNESS: PASS
```

## 4. Artifact SHA-256, Typesetting & Honest Scope Boundaries

- `proofs/StatMechIsingPottsLaw.lean`: `f79dacaca232b65dd99964760a42425c9e5ab43232acdf88813b51ee7c3b852d`
- `src/omsci_statmech_ising_potts_gaps.om`: `56b9074b32769428e3a931044b8e141a92ce27019ab174a8ff8dd9ea9149a134`
- `src/omsci_statmech_ising_potts_gaps_publish.om`: `077579a3ee19343ada5bf2b66ab2538ec4a724b051d05372bf285017f489e2bb`
- `paper/statmech_ising_potts_gaps.omp` (`672` bytes): `fde73168e996109afeafeca0d931aebc93d01556212f4b4e1df15fc8d3244a8b` (`CAPS` stdout SHA-256 identical)
- `paper/statmech_ising_potts_gaps.tex`: `927936786408b15a33c39c06f76a26030b985cfcc146b31cdca730c22fcb96a4`
- `paper/statmech_ising_potts_gaps.pdf`: `affaa58c7744f69d6f32d193607fc12321d0c2685f1882715688caf69ce4d5eb` (`tectonic`, `OVERFULL_HBOX=0`)
- `paper/statmech_ising_potts_gaps.zenodo.json`: `761aef1e9043270182b2371d7779b7ad80ee35d6bff4d4304a41b50b08440dd0` (`jq .` valid)
- `paper/statmech_ising_potts_gaps.cff`: `2482199ddeee44621fd3827f8564cb9328fb2f4c6a6c3285b5ce6d32d1a55778`
- **Source & Experiment Receipts (`experiments/statmech_ising_potts_gaps/RECEIPT.md`):**
  - `statmech_ising_potts_cert.om`: `93330b371e4ef0b5ed30302490a25eeed82df03d2712cca302658362d4d8e3fa`
  - `verify_statmech_exact.py`: `f91138ef9758067060c5b6504756fba8baa8042cc8cfb38d3b290bf47bba47a3` (`92/92` enclosures bit-exact to last ppb, spin-vs-dual trace similarity PASS, `14/14` independent negative controls PASS)
  - **Honest Claim-to-Proof Scope:** `CPU_HOST_VERIFIED` (zero GPU claims). The closed-loop Peierls bounds ($x = 5, 4, 11/3$), Dobrushin uniqueness ($\mathbb{Z}^2$ at $x < 5/3$, $\mathbb{Z}^3$ at $x < 7/5$), Kramers-Wannier duality, $9/9$ Pell convergent brackets, Baxter boundary ($q \le 4$ vs $q \ge 5$), and all `92/92` finite-strip Fourier-dual Collatz-Wielandt spectral-gap enclosures are **100% unconditional**. The single refined SAW-parametric Peierls bound at $x = 10/3$ ($\langle \sigma_0 \rangle^+ \ge 16921/11826721$) is **explicitly conditional** on the external square-lattice self-avoiding-walk connective-constant bound $\mu_2 \le 27/10 = 2.70$ ($N_{\mathrm{enc}}(\ell) \le (\ell/2 - 1)(27/10)^{\ell - 2}$).
