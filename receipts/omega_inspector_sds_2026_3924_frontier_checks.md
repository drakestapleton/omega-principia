---
audit_metadata:
  paper_stem: sds_2026_3924_frontier
  audit_floor: "2026-11-28"
  hardware_scope: FULL_APU_CPU_AND_GB10_VFIO
  claims_gpu: true
  gpu_verdict: FULL_WORKLOAD_GPU_PASS
  workload_kind: gemm
  gemm_shape: cand2opt_x_M_x_48_and_cwc_pt16_hmma
  payload_bytes: 65536
  xid_delta: 0
  lean_verified: true
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - neg_ctrl_witness_flip_fails (SignedDiffSets2026WitnessesLaw.lean)
    - neg_ctrl_witness_overlap_fails (SignedDiffSets2026WitnessesLaw.lean)
    - neg_ctrl_witness_dup_fails (SignedDiffSets2026WitnessesLaw.lean)
    - neg_ctrl_witness_wrong_lam_fails (SignedDiffSets2026WitnessesLaw.lean)
    - neg_ctrl_witness_chunk_boundary_fails (SignedDiffSets2026WitnessesLaw.lean)
    - neg_ctrl_paley5_valid (SignedDiffSets2026NonexistCore.lean)
    - neg_ctrl_broken_c_init_fails (SignedDiffSets2026NonexistCore.lean)
    - neg_ctrl_turyn_not_vacuous (SignedDiffSets2026NonexistCore.lean)
    - neg_ctrl_paley5_mutant_breaks (SignedDiffSets2026NonexistCore.lean)
    - neg_ctrl_all_ones_not_sds (SignedDiffSets2026NonexistCore.lean)
    - neg_ctrl_tower_odd_violation (SignedDiffSets2026NonexistCore.lean)
    - neg_ctrl_non_selfConjugate_prime_5_in_Z_i (SdsCyclotomicBridge.lean)
    - neg_ctrl_non_unit_norm_fails_kronecker (SdsCyclotomicBridge.lean)
    - neg_ctrl_non_integral_norm_one_fails_kronecker (SdsCyclotomicBridge.lean)
    - neg_ctrl_composite_w6_fails_primePow_congruence (SdsCyclotomicBridge.lean)
---

# Omega Inspector, Lean 4, Turing Gain & GB10 Audit Receipt: `sds_2026_3924_frontier`

- **Date:** 2026-12-08 (UTC)
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`, sole human author; AI tooling disclosed via provenance notes)
- **Live Zenodo DOI:** `10.5281/zenodo.24971475` (Concept `10.5281/zenodo.24971474`, `https://zenodo.org/records/24971475`, HTTP `200 OK`)
- **Scope Separation:** All **3,924** settled 2026 `"Open"` Signed Difference Sets (`64` new constructions + `3,856` Theorem A/B nonexistence proofs + `4` hard $\mathbb{Z}_2^m$ Walsh-Hadamard proofs) and the preregistered `TURING-SDS-2026-P1` protocol (`n = 17,195` unseen `v > 250`) are 100% CPU-reproducible across Apple Silicon macOS, DGX Spark Grace AArch64, and Raspberry Pi 5 `hub` AArch64 without GPU hardware. Live 48-SM Blackwell GB10 Tier 5–6 Brouwer/CWC sweeps (`FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `gemm_shape=cand2opt_x_M_x_48_and_cwc_pt16_hmma`, `payload_bytes=65536`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `fault=0x00000000`, `PID_PRE=PID_POST=120229`, `pre_test_vec_rc=0`, `post_test_vec_rc=0`, `uefi_spi_touches=0`) tied Brouwer `A_3(15,9) = 81` and `A_3(14,7) = 243` and honestly yielded `0` new Brouwer/CWC world records beyond ties.

## 1. Pure Seeded `OM-2` Static, Literal-Capsule & 3-Node Bit-Exact `OMSC01` Audit

| Artifact | SHA-256 | Static / Gate Verdict |
|---|---|---|
| `src/omsci_sds_2026_3924_frontier.om` | `f47a08ac39c3698c7a2bb16b3bfa5eaa4a310cda38845ffa38487340585b5c4c` | `omega-inspector scan --strict CLEAN` (`max_regs=15`, `spill_regs=0`, `reg_over=0`, `param_over6=0`); `omsci_literal_audit_gate AUDIT_PASS` (`0` violations, `live_checked=53`, `dyn_odec_prints=24`) |
| `src/omsci_sds_2026_3924_frontier_publish.om` | `85bb7f994afaa1c86f2040881accd912fe2363161798d96b83c3bdd464bf59a3` | `omega-inspector scan --strict CLEAN` (`max_regs=11`, `reg_warn=0`, `spill_regs=0`, `reg_over=0`, `param_over6=0`); compiles on MacBook + Spark; `6/6` refusal guards (`tamper192`, `trunc671`, `trail673`, `trail720`, `cross-paper`, `empty` -> `rc=61`, `0` output bytes) |
| `paper/sds_2026_3924_frontier.omp` (`672`-byte capsule) | `11c93cbe967d3541b49669aaf7840a8b10921ed63f0e670ca3a1f014ec2b5fb7` | `omh08_x0=0x93a36b1575c05e2b`, `root_digest=0x3ad8b7397f13fa86`; **3-node bit-exact** (`Apple Silicon MacBook Darwin/arm64 == DGX Spark Linux/aarch64 == Raspberry Pi 5 hub Linux/aarch64`); `omega-inspector verify-capsule rc=0 PASS`, 1-bit tamper `rc=61` |
| `paper/sds_2026_3924_frontier.tex` | `91fa951b656158ee8f6bc0a4876818afe1a1dc9728abc67de90caba02c3128e0` | Strictly solo-author first-person singular (`0` editorial `we`/`our`/`ours`/`us`/`ourselves`) |
| `paper/sds_2026_3924_frontier.pdf` | `dec06002d112b1f5aca4e3433841b6ca9e9c22155ded1ebea4fc8059200610b6` | `tectonic 0.17.0` (`OVERFULL_HBOX: 0`, 4 pages) |
| `paper/sds_2026_3924_frontier.zenodo.json` | `39f54d7bd9e37f88953a9782ff42c081a94ceb9ccf49a5d0be0cb75d1e920574` | `jq empty` valid, canonical `"Stapleton, M. Drake"`, `"publication_type": "preprint"` |
| `paper/sds_2026_3924_frontier.cff` | `bf1d8814c41c290d76a3cd7e1be6be4428340b1a9770d9f46fb32355a0c21b0e` | Valid CFF 1.2.0 metadata |

### Live Witness Engine Output Summary (`src/omsci_sds_2026_3924_frontier.om`)
- `new_sds_cyclo=18 cyclo_ac=5036 cyclo_tamper_ac_bad=34`
- `new_sds_mult=46 mult_ac=6716 mult_tamper_ac_bad=26 total_bilinear_terms=2853064`
- `nonexist_thmA=2075 nonexist_thmB=1781 nonexist_failed=0`
- `yes_all_entries=176 yes_all_checks=831 yes_all_false_kills=0 new64_survived_ab=64`
- `z2_hard_survived_ab=4 z2_wh_invariants=4 total_settled_open=3924`
- `c_init_32_pairs=1089 c_init_31_broken_errs=1`
- `kraft_num=173447 kraft_den=262144 turing_active_ub=7016868128 turing_random_ub=2709484519 turing_delta_ub=4307383609`
- `ctrl_mem24_ub=-312000000 ctrl_mem2565_ub=-2565000000 ctrl_null_act_ub=-17598201386 ctrl_null_rnd_ub=-3573017231`
- `runtime_neg_ctrls=16 capsule_bytes=672 capsule_x0=0x93a36b1575c05e2b capsule_root=0x3ad8b7397f13fa86`

## 2. Three-Suite Lean 4 Formal Verification Audit (`114` Major Theorems / `277` Total Declarations, `15/15` Broken-Model Controls)

1. **`proofs/SignedDiffSets2026WitnessesLaw.lean`** (`2,225` lines, SHA-256 `e2e6eb0e91fffe45c4e9fa73354a12867473095097e1fd1142557cf545a07e8a`):
   - Standalone Lean `4.36.0` (`0` imports, `0` `set_option`, `exit 0`, `0` errors/warnings, `sorry_count: 0`, `native_decide_count: 0`).
   - `73` major headline theorems (`140` total `theorem` declarations): `checkSDSBool_sound`, `checkSDSChunksBool_sound`, all `64/64` brand-new live 2026 `"Open"` SDS witnesses (`witness_01`..`witness_64`), master conjunction `all_64_live_2026_open_sds_exist`, `smoke_paley5_passes`, and `5/5` axiom-free (`[]`) broken-model controls (`neg_ctrl_witness_*`).
   - `#print axioms`: strictly subset of `[propext, Classical.choice, Quot.sound]`.
2. **`proofs/SignedDiffSets2026NonexistCore.lean`** (`2,880` lines, SHA-256 `f79e12c511994db84e8ba51cc6b0e36256f6def30b9607d1623adee2f9adafd3`):
   - Standalone Lean `4.36.0` (`0` imports, `exit 0`, `0` errors/warnings, `sorry_count: 0`, `native_decide_count: 0`).
   - `18` `#print axioms`-audited major theorems (`101` total `theorem` declarations): `5` Universal `C_init = 32` SM121 `HMMA.16816` Dual-`(C, E)` bijection theorems, `3` Theorem A & B soundness theorems, `4` hard elementary-abelian $\mathbb{Z}_2^m$ nonexistence theorems (`SDS(64,58,42,Z_2^6)`, `SDS(64,58,22,Z_2^6)`, `SDS(128,122,22,Z_2^7)`, `SDS(128,124,60,Z_2^7)`), and `6/6` broken-model controls (`neg_ctrl_*`).
3. **`proofs/SdsCyclotomicBridge.lean`** (`1,163` lines, SHA-256 `2f627e1f4fc8d55f6f01aacd5288b29b8f83bf20ce6be76953065503d87ceae9`):
   - Lean 4 + Mathlib `v4.35.0` (`lake env lean` `exit 0`, `0` errors/warnings, `sorry_count: 0`, `native_decide_count: 0`).
   - `23` `#print axioms`-audited major theorems (`36` total `theorem` declarations): canonical cyclotomic complex conjugation (`3`), unified Frobenius self-conjugate prime-power divisibility (`7`), Kronecker root-of-unity torsion (`5`), prime-power cyclotomic $\mathbb{Z}$-basis bridge (`4`), and `4/4` broken-model controls (`neg_ctrl_*`).

## 3. Preregistered Active vs Random Turing Gain (`TURING-SDS-2026-P1`)

- Protocol: `omega-turing-swarm/v1.14` (M. Drake Stapleton, DOI `10.5281/zenodo.23437498`, `https://zenodo.org/records/23437498`, HTTP 200).
- Pre-discovery seal: `experiments/omega_8h_frontier/turing_sds_protocol/profile_P.json` (`7d7f08ea56fe5a793de23b0639932e6f79e038858dff32acd6c06610bf644683`, `test_query_history = NONE`, exact Kraft sum `173447/262144 = 0.661648 <= 1.0`, `4,317` candidate rules, `B_q = 24` queries, `B_ops = 10,000`).
- Blinded unseen `v > 250` (`n = 17,195`): Active `frozen_active_rule_v1` `+7016.868128 T_ideal` (`+0.408076 T_ideal/obs`, `0` FP, `779` FN) vs Random `frozen_random_rule_v1` `+2709.484519 T_ideal` (`+0.157573 T_ideal/obs`, `1,814` FP, `915` FN) = `+4307.383609 T_ideal` (`2.59x`).
- Negative controls: Lemma 2 Memorizer `-312.000000` / `-2565.000000 T_ideal` (`<= 0 PASS`); Shuffled-Label Null Active `-17598.201386` / Random `-3573.017231 T_ideal` (`<= 0 PASS`). `T_real` and `T/J` explicitly `NOT_RUN`.
