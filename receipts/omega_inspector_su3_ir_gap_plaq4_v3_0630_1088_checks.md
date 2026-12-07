# Audit Receipt — Wave 1 IR Strong-Coupling Unconditional Full-Hilbert-Space 4D SU(3) Spectral Mass Gaps (`[0, 0.6300]` Degree-14 Pair & `[0, 1.0880]` 4-Link Plaquette `> 5/6`) (`su3_ir_gap_plaq4_v3_0630_1088`, Paper #491)

- **Date:** 2026-12-07
- **Author:** M. Drake Stapleton (ORCID: 0009-0002-6890-7111)
- **Hardware / Execution Scope:** `CPU_ONLY` (DGX Spark 20-core Grace ARM64 + Apple Silicon MacBook ARM64 + Raspberry Pi 5 `hub` ARM64), `Accelerator: NOT_RUN`, `XID_DELTA=N/A` (100% Pure Seeded Omega `OM-2` + Standalone Zero-Mathlib, Zero-`Classical.choice` Lean 4; zero C/GCC, zero Python, zero CUDA, zero Wolfram, zero Monte Carlo).

## 1. Verified Unconditional Full-Hilbert-Space IR Mass-Gap Certificates (v3)
- **Degree-14 2-Link Knabe Pair Gap (`L >= 2`, directly feeding Mathlib Module #41 `SU3OperatorGapBridge.su3_knabe_pair_implies_operator_norm_mass_gap`):**
  - Certified unconditionally on **`beta in [0, 0.6300]`** (`14 * r_01 <= 0.994406 < 1`, **`+34.9%`** past `0.4670`).
- **4-Link Plaquette Knabe Gap (`L >= 3`, across ALL admissible non-abelian physical 5-staple boundaries `S_0..S_3 in S_phys(beta)`):**
  - Certified unconditionally across all 7 contiguous intervals covering **`beta in [0, 1.0880]`** (`2,403,302` total Weyl/Schur polytope boxes; `572,857` on top rung `[1.0800, 1.0880]`):
    - `[0.0000, 0.6300]`: `gamma_P_lo = 0.981495` (`OM-2`) / `0.980188` (Lean `QPos`), `17,365` boxes
    - `[0.6300, 0.8600]`: `gamma_P_lo = 0.939825` (`OM-2`) / `0.938769` (Lean `QPos`), `44,759` boxes
    - `[0.8600, 1.0070]`: `gamma_P_lo = 0.887127` (`OM-2`) / `0.886762` (Lean `QPos`), `294,643` boxes
    - `[1.0070, 1.0350]`: `gamma_P_lo = 0.872405` (`OM-2`) / `0.872187` (Lean `QPos`), `434,776` boxes (`+0.0344` vs Paper #481)
    - `[1.0350, 1.0600]`: `gamma_P_lo = 0.855732` (`OM-2`) / `0.855311` (Lean `QPos`), `500,982` boxes
    - `[1.0600, 1.0800]`: `gamma_P_lo = 0.840602` (`OM-2`) / `0.840343` (Lean `QPos`), `537,920` boxes (**surpasses `beta_Kraft = 1.0800`**)
    - `[1.0800, 1.0880]`: `gamma_P_lo = 0.833961` (`OM-2`) / `0.833450` (Lean `QPos`, strictly `> 5/6 = 0.833333...`), `572,857` boxes
    - Honest below-`5/6` control `[1.1200, 1.1200]`: `gamma_P_lo = 0.768347` (`OM-2`) / `0.751552` (Lean `QPos`, `< 5/6`), `267,180` boxes
- **Dual-Node Bit-Exact `OM-2` Polytope Execution (`MacBook W=1 == Spark 20-core Grace W=20`):**
  - `experiments/ym_1pflop_ir_gap/su3_ir_gap_plaq4_v3_macos.out` == `experiments/ym_1pflop_ir_gap/su3_ir_gap_plaq4_v3_spark20.out`
  - Exact SHA-256: `4c7d607b6dfc53f744b02638b59947f44acf79875ca605f3e889c96667498732` (`SU3_PLAQ4_UNIF_LB_V3_STATUS=PASS checks_passed=38`, 4/4 `[S3]` controls PASS, `2m30.4s` on Spark 20-core).
  - 3x deterministic Spark static AArch64 ELF SHAs: `cfdd91941edd71f4211e4bbce5ca3315ba7f3ce220dcf94d3a271b761088545a` (`v3.om`), `1a9eebbe29d0f6e46f7bf300a8043875254e3553b7ed55749207bf4ecc0c9c19` (`v3_grace20.om`).

## 2. Lean 4 Formal Verification Gate (`0 sorry`, `0 native_decide`, Zero `Classical.choice`)
- **Standalone Dual-Node Proof (`proofs/SU3IRGapPlaq4V3Law.lean`):**
  - SHA-256: `28e96a15911addd15c43dd80f5cc92bcc8782926023cec269e3ece8adb05c52f` (`1,158` lines, `60,130` bytes)
  - Verified byte-identically on BOTH DGX Spark Lean `4.36.0` (`682.6 MiB` peak RSS `<= 1.5 GiB`, `0` swaps) AND MacBook Lean `4.32.2` (`nice -n 15 /Users/drakestapleton/.local/bin/lean -j 1`): `0` errors, `0` warnings, `sorry_count: 0`, `native_decide_count: 0`
  - Byte-identical `#print axioms` output SHA-256 (Spark == MacBook): `b016e63644afde5b5be17bc4c245328e2b9d8999c5c9caf644f68fd8b30c0b3b`
  - `#print axioms` (`27/27` = `15` positive `thm_01..15` + `12` `neg_ctrl_01..12`): `14/27 []`, `13/27 [propext, Quot.sound]` (`axioms: [propext, Quot.sound]`, ZERO `Classical.choice`)
- broken_model_controls: 12 (`neg_ctrl_01_trace_floor_tight`, `neg_ctrl_02_v8_concave_constant_sharp`, `neg_ctrl_03_v6_concave_constants_sharp`, `neg_ctrl_04_v3_rank1_endpoint_required`, `neg_ctrl_05_invalid_Z2p_prior_rejected`, `neg_ctrl_06_invalid_V33p_prior_rejected`, `neg_ctrl_07_omitting_2G_le_3smax_breaks_monotonicity`, `neg_ctrl_08_deg14_pair_fails_on_R1`, `neg_ctrl_09_honest_control_11200_below_5_6`, `neg_ctrl_10_missing_rung_breaks_cover`, `neg_ctrl_11_tampered_m1_c0L_fails`, `neg_ctrl_12_open_canyon_beta6_outside_ir_cert`, all refuted in Lean 4 kernel).

## 3. Pure-OM-2 Static Scan & 3-Node Bit-Exact 672-byte `OMSC01` Capsule Parity
- **All `4/4` Pure-`OM-2` Source Files Pass `omega-inspector scan --strict --json` (`rc=0 CLEAN`, `spill_regs=0`):**
  - `src/omsci_su3_ir_gap_plaq4_v3_0630_1088.om`: `rc=0 CLEAN` (`max_regs=10`, `spill_regs=0`), SHA-256 `5f6a6cee84ab619bfbab36d25f77c6f2442e5b0f8807fb955d5de6291d163ee7`
  - `src/omsci_su3_ir_gap_plaq4_v3_0630_1088_publish.om`: `rc=0 CLEAN` (`max_regs=9`, `spill_regs=0`), SHA-256 `0c62dc893902f77aa1fc8161277b8c6f0864831f281abdcd4d4c6d2b58f8031c`
  - `src/su3_ir_gap_plaq4_v3.om`: `rc=0 CLEAN` (`functions=205`, `max_regs=14`, `spill_regs=0`), SHA-256 `9e842ec3e7b16cbb919f782a488f9928fb993e0810d895f3cb37677d8ae11586`
  - `src/su3_ir_gap_plaq4_v3_grace20.om`: `rc=0 CLEAN` (`functions=213`, `max_regs=14`, `spill_regs=0`), SHA-256 `729ca6982c9846f5f8c376882ff5cb7fbcce35ea1cc6e5e98e95984bc50638db`
- **3-Node Bit-Exact 672-byte `OMSC01` Capsule (`paper/su3_ir_gap_plaq4_v3_0630_1088.omp`):**
  - Compiled and executed natively on **MacBook Apple Silicon (`a64macos`)**, **DGX Spark (`aarch64`)**, and **Raspberry Pi 5 `hub` (`aarch64`)**:
  - 3-node identical `.omp` SHA-256: `4d1f1a83563c66400c2ff80a6499c428faa2917461c73aaae9dd6406ac5f09ac` (`672` bytes)
  - 3-node identical witness stdout SHA-256: `61ef97627ab8dd59406535e87fb29a65a41c6b8058b94789cc73da95e340f786`
  - `OMH08_X0`: `0x218efd20cc014497` | `ROOT_DIGEST`: `0xc2341173a1c89830`
  - `omega-inspector verify-capsule`: `rc=0 PASS`; 1-bit tamper (`byte 192 ^= 1`): `rc=61 FAIL`
- **Fail-Closed `S9 PUBLISH` Dual-Node Parity & PDF Gate:**
  - Bit-exact identical across MacBook (`a64macos`) and DGX Spark (`aarch64`):
    - `paper/su3_ir_gap_plaq4_v3_0630_1088.tex`: SHA-256 `6f3ab1c11ae47b063d98b61b6d69e8c9ad67bb403d4756fda8362d14779ce1dc`
    - `paper/su3_ir_gap_plaq4_v3_0630_1088.zenodo.json`: SHA-256 `7c00e0cb89f61ff28b07b2842175cd9bcf61ecae3328671226d097251380f1a6` (`jq empty` PASS)
    - `paper/su3_ir_gap_plaq4_v3_0630_1088.cff`: SHA-256 `6d254876855ae8963276e3a1d2504aa6cb2c506888e8c9ffc3c7a5aef5f1da85`
  - Fail-closed 1-bit tamper test on BOTH MacBook and Spark: `rc=61`, zero-byte output.
  - Solo-author first-person singular audit: `PLURAL_HITS=0` (`I`/`my`/`me`, transparent AI provenance disclosure).
  - `tectonic` PDF build (`paper/su3_ir_gap_plaq4_v3_0630_1088.pdf`): `86,957` bytes, SHA-256 `1f82f35f6a5d19c8bcec90137464f3c95251211a10f858fbb674ce3c6491be4c`, `OVERFULL_HBOX: 0`.

## 4. Cross-Cited Live Zenodo Records (HTTP `200` Verified)
- Paper #481 (4-Link Plaquette Glauber Gap `v2`, `1.0350`): https://zenodo.org/records/24909412
- Paper #456 (Operator-Norm 4D `SU(3)` Transfer Mass Gap & `SU3OperatorGapBridge`): https://zenodo.org/records/24898856
- Paper #455 (4-Link `SU(3)` Plaquette Knabe-Gibbs Gap): https://zenodo.org/records/24898805
- Paper #489 (UV Waves 2–3 `Z_other/Z_Lambda` Peierls & Coupled 4-Ch Closure): https://zenodo.org/records/24935979
- Paper #490 (GB10 Wave 2 `508.859 PFLOP-s` & 14-Point 4D-FFT Atlas): https://zenodo.org/records/24937301

## 5. Honest Scope & Negative-Control Boundary
- Fixed lattice spacing `a > 0`; the `2,403,302`-box Weyl/Schur polytope sweep is computed by pure-`OM-2` (`src/su3_ir_gap_plaq4_v3.om`, `src/su3_ir_gap_plaq4_v3_grace20.om`) and its outward-rounded extrema plus all symbolic algebraic lemmas are Lean 4 `QPos` kernel-verified (`proofs/SU3IRGapPlaq4V3Law.lean`); intermediate crossover canyon `(1.0880, 6.0]`, physical `beta = 6.0`, and Clay continuum limit `a -> 0` remain explicitly open.
