---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "su3_gb10_v6_3step_hyp_rg16_and_b222_ds"
  gpu_verification:
    scope: "FULL_WORKLOAD_GPU_PASS"
    workload_kind: "gemm"
    payload_bytes: 40501248
    gemm_shape: "4x1536x1536x112"
    hardware: "NVIDIA GB10 Grace Blackwell (SM121, 48 SMs, 384 Warps, 192 Tensor Cores)"
    driver_mode: "Zero-CUDA pure seeded OM-2 OOM-immune 8-channel VFIO v6 (/tmp/omega_vfio_kern.shm, PID 66403, oom_score_adj=-1000, SLICE_UNCACHED=0x7c0000000, wrapped in gb10-vfio-guard)"
    nvidia_mods: 0
    xid_delta: 0
    dmesg_base: 0
    dmesg_after: 0
    fault: "0x00000000"
    total_launches: 64744
    max_payload_bytes: 40501248
    gemm_shapes:
      - "4x1536x1536x112"
      - "1536x1536x112"
  lean4:
    files:
      - "proofs/SU3Gb10Hyp3StepRgAndB222DsLaw.lean"
    theorems_checked: 32
    sorry_count: 0
    native_decide_count: 0
    axioms:
      - "propext"
    negative_control: "refuted (16/16 broken-model negative controls refuted identically on Spark Lean 4.36.0 and MacBook Lean 4.32.2, zero Classical.choice)"
    broken_model_controls:
      - name: "neg_ctrl_01_ape2_violates_subunity_at_k3"
        refuted: true
      - name: "neg_ctrl_02_bare_b6000_fails_small_field_all3_levels"
        refuted: true
      - name: "neg_ctrl_03_b5600_hyp_does_not_contract_L1_to_L3"
        refuted: true
      - name: "neg_ctrl_04_raw_bf16_b5600_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_05_raw_bf16_b5800_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_06_raw_bf16_b6000_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_07_raw_bf16_b6200_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_08_raw_bf16_b6500_L3_fails_1e6"
        refuted: true
      - name: "neg_ctrl_09_ape2_leaks_at_distance_2"
        refuted: true
      - name: "neg_ctrl_10_nc1_ising_pair_lb_breaks_b050"
        refuted: true
      - name: "neg_ctrl_11_nc1_ising_pair_ub_breaks_b075"
        refuted: true
      - name: "neg_ctrl_12_naive_haar_tv_ub_exceeds_1_at_b050"
        refuted: true
      - name: "neg_ctrl_13_raw_bf16_b222_b050_fails_1e6"
        refuted: true
      - name: "neg_ctrl_14_raw_bf16_b222_b075_fails_1e6"
        refuted: true
      - name: "neg_ctrl_15_monolithic_4x1536_violates_16mib"
        refuted: true
      - name: "neg_ctrl_16_fixed_a_does_not_claim_clay_continuum_gap"
        refuted: true
---

# Phase-3 Track-3 Flagship Audit Receipt — Live 48-SM Blackwell GB10 `v6` Three-Step Strict-`HYP` Balaban RG ($16^4 \to 8^4 \to 4^4 \to 2^4$, `2.97M` Live Zero-CUDA `SU(3)` MatMuls, `100.0%` Level-3 Closure at $\beta \ge 6.00$) & Ozaki-3 `B_{2×2×2}` True-Joint Dobrushin–Shlosman Contraction Map (`94.4M` Live All-Pairs `SU(3)` Traces)

- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`; sole human author; AI tooling disclosed in provenance).
- **Date:** 2026-12-06
- **Continues Live Zenodo Series:**
  - Paper `#444` (prior live 48-SM GB10 `v6` 2-step APE Balaban RG $16^4 \to 8^4 \to 4^4$): `https://zenodo.org/records/24895000` (`10.5281/zenodo.24895000`)
  - Paper `#449` (live 48-SM GB10 `v6` `155.7M`-trace Knabe–Gibbs zero-field refutation): `https://zenodo.org/records/24897311` (`10.5281/zenodo.24897311`)
  - Paper `#453` (CPU-only Wave 27 all-$k$ sub-unity `HYP` locality & 3-step scale-dependent $\kappa_B(\beta)$ RG): `https://zenodo.org/records/24898711` (`10.5281/zenodo.24898711`)
  - Paper `#455` (physical 4D-realizable 4-link plaquette Glauber gap $\gamma_P > 5/6$ surviving to $\beta \approx 2.00$): `https://zenodo.org/records/24898805` (`10.5281/zenodo.24898805`)
  - Paper `#456` (Mathlib Module `#41` operator-gap bridge Links A + B + B$\to$A): `https://zenodo.org/records/24898856` (`10.5281/zenodo.24898856`)
- **Live Silicon Scope:** `scope=FULL_WORKLOAD_GPU_PASS` `workload_kind=gemm` `payload_bytes=40501248` (`10,125,312 B` per anti-wedge launch for 3-step `HYP` RG and `9,437,184 B` per launch for `B_{2×2×2}` DS — strictly `< 16 MiB`), live OOM-immune 8-channel `omega-vfio-compute-32g-v6 36 --reflex` (`PID_PRE=66403 == PID_POST=66403`, `oom_score_adj=-1000`, `SLICE_UNCACHED=0x00000007c0000000`, wrapped in `gb10-vfio-guard`, `pre_tv=0`, `post_tv=0`, `245,982 + 845 = 246,827` live IPC ops, `NVIDIA_MODS=0`, `XID_DELTA=0`, `fault=0x00000000`).
- **Pure Seeded `OM-2` Purity (Zero C, Zero `gcc`, Zero CUDA, Zero `nvidia.ko`, Zero Python, Zero Wolfram):**
  - 3-step strict-`HYP` + 8-path Balaban RG GPU engine: `src/su3_gb10_3step_hyp_rg16_gpu.om` (`omega-inspector scan --strict CLEAN`, `functions=256, max_regs=15, reg_over=0, spill_regs=0, param_over6=0`, SHA-256 `ec270b52a0488a375fffd3baeebfeaa4e223e3fbd515b419c10ba26f33d23e85`). Built-in self-tests (`receipts/gb10_paperh/hyp3_selftest_cov.txt`, SHA-256 `65ba7b01e2e2acddd8792d3aa2f9bf415cc2cd0a355764b14edc62e3b64a3350`): `SU3_GB10_SM121_SELF_TEST: PASS` (`unitarity_max_err=0.0000000`, `ozaki3_max_abs_err_fp64=0.0000001`), `HYP_GAUGE_COV_SELF_TEST max_hyp_cov_err=0.0000009 max_unit_err=0.0000000 status=PASS` (`16,384` Haar-random $8^4$ links), and **`HYP_STRICT_LOCALITY_SELF_TEST hyp_dist2_err=0.0000000 ape2_dist2_err=0.0142431 status=PASS`**.
  - `B_{2×2×2}` True-Joint Dobrushin–Shlosman GPU engine: `src/su3_gb10_b222_ds_gpu.om` (`omega-inspector scan --strict CLEAN`, `functions=256, max_regs=15, reg_over=0, spill_regs=0, param_over6=0`, SHA-256 `d64c423593a278ad2e2a3b5a833a39dd328dab430d2fde90625c4fb0fb25a9e6`). Built-in self-tests (`receipts/gb10_paperh/b222_ds_selftest.txt`, SHA-256 `71e93cefb092bf40505f32a877525c5f4079560d716bc6fdb966695546dd8e0a`): `SU3_GB10_SM121_SELF_TEST: PASS` and **`B222_STAPLE_SELF_TEST max_staple_err=0.0000000 same_bc_dist=0.0000000 status=PASS`**.
- **Dual-Node Zero-Choice Lean 4 Companion:** `proofs/SU3Gb10Hyp3StepRgAndB222DsLaw.lean` (SHA-256 `4c300a93d3a6905f46282b0e88e27b515d229ffd8e8addb79075fc957fd606e7`) — **`32/32` declarations** (`16` positive theorems + `16` `neg_ctrl_01..16`, **`31/32` `#print axioms` = `[]`**, **`1/32` `#print axioms` = `[propext]`**, **ZERO `Classical.choice`**, **ZERO `Quot.sound`**, `0 sorry`, `0 native_decide`, `0 warnings`). Verified byte-identical on DGX Spark Lean `4.36.0` (`0.76 s`, peak RSS `492,612 kB` = `481.1 MiB <= 1.5 GiB`) and MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`), `#print axioms` SHA-256 `580d341cf4af2234ad8cc65ece2babb208693b73fb4dffb596ff2c99f430cc16`.

---

## 1. Live 48-SM Blackwell GB10 `v6` Three-Step Strict-`HYP` + 8-Path Balaban RG ($16^4 \to 8^4 \to 4^4 \to 2^4$, `2,967,552` Live Zero-CUDA `SU(3)` MatMuls)

Extending Paper `#444`'s 2-step APE GPU blocking and Paper `#453`'s CPU-only Wave 27 strict-`HYP` scaling directly onto live 48-SM Blackwell GB10 `v6` silicon, I executed **three consecutive RG steps ($16^4 \to 8^4 \to 4^4 \to 2^4$, $b^3 = 8$) with ZERO CPU reset between Level 1, Level 2, and Level 3**, applying exact 3-level nested Hasenfratz–Knechtli 4D hypercubic smearing $\mathrm{HYP}(\alpha_1=0.75, \alpha_2=0.60, \alpha_3=0.30)$ at each scale (proved in Lean 4 to satisfy universal strict sub-unity locality $R_{\mathrm{HYP}}^{(k)} = (1 - 2^{-k}) a_k < 1\,a_k$ for all $k \in \mathbb{N}$, whereas iterated `APE-2` exceeds $1\,a_k$ for all $k \ge 2$). Each run evaluates **`494,592` live Zero-CUDA `SU(3)` matmuls** (`393,216` L1 Oz + `49,152` L1 Raw + `24,576` L2 Oz + `24,576` L2 Raw + `1,536` L3 Oz + `1,536` L3 Raw) across `40,997` live `v6` IPC ops (`6` runs = **`2,967,552` live `SU(3)` matmuls**, `245,982` live IPC ops, `receipts/gb10_paperh/gb10_v6_hyp3_b*.txt`):

| Run ($\beta$, `n_hyp`) | L1 ($16^4 \to 8^4$) $\langle P_1\rangle$ CPU == GPU | L1 $\langle r_8\rangle$ / $f(r_8<1)$ | L2 ($8^4 \to 4^4$) $\langle P_2\rangle$ CPU == GPU | L2 $\langle r_8\rangle$ / $f(r_8<1)$ | L3 ($4^4 \to 2^4$) $\langle P_3\rangle$ CPU == GPU | L3 $\langle r_8\rangle$ / **`f(r_8 < 1)`** | 3-Step `L_sc15` (`0.15β`) L1 $\to$ L2 $\to$ L3 | 3-Step `path` / `unit` / `r` | Oz vs Raw Flips |
|---|---:|---|---:|---|---:|---|---|---:|---:|
| **`5.60`, `h=1`** | `0.7203682 == 0.7203682` | `1.0860` / `37.55%` | `0.6014995 == 0.6014995` | `1.2130` / `20.02%` | `0.6524757 == 0.6524757` | `1.3032` / **`9.38%`** (IR flow) | `0.385 -> 0.312 -> 0.255` | `3e-7 / 6e-7 / 2e-7` | **`0` vs `9`** |
| **`5.80`, `h=1`** | `0.8116202 == 0.8116202` | `0.9294` / `70.59%` | `0.7944846 == 0.7944846` | `0.8843` / `78.13%` | `0.9098644 == 0.9098644` | `0.8352` / **`84.38%`** (UV flip!) | `0.477 -> 0.511 -> 0.547` | `3e-7 / 6e-7 / 2e-7` | **`0` vs `12`** |
| **`6.00`, `h=1`** | `0.8476563 == 0.8476563` | `0.8494` / `87.06%` | `0.8622144 == 0.8622144` | `0.7189` / `98.24%` | `0.9507186 == 0.9507186` | `0.5878` / **`100.00%` (64/64)** | `0.525 -> 0.628 -> 0.730` | `3e-7 / 6e-7 / 1e-7` | **`0` vs `5`** |
| **`6.20`, `h=1`** | `0.8702647 == 0.8702647` | `0.7994` / `94.18%` | `0.8867664 == 0.8867664` | `0.6520` / `99.90%` | `0.9562131 == 0.9562131` | `0.5154` / **`100.00%` (64/64)** | `0.554 -> 0.672 -> 0.780` | `3e-7 / 6e-7 / 1e-7` | **`0` vs `3`** |
| **`6.50`, `h=1`** | `0.8913520 == 0.8913520` | `0.7406` / `98.17%` | `0.9169181 == 0.9169181` | `0.5727` / **`100.00%`** | `0.9740098 == 0.9740098` | `0.4369` / **`100.00%` (64/64)** | `0.587 -> 0.724 -> 0.829` | `3e-7 / 5e-7 / 1e-7` | `0` vs `0` |
| **`6.00`, `h=0`** | `0.4555267 == 0.4555267` | `1.7200` / `0.00%` | `0.2762322 == 0.2762322` | `1.7648` / `0.00%` | `0.0969244 == 0.0969244` | `1.7999` / `0.00%` (bare ctrl) | `0.074 -> 0.063 -> 0.056` | `6e-7 / 6e-7 / 3e-7` | `0` vs `0` |

- **Key Live Silicon Findings:**
  1. **Exact 18/18 7-Digit End-to-End Parity (`ZERO` CPU Reset Across 3 RG Steps):** Every single plaquette expectation across all 6 runs and all 3 scales matches CPU FP64 to all 7 printed digits, with Level-3 propagated `max_path <= 6e-7`, `max_unit <= 7e-7`, `max_r <= 3e-7`, and **`0 / 104,832` Ozaki-3 small-field flips** versus **`29` false Raw BF16 boundary crossings** (`12` right at the crossover $\beta = 5.80$ and `5` at physical $\beta = 6.00$).
  2. **Sharp Live RG Bifurcation Between $\beta = 5.60$ and $\beta = 5.80$:** At $\beta = 5.60$, strict-`HYP` flows cleanly into strong-coupling IR disorder (`37.55% -> 20.02% -> 9.38%`, `L_sc15: 0.385 -> 0.255`). Immediately past the bulk crossover at $\beta = 5.80$, all three scales flip to monotonic small-field contraction (`70.59% -> 78.13% -> 84.38%`), hitting **`100.00%` (`64/64`) Level-3 closure at $\beta = 6.00, 6.20, 6.50$** and **`100.00%` (`1024/1024`) Level-2 + Level-3 closure at $\beta = 6.50$** — at strictly half the locality radius of Paper `#444`'s `APE-2` (`0.0000000` dist-2 leakage vs `0.0142431`).

---

## 2. Live 48-SM Blackwell GB10 `v6` Ozaki-3 `B_{2×2×2}` True-Joint Dobrushin–Shlosman Contraction Map (`94,371,840` Live All-Pairs `SU(3)` Traces)

On the 4D-embedded spatial cube $B_{2\times 2\times 2} = \{0,1\}^3$ (`8` vertices, `12` interior spatial links, `6` interior spatial faces, `48` exterior plaquettes), exact combinatorial counting (`b222_cube_exact_boundary_combinatorics`) gives **`88` distinct exterior boundary links** partitioned into `48` parallel links ($k=1$ plaquette), `24` spatial-protruding links ($k=2$ plaquettes), and `16` temporal-protruding links ($k=3$ plaquettes), with $48\cdot 1 + 24\cdot 2 + 16\cdot 3 = 144$ incidences ($144 / 12 = 12 < 18$, an immediate `33.3%` geometric reduction versus single-link Dobrushin). In the exact normalized `SU(3)` Frobenius metric $d(U, V) = \tfrac{1}{3}\|U - V\|_F \in [0, 1]$ ($D_{\max} = 3$ achieved at $\omega I_3$), the true-joint non-additive Dobrushin–Shlosman coefficient is $\alpha_{\mathrm{DS}}^{\mathrm{joint}} = 4\Delta_1 + 2\Delta_2 + \tfrac{4}{3}\Delta_3$ versus additive $12\Delta_1$.

Running `src/su3_gb10_b222_ds_gpu.om` on live 48-SM Blackwell GB10 `v6` (`receipts/gb10_paperh/gb10_v6_b222_ds.txt`, SHA-256 `d51771150b07dbfcaa05dcbc1fd5fce908436013f1ae6dc57d3937a2c80a0cd9`) executed **`35` Ozaki-3 + `5` Raw BF16 live `1536 × 1536 × 112` launches = `94,371,840` (`94.4M`) live all-pairs `SU(3)` traces** in **`145,233` microseconds (`0.145 s`)** GPU compute time (`845` live IPC ops, `9,437,184 B/launch < 16 MiB`, **`max_oz_trace_err = 0.0000003` vs `max_raw_trace_err = 0.0081291` = `27,097×` sharper than Raw BF16!**):

| Coupling $\beta$ | Regime (`0`=Zero, `1`=Cold, `2`=`NC1_ISING`) | Coupled $\Delta_1$ / $\Delta_2$ / $\Delta_3$ | True-Joint $\alpha_{\mathrm{DS}}^{\mathrm{joint}}$ | Additive $\alpha_{\mathrm{DS}}^{\mathrm{add}}$ | Non-Additive Gain | **Exact Dual `LB_DS`** ($1$-Lip) | Live GPU `d0_gpu` vs `d0_indep` | Oz vs Raw Err | Verdict |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| **`0.50`** | `0` (`ZERO_FIELD`) | `0.185 / 0.341 / 0.490` | `2.0775` | `2.2232` | **`6.55%`** | **`0.5472 < 1`** | `0.1033` vs `0.8100` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.50`** | `1` (`SMALL_FIELD_COLD`) | `0.234 / 0.398 / 0.523` | `2.4303` | `2.8125` | **`13.59%`** | **`0.6177 < 1`** | `0.1231` vs `0.8034` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.50`** | `2` (`NC1_ISING_PAIR`) | `0.360 / — / —` | **`4.3147`** | `4.3147` | `0.00%` | **`1.5768 > 1`** | `0.2158` vs `0.7477` | `3e-7` / `0.00706` | **`NC1_ISING_REFUTED_GT1`** |
| **`0.60`** | `0` (`ZERO_FIELD`) | `0.257 / 0.434 / 0.624` | `2.7274` | `3.0793` | **`11.43%`** | **`0.6623 < 1`** | `0.1227` vs `0.8101` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.60`** | `1` (`SMALL_FIELD_COLD`) | `0.294 / 0.574 / 0.768` | `3.3489` | `3.5303` | **`5.14%`** | **`0.7726 < 1`** | `0.1329` vs `0.8037` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.60`** | `2` (`NC1_ISING_PAIR`) | `0.488 / — / —` | **`5.8519`** | `5.8519` | `0.00%` | **`2.2132 > 1`** | `0.2610` vs `0.7503` | `3e-7` / `0.00766` | **`NC1_ISING_REFUTED_GT1`** |
| **`0.65`** | `0` (`ZERO_FIELD`) | `0.323 / 0.508 / 0.743` | `3.2996` | `3.8799` | **`14.96%`** | **`0.7291 < 1`** | `0.1431` vs `0.8098` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.65`** | `1` (`SMALL_FIELD_COLD`) | `0.369 / 0.679 / 0.843` | `3.9550` | `4.4221` | **`10.56%`** | **`0.8240 < 1`** | `0.1426` vs `0.8000` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.65`** | `2` (`NC1_ISING_PAIR`) | `0.538 / — / —` | **`6.4613`** | `6.4613` | `0.00%` | **`2.1786 > 1`** | `0.2681` vs `0.7506` | `3e-7` / `0.00780` | **`NC1_ISING_REFUTED_GT1`** |
| **`0.70`** | `0` (`ZERO_FIELD`) | `0.398 / 0.630 / 0.799` | `3.9190` | `4.7778` | **`17.97%`** | **`0.8049 < 1`** | `0.1515` vs `0.8096` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.70`** | `1` (`SMALL_FIELD_COLD`) | `0.399 / 0.810 / 0.963` | `4.5013` | `4.7937` | **`6.10%`** | **`0.9398 < 1`** | `0.1531` vs `0.7993` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.70`** | `2` (`NC1_ISING_PAIR`) | `0.580 / — / —` | **`6.9548`** | `6.9548` | `0.00%` | **`2.2543 > 1`** | `0.2826` vs `0.7522` | `3e-7` / `0.00762` | **`NC1_ISING_REFUTED_GT1`** |
| **`0.75`** | `0` (`ZERO_FIELD`) | `0.420 / 0.692 / 0.939` | `4.3133` | `5.0357` | **`14.34%`** | **`0.8523 < 1`** | `0.1522` vs `0.8101` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.75`** | `1` (`SMALL_FIELD_COLD`) | `0.505 / 0.810 / 1.058` | `5.0503` | `6.0625` | **`16.70%`** | **`0.9779 < 1`** | `0.1786` vs `0.7963` | `3e-7` / `—` | Dual `< 1`; TV-UB `> 1` |
| **`0.75`** | `2` (`NC1_ISING_PAIR`) | `0.664 / — / —` | **`7.9740`** | `7.9740` | `0.00%` | **`2.4838 > 1`** | `0.2978` vs `0.7520` | `3e-7` / `0.00813` | **`NC1_ISING_REFUTED_GT1`** |

- **Honest Quantitative Diagnostic on `B_{2×2×2}` True-Joint Contraction:**
  1. **Strict Non-Additive True-Joint Gain Everywhere:** All `10/10` physical `(β, regime)` rows show strict sub-additivity $\alpha_{\mathrm{DS}}^{\mathrm{joint}} < \alpha_{\mathrm{DS}}^{\mathrm{add}}$ (`5.14% – 17.97%` reduction, peaking at `17.97%` at $\beta = 0.70$ Zero-Field and `16.70%` at $\beta = 0.75$ Cold).
  2. **Exact 1-Lipschitz Kantorovich Dual Lower Bound `< 1` Through $\beta = 0.75$ vs `NC1_ISING_PAIR > 1`:** The exact dual witness $\mathrm{LB}_{\mathrm{DS}} = \sum_{e=0}^{11} \tfrac{1}{3}\|\mathbb{E}[A_e] - \mathbb{E}[B_e]\|_F \le W_{1, d_B}$ stays strictly `< 1` across all 5 couplings up to $\beta = 0.75$ on both `ZERO_FIELD` (`0.5472..0.8523`) and `SMALL_FIELD_COLD` (`0.6177..0.9779`), whereas adversarial **`NC1_ISING_PAIR` (`-15 I_3`) shatters even the dual lower bound `> 1` (`1.5768..2.4838 > 1`) and coupled UB (`4.31..7.97`) at every $\beta$**.
  3. **Honest Coupling-Algorithm Boundary (`neg_ctrl_12`):** Naive independent-Haar TV-coalescing Metropolis gives an upper bound `2.08..5.05 > 1` (`3.8×–5.0×` looser than `LB_DS`) because single-link rejections jump by the full Haar chord `~0.81`; closing an unconditional *upper* bound `< 1` past `0.6020` on $B_{2\times 2\times 2}$ requires source-first sequential disintegration or geodesic optimal transport rather than independent-Haar TV-jump coupling.

---

## 3. Dual-Node Zero-Choice Lean 4 `#print axioms` Receipt (Verbatim)

Verified byte-identical on DGX Spark Lean `4.36.0` (`0.76 s`, `481.1 MiB` peak RSS `<= 1.5 GiB`) and MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`), `#print axioms` SHA-256 `580d341cf4af2234ad8cc65ece2babb208693b73fb4dffb596ff2c99f430cc16`:

```text
'SU3Gb10Hyp3StepRgAndB222DsLaw.hyp_all_k_strict_subunity_locality' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.ape2_exceeds_unity_from_k2' depends on axioms: [propext]
'SU3Gb10Hyp3StepRgAndB222DsLaw.b222_cube_exact_boundary_combinatorics' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.su3_frob_diameter_exact_three' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.hyp3step_exact_workload_and_antiwedge' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.b222_ds_exact_workload_and_antiwedge' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.hyp3step_all18_plaquette_exact_parity' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.hyp3step_all6_ozaki3_sub1e6_zero_flips' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.hyp3step_raw_bf16_29_flips_and_fails_gate' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.hyp3step_sharp_rg_crossover_and_full_l3_closure' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.hyp3step_scale_dependent_kappa_bifurcation' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.paperh_builtin_selftests_exact' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.b222_ds_ozaki3_beats_raw_bf16_27097x' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.b222_ds_all10_true_joint_subadditive_gain' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.b222_ds_dual_lb_lt1_through_b075_and_coupling_compression' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.b222_ds_nc1_ising_pair_shatters_gt1_all5' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_01_ape2_violates_subunity_at_k3' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_02_bare_b6000_fails_small_field_all3_levels' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_03_b5600_hyp_does_not_contract_L1_to_L3' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_04_raw_bf16_b5600_flips_nonzero' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_05_raw_bf16_b5800_flips_nonzero' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_06_raw_bf16_b6000_flips_nonzero' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_07_raw_bf16_b6200_flips_nonzero' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_08_raw_bf16_b6500_L3_fails_1e6' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_09_ape2_leaks_at_distance_2' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_10_nc1_ising_pair_lb_breaks_b050' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_11_nc1_ising_pair_ub_breaks_b075' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_12_naive_haar_tv_ub_exceeds_1_at_b050' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_13_raw_bf16_b222_b050_fails_1e6' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_14_raw_bf16_b222_b075_fails_1e6' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_15_monolithic_4x1536_violates_16mib' does not depend on any axioms
'SU3Gb10Hyp3StepRgAndB222DsLaw.neg_ctrl_16_fixed_a_does_not_claim_clay_continuum_gap' does not depend on any axioms
```

---

## 4. Honest 4-Layer Scope Table & Boundaries

| Layer | Claim Status | Exact Verified Scope |
|---|---|---|
| **Layer 1: Universal Algebraic & Combinatorial Lean 4** | **PROVED** | Universal all-$k$ strict-`HYP` sub-unity locality $2^k - 1 < 2^k$ vs `APE-2` violation $2(2^k - 1) > 2^k$ ($k \ge 2$), exact $B_{2\times 2\times 2}$ boundary combinatorics ($48\cdot 1 + 24\cdot 2 + 16\cdot 3 = 144 \implies 12 < 18$), and exact $D_{\max}(SU(3)) = 3$ (`32/32` zero-choice Lean 4). |
| **Layer 2: Live 48-SM GB10 `v6` 3-Step Strict-`HYP` RG** | **VERIFIED (`FULL_WORKLOAD_GPU_PASS`)** | `2,967,552` live `SU(3)` matmuls (`245,982` IPC ops, `PID 66403` untouched, `fault=0x00000000`): 18/18 exact 7-digit CPU == GPU parity across L1/L2/L3 (zero CPU reset), `0` Ozaki-3 flips vs `29` Raw BF16 flips, sharp RG crossover $\beta = 5.60 \to 5.80$, **`100.0%` L3 closure at $\beta \ge 6.00$** and **`100.0%` L2+L3 closure at $\beta = 6.50$**. |
| **Layer 3: Live 48-SM GB10 `v6` `B_{2×2×2}` DS Map** | **VERIFIED (`FULL_WORKLOAD_GPU_PASS`)** | `94,371,840` live all-pairs `SU(3)` traces (`max_oz_trace_err = 3e-7` vs Raw BF16 `0.0081291` = `27,097×` sharper): 10/10 strict non-additive true-joint gains (`5.14%..17.97%`), exact 1-Lipschitz dual `LB_DS < 1` through $\beta = 0.75$ on zero/cold boundaries vs `NC1_ISING_PAIR > 1` (`1.58..2.48` LB, `4.31..7.97` UB), while honestly flagging naive independent-Haar TV-jump UB `> 1` (`neg_ctrl_12`). |
| **Layer 4: Continuum Yang–Mills Mass Gap ($a \to 0, \beta \to \infty$)** | **OPEN (`NOT_CLAIMED`)** | Finite-lattice 3-step `HYP` RG ($L=16 \to 2$) and $B_{2\times 2\times 2}$ DS contraction maps do **not** close the open Clay continuum Yang–Mills mass gap (`neg_ctrl_16`). |
