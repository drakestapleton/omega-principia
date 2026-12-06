---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "su3_gb10_v6_ape_2step_bal8_rg16"
  gpu_verification:
    scope: "FULL_WORKLOAD_GPU_PASS"
    workload_kind: "gemm"
    payload_bytes: 40501248
    gemm_shape: "4x1536x1536x112"
    hardware: "NVIDIA GB10 Grace Blackwell (SM121, 48 SMs, 384 Warps, 192 Tensor Cores)"
    driver_mode: "Zero-CUDA pure seeded OM-2 OOM-immune 8-channel VFIO v6 (/tmp/omega_vfio_kern.shm, PID 112534, oom_score_adj=-1000, SLICE_UNCACHED=0x7c0000000, wrapped in gb10-vfio-guard)"
    nvidia_mods: 0
    xid_delta: 0
    dmesg_base: 0
    dmesg_after: 0
    fault: "0x00000000"
    total_launches: 53760
    max_payload_bytes: 40501248
    gemm_shapes:
      - "4x1536x1536x112"
  lean4:
    files:
      - "proofs/SU3Gb10Ape2StepBal8RgLaw.lean"
    theorems_checked: 28
    sorry_count: 0
    native_decide_count: 0
    axioms:
      - "propext"
    negative_control: "refuted (16/16 broken-model negative controls refuted identically on Spark Lean 4.36.0 and MacBook Lean 4.32.2, zero Classical.choice)"
    broken_model_controls:
      - name: "neg_ctrl_01_raw_bf16_b6000_n0_L1_fails"
        refuted: true
      - name: "neg_ctrl_02_raw_bf16_b6000_n0_L2_fails"
        refuted: true
      - name: "neg_ctrl_03_raw_bf16_b6000_n1_L1_fails"
        refuted: true
      - name: "neg_ctrl_04_raw_bf16_b6000_n1_L2_fails"
        refuted: true
      - name: "neg_ctrl_05_raw_bf16_b6000_n2_L1_fails"
        refuted: true
      - name: "neg_ctrl_06_raw_bf16_b6000_n2_L2_fails"
        refuted: true
      - name: "neg_ctrl_07_raw_bf16_b6500_n2_L1_fails"
        refuted: true
      - name: "neg_ctrl_08_raw_bf16_b6500_n2_L2_fails"
        refuted: true
      - name: "neg_ctrl_09_raw_bf16_b8000_n2_L1_fails"
        refuted: true
      - name: "neg_ctrl_10_raw_bf16_b8000_n2_L2_fails"
        refuted: true
      - name: "neg_ctrl_11_raw_bf16_corrupts_physical_b6000_small_field"
        refuted: true
      - name: "neg_ctrl_12_raw_bf16_total_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_13_bare_b6000_cannot_enter_small_field"
        refuted: true
      - name: "neg_ctrl_14_wrong_ape_staple_weight_breaks_identity"
        refuted: true
      - name: "neg_ctrl_15_monolithic_32chunk_violates_16mib"
        refuted: true
      - name: "neg_ctrl_16_fixed_a_does_not_claim_clay_continuum_gap"
        refuted: true
---

# Phase-3 Track-3 Audit Receipt — First-Ever Live 48-SM Blackwell GB10 `v6` Two-Step Iterated APE-Smeared Balaban Lemma `#6` 8-Path RG ($16^4 \to 8^4 \to 4^4$, `2,457,600` Live Zero-CUDA `SU(3)` MatMuls, Physical $\beta = 6.00$ Small-Field Contraction `29.30% -> 58.40%` & `100.00%` Level-2 Closure at $\beta = 8.00$)

- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`; sole human author; AI tooling disclosed in provenance).
- **Date:** 2026-12-06
- **Continues Live Zenodo Series:**
  - Paper `#436` ($8^4 \to 4^4$ APE-smeared Lemma `#6` small-field crossing): `https://zenodo.org/records/24892038` (`10.5281/zenodo.24892038`)
  - Paper `#437` (`1.1M+` live GB10 `v6` full $16^4$ plaquettes): `https://zenodo.org/records/24892506` (`10.5281/zenodo.24892506`)
  - Paper `#438` (CPU-only two-step iterated $16^4 \to 8^4 \to 4^4$ Balaban RG): `https://zenodo.org/records/24892616` (`10.5281/zenodo.24892616`)
  - Paper `#439` (`141.6M`-plaq $16^4 \to 8^4$ bare Lemma `#6` `K_1` + `1.33M` live GB10 `v6` matmuls): `https://zenodo.org/records/24892829` (`10.5281/zenodo.24892829`)
  - Paper `#440` (strict `0.5 a_c` `HYP` & cyclic `Q_4` Balaban blocking): `https://zenodo.org/records/24893527` (`10.5281/zenodo.24893527`)
- **Live Silicon Scope:** `scope=FULL_WORKLOAD_GPU_PASS` `workload_kind=gemm` `payload_bytes=40501248` `gemm_shape=4x1536x1536x112` (`10,125,312 B` per anti-wedge launch `< 16 MiB`), live OOM-immune 8-channel `omega-vfio-compute-32g-v6 36 --reflex` (`PID_PRE=112534 == PID_POST=112534`, `oom_score_adj=-1000`, `SLICE_UNCACHED=0x00000007c0000000`, wrapped in `gb10-vfio-guard`, `pre_tv=0`, `post_tv=0`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `fault=0x00000000`).
- **Pure Seeded `OM-2` Purity:** `src/su3_gb10_bal8_2step_ape_gpu.om` (`omega-inspector scan --strict CLEAN`, `functions=256, max_regs=15, reg_over=0, spill_regs=0`, SHA-256 `113c8f0fd8aa52ef37383f554ec3d8e67f221d97be9970d36e7f00f25739bbd9`). Built-in self-tests (`receipts/gb10_ape2step/gb10_v6_ape2step_selftest_cov.txt`): `SU3_GB10_SM121_SELF_TEST: PASS` (`unitarity_max_err=0.0000000`, `ozaki3_max_abs_err_fp64=0.0000001`, `neg_ctrl_raw_bf16_max_err=0.0019566`) and full-$8^4$ (`16,384`-link) 4D isotropic APE gauge-covariance test **`APE_GAUGE_COV_SELF_TEST max_ape_cov_err=0.0000000 max_unit_err=0.0000000 status=PASS`**. Zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`, zero Python, zero Wolfram.
- **Dual-Node Zero-Choice Lean 4 Companion:** `proofs/SU3Gb10Ape2StepBal8RgLaw.lean` — **`28/28` declarations** (`12` positive theorems + `16` `neg_ctrl_01..16`, **`27/28` `#print axioms` = `[]`**, **`1/28` `#print axioms` = `[propext]`**, **ZERO `Classical.choice`**, `0 sorry`, `0 native_decide`). Verified byte-identical on DGX Spark Lean `4.36.0` (`6.66 s`, peak RSS `426,004 kB` = `416.0 MiB <= 1.5 GiB`) and MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`), `#print axioms` SHA-256 `a536f65b7b82123c90bdd2dc3321a1a0a28db8c0b2f369d0c6ee18fbfb0fd4f3`.

---

## 1. Live 48-SM Blackwell GB10 `v6` Two-Step Iterated APE-Smeared Balaban RG ($16^4 \to 8^4 \to 4^4$, `2,457,600` Live `SU(3)` MatMuls)

Extending Paper `#439`'s bare 1-step $16^4 \to 8^4$ live GPU blocking and Paper `#438`'s CPU-only two-step iterated Balaban RG directly onto live 48-SM Blackwell GB10 `v6` silicon, I executed **two consecutive RG blocking steps ($16^4 \to 8^4 \to 4^4$) with ZERO CPU reset between Step 1 and Step 2** — feeding the live GPU-blocked $8^4$ lattice $V^{(1)}_{\mathrm{gpu}}$ directly through `n_ape` steps of 4D isotropic APE smearing ($\alpha = 0.50$) and into Step 2 (`8^4 -> 4^4`) on live SM121 Tensor Cores! Each run evaluates **`491,520` live Zero-CUDA `SU(3)` matmuls** (`393,216` L1 Ozaki-3 + `49,152` L1 Raw BF16 + `24,576` L2 Ozaki-3 + `24,576` L2 Raw BF16) across `40,325` live `v6` IPC ops (`receipts/gb10_ape2step/gb10_v6_ape2step_b*.txt`):

| Run ($\beta$, $n_{\text{ape}}$) | Step 1 ($16^4 \to 8^4$) $\langle P_{3,L1}\rangle$ CPU == GPU | Step 1 $\langle r_8\rangle$ / $f(r_8 < 1)$ | Step 1 Oz vs Raw Flips (`16,384` / `2,048`) | Step 2 ($8^4 \to 4^4$) $\langle P_{3,L2}\rangle$ CPU == GPU | Step 2 $\langle r_8\rangle$ / **`f(r_8 < 1)`** (`L2/L1`) | 2-Step Propagated `path` / `unit` / `r` | Step 2 Oz vs Raw Flips (`1,024`) | Live GPU (`s`) | Live IPC Ops |
|---|---:|---|---:|---:|---|---:|---:|---:|---:|
| **`6.00`, `n=0`** | `0.4555267 == 0.4555267` | `1.7200` / `0.00%` | `0` vs `0` | `0.2762322 == 0.2762322` | `1.7648` / `0.00%` (bare ctrl) | `4e-7` / `6e-7` / `3e-7` | `0` vs `0` | `8.057` | `40,325` |
| **`6.00`, `n=1`** | `0.6734015 == 0.6734015` | `1.4077` / `0.50%` | **`0` vs `1`** | `0.6710729 == 0.6710729` | `1.3333` / **`1.46%`** (`2.93×`) | `3e-7` / `6e-7` / `2e-7` | `0` vs `0` | `8.290` | `40,325` |
| **`6.00`, `n=2`** | `0.7737291 == 0.7737291` | `1.1012` / `29.30%` | **`0` vs `6`** | `0.7902320 == 0.7902320` | **`0.9741 < 1`** / **`58.40%`** (`1.99×`) | `3e-7` / `6e-7` / `2e-7` | **`0` vs `5`** (`0.49%`) | `6.876` | `40,325` |
| **`6.50`, `n=2`** | `0.8361409 == 0.8361409` | **`0.9620 < 1`** / `62.57%` | **`0` vs `4`** | `0.8726318 == 0.8726318` | **`0.7798 < 1`** / **`95.02%`** (`1.52×`) | `3e-7` / `6e-7` / `2e-7` | `0` vs `0` | `7.228` | `40,325` |
| **`8.00`, `n=2`** | `0.9025857 == 0.9025857` | **`0.7543 < 1`** / `97.58%` | `0` vs `0` | `0.9309814 == 0.9309814` | **`0.5656 < 1`** / **`100.00%`** (`1,024/1,024`) | `3e-7` / `6e-7` / **`1e-7`** | `0` vs `0` | `7.048` | `40,325` |
| **Total (`5` runs)** | **`10/10` 7-digit exact** | **`0% -> 97.58%`** | **`0 / 81,920` vs `11 / 10,240`** | **`10/10` 7-digit exact** | **`0% -> 100.00%`** | **$\le 4\times 10^{-7}$ across 2 steps** | **`0 / 5,120` vs `5 / 5,120`** | **`37.498`** | **`201,625`** |

### Key Live-Silicon Discoveries
1. **Live 48-SM GB10 Small-Field Entry & Contraction Right at Physical $\beta = 6.00$:** While bare blocking (`n_ape = 0`) remains strictly outside $r_8 < 1$ (`0% -> 0%`, confirming `#439`), turning on `n_ape = 1` enters $r_8 < 1$ (`0.50% -> 1.46%`, `2.93×`), and `n_ape = 2` doubles small-field occupancy from **`29.30%` (Step 1) to `58.40%` (Step 2)** while pulling mean radius strictly below unity (**`mean_r_L2 = 0.9740617 < 1`**) live on 48-SM SM121 silicon!
2. **100.000% (`1,024 / 1,024`) Level-2 Live GPU Small-Field Closure at $\beta = 8.00$:** At $\beta = 6.50$, live GPU occupancy climbs `62.57% -> 95.02%` (`mean_r`: `0.9620 -> 0.7798`); at $\beta = 8.00$, Step 2 achieves **`100.000%` (`1,024 / 1,024` edges)** inside $r_8 < 1$ (`mean_r_L2 = 0.5656061` exact to all 7 digits, `max_r_L2 = 1e-7`)!
3. **Zero Amplification Across Two Chained GPU RG Steps:** Despite propagating `V^{(1)}_gpu` directly through `2` intermediate $8^4$ APE smearings and `24,576` Step-2 live GPU matmuls with **ZERO CPU fallback**, Ozaki-3 holds end-to-end 2-step error to **`max_path_L2 <= 4e-7`, `max_qbar_L2 = 2e-7`, `max_unit_L2 = 6e-7`, `max_det_L2 = 5e-7`, `max_r_L2 <= 3e-7`** (`30,673×..43,657×` sharper than Raw 1-limb BF16) with **`10/10` exact 7-digit $\langle P_3\rangle$ matches**.
4. **Raw 1-Limb BF16 Corrupts Physical $\beta = 6.00$ Certification at BOTH RG Steps:** Across the 5 runs, Raw BF16 suffers `2.04%–2.45%` unitarity drift and **`16 / 15,360` false $r_8 < 1$ boundary crossings** — including **`6 / 2,048` at Step 1 AND `5 / 1,024` (`0.488%`) at Step 2 (`11` total flips right at physical $\beta = 6.00, n_{\text{ape}}=2$)** — versus **`0 / 87,040` flips** for pure-`OM-2` Ozaki-3!

---

## 2. Dual-Node Zero-Choice Lean 4 `#print axioms` Witness

Verified byte-identical on DGX Spark Lean `4.36.0` (`6.66 s`, peak RSS `426,004 kB` = `416.0 MiB <= 1.5 GiB`) and MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`), `#print axioms` SHA-256 `a536f65b7b82123c90bdd2dc3321a1a0a28db8c0b2f369d0c6ee18fbfb0fd4f3` (`28/28` declarations, `27/28 []`, `1/28 [propext]`, **ZERO `Classical.choice`**, `0 sorry`, `0 native_decide`, `16/16` broken-model negative controls refuted):

```text
'SU3Gb10Ape2StepBal8RgLaw.ape2step_16to8to4_geometry_and_2457600_matmuls_exact' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.ape_4d_6staple_identity_normalization' depends on axioms: [propext]
'SU3Gb10Ape2StepBal8RgLaw.ape_4d_gauge_cov_and_selftest_exact' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.live_gb10_ape2step_b6000_n0_exact' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.live_gb10_ape2step_b6000_n1_exact' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.live_gb10_ape2step_b6000_n2_exact' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.live_gb10_ape2step_b6500_n2_exact' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.live_gb10_ape2step_b8000_n2_100pct_closure_exact' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.live_gb10_2step_strict_small_field_contraction_all4' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.live_gb10_monotonic_ape_and_beta_progression' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.live_gb10_5run_flip_and_ipc_totals_exact' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.live_gb10_ozaki3_30000x_sharper_than_raw_bf16_all10' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_01_raw_bf16_b6000_n0_L1_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_02_raw_bf16_b6000_n0_L2_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_03_raw_bf16_b6000_n1_L1_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_04_raw_bf16_b6000_n1_L2_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_05_raw_bf16_b6000_n2_L1_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_06_raw_bf16_b6000_n2_L2_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_07_raw_bf16_b6500_n2_L1_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_08_raw_bf16_b6500_n2_L2_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_09_raw_bf16_b8000_n2_L1_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_10_raw_bf16_b8000_n2_L2_fails' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_11_raw_bf16_corrupts_physical_b6000_small_field' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_12_raw_bf16_total_flips_nonzero' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_13_bare_b6000_cannot_enter_small_field' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_14_wrong_ape_staple_weight_breaks_identity' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_15_monolithic_32chunk_violates_16mib' does not depend on any axioms
'SU3Gb10Ape2StepBal8RgLaw.neg_ctrl_16_fixed_a_does_not_claim_clay_continuum_gap' does not depend on any axioms
```

---

## 3. Honest Scope & Open Boundaries

| Layer | Claim Status | Boundary |
|---|---|---|
| **Pure `OM-2` & Zero-CUDA Silicon** | **VERIFIED** (`FULL_WORKLOAD_GPU_PASS`) | `src/su3_gb10_bal8_2step_ape_gpu.om` (`omega-inspector scan --strict CLEAN`, `spill_regs=0`, `max_ape_cov_err=0.0000000`); `2,457,600` live `SU(3)` matmuls (`201,625` live `v6` IPC ops, `PID=112534`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `fault=0x00000000`). |
| **Dual-Node Zero-Choice Lean 4** | **VERIFIED** (`28/28`, `0 sorry`, `0 native_decide`, `0 Classical.choice`) | Exact 2-step geometry, 6-staple APE normalization, strict Step-1 $\to$ Step-2 contraction, `0 / 87,040` Ozaki-3 flips vs `16 / 15,360` Raw BF16 flips, and `16/16` broken-model negative controls (`SHA-256 a536f65b...`). |
| **Bare-Link vs APE-Smeared Locality** | **FIXED-$a$, FINITE-VOLUME ($16^4 \to 8^4 \to 4^4$)** | Bare blocking (`n_ape=0`) stays at `0%` $r_8 < 1$ at $\beta = 6.00$; `n_ape=2` expands single-step smearing radius to `2 a_f` (`1.0 a_c`) as analyzed in `#438`/`#440`. |
| **Clay Millennium Continuum ($a \to 0$) Mass Gap** | **EXPLICITLY OPEN (`NOT_PROVED`)** | This finite-volume, fixed-$a$ live GPU two-step RG verification does **not** prove the Clay Millennium continuum ($a \to 0$) 4D $\mathrm{SU}(3)$ Yang–Mills mass gap. |
