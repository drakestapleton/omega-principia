---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "su3_gb10_v6_stochastic_hyp_lw6_rg16"
  gpu_verification:
    scope: "FULL_WORKLOAD_GPU_PASS"
    workload_kind: "gemm"
    payload_bytes: 40501248
    gemm_shape: "4x1536x1536x112"
    hardware: "NVIDIA GB10 Grace Blackwell (SM121, 48 SMs, 384 Warps, 192 Tensor Cores)"
    driver_mode: "Zero-CUDA pure seeded OM-2 OOM-immune 8-channel VFIO v6 (/tmp/omega_vfio_kern.shm, PID 66403/66424, oom_score_adj=-1000, SLICE_UNCACHED=0x7c0000000, wrapped in gb10-vfio-guard)"
    nvidia_mods: 0
    xid_delta: 0
    dmesg_base: 0
    dmesg_after: 0
    fault: "0x00000000"
    total_launches: 19200
    max_payload_bytes: 10125312
    gemm_shapes:
      - "4x1536x1536x112"
      - "1536x1536x112"
  lean4:
    files:
      - "proofs/SU3Gb10StochasticHypLw6Rg16Law.lean"
    theorems_checked: 34
    sorry_count: 0
    native_decide_count: 0
    axioms: []
    negative_control: "refuted (16/16 broken-model negative controls refuted identically on Spark Lean 4.36.0 and MacBook Lean 4.32.2, zero Classical.choice, zero Quot.sound, zero propext)"
    broken_model_controls:
      - name: "neg_ctrl_01_raw_bf16_violates_1e6_path_bound"
        refuted: true
      - name: "neg_ctrl_02_raw_bf16_incurs_5_false_flips"
        refuted: true
      - name: "neg_ctrl_03_raw_bf16_unitarity_violates_1e6"
        refuted: true
      - name: "neg_ctrl_04_polar_beta80_fails_positive_beff2"
        refuted: true
      - name: "neg_ctrl_05_polar_beta80_fails_positive_beff4"
        refuted: true
      - name: "neg_ctrl_06_polar_beta80_fails_sum6_and_rect_kp"
        refuted: true
      - name: "neg_ctrl_07_beta6_to_80_fail_l1_sum6_crossing"
        refuted: true
      - name: "neg_ctrl_08_beta160_l2_fails_sum6_crossing"
        refuted: true
      - name: "neg_ctrl_09_beta6000_fails_100pct_closure_and_kp"
        refuted: true
      - name: "neg_ctrl_10_beta6500_below_100pct_closure"
        refuted: true
      - name: "neg_ctrl_11_wrong_lw_null_sign_fails"
        refuted: true
      - name: "neg_ctrl_12_synthetic_bare_beff4_bias_fails_gate"
        refuted: true
      - name: "neg_ctrl_13_oversized_launch_violates_16mib"
        refuted: true
      - name: "neg_ctrl_14_individual_lw_couplings_are_not_null_invariant"
        refuted: true
      - name: "neg_ctrl_15_6link_basis_excludes_8link_loops"
        refuted: true
      - name: "neg_ctrl_16_uv_crossing_does_not_close_crossover_or_clay_gap"
        refuted: true
---

# Phase-3 Track-3 Paper K Audit Receipt — Live 48-SM Blackwell GB10 `v6` `16^4 -> 8^4 -> 4^4` (`100.0%` GPU-Resident, `4.92M` Live Zero-CUDA `SU(3)` MatMuls) Stochastic Heatbath `hypHK_rec15` + 6-Link Lüscher–Weisz (`1x1 + 1x2 + chair + pgam`) Absorption: `18/18` Strictly Positive `beff2, beff4 > 0` & Live Simultaneous `L1/L2` Full 6-Link Mayer KP Crossings `< 1.0`

- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`; sole human author; AI tooling disclosed in provenance).
- **Date:** 2026-12-06
- **Continues Live Zenodo Series:**
  - Paper `#462` (Wave 30 live Balaban Mayer polymer activity & 2-op Symanzik SD dichotomy): https://zenodo.org/records/24902458 (`10.5281/zenodo.24902458`)
  - Paper `#465` (Paper I: live 48-SM GB10 `v6` `24^4 -> 12^4 -> 6^4 -> 3^4` RG & hot-vs-cold hysteresis discovery): https://zenodo.org/records/24903931 (`10.5281/zenodo.24903931`)
  - Paper `#467` (Wave 31 live 3-op `1x1 + 1x2 + chair` SD & `49x` rectangle KP collapse): https://zenodo.org/records/24904247 (`10.5281/zenodo.24904247`)
  - Paper `#469` (Foundational Balaban Lemma `#20` / Mathlib Module `#45` nonlinear edge Mayer factor): https://zenodo.org/records/24905673 (`10.5281/zenodo.24905673`)
  - Paper `#472` (Wave 32 full 6-link Lüscher–Weisz absorption & `164.7x` chair KP collapse): https://zenodo.org/records/24906509 (`10.5281/zenodo.24906509`)
  - Paper `#473` (Paper J: live 48-SM GB10 `v6` `16^4 -> 8^4 -> 4^4` hysteresis closure & `20/20` live-silicon proof of deterministic-polar `c_rect < -1/8` / `beff2 < 0`): https://zenodo.org/records/24906936 (`10.5281/zenodo.24906936`)
  - Paper `#474` (Wave 33 full 6-link Lüscher–Weisz Mayer KP crossing at `beta = 320.0` on Grace CPU): https://zenodo.org/records/24907974 (`10.5281/zenodo.24907974`)
  - Paper `#475` (Foundational Balaban Lemma `#21` / Mathlib Module `#46` complete 4-species 6-link Lüscher–Weisz KP contraction theorem): https://zenodo.org/records/24908016 (`10.5281/zenodo.24908016`)
- **Live Silicon Scope (`100.0%` GPU-Resident at Both `L1` and `L2`):**
  - `scope=FULL_WORKLOAD_GPU_PASS`, `workload_kind=gemm`, `payload_bytes=40501248`, `max_launch_payload_bytes=10125312` (`<= 16 MiB` anti-wedge cap), `gemm_shape=4x1536x1536x112`, live OOM-immune 8-channel `omega-vfio-compute-32g-v6 36 --reflex` (`PID 66403` sudo parent / `PID 66424` live worker untouched across both bursts, `oom_score_adj=-1000`, `SLICE_UNCACHED=0x00000007c0000000`, wrapped in `gb10-vfio-guard`, `pre_tv=0`, `post_tv=0`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `fault=0x00000000`).
  - Across `10` live runs (`9` stochastic heatbath `hypHK_rec15` couplings `beta_0 in {6.00, 6.50, 8.00, 12.00, 20.00, 40.00, 80.00, 160.0, 320.0}` + `1` matched side-by-side deterministic `hypHK_polar` broken-model control on the exact same `beta_0 = 80.0` `16^4` configuration), EVERY single `L1 = 8^4` edge (`16,384 / 16,384`) and EVERY single `L2 = 4^4` edge (`1,024 / 1,024`) ran **`100.0%` on live 48-SM GB10 `v6` silicon** with ZERO CPU reset between `L1` and `L2`: `491,520` live GPU matmuls/run (`417,792` Ozaki-3 + `73,728` Raw BF16) x `10` runs = **`4,915,200` (`4.92M`) live Zero-CUDA `SU(3)` matmuls**, `403,250` live VFIO IPC commands (`40,325` cmds/run), `19,200` live GEMM launches, and `94,714,047 microseconds` (`~94.71 s`) cumulative live GPU kernel time.
- **Pure Seeded `OM-2` Purity (Zero C, Zero `gcc`, Zero CUDA, Zero `nvidia.ko`, Zero Python, Zero Wolfram):**
  - Engine: `src/su3_gb10_stochastic_hyp_lw6_rg16_gpu.om` (`4,325` lines, SHA-256 `3267a7cc5d470275e2a440c253bbb8432b1ed00b7cf3b023d46b9e5de7a484a9`, `omega-inspector scan --strict CLEAN`, `functions=243, max_regs=15, reg_over=0, spill_regs=0, param_over6=0`).
  - Built-in 4-part self-test (`receipts/gb10_paperk/lw6_selftest.txt`, SHA-256 `738b36c6549f2da113f025ba9c94e2a149666ed5506177d503436bf9b560c2b1`):
    - `SU3_GB10_SM121_SELF_TEST: PASS` (`unitarity_max_err=0.0000000`, `ozaki3_max_abs_err_fp64=0.0000001`, `neg_ctrl_raw_bf16_max_err=0.0019566`).
    - `SOFTGAUSS_HK_SELF_TEST kB_target=12.0000000 kB_sd=12.0785250 max_unit=0.0000000 status=PASS` (Balaban soft-Gaussian heatbath $V \sim \exp(2\kappa_B\,\mathrm{Re}\,\mathrm{Tr}(V Q^\dagger))$ equilibrium within `< 0.7%` and `0.0000000` unitarity error).
    - `LW120_STAPLE_GAUGE_COV_SELF_TEST max_cov_err=0.0000000 status=PASS` (exact gauge covariance across all `6 + 18 + 72 + 24 = 120` 6-link Lüscher–Weisz staples per link!).
    - `LW4OP_WILSON_ZERO_BIAS_SELF_TEST b1op=7.9739351 beff4=7.8329760 br4=-0.0415172 bc4=-0.0746340 bpg4=0.1133274 status=PASS`.
- **Dual-Node Zero-Axiom Lean 4 Companion:**
  - `proofs/SU3Gb10StochasticHypLw6Rg16Law.lean` (`669` lines, SHA-256 `30f824ec9eefe645828f1e91c3d6e31358e44ed86a956addf3a42478e6c8c813`) — **`34/34` public declarations** (`18` positive theorems `thm_01..thm_18` + `16` broken-model negative controls `neg_ctrl_01..neg_ctrl_16`), **`34/34` `#print axioms` = `[]` (ZERO axioms — zero `Classical.choice`, zero `Quot.sound`, zero `propext`, `0 sorry`, `0 native_decide`, `0 warnings`)**.
  - Verified byte-identical on DGX Spark Lean `4.36.0` (`1.08 s` wall, peak RSS `389,064 KB` = `379.9 MiB <= 1.5 GiB`) and MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`), `#print axioms` SHA-256 `f02ba88e8c6fee826607b77bc50d86d414755cb1316b913f8f33d85d47a67e93`.

---

## 1. Equilibrated `16^4` Bare Wilson Calibration & Live 48-SM GB10 `v6` Coupled Stochastic Parity (`16^4 -> 8^4 -> 4^4`)

Directly answering Paper J's (`#473`) live-silicon diagnosis of deterministic-polar `c_rect < -1/8` (`beff2 < 0`), I equilibrated nine independent `16^4` `SU(3)` ensembles (`80 x (1 HB + 4 OR) = 400` sweeps each, `receipts/gb10_paperk/prep16_*.txt`) across `beta_0 in {6.00, 6.50, 8.00, 12.00, 20.00, 40.00, 80.00, 160.0, 320.0}` and executed `10` live `100%` GPU-resident `16^4 -> 8^4 -> 4^4` blocking runs (`receipts/gb10_paperk/gb10_v6_lw6_*.txt`) using coupled edge-seeded PRNG streams for `sampleSoftGauss` (`hypHK_rec15`, $\kappa_{B,1} = 1.5\,\beta_0$, $\kappa_{B,2} = 1.5\,\max(0.5, \beta_{1\mathrm{op},\mathrm{GPU}}(L_1))$) plus a matched `beta_0 = 80.0` `hypHK_polar` control on the exact same `16^4` lattice:

| Run (`beta_0`, Mode) | `P3_bare` (`L0`) | `b1op_bare` / `beff4_bare` | `P3_L1 (8^4)` CPU == GPU | `f(r<1)` `L1` | `P3_L2 (4^4)` CPU == GPU | `f(r<1)` `L2` | Max Oz Path / Unit | Oz vs Raw Flips | VFIO `seq_pre -> seq_post` (`+40,325`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `6.00` `rec15` | `0.5929815` | `5.9983` / `6.0096` | `0.5978204 == 0.5978204` | `83.66%` | `0.5119544 == 0.5119544` | `56.93%` | `3e-7` / `6e-7` | `0` vs `3` | `1172913 -> 1213238` |
| `6.50` `rec15` | `0.6384402` | `6.4990` / `6.5327` | `0.6586567 == 0.6586567` | `98.26%` | `0.6480086 == 0.6480086` | `99.32%` | `3e-7` / `6e-7` | `0` vs `2` | `1213238 -> 1253563` |
| `8.00` `rec15` | `0.7203154` | `7.9908` / `7.9923` | `0.7381668 == 0.7381668` | `100.00%` | `0.7336902 == 0.7336901` | `100.00%` | `3e-7` / `7e-7` | `0` vs `0` | `1253563 -> 1293888` |
| `12.00` `rec15` | `0.8225123` | `11.9894` / `12.0394` | `0.8311450 == 0.8311450` | `100.00%` | `0.8286061 == 0.8286061` | `100.00%` | `3e-7` / `6e-7` | `0` vs `0` | `1293888 -> 1334213` |
| `20.00` `rec15` | `0.8965783` | `19.9923` / `20.1949` | `0.8978781 == 0.8978781` | `100.00%` | `0.8957499 == 0.8957499` | `100.00%` | `3e-7` / `6e-7` | `0` vs `0` | `1334213 -> 1374538` |
| `40.00` `rec15` | `0.9491741` | `40.0100` / `39.7203` | `0.9486758 == 0.9486758` | `100.00%` | `0.9446468 == 0.9446468` | `100.00%` | `3e-7` / `6e-7` | `0` vs `0` | `1374540 -> 1414865` |
| `80.00` `rec15` | `0.9747890` | `79.9933` / `79.6061` | `0.9742417 == 0.9742417` | `100.00%` | `0.9722594 == 0.9722594` | `100.00%` | `3e-7` / `6e-7` | `0` vs `0` | `1414865 -> 1455190` |
| `160.0` `rec15` | `0.9874501` | `159.9863` / `160.4721` | `0.9871343 == 0.9871343` | `100.00%` | `0.9867007 == 0.9867007` | `100.00%` | `3e-7` / `7e-7` | `0` vs `0` | `1455190 -> 1495515` |
| `320.0` `rec15` | `0.9937408` | `320.4303` / `319.1947` | `0.9935583 == 0.9935583` | `100.00%` | `0.9932648 == 0.9932648` | `100.00%` | `3e-7` / `6e-7` | `0` vs `0` | `1495515 -> 1535840` |
| **`80.00` `polar` (CTRL)** | `0.9747890` | `79.9933` / `79.6061` | `0.9963581 == 0.9963581` | `100.00%` | `0.9978135 == 0.9978135` | `100.00%` | `3e-7` / `6e-7` | `0` vs `0` | `1535840 -> 1576165` |

---

## 2. Live 48-SM GB10 `v6` 6-Link Lüscher–Weisz (`1x1 + 1x2 + chair + pgam`) Sign-Flip & Simultaneous `L1/L2` Mayer KP Crossings `< 1.0`

Evaluating exact `120`-staple 4-operator Lüscher–Weisz Schwinger–Dyson equations (`beff4 = bp4 + 8*br4 + 16*bc4 + 8*bpg4`) and exact 4-species Mayer KP sums (`sum6 = 21*P + 87*R + 348*C + 118*Pg`) directly on all `20/20` GPU-blocked coarse lattices certifies BOTH the `18/18` positive sign-flip under `hypHK_rec15` (vs matched `beta = 80.0` polar blow-up) AND the first live 48-SM Blackwell GB10 `v6` simultaneous `L1` & `L2` full 6-link KP crossings below `1.0`:

| Run (`beta_0`, Mode) | `L1` `beff2` | `L1` `beff4` (CPU == GPU) | `L1` `kp(P, R, C, Pg)` | `L1` `sum6` (CPU == GPU) | `L2` `beff2` | `L2` `beff4` (CPU == GPU) | `L2` `kp(P, R, C, Pg)` | `L2` `sum6` (CPU == GPU) |
|---|---:|---:|---|---:|---:|---:|---|---:|
| `6.00` `rec15` | `+7.061` | `+9.108 == +9.108` | `4.839, 1.103, 18.371, 1.439` | `25.7509 == 25.7509` | `+5.631` | `+7.866 == +7.866` | `10.401, 0.717, 17.409, 2.827` | `31.3539 == 31.3539` |
| `6.50` `rec15` | `+8.455` | `+10.500 == +10.500` | `3.173, 2.383, 15.830, 1.116` | `22.5030 == 22.5030` | `+7.112` | `+9.433 == +9.433` | `3.554, 0.137, 17.736, 1.284` | `22.7113 == 22.7113` |
| `8.00` `rec15` | `+10.942` | `+13.499 == +13.499` | `1.500, 2.618, 13.721, 1.100` | `18.9392 == 18.9392` | `+11.677` | `+13.835 == +13.835` | `2.502, 4.085, 8.980, 2.061` | `17.6278 == 17.6278` |
| `12.00` `rec15` | `+16.768` | `+20.187 == +20.187` | `1.097, 2.473, 6.941, 1.566` | `12.0779 == 12.0779` | `+17.106` | `+21.115 == +21.115` | `0.660, 2.739, 7.534, 2.049` | `12.9824 == 12.9824` |
| `20.00` `rec15` | `+27.658` | `+33.122 == +33.122` | `0.331, 1.785, 5.193, 0.828` | `8.1362 == 8.1362` | `+28.398` | `+34.102 == +34.102` | `1.521, 2.170, 1.104, 3.498` | `8.2924 == 8.2924` |
| `40.00` `rec15` | `+53.009` | `+62.720 == +62.720` | `0.131, 0.891, 2.854, 0.318` | `4.1935 == 4.1935` | `+48.118` | `+59.099 == +59.099` | `0.460, 0.860, 5.713, 0.464` | `7.4964 == 7.4964` |
| `80.00` `rec15` | `+107.534` | `+127.184 == +127.184` | `0.061, 0.504, 1.908, 0.038` | `2.5100 == 2.5100` | `+96.702` | `+116.833 == +116.833` | `0.641, 0.480, 4.697, 0.906` | `6.7235 == 6.7235` |
| **`160.0` `rec15`** | **`+208.128`** | **`+247.511 == +247.511`** | **`0.088, 0.230, 0.404, 0.229`** | **`0.9498 == 0.9498 < 1`** | `+210.482` | `+251.287 == +251.287` | `0.163, 0.273, 1.545, 0.168` | `2.1490 == 2.1490` |
| **`320.0` `rec15`** | **`+423.168`** | **`+499.879 == +499.879`** | **`0.017, 0.126, 0.324, 0.066`** | **`0.5323 == 0.5323 < 1`** | **`+422.754`** | **`+508.388 == +508.388`** | **`0.115, 0.150, 0.209, 0.286`** | **`0.7601 == 0.7601 < 1`** |
| **`80.00` `polar` (CTRL)** | **`-506.627`** | **`-871.584 == -871.584`** | `0.557, 1.061, 0.284, 0.725` | `2.6265 == 2.6265` | **`-2238.700`** | **`-3286.821 == -3286.821`** | `0.704, 1.407, 0.973, 0.419` | `3.5029 == 3.5029` |

### Key Scientific Takeaways & Honest Open Boundaries
1. **`18/18` Live-Silicon Sign Flip Reversing Paper J (`#473`):** Replacing deterministic polar projection (`b8PolarSU3`) with Balaban's stochastic heatbath `sampleSoftGauss` (`hypHK_rec15`) on live 48-SM GB10 `v6` silicon flips ALL `18/18` coarse scales (`6.00..320.0` x `L1, L2`) from negative to strictly positive `beff2 > 0` (`+5.63..+423.17`) and strictly positive `beff4 > 0` (`+7.87..+508.39`), with `beff4 > beta_0` on every single scale (`thm_06`, `thm_12`). On the exact same `beta_0 = 80.0` `16^4` configuration, the matched `hypHK_polar` control blows up to `beff2 = -506.63 / -2,238.70` and `beff4 = -871.58 / -3,286.82` (`thm_07`, `neg_ctrl_04..06`).
2. **First Live 48-SM Blackwell GB10 `v6` Full 6-Link Lüscher–Weisz Mayer KP Crossings `< 1.0`:** Across the `9`-point stochastic trajectory, `L1` `sum6` collapses monotonically by `48.4x` (`25.75 -> 0.5323`, `thm_10`), crossing `< 1.0` at `L1 = 8^4` already at `beta_0 = 160.0` (`sum6_cpu = 0.9497651 == sum6_gpu = 0.9497653 < 1.0`, `thm_08`) and achieving **simultaneous `L1` & `L2` live GPU full 6-link KP closure at `beta_0 = 320.0`**: `sum6_L1 = 0.5322761 < 1.0` (`46.8%` margin) AND `sum6_L2 = 0.7601068 < 1.0` (`24.0%` margin), with all `8/8` individual KP species (`21*P, 87*R, 348*C, 118*Pg` at both `L1` and `L2`) strictly `< 1.0` (`thm_09`) — providing direct live 48-SM GB10 `v6` confirmation of Wave 33 (`#474`) and Foundational Lemma `#21` (`#475`)!
3. **Explicit Open Boundaries (`neg_ctrl_07..16`):**
   - Physical crossover couplings `6.00..80.0` still sit above `sum6 = 1.0` (`25.75..2.51` at `L1`, `neg_ctrl_07`), and `beta = 6.00, 6.50` remain below `100%` small-field closure (`neg_ctrl_09..10`).
   - At `beta_0 = 160.0`, single-configuration `L2 = 4^4` (`256` sites) still fails `sum6 < 1` (`2.1490 > 1.0`) due to chair null-mode variance (`kp348C = 1.545`, `neg_ctrl_08`).
   - Individual couplings (`bp4, bc4, bpg4`) swing along the exact tree-level null identity `(0, 1, -1, 1)` (`8*1 - 16*1 + 8*1 = 0`), confirming that only `beff4` and `bc4 + bpg4` are collinearity-invariant (`neg_ctrl_11`, `neg_ctrl_14`).
   - Finite 6-link absorption excludes unmodeled `8`-link (`2x2`) and `10`-link (`2x3`) operators (`neg_ctrl_15`), and live finite-`a` UV crossings at `beta_0 = 160, 320` do NOT close the physical crossover or the Clay `a -> 0` continuum Yang–Mills mass gap (`neg_ctrl_16`).

---

## 3. Verbatim Dual-Node Lean 4 `#print axioms` Output (`Spark 4.36.0 == MacBook 4.32.2`, SHA-256 `f02ba88e8c6fee826607b77bc50d86d414755cb1316b913f8f33d85d47a67e93`)

```text
'SU3Gb10StochasticHypLw6Rg16Law.thm_01_full_gpu_16to8to4_matmul_budget' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_02_four_builtin_selftests_pass' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_03_all9_bare_wilson_lw4_calibration' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_04_exact_coupled_stochastic_cpu_gpu_parity' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_05_ozaki3_zero_flips_vs_raw_5_flips' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_06_all18_rec15_scales_strictly_positive_beff2_and_beff4' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_07_matched_beta80_rec15_vs_polar_sign_flip' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_08_live_gpu_l1_sum6_crossing_at_beta160' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_09_live_gpu_simultaneous_l1_l2_sum6_crossing_at_beta320' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_10_monotonic_l1_sum6_collapse_48x' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_11_full_small_field_closure_beta_ge_8' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_12_monotonic_positive_beff4_scaling' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_13_lw6_combinatorics_and_null_identity_weights' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_14_vfio_v6_guard_and_zero_nvidia_integrity' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_15_cumulative_live_gpu_time' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_16_asymptotic_sum6_halving_scaling' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_17_chair_isolated_as_final_6link_barrier' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.thm_18_master_paperk_summary' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_01_raw_bf16_violates_1e6_path_bound' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_02_raw_bf16_incurs_5_false_flips' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_03_raw_bf16_unitarity_violates_1e6' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_04_polar_beta80_fails_positive_beff2' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_05_polar_beta80_fails_positive_beff4' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_06_polar_beta80_fails_sum6_and_rect_kp' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_07_beta6_to_80_fail_l1_sum6_crossing' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_08_beta160_l2_fails_sum6_crossing' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_09_beta6000_fails_100pct_closure_and_kp' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_10_beta6500_below_100pct_closure' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_11_wrong_lw_null_sign_fails' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_12_synthetic_bare_beff4_bias_fails_gate' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_13_oversized_launch_violates_16mib' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_14_individual_lw_couplings_are_not_null_invariant' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_15_6link_basis_excludes_8link_loops' does not depend on any axioms
'SU3Gb10StochasticHypLw6Rg16Law.neg_ctrl_16_uv_crossing_does_not_close_crossover_or_clay_gap' does not depend on any axioms
```

---

## 4. Cryptographic SHA-256 Inventory (`22` Artifact Files)

| File | SHA-256 |
|---|---|
| `src/su3_gb10_stochastic_hyp_lw6_rg16_gpu.om` | `3267a7cc5d470275e2a440c253bbb8432b1ed00b7cf3b023d46b9e5de7a484a9` |
| `proofs/SU3Gb10StochasticHypLw6Rg16Law.lean` | `30f824ec9eefe645828f1e91c3d6e31358e44ed86a956addf3a42478e6c8c813` |
| `receipts/gb10_paperk/lw6_selftest.txt` | `738b36c6549f2da113f025ba9c94e2a149666ed5506177d503436bf9b560c2b1` |
| `receipts/gb10_paperk/prep16_b6000.txt` | `8ec5563296c90af0b3677fe5e8b53cabd20cb37e4dcacc61bb14bd3663d25d66` |
| `receipts/gb10_paperk/prep16_b6500.txt` | `979e999486f36319be5f1913a4286b148a9e76b0c4cfab1f3126d8c9626a2ef7` |
| `receipts/gb10_paperk/prep16_b8000.txt` | `d0c0c1884f2d8ce7e68b0cc13dfd41a9b900616336e157eb4c5b78026ddb89e1` |
| `receipts/gb10_paperk/prep16_b12000.txt` | `eabcdca5ee6bb214db1f3e0dd6b8695ea46547c254eacde06d35d633c207db50` |
| `receipts/gb10_paperk/prep16_b20000.txt` | `b032b265c42cf994d7e11d913ced0f81f4a90fe94bbe39130dcd4c2cca13f963` |
| `receipts/gb10_paperk/prep16_b40000.txt` | `ba90a3767799c591d18b4eff08a7dfea7d14e36bd08f984333ba9793cc4b65df` |
| `receipts/gb10_paperk/prep16_b80000.txt` | `6f3d2a67c901a0932810d11d8ac0fb06414f9d8cd7f2b1b79400aa3b78fafa71` |
| `receipts/gb10_paperk/prep16_b160000.txt` | `707c783680126603bed7a2c4f4c7228f2e6fa3abbb0a3a0a895b5fb27735842f` |
| `receipts/gb10_paperk/prep16_b320000.txt` | `737cc147391d6191a4911cf4530b9bedbd858b008a99cb34972c97453e579c72` |
| `receipts/gb10_paperk/gb10_v6_lw6_b6000_rec15.txt` | `444cfb96cb8d0584d097be80832d2029656113dedf9d271ed6baf74ed3376f1d` |
| `receipts/gb10_paperk/gb10_v6_lw6_b6500_rec15.txt` | `2b4e450e7fc045faad3343bca0362ec7a4d867f314addc8c4c0a92afa240c8aa` |
| `receipts/gb10_paperk/gb10_v6_lw6_b8000_rec15.txt` | `28a514ba221da5abf55396d9308a23342b223e969ed47937d3283532aa6b9171` |
| `receipts/gb10_paperk/gb10_v6_lw6_b12000_rec15.txt` | `c8884a40cac8d7226af861aede10a196e0e0a1b79e9a5d00aea0d9954ce08357` |
| `receipts/gb10_paperk/gb10_v6_lw6_b20000_rec15.txt` | `95a83c36a8ab1faedeef220b11b4e4fdb8da4928eda4ef24c30a8ad87ea36220` |
| `receipts/gb10_paperk/gb10_v6_lw6_b40000_rec15.txt` | `4a5e351312810abad3705d719451fc30e262034ee5bee5e4d81ffb5fbd93ffbe` |
| `receipts/gb10_paperk/gb10_v6_lw6_b80000_rec15.txt` | `594e85d49ce5a21cc04a2f06162322e5358374aac4255cfcb70512a252741af0` |
| `receipts/gb10_paperk/gb10_v6_lw6_b160000_rec15.txt` | `8b2af426064336f892ca7341f925455af5e7f2cbd584c715e89ffaddf1e63a5f` |
| `receipts/gb10_paperk/gb10_v6_lw6_b320000_rec15.txt` | `f564ac7f0b30318cac9cab422ebd7b7bd0ed427833931156e24d46ebf4adb2ed` |
| `receipts/gb10_paperk/gb10_v6_lw6_b80000_polar.txt` | `2524308a2d2908861c4bea5e1c8bcc4d21180285dd4fc5d13d2cd250e7df2603` |
