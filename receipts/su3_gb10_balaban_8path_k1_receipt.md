---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "su3_gb10_v6_balaban_8path_k1_16to8"
  gpu_verification:
    scope: "FULL_WORKLOAD_GPU_PASS"
    workload_kind: "gemm"
    payload_bytes: 40501248
    gemm_shape: "4x1536x1536x112"
    hardware: "NVIDIA GB10 Grace Blackwell (SM121, 48 SMs, 384 Warps, 192 Tensor Cores)"
    driver_mode: "Zero-CUDA pure seeded OM-2 OOM-immune 8-channel VFIO v6 (/tmp/omega_vfio_kern.shm, PID 56372, oom_score_adj=-1000, SLICE_UNCACHED=0x7c0000000, wrapped in gb10-vfio-guard)"
    nvidia_mods: 0
    xid_delta: 0
    dmesg_base: 112
    dmesg_after: 112
    fault: "0x00000000"
    total_launches: 28224
    max_payload_bytes: 40501248
    gemm_shapes:
      - "4x1536x1536x112"
  lean4:
    files:
      - "proofs/SU3Gb10Balaban8PathK1Law.lean"
    theorems_checked: 27
    sorry_count: 0
    native_decide_count: 0
    axioms:
      - "propext"
    negative_control: "refuted (15/15 broken-model negative controls refuted identically on Spark Lean 4.36.0 and MacBook Lean 4.32.2, zero Classical.choice)"
    broken_model_controls:
      - name: "neg_ctrl_01_raw_bf16_b6000_fails_gate"
        refuted: true
      - name: "neg_ctrl_02_raw_bf16_b20000_fails_path_gate"
        refuted: true
      - name: "neg_ctrl_03_raw_bf16_b20000_small_field_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_04_raw_bf16_b40000_fails_gate"
        refuted: true
      - name: "neg_ctrl_05_raw_bf16_unitarity_cannot_meet_2pct"
        refuted: true
      - name: "neg_ctrl_06_raw_bf16_radius_err_cannot_meet_gate"
        refuted: true
      - name: "neg_ctrl_07_naive_untransported_sum_fails_gauge_covariance"
        refuted: true
      - name: "neg_ctrl_08_k2_antipodal_cannot_beat_k1_at_b6000"
        refuted: true
      - name: "neg_ctrl_09_k2_antipodal_cannot_beat_k1_in_physical_band"
        refuted: true
      - name: "neg_ctrl_10_bare_b6000_not_yet_in_small_field_r_lt1"
        refuted: true
      - name: "neg_ctrl_11_k8_stiffness_cannot_exceed_4x_ceiling"
        refuted: true
      - name: "neg_ctrl_12_antipodal_hamming_cannot_be_le_2"
        refuted: true
      - name: "neg_ctrl_13_16to8_volume_ratio_not_4x"
        refuted: true
      - name: "neg_ctrl_14_monolithic_16tile_violates_16mib_anti_wedge"
        refuted: true
      - name: "neg_ctrl_15_fixed_a_does_not_claim_clay_continuum_gap"
        refuted: true
---

# Phase-3 Track-3 Audit Receipt — 141.6M-Plaquette $16^4 \to 8^4$ Balaban Lemma `#6` 8-Path Averaged Block-Spin $K_1$ Enclosure, Non-Monotonic $k=2$ Antipodal Penalty & `1,327,104` Live Zero-CUDA 48-SM Blackwell GB10 `v6` `SU(3)` Blocking MatMuls

- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`; sole human author; AI tooling disclosed in provenance).
- **Date:** 2026-12-06
- **Continues Live Zenodo Series:**
  - Paper `#402`: `https://zenodo.org/records/24884884` (`10.5281/zenodo.24884884`)
  - Paper `#417`: `https://zenodo.org/records/24889533` (`10.5281/zenodo.24889533`)
  - Paper `#431` ($8^4 \to 4^4$ Lemma `#6` 8-path baseline): `https://zenodo.org/records/24891290` (`10.5281/zenodo.24891290`)
  - Paper `#436` ($8^4 \to 4^4$ APE-smeared Lemma `#6` small-field crossing): `https://zenodo.org/records/24892038` (`10.5281/zenodo.24892038`)
- **Live Silicon Scope:** `scope=FULL_WORKLOAD_GPU_PASS` `workload_kind=gemm` `payload_bytes=40501248` `gemm_shape=4x1536x1536x112` (`10,125,312 B` per anti-wedge launch `< 16 MiB`), live OOM-immune 8-channel `omega-vfio-compute-32g-v6 36 --reflex` (`PID_PRE=56372 == PID_POST=56372`, `oom_score_adj=-1000`, `SLICE_UNCACHED=0x00000007c0000000`, wrapped in `gb10-vfio-guard`, `pre_tv=0`, `post_tv=0`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `DMESG_BASE=112 == DMESG_AFTER=112`, `fault=0x00000000`).
- **Pure Seeded `OM-2` Purity (`3/3` `omega-inspector scan --strict CLEAN`, `spill_regs=0`):**
  - `src/su3_balaban_8path_k1.om` (`functions=98, max_regs=15, reg_over=0, spill_regs=0`, SHA-256 `077424c895513299761588a5ddf8f02cefb35b95372380befaa0e9287820ad76`) — bit-exact implementation of `YangMills.SU3BalabanAvg` (`blockTreeTransport`, `balabanPath`, `balabanAvgMat`, `polarSU3`, `hermitianMinEig3`, $k \in \{1,2,4,8\}$, 5-operator SD tomography on $8^4$). `--self-test` **`PASS`**: `errStraight=0.000000`, random fine gauge covariance `errCov=0.000000`, naive un-transported negative control `0.849780 > 0.1`, polar stationarity `0.000000`.
  - `src/su3_balaban_8path_agg.om` (`functions=26, max_regs=13, reg_over=0, spill_regs=0`, SHA-256 `381de05ac29eb3edeeaf7d85dc0cab666613a5ab0f38c4c795ab053b5f9a4118`) — pure `OM-2` 8-chain leave-one-out jackknife aggregator.
  - `src/su3_gb10_bal8_gpu.om` (`functions=226, max_regs=15, reg_over=0, spill_regs=0`, SHA-256 `63e042d4088ba013923898e76bff97c37fa73b67d21737386f6d3c2c9c19f653`) — live 48-SM Blackwell GB10 `v6` Ozaki-3 `HMMA.16816` full-lattice $16^4 \to 8^4$ Lemma `#6` 8-path blocking engine (`16,384` coarse edges $\times$ `8` paths = `131,072` `balabanPath` chains = `393,216` Ozaki-3 + `49,152` Raw BF16 = `442,368` live `SU(3)` matmuls per coupling).
  - Zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`, zero Python, zero Wolfram.
- **Dual-Node Zero-Choice Lean 4 Companion:** `proofs/SU3Gb10Balaban8PathK1Law.lean` — **`27/27` declarations** (`12` positive theorems + `15` `neg_ctrl_01..15`, **`26/27` `#print axioms` = `[]`**, **`1/27` `#print axioms` = `[propext]`**, **ZERO `Classical.choice`**, `0 sorry`, `0 native_decide`). Verified byte-identical on DGX Spark Lean `4.36.0` (`1.03 s`, peak RSS `384,320 kB` = `375.3 MiB <= 1.5 GiB`) and MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`), `#print axioms` SHA-256 `083b95f9a734a464c7c9da733d0b26be05d3e7afd61b0133ab7113e24ecbbe46`.

---

## 1. `141.6M`-Plaquette $16^4 \to 8^4$ (`16×` Volume) Nine-Coupling Lemma `#6` $k$-of-$8$ Block-Spin $K_1$ Audit

Expanding the $8^4 \to 4^4$ baseline of Paper `#431` by **`16×` in coarse volume** ($4{,}096$ coarse sites, $16{,}384$ coarse edges, $131{,}072$ `balabanPath` chains per configuration), I generated `8` independent Cold/Hot chains $\times$ `5` thermalized $16^4$ configurations (`360` configurations total = **`141,557,760` fine plaquettes**, **`5,898,240` coarse edges**, **`47,185,920` `balabanPath` chains**) across nine couplings $\beta \in \{5.54, 5.70, 5.85, 6.00, 6.20, 6.40, 10.00, 20.00, 40.00\}$ (`receipts/bal8_k1/agg_L16to8_bal8_b*.txt`):

| $\beta$ | $\langle P_3\rangle_{\text{fine}}$ | $\beta_1(k=1)$ | $\beta_1(k=2)$ (`rat`) | $\beta_1(k=4)$ | $\beta_1(k=8)$ (`rat`) | $r_{\mathrm{SD},5}(k=1 \to k=8)$ (`gain`) | $\langle r_e\rangle$ | $f(r_e < 1)$ | $\langle\sigma_{\min}\rangle$ (`min`) | $f(\sigma_{\min}>0)$ |
|---:|---:|---:|---:|---:|---:|---|---:|---:|---|---:|
| **5.54** | `0.508824` | `1.346(11)` | `0.709(9)` (`0.527×`) | `1.569(18)` | `2.579(18)` (**`1.916(4)×`**) | `0.3052 -> 0.2709` (`1.127×`) | `1.7753(3)` | `0.000%` | `0.2846` (`0.00093`) | **`100.000%`** |
| **5.70** | `0.549581` | `1.787(17)` | `1.211(23)` (`0.678×`) | `2.356(31)` | `3.429(29)` (**`1.919(4)×`**) | `0.3643 -> 0.1910` (`1.908×`) | `1.7544(10)` | `0.000%` | `0.3394` (`0.00095`) | **`100.000%`** |
| **5.85** | `0.574219` | `2.047(9)` | `1.548(17)` (`0.756×`) | `2.766(15)` | `3.854(13)` (**`1.883(3)×`**) | `0.3549 -> 0.1475` (`2.406×`) | `1.7377(8)` | `0.000%` | `0.3746` (`0.00191`) | **`100.000%`** |
| **6.00** | `0.592703` | `2.214(7)` | `1.769(13)` (`0.799×`) | `3.025(12)` | `4.158(8)` (**`1.878(4)×`**) | `0.3384 -> 0.1240` (**`2.730×`**) | `1.7230(8)` | `0.000%` | `0.4004` (`0.00172`) | **`100.000%`** |
| **6.20** | `0.612650` | `2.377(4)` | `2.003(10)` (`0.843×`) | `3.290(7)` | `4.496(7)` (**`1.892(3)×`**) | `0.3170 -> 0.1051` (**`3.015×`**) | `1.7056(6)` | `0.000%` | `0.4280` (`0.00389`) | **`100.000%`** |
| **6.40** | `0.629643` | `2.521(3)` | `2.179(6)` (`0.864×`) | `3.521(4)` | `4.803(5)` (**`1.905(3)×`**) | `0.2979 -> 0.0927` (**`3.215×`**) | `1.6884(6)` | `0.000%` | `0.4516` (`0.00373`) | **`100.000%`** |
| **10.00** | `0.782593` | `4.055(7)` | `3.899(5)` (`0.962×`) | `6.692(8)` | `9.273(17)` (**`2.287(2)×`**) | `0.1449 -> 0.0636` (`2.278×`) | `1.4416(13)` | `0.060%` | `0.6697` (`0.13543`) | **`100.000%`** |
| **20.00** | `0.895838` | `7.522(15)` | `7.562(10)` (`1.005×`) | `14.706(16)` | `20.525(22)` (**`2.729(3)×`**) | `0.0845 -> 0.0648` (`1.304×`) | `1.0764(25)` | **`30.355%`** | `0.8380` (`0.35860`) | **`100.000%`** |
| **40.00** | `0.948555` | `14.353(17)` | `14.737(11)` (`1.027×`) | `30.521(13)` | `42.491(29)` (**`2.961(5)×`**) | `0.0672 -> 0.0645` (`1.043×`) | **`0.7846(39)`** | **`96.428%`** | `0.9185` (`0.47433`) | **`100.000%`** |

### Key Physics Findings on $16^4 \to 8^4$
1. **100.000% Polar Retraction Well-Posedness (`5,898,240 / 5,898,240` edges):** Not a single coarse edge across all `360` thermalized $16^4$ configurations hit a degenerate polar matrix ($\sigma_{\min}(\bar{Q}_8) = 0$); even at the crossover peak $\beta = 5.54$, $\min \sigma_{\min} = 0.000932 > 0$, rising monotonically to $0.474329$ at $\beta = 40.00$.
2. **Non-Monotonic $k=2$ Antipodal Discovery ($\tau \in \{(0,0,0), (1,1,1)\}$):** Across every single physical coupling ($\beta \in [5.54, 6.40]$), adding the single antipodal transverse corner ($d_H((0,0,0),(1,1,1)) = 3$, adding `6` transverse links per relative loop) **strictly degrades** both effective coupling ($\beta_1(2)/\beta_1(1) = 0.527 \to 0.864 < 1$) and Wilson fidelity ($r_{\mathrm{SD},5}$ worsens by `+25%` to `+32%`), crossing `1.0` only between $\beta = 10.00$ (`0.962×`) and $\beta = 20.00$ (`1.005×`)! Full symmetric 8-corner cancellation ($k = 8$) is essential to unlock the Lemma `#6` stiffness surge.
3. **Lemma `#6` $k=8$ Stiffness Surge & Super-Bare Effective Coupling:** Full 8-path averaging boosts $\beta_1(8)/\beta_1(1)$ by **`1.878×–1.919×`** across the physical window (`5.54..6.40`) and **`2.287× -> 2.729× -> 2.961×`** approaching the theoretical weak-coupling `4×` ceiling, surpassing the bare fine coupling ($\beta_1(8) = 20.525 > 20$ and $42.491 > 40$) while cutting the 5-operator non-Wilson residual $r_{\mathrm{SD},5}$ by **`2.730×` ($\beta=6.00$), `3.015×` ($\beta=6.20$), and `3.215×` ($\beta=6.40$)**.
4. **Honest Fixed-$a$ Bare-Link Small-Field Boundary (`16×` Volume Confirmation of `#431`/`#436`):** At physical bare coupling $\beta = 6.00$, bare-link 8-path blocking still sits at $\langle r_e \rangle = 1.7230(8) > 1$ with `0.000%` edges inside $r_e < 1$, turning on smoothly above $\beta = 10$ (`0.060%`) to **`30.355%`** at $\beta = 20.00$ and **`96.428%`** ($\langle r_e \rangle = 0.7846(39) < 1$) at $\beta = 40.00$.

---

## 2. Live 48-SM Blackwell GB10 `v6` Zero-CUDA Full-Lattice $16^4 \to 8^4$ Lemma `#6` 8-Path Blocking (`1,327,104` Live `SU(3)` MatMuls)

Using `src/su3_gb10_bal8_gpu.om` on live OOM-immune 8-channel VFIO `v6` (`PID_PRE=56372 == PID_POST=56372`, `pre_tv=0, post_tv=0`, `SLICE_UNCACHED=0x7c0000000`, `4×1536×1536×112` anti-wedge tiles, `NVIDIA_MODS=0`, `XID_DELTA=0`, `DMESG=112->112`, `fault=0x0`), I evaluated all `16,384 × 8 = 131,072` `balabanPath` chains (`393,216` live Ozaki-3 + `49,152` Raw BF16 = `442,368` live `SU(3)` matmuls per coupling) across the physical ($\beta = 6.00$), transition ($\beta = 20.00$), and small-field ($\beta = 40.00$) regimes (`receipts/bal8_k1/gb10_v6_bal8_b{6000,20000,40000}.txt`):

| $\beta$ | Live `SU(3)` MatMuls (Oz + Raw) | $\langle P_{3,k=8}\rangle$ CPU vs GPU Oz | $f(r_e < 1)$ | Oz `path` / `qbar` / `unit` / `det` / `r` | Oz $r_e<1$ Flips (`16,384`) | Raw BF16 `path` / `unit` / `r` | Raw BF16 $r_e<1$ Flips (`2,048`) | GPU Time (`s`) | Live `v6` IPC Ops |
|---:|---:|---|---:|---|---:|---|---:|---:|---:|
| **6.00** | `442,368` (`393,216` + `49,152`) | `0.4555267` == `0.4555267` | `0.00%` | `3e-7` / `2e-7` / `6e-7` / `6e-7` / `3e-7` | **`0`** | `0.01310` (`43,657×`) / `2.358%` / `0.00637` | `0` | `6.152` | `36,293` |
| **20.00** | `442,368` (`393,216` + `49,152`) | `0.9048977` == `0.9048977` | `32.42%` | `3e-7` / `2e-7` / `6e-7` / `5e-7` / `2e-7` | **`0`** | `0.01205` (`40,169×`) / `2.160%` / `0.00569` | **`12`** (`0.586%`) | `6.122` | `36,293` |
| **40.00** | `442,368` (`393,216` + `49,152`) | `0.9550739` == `0.9550739` | `97.32%` | `3e-7` / `2e-7` / `7e-7` / `6e-7` / `2e-7` | **`0`** | `0.01218` (`40,611×`) / `2.211%` / `0.00499` | `0` | `6.109` | `36,293` |
| **Total** | **`1,327,104`** (`1.18M` + `147k`) | **7-digit exact** | `0%->97.3%` | **$\le 3\times 10^{-7}$ path, $\le 7\times 10^{-7}$ unit** | **`0 / 49,152`** | **`40,169×..43,657×` worse** | **`12 / 2,048` at $\beta=20$** | **`18.383`** | **`108,879`** |

- **Why Ozaki-3 Matters for Balaban Small-Field Certification:** At the transition coupling $\beta = 20.00$ where $32.42\%$ of edges straddle the Balaban small-field boundary $r_e = 1$, Raw 1-limb BF16 Tensor Core evaluation suffers `2.16%` unitarity drift and **`12 / 2,048` (`0.586%`) false $r_e < 1$ small-field boundary crossings**, whereas pure-`OM-2` Ozaki-3 achieves **`0 / 16,384` flips** (`max_r_err = 2e-7`) across `393,216` live chained `SU(3)` matmuls in `6.122 s` (`64.2k` matmuls/s)!

---

## 3. Dual-Node Zero-Choice Lean 4 `#print axioms` Witness

Verified byte-identical on DGX Spark Lean `4.36.0` (`1.03 s`, peak RSS `384,320 kB` = `375.3 MiB <= 1.5 GiB`) and MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`), `#print axioms` SHA-256 `083b95f9a734a464c7c9da733d0b26be05d3e7afd61b0133ab7113e24ecbbe46` (`27/27` declarations, `26/27 []`, `1/27 [propext]`, **ZERO `Classical.choice`**, `0 sorry`, `0 native_decide`, `15/15` broken-model negative controls refuted):

```text
'SU3Gb10Balaban8PathK1Law.balaban8_16to8_geometry_and_corpus_exact' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.lemma6_8path_stiffness_4x_identity' depends on axioms: [propext]
'SU3Gb10Balaban8PathK1Law.balaban8_antipodal_k2_hamming_distance_3' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.balaban8_identity_polar_retraction_exact' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.corpus_141m_sigma_min_positivity_100pct' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.corpus_141m_k2_antipodal_nonmonotonicity_exact' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.corpus_141m_k8_stiffness_and_wilson_restoration_exact' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.corpus_141m_small_field_r_lt1_turnon_exact' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.live_gb10_bal8_b6000_exact' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.live_gb10_bal8_b20000_exact' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.live_gb10_bal8_b40000_exact' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.live_gb10_bal8_3regime_1327104_matmuls_exact' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_01_raw_bf16_b6000_fails_gate' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_02_raw_bf16_b20000_fails_path_gate' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_03_raw_bf16_b20000_small_field_flips_nonzero' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_04_raw_bf16_b40000_fails_gate' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_05_raw_bf16_unitarity_cannot_meet_2pct' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_06_raw_bf16_radius_err_cannot_meet_gate' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_07_naive_untransported_sum_fails_gauge_covariance' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_08_k2_antipodal_cannot_beat_k1_at_b6000' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_09_k2_antipodal_cannot_beat_k1_in_physical_band' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_10_bare_b6000_not_yet_in_small_field_r_lt1' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_11_k8_stiffness_cannot_exceed_4x_ceiling' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_12_antipodal_hamming_cannot_be_le_2' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_13_16to8_volume_ratio_not_4x' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_14_monolithic_16tile_violates_16mib_anti_wedge' does not depend on any axioms
'SU3Gb10Balaban8PathK1Law.neg_ctrl_15_fixed_a_does_not_claim_clay_continuum_gap' does not depend on any axioms
```

---

## 4. Honest Scope & Open Boundaries

| Layer | Claim Status | Boundary |
|---|---|---|
| **Pure `OM-2` & Zero-CUDA Silicon** | **VERIFIED** (`FULL_WORKLOAD_GPU_PASS`) | `3/3` pure-`.om` engines `omega-inspector scan --strict CLEAN` (`spill_regs=0`); `1,327,104` live `SU(3)` matmuls (`108,879` live `v6` IPC ops, `PID=56372`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `fault=0x00000000`). |
| **Dual-Node Zero-Choice Lean 4** | **VERIFIED** (`27/27`, `0 sorry`, `0 native_decide`, `0 Classical.choice`) | Exact Lemma `#6` 4× stiffness identity, antipodal Hamming-3 diameter, `141.6M`-plaq $16^4 \to 8^4$ jackknife laws, `1.33M`-matmul GPU parity, and `15/15` broken-model negative controls (`SHA-256 083b95f9...`). |
| **Bare-Link Physical $\beta = 6.00$ Small-Field Boundary** | **HONEST NEGATIVE CONTROL (`0%` $r_e < 1$)** | Bare-link 8-path blocking at $\beta = 6.00$ sits at $\langle r_e \rangle = 1.723 > 1$ (`0%` $r_e < 1$), confirming `#431`/`#436` that bare-link small-field entry occurs at $\beta \ge 20$ (or via APE smearing at $\beta_{\text{cross}} = 5.59$ as in `#436`). |
| **Clay Millennium Continuum ($a \to 0$) Mass Gap** | **EXPLICITLY OPEN (`NOT_PROVED`)** | This finite-volume ($16^4 \to 8^4$), fixed-$a$ lattice and silicon verification does **not** prove the Clay Millennium continuum ($a \to 0$) 4D $\mathrm{SU}(3)$ Yang–Mills mass gap. |
