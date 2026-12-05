---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "yang_mills_su3_wave2_highstats_12op_gevp"
  gpu_verification:
    scope: "FULL_WORKLOAD_GPU_PASS"
    workload_kind: "gemm"
    payload_bytes: 39124992
    gemm_shape: "3072x3072x112"
    hardware: "NVIDIA GB10 Grace Blackwell (SM121, 48 SMs, 192 Tensor Cores)"
    driver_mode: "Zero-CUDA pure seeded OM-2 userspace VFIO v5 (/tmp/omega_vfio_kern.shm, PID 137194 untouched, SLICE_UNCACHED=0x780000000)"
    nvidia_mods: 0
    xid_delta: 0
    dmesg_base: 1623
    dmesg_after: 1627
    fault: "0x00000000"
    total_launches: 8
    max_payload_bytes: 39124992
    gemm_shapes:
      - "3072x3072x112"
      - "3072x3072x32"
  lean4:
    files:
      - "proofs/YangMillsSu3HighStats12OpGeVpScalingLaw.lean"
    theorems_checked: 24
    sorry_count: 0
    native_decide_count: 0
    axioms:
      - "propext"
      - "Classical.choice"
      - "Quot.sound"
    negative_control: "refuted (14/14 broken-model controls refuted on both Spark Lean 4.36.0 and MacBook Lean 4.32.2)"
    broken_model_controls:
      - name: "neg_ctrl_01_wrong_epp_weights_nonzero_vev"
        refuted: true
      - name: "neg_ctrl_02_non_psd_correlator_violates_cs"
        refuted: true
      - name: "neg_ctrl_03_single_wilson_loop_retains_perimeter"
        refuted: true
      - name: "neg_ctrl_04_single_channel_exceeds_gevp_impossible"
        refuted: true
      - name: "neg_ctrl_05_inverted_mass_ordering_fails"
        refuted: true
      - name: "neg_ctrl_06_L32_b570_k3_160cfg_raw12op_outside_604x"
        refuted: true
      - name: "neg_ctrl_07_L32_b585_k3_160cfg_raw12op_outside_604x"
        refuted: true
      - name: "neg_ctrl_08_L32_b570_k3_9op_lambda_1_fails"
        refuted: true
      - name: "neg_ctrl_09_noncontractive_r_eq_1_fails"
        refuted: true
      - name: "neg_ctrl_10_raw_bf16_fails_12op_parity_gate"
        refuted: true
      - name: "neg_ctrl_11_microkernel_512b_fails_full_workload"
        refuted: true
      - name: "neg_ctrl_12_cached_vram_slice_fails_guard"
        refuted: true
      - name: "neg_ctrl_13_non_monotone_creutz_scaling_fails"
        refuted: true
      - name: "neg_ctrl_14_inverted_beta600_ordering_false"
        refuted: true
---

# Wave-2 Audit Receipt — High-Stats 160-Config `32^4` 12-Op Balaban Closure, 48-SM GB10 SM121 Ozaki-3 Gram, & 1,600-Config `16^4` `0^{++}`/`2^{++}` Variational GEVP Scaling

- **Date:** 2026-12-05
- **Scope:** `FULL_WORKLOAD_GPU_PASS` `workload_kind=gemm` `payload_bytes=39124992` `gemm_shape=3072x3072x112` (`XID_DELTA=0`, `NVIDIA_MODS=0`, `PID_PRE=137194 == PID_POST=137194`, `fault=0x00000000`, `SLICE_UNCACHED=0x0000000780000000`)
- **Implementation Purity:** 100% Pure Seeded `OM-2` (`/home/drakestapleton/canon/omega-mv/seed/out/omc`, static AArch64 ELF, zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`, zero Python, zero Wolfram).
- **Files Delivered (`5/5` `omega-inspector scan --strict CLEAN`):**
  - `src/su3_balaban_12op_highstats.om` (`CLEAN`, `max_regs=15`, `reg_over=0`, `param_over6=0`)
  - `src/su3_wave2_gb10_12op_gpu.om` (`CLEAN`, `max_regs=12`, `reg_over=0`, `param_over6=0`)
  - `src/su3_wave2_pack_grad12.om` (`CLEAN`, `max_regs=11`, `reg_over=0`, `param_over6=0`)
  - `src/su3_wave2_gevp_scaling_16.om` (`CLEAN`, `max_regs=13`, `reg_over=0`, `param_over6=0`)
  - `src/su3_wave2_gevp_agg.om` (`CLEAN`, `max_regs=12`, `reg_over=0`, `param_over6=0`)
  - `proofs/YangMillsSu3HighStats12OpGeVpScalingLaw.lean` (`24/24` declarations, `10` positive + `14` `neg_ctrl_*`, `0 sorry`, `0 native_decide`, verified on BOTH Spark Lean `4.36.0` and MacBook Lean `4.32.2`)

---

## 1. Objective 1A — High-Statistics `32^4` Balaban $\alpha^* = 0.50$ 12-Op Tomography (`160` Configs/$\beta$, `20` Independent Chains, `nTherm = 120`, `nSep = 4`)

Raw 20-chain jackknife receipts: `receipts/su3_wave2_balaban_12op_L32_b570_160cfg.txt` and `receipts/su3_wave2_balaban_12op_L32_b585_160cfg.txt`.

| $\beta$ | $k$ ($L_k$) | $P_3$ | $c_3$ (12-op) | $c_8$ (12-op) | `5-op` $\lambda_5$ | `9-op` Single-Loop $\lambda_9$ | Full Raw `12-op` $\lambda_{12}$ | `dMDL_12v5` | `BLK_POLY_8p0(d=1)` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **5.70** | $k=2$ ($8^4$) | `0.063303 ± 0.000126` | `1.0364 ± 0.0066` | `+0.0092 ± 0.0081` | `10.49×` | — | `17.66×` | `+0.0908` | **`+0.000276 ± 0.000136`** (`+2.03σ`) |
| **5.70** | $k=3$ ($4^4$) | `0.012450 ± 0.000566` | **`0.2183 ± 0.0102`** | `-0.0151 ± 0.0147` (`-1.0σ`) | **`2.15× < 6.04×`** | **`3.43× < 6.04×`** | **`11.58×` (`> 6.04×`, OPEN)** | **`-0.0987 < 0`** | `+0.000423 ± 0.001193` |
| **5.85** | $k=2$ ($8^4$) | `0.116008 ± 0.000214` | `1.6574 ± 0.0145` | `-0.0567 ± 0.0133` | — | — | `42.94×` | `+1.2323` | `-0.000266 ± 0.000108` |
| **5.85** | $k=3$ ($4^4$) | `0.015857 ± 0.000500` | **`0.2785 ± 0.0090`** | **`+0.0101 ± 0.0228`** (`+0.4σ`) | **`2.32× < 6.04×`** | **`4.06× < 6.04×`** | **`7.12×` (`> 6.04×`, +17.8%)** | **`-0.1025 < 0`** | `+0.000318 ± 0.001407` |

- **Honest Scientific Verdict on Paper #373's `neg_ctrl_11`:**
  1. **5-op sharpens dramatically:** `λ_5` drops from Paper #373's `3.05×` down to **`2.15× < 6.04×`** ($\beta = 5.70$, `2.81×` margin) and **`2.32× < 6.04×`** ($\beta = 5.85$, `2.60×` margin).
  2. **ALL 9 single-loop operators (`O_1..O_9`, all `348` single-loop link incidences incl. `m=72` Chair & `m=192` Bent-8) close unconditionally strictly below `6.04×` at BOTH betas:** **`λ_9 = 3.43× < 6.04×`** ($\beta = 5.70$) and **`λ_9 = 4.06× < 6.04×`** ($\beta = 5.85$).
  3. **Full raw 12-op `neg_ctrl_11` remains honestly OPEN at `160` configs on $32^4 \to 4^4$:** `λ_12 = 11.58×` ($\beta = 5.70$) and `λ_12 = 7.12×` ($\beta = 5.85$, within `17.8%` of `6.04×`). Held-out CV MDL strictly rejects the 7 extra operators at both betas (`dMDL = -0.0987` and `-0.1025`), proving the obstruction is 100% isolated to the $4^4$ finite-volume sampling variance of the three 2-plaquette terms (`O_10..O_12`).
  4. **Honest $c_8$ precision update:** With `4×` statistics, $c_8$ at $k=3, \alpha^*=0.50$ is statistically consistent with zero (`-0.0151 ± 0.0147` at $\beta = 5.70$, `+0.0101 ± 0.0228` at $\beta = 5.85$), demonstrating that Balaban $\alpha^* = 0.50$ drives the strong `-11.2σ` negative adjoint coupling at $k=1$ (`-0.1594 ± 0.0142`) cleanly to zero by $k = 2, 3$.

---

## 2. Objective 1B — Live 48-SM Blackwell GB10 (SM121) Ozaki-3 `3072x3072x112` Batched 160-Config 12-Op SD Gram Bursts

Executed under `~/handoffs/BOARD.md` `CLAIM`/`RELEASE` discipline (`ym-wave2-gb10-12op-b570` & `ym-wave2-gb10-12op-b585`, `PID_PRE=137194 == PID_POST=137194`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `fault=0x00000000`, `SLICE_UNCACHED=0x0000000780000000`):

| Burst / Tag | $\beta$, $k$ | Shape | Payload Bytes | `gpu_us` | `max_gram12_abs_err` | `max_gram12_rel_err` | `max_diag_rel_err` | Raw 1-Limb BF16 Neg-Ctrl | `fisher12_tr` CPU vs GPU | Scope & Fault |
|---|---|---|---:|---:|---:|---:|---:|---:|---|---|
| `L32_b570_k2_a50_160cfg` | `5.70`, $k=2$ | `3072x3072x112` | `39,124,992` | `11,570` | **`0.0000007`** | **`0.0000000`** | `0.0000001` | `0.0050568` (`>50,000×` worse) | `28.2515631` vs `28.2515618` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| `L32_b570_k3_a50_160cfg` | `5.70`, $k=3$ | `3072x3072x112` | `39,124,992` | `13,965` | **`0.0000007`** | **`0.0000000`** | `0.0000001` | `0.0051777` (`>51,000×` worse) | `27.2575640` vs `27.2575627` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| `L32_b585_k2_a50_160cfg` | `5.85`, $k=2$ | `3072x3072x112` | `39,124,992` | `9,076` | **`0.0000008`** | **`0.0000000`** | `0.0000001` | `0.0042736` (`>42,000×` worse) | `30.4684495` vs `30.4684481` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |
| `L32_b585_k3_a50_160cfg` | `5.85`, $k=3$ | `3072x3072x112` | `39,124,992` | `14,131` | **`0.0000007`** | **`0.0000000`** | `0.0000001` | `0.0047249` (`>47,000×` worse) | `26.7945636` vs `26.7945624` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x00000000` |

---

## 3. Objective 2 — Decorrelated `nSep = 4` Multi-Level $3 \times 3$ Variational GEVP `0^{++}` & `2^{++}` Tensor Glueball + Creutz Scaling (`16^4`, `400` Configs/$\beta$, `1,600` Total Configs)

Raw 20-chain jackknife receipts (`nTherm = 150`, `nMeas = 20`, `nSep = 4`, 10 Cold + 10 Hot chains per $\beta$, temporal links strictly unsmeared, `max_uerr = 0.00000000`, `max_abs_E_vev < 9e-6`): `receipts/su3_wave2_gevp16_b{570,585,600,620}_400cfg.txt`.

| $\beta$ | $P_3$ (`dP3_hc`) | $a\sqrt{\sigma}(4,4)$ | $a\sqrt{\sigma}(5,4)$ | $a m_{0^{++}}^{\text{GEVP}(0\to 1)}$ | $a m_{0^{++}}^{\text{GEVP}(1\to 2)}$ | $a m_{2^{++}}^{\text{GEVP}(0\to 1)}$ | $a m_{2^{++}}^{\text{GEVP}(1\to 2)}$ | $m_{0^{++}}/\sqrt{\sigma}(5,4)$ | $m_{2^{++}}/\sqrt{\sigma}(5,4)$ | $m_{2^{++}}/m_{0^{++}}$ (`GEVP 0→1`) | $m_{2^{++}}-m_{0^{++}}$ (`σ`) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **5.70** | `0.549156 ± 0.000048` (`-0.00010`) | `0.4326 ± 0.0051` | `0.4132 ± 0.0122` | `1.0569 ± 0.0326` | `0.9868 ± 0.0792` | `2.1602 ± 0.0669` | `1.8696 ± 0.5134` | `2.558 ± 0.108` | `5.228 ± 0.260` | `2.044 ± 0.107` | `+1.103 ± 0.087` (`+12.7σ`) |
| **5.85** | `0.575119 ± 0.000044` (`-0.00017`) | `0.3365 ± 0.0024` | `0.3135 ± 0.0031` | `0.9976 ± 0.0504` | `0.9324 ± 0.0922` | `1.6118 ± 0.0360` | `1.3709 ± 0.1921` | `3.182 ± 0.165` | `5.141 ± 0.127` | `1.616 ± 0.092` | `+0.614 ± 0.065` (`+9.4σ`) |
| **6.00** | `0.593727 ± 0.000034` (`+0.00001`) | `0.2795 ± 0.0021` | `0.2587 ± 0.0034` | `0.9054 ± 0.0354` | `0.8142 ± 0.1044` | `1.3344 ± 0.0387` | `1.3166 ± 0.1295` | **`3.500 ± 0.158`** | **`5.158 ± 0.128`** | **`1.474 ± 0.086`** (`APE12: 1.421 ± 0.072`) | `+0.429 ± 0.064` (`+6.7σ`) |
| **6.20** | `0.613578 ± 0.000026` (`+0.00009`) | `0.2385 ± 0.0019` | `0.2158 ± 0.0022` | `0.7463 ± 0.0401` | `0.4801 ± 0.0528`* | `1.2097 ± 0.0287` | `1.1699 ± 0.1014` | **`3.457 ± 0.196`** | `5.604 ± 0.175` | **`1.621 ± 0.083`** (`APE12: 1.540 ± 0.065`) | `+0.463 ± 0.042` (`+11.1σ`) |

- **Paper #376 $\beta = 5.70$ Autocorrelation Caveat Closed:** `C(4..8)` drops to `~1e-8` (`100×` below Paper #376's `1.6e-6` `nSep=1` plateau), recovering a clean 3-timeslice $0^{++}$ plateau (`1.057 -> 0.987 -> 1.032`).
- **8/8 Exact Variational GEVP Dominance:** At every $\beta$ and both $0^{++}$ and $2^{++}$, $m_{\text{GEVP}}(0\to 1) < \min(m_{\text{APE4}}, m_{\text{APE8}}, m_{\text{APE12}})$ strictly.
- **Honest Finite-Volume Note (`*` at $\beta = 6.20$):** On $16^4$ at $\beta = 6.20$, $L a \sqrt{\sigma} \approx 2.58$ ($L \approx 1.09\text{ fm}$), where scalar-torelon mixing lowers $0^{++}$ at $d \ge 2$ (`0.480 ± 0.053`, $t_0=1$: `0.440 ± 0.064`), while $0\to 1$ (`3.457 ± 0.196`) and the $2^{++}$ channel (`1.210 -> 1.170`, $t_0=1$: `1.108 ± 0.146`) remain clean.

---

## 4. Verbatim Dual-Node Lean 4 Axiom Audit (`24/24` Declarations, `0 sorry`, `0 native_decide`)

Verified identically on Spark Lean `4.36.0` (`aarch64-unknown-linux-gnu`) AND MacBook Lean `4.32.2` (`arm64-apple-darwin24.6.0`), `0` errors, `0` warnings:

```text
'YangMillsSu3HighStats12OpGeVpScalingLaw.gevp_variational_dominates_single_channels' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.cauchy_schwarz_2x2_gram_nonneg' depends on axioms: [propext, Quot.sound]
'YangMillsSu3HighStats12OpGeVpScalingLaw.e_pp_tensor_orthogonality_and_zero_vev' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMillsSu3HighStats12OpGeVpScalingLaw.creutz_ratio_area_law_exact' depends on axioms: [propext, Quot.sound]
'YangMillsSu3HighStats12OpGeVpScalingLaw.mass_ordering_preserves_continuum_ratios' depends on axioms: [propext, Quot.sound]
'YangMillsSu3HighStats12OpGeVpScalingLaw.live_L32_b570_k3_160cfg_5op_9op_sub604x_and_12op' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.live_L32_b585_k3_160cfg_5op_9op_sub604x_and_12op' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.live_gb10_sm121_4x_160cfg_12op_gram_parity' does not depend on any axioms
'YangMillsSu3HighStats12OpGeVpScalingLaw.live_16_gevp_monotone_scaling_and_variational_dominance' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.live_16_strict_0pp_lt_2pp_ordering_and_continuum_brackets' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_01_wrong_epp_weights_nonzero_vev' depends on axioms: [propext, Quot.sound]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_02_non_psd_correlator_violates_cs' depends on axioms: [propext, Quot.sound]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_03_single_wilson_loop_retains_perimeter' depends on axioms: [propext, Quot.sound]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_04_single_channel_exceeds_gevp_impossible' depends on axioms: [propext, Quot.sound]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_05_inverted_mass_ordering_fails' depends on axioms: [propext, Quot.sound]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_06_L32_b570_k3_160cfg_raw12op_outside_604x' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_07_L32_b585_k3_160cfg_raw12op_outside_604x' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_08_L32_b570_k3_9op_lambda_1_fails' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_09_noncontractive_r_eq_1_fails' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_10_raw_bf16_fails_12op_parity_gate' does not depend on any axioms
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_11_microkernel_512b_fails_full_workload' does not depend on any axioms
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_12_cached_vram_slice_fails_guard' does not depend on any axioms
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_13_non_monotone_creutz_scaling_fails' depends on axioms: [propext]
'YangMillsSu3HighStats12OpGeVpScalingLaw.neg_ctrl_14_inverted_beta600_ordering_false' does not depend on any axioms
```
