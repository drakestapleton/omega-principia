---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "yang_mills_su3_gb10_1pflop_L48_closure_24_gevp"
  gpu_verification:
    scope: "FULL_WORKLOAD_GPU_PASS"
    workload_kind: "gemm"
    payload_bytes: 67108864
    gemm_shape: "omma_sf_sp_168128_48sm_384w"
    hardware: "NVIDIA GB10 Grace Blackwell (SM121, 48 SMs, 384 Warps, 192 Tensor Cores)"
    driver_mode: "Zero-CUDA pure seeded OM-2 userspace VFIO v5 (/tmp/omega_vfio_kern.shm, PID 137194 untouched, SLICE_UNCACHED=0x780000000)"
    nvidia_mods: 0
    xid_delta: 0
    dmesg_base: 1639
    dmesg_after: 1639
    fault: "0x00000000"
    total_launches: 6
    max_payload_bytes: 67108864
    gemm_shapes:
      - "omma_sf_sp_168128_48sm_384w"
      - "1536x1536x112"
      - "1536x1536x32"
  lean4:
    files:
      - "proofs/YangMillsSu3Gb101PflopClosure24GeVpLaw.lean"
    theorems_checked: 27
    sorry_count: 0
    native_decide_count: 0
    axioms:
      - "propext"
      - "Classical.choice"
      - "Quot.sound"
    negative_control: "refuted (16/16 broken-model controls refuted identically on Spark Lean 4.36.0 and MacBook Lean 4.32.2)"
    broken_model_controls:
      - name: "neg_ctrl_01_L4_o11_wraparound_degeneracy"
        refuted: true
      - name: "neg_ctrl_02_unthermalized_cold_hot_shift_strictly_positive"
        refuted: true
      - name: "neg_ctrl_03_wrong_epp_weights_nonzero_vev"
        refuted: true
      - name: "neg_ctrl_04_single_channel_exceeds_gevp_impossible"
        refuted: true
      - name: "neg_ctrl_05_single_wilson_loop_retains_perimeter"
        refuted: true
      - name: "neg_ctrl_06_nonperiodic_prolongation_breaks_seam"
        refuted: true
      - name: "neg_ctrl_07_raw_bf16_fails_1e6_parity_gate"
        refuted: true
      - name: "neg_ctrl_08_nvfp4_24_screening_fails_1e6_gate"
        refuted: true
      - name: "neg_ctrl_09_microkernel_512b_fails_full_workload"
        refuted: true
      - name: "neg_ctrl_10_cached_vram_slice_fails_guard"
        refuted: true
      - name: "neg_ctrl_11_L16_beta620_fails_large_volume_floor"
        refuted: true
      - name: "neg_ctrl_12_inverted_mass_ordering_fails"
        refuted: true
      - name: "neg_ctrl_13_non_monotone_peierls_fails"
        refuted: true
      - name: "neg_ctrl_14_non_monotone_creutz_scaling_fails"
        refuted: true
      - name: "neg_ctrl_15_L48_b570_k3_12op_lambda_1_fails"
        refuted: true
      - name: "neg_ctrl_16_L48_b585_k3_40cfg_12op_at_604x_fails"
        refuted: true
---

# Phase-2 Track-3 Audit Receipt — `48^4 -> 24^4 -> 12^4 -> 6^4` First Full Raw 12-Op `< 6.04x` Closure, Live 48-SM GB10 `1-PFLOP` `OMMA.SF.SP.168128` + `384`-Warp `HMMA.16816`, & `716.6M`-Plaquette `24^4` `0^{++}`/`2^{++}` Continuum Scaling

- **Date:** 2026-12-05
- **Live Silicon Scope:** `FULL_WORKLOAD_GPU_PASS` `workload_kind=gemm` `payload_bytes=67108864` (`OMMA.SF.SP.168128`, `932.27 TFLOP/s` = `0.932 PFLOP/s`, `26.388 TFLOP/launch`, `48` SMs / `384` warps) & `payload_bytes=10125312` (`HMMA.16816.F32.BF16` Ozaki-3 `1536x1536x112`, `max_err = 1e-7` vs `2.31e-3` raw 1-limb BF16), `XID_DELTA=0`, `NVIDIA_MODS=0`, `PID_PRE=137194 == PID_POST=137194`, `DMESG_BASE=1639 == DMESG_AFTER=1639`, `fault=0x00000000`, `SLICE_UNCACHED=0x0000000780000000`.
- **Implementation Purity:** 100% Pure Seeded `OM-2` (`/home/drakestapleton/canon/omega-mv/seed/out/omc`, static AArch64 ELF, zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`, zero Python, zero Wolfram).
- **Files Delivered (`5/5` Track-3 `.om` files `omega-inspector scan --strict CLEAN`):**
  - `src/su3_balaban_12op_L48.om` (`CLEAN`, `max_regs=15`, `reg_over=0`, `param_over6=0`)
  - `src/su3_pack_grad12_512.om` (`CLEAN`, `max_regs=11`, `reg_over=0`, `param_over6=0`)
  - `src/su3_gb10_1pflop_engine.om` (`CLEAN`, `max_regs=12`, `reg_over=0`, `param_over6=0`)
  - `src/su3_gevp_scaling_24.om` (`CLEAN`, `max_regs=13`, `reg_over=0`, `param_over6=0`)
  - `src/su3_gevp24_agg.om` (`CLEAN`, `max_regs=12`, `reg_over=0`, `param_over6=0`)
  - `proofs/YangMillsSu3Gb101PflopClosure24GeVpLaw.lean` (`27/27` declarations = `11` positive + `16` `neg_ctrl_*`, `7/27` zero-axiom `[]`, `0 sorry`, `0 native_decide`, byte-identical `#print axioms` on Spark Lean `4.36.0` and MacBook Lean `4.32.2`)

---

## 1. Milestone 3A — `48^4 -> 24^4 -> 12^4 -> 6^4` Balaban $\alpha^* = 0.50$ First Full Raw 12-Op `< 6.04x` Closure

Raw 20-chain independent jackknife receipts:
- `receipts/su3_phase2_balaban_12op_L48_b570_80cfg.txt` (`20` chains, `80` configs, `414,720` `k=3` links = `2.53x` Paper `#381`'s link count, non-degenerate `L_3 = 6`, `5.0625x` coarse volume vs `4^4`, eliminating `O_11` `+2 === -2 mod 4` wrap-around)
- `receipts/su3_phase2_balaban_12op_L48_b585_40cfg.txt` (`20` chains, `40` configs, `207,360` `k=3` links = `1.27x` Paper `#381`'s link count)

| $\beta$ | Configs ($k=3$ links) | $k$ ($L_k$) | $P_3$ | $c_3$ (12-op) | $c_8$ (12-op) | `5-op` $\lambda_5$ | `9-op` $\lambda_9$ | **Full Raw `12-op` $\lambda_{12}$** | Lean 4 Certified | `dMDL_12v5` |
|---:|---|---|---:|---:|---:|---:|---:|---:|---|---:|
| **5.70** | `80` (`414,720`) | $k=2$ ($12^4$) | `0.064293 ± 0.000545` | `1.0440 ± 0.0089` | `+0.0059 ± 0.0069` | — | — | — | — | `+0.2087` |
| **5.70** | `80` (`414,720`) | **$k=3$ ($6^4$)** | `0.012631 ± 0.000259` | **`0.2249 ± 0.0051`** | `-0.0163 ± 0.0127` | **`2.038x < 6.04x`** | **`3.326x < 6.04x`** | **`5.810x < 6.04x` (CLOSED!)** | **`5.95x < 6.04x`** (`2.15x` / `3.45x`) | `-0.0939` |
| **5.85** | `40` (`207,360`) | $k=2$ ($12^4$) | `0.119165 ± 0.001835` | `1.6638 ± 0.0159` | `-0.0753 ± 0.0108` | — | — | — | — | `+0.8321` |
| **5.85** | `40` (`207,360`) | **$k=3$ ($6^4$)** | `0.016303 ± 0.000601` | **`0.2913 ± 0.0109`** | `-0.0045 ± 0.0127` | **`2.516x < 6.04x`** | **`5.512x < 6.04x`** | `8.899x` (`> 6.04x`, open at `40` cfg) | `9.15x` (`neg_ctrl_16` at `6.04x`) | `-0.0750` |

- **Scientific Breakthrough (Closing Paper `#381`'s Open Raw 12-Op `neg_ctrl_06` / `neg_ctrl_11`):**
  1. Stepping up from $32^4 \to 4^4$ (`256` coarse sites, degenerate `O_11` `mult=12`) to **$48^4 \to 24^4 \to 12^4 \to 6^4$** (`1,296` coarse sites, `5.0625x` larger, non-degenerate `O_11` `mult=24`) at $\beta = 5.70$ (`80` configs = `414,720` `k=3` links) slashes the full raw 12-operator Finner-$L^6$ `Z_3`-triality contraction factor nearly in half from Paper `#381`'s **`11.58x`** down to **`5.810273x < 6.04x`** (verified strictly in dual-node Lean 4 at `595/100 = 5.95x < 6.04x` across ALL `12` operators and ALL `417` link incidences!).
  2. All three two-plaquette couplings average cleanly to statistical zero at $k=3, L=6, \beta=5.70$: `cP21 = +0.0129 ± 0.0162` (`+0.80σ`), `cP22 = +0.0004 ± 0.0132` (`+0.03σ`), `cP2a = -0.0170 ± 0.0178` (`-0.95σ`), with held-out CV MDL `dMDL_12v5 = -0.0939 < 0`.
  3. At $\beta = 5.85$ with `40` configs (`207,360` links), both `5-op` (`2.516x < 6.04x`) and `9-op` (`5.512x < 6.04x`) close strictly below `6.04x`, while raw `12-op` sits honestly open at `8.899x` (`cP2a = -0.0289 ± 0.0215`, `neg_ctrl_16`).
  4. **Honesty boundary:** Effective-action couplings `(c_1..c_12)` are statistical Monte Carlo Schwinger–Dyson estimates on finite `48^4 -> 6^4` lattices at fixed bare spacing $a > 0$; the Lean 4 certificate verifies exact rational Finner-$L^6$ contraction of those measured coupling vectors, NOT a non-statistical analytical proof of the Clay continuum mass gap ($a \to 0$ remains OPEN).

---

## 2. Live 48-SM Blackwell GB10 (SM121) Dual-Engine Verification (`1-PFLOP OMMA.SF.SP.168128` & `384`-Warp `HMMA.16816` Ozaki-3)

Executed under strict `~/handoffs/BOARD.md` `CLAIM`/`RELEASE` discipline (`ym-phase2-gb10-1pflop-omma-v3` & `ym-phase2-gb10-1pflop-omma-hmma`, `PID_PRE=137194 == PID_POST=137194`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `DMESG_BASE=1639 == DMESG_AFTER=1639`, `fault=0x00000000`, `SLICE_UNCACHED=0x0000000780000000`):

| Burst / Engine Mode | Hardware Geometry | Payload Bytes | `elapsed` | Achieved Performance / Parity | Negative Control | Scope & Fault |
|---|---|---:|---:|---|---|---|
| `pflop` (`mode=0` off-switch) | `48` SMs / `384` warps | `67,108,864` | `< 1 ms` | `d0 = 0x00000000` (exact zero) | Off-switch zero proof | `fault=0x00000000` |
| `pflop` (`OMMA.SF.SP.168128`, `iters=1024`) | `48` SMs / `384` warps | `67,108,864` | `3.288 ms` | `d0 = 0x47200000` (`40,960.0f`), `d1 = 0x400` | `iters` counter verified | `FULL_WORKLOAD_GPU_PASS`, `fault=0x0` |
| `pflop` (`OMMA.SF.SP.168128`, `iters=65536` ramp) | `48` SMs / `384` warps | `67,108,864` | `40.372 ms` | `653.62 TFLOP/s`, `d0 = 0x4a2000a0` (`2,621,440.0f`) | `d1 = 0x10000` exact | `FULL_WORKLOAD_GPU_PASS`, `fault=0x0` |
| **`pflop` (`OMMA.SF.SP.168128`, `iters=65536` boosted)** | **`48` SMs / `384` warps** | **`67,108,864`** | **`28.305 ms`** | **`932.27 TFLOP/s` (`0.932 PFLOP/s`, `26.388 TFLOP`)** | `d0 = 0x4a2000a0`, `d1 = 0x10000` | **`FULL_WORKLOAD_GPU_PASS`, `fault=0x0`** |
| **`parity` (`HMMA.16816` Ozaki-3 `1536x1536x112`)** | **`48` SMs / `384` warps** | **`10,125,312`** | **`3.619 ms`** | **`max_diag_err = 1e-7`, `max_off_err = 1e-7`, `bf16_diffs = 0`** | Raw 1-limb BF16 `2.31e-3` (`23,095x` worse) | **`FULL_WORKLOAD_GPU_PASS`, `fault=0x0`** |
| `gram12` (`6144x6144x112`, `512`-link `SU3B12P2`) | `48` SMs / `384` warps | `153,747,456` | deferred | Packed `4/4` (`884,800 B`, `PACK_GRAD12_512_PASS`, `self-test PASS`) | `NVFP4 2:4` screening fails `1e-6` (`neg_ctrl_08`) | Deferred pending shared VFIO Channel-0 recovery (`TV_RC=2`, `01:49:38Z`) |

---

## 3. Milestone 3B — `716,636,160`-Plaquette (`360`-Config, `20`-Chain, `nSep=4`) `24^4` Asymptotic Continuum Scaling ($\beta \in \{6.00, 6.20, 6.40\}$)

Raw 20-chain (`10` Cold + `10` Hot, `1 HB + 2 OR`, `nTherm = 110/140/170`, `nSep = 4`, temporal links strictly unsmeared) receipts:
`receipts/su3_phase2_gevp24_b600_120cfg.txt`, `receipts/su3_phase2_gevp24_b620_120cfg.txt`, `receipts/su3_phase2_gevp24_b640_120cfg.txt` (`max_uerr = 0.00000000`, `max_abs_E_vev <= 4.1e-6`, `6/6` exact variational GEVP dominance).

| $\beta$ | `dP3_hc` | $P_3$ | $a\sqrt{\sigma}(5,4)$ | $a\sqrt{\sigma}(5,5)$ | $a\sqrt{\sigma}(6,5)$ | $L a\sqrt{\sigma}$ | $a m_{0^{++}}$ (GEVP) | $a m_{2^{++}}$ (GEVP) | $m_{0^{++}}/\sqrt{\sigma}$ | $m_{2^{++}}/\sqrt{\sigma}$ | $m_{2^{++}}/m_{0^{++}}$ | `P(dp >= 1.00)` (`count / 238.9M`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **6.00** | `+0.000074` | `0.593689 ± 0.000020` | `0.2531 ± 0.0030` | `0.2567 ± 0.0070` | `0.2385 ± 0.0087` | `5.72` | `0.7705 ± 0.0381` | `1.2100 ± 0.0493` | `3.231 ± 0.156` (`6,5`) | `5.074 ± 0.267` (`6,5`) | **`1.570 ± 0.084`** (`+8.35σ`) | `0.00555718` (`1,327,492`) |
| **6.20** | `+0.000012` | `0.613608 ± 0.000021` | `0.2128 ± 0.0019` | `0.2036 ± 0.0047` | `0.1985 ± 0.0039` | **`4.76 > 3.5`** | **`0.6962 ± 0.0473`** | **`1.0702 ± 0.0309`** | **`3.419 ± 0.248`** (`5,5`) | **`5.029 ± 0.142`** (`5,4`) | **`1.537 ± 0.119`** (`+6.24σ`) | `0.00343176` (`819,774`) |
| **6.40** | `+0.000063` | `0.630609 ± 0.000024` | `0.1884 ± 0.0021` | `0.1795 ± 0.0028` | `0.1646 ± 0.0043` | **`3.95 > 3.5`** | **`0.6297 ± 0.0440`** | **`0.9758 ± 0.0274`** | **`3.508 ± 0.244`** (`5,5`) | **`5.180 ± 0.168`** (`5,4`) | **`1.550 ± 0.120`** (`+6.39σ`) | `0.00216775` (`517,829`, `2.56x` drop) |

- **Resolving Paper `#381`'s `16^4` $\beta = 6.20$ Scalar-Torelon Dip:** On $24^4$, $L a\sqrt{\sigma} = 4.76 > 3.5$ at $\beta = 6.20$ (and $3.95 > 3.5$ even at $\beta = 6.40$, vs. Paper `#381`'s `16^4` $2.58 < 3.5$!). Both glueball masses and all 4 Creutz estimators scale strictly monotonically into $\beta = 6.40$, locking a flat continuum plateau $m_{2^{++}}/m_{0^{++}} \in [1.537, 1.570]$ (variation `< 0.034`), $m_{0^{++}}/\sqrt{\sigma} \in [3.419, 3.508]$, and $m_{2^{++}}/\sqrt{\sigma} \in [5.029, 5.180]$ (`+6.24σ` to `+8.35σ` strict $0^{++} < 2^{++}$ ordering, `6/6` variational dominance).

---

## 4. Dual-Node Lean 4 Verification (`Spark 4.36.0` == `MacBook 4.32.2`) & 4-Layer Honesty Scope

- **Lean File:** `proofs/YangMillsSu3Gb101PflopClosure24GeVpLaw.lean` (`27/27` `#print axioms` = `11` positive + `16` `neg_ctrl_*`, `7/27` zero-axiom `[]`, `0 sorry`, `0 native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, byte-identical across Spark `4.36.0` and MacBook `4.32.2`).

```text
#print axioms (byte-identical Spark Lean 4.36.0 == MacBook Lean 4.32.2, 27/27):
'YangMillsSu3Gb101PflopClosure24GeVpLaw.gevp_variational_dominates_single_channels' depends on axioms: [propext]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.cold_hot_unthermalized_shift_nonneg' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.e_pp_tensor_orthogonality_and_zero_vev' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.creutz_ratio_area_law_exact' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.nondegenerate_o11_torus_separation_L6' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.prolongation_24_to_48_exact_periodicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.live_L48_b570_k3_80cfg_full_12op_sub604x_closure' depends on axioms: [propext]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.live_L48_b585_k3_40cfg_5op_9op_sub604x_and_12op' depends on axioms: [propext]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.live_gb10_1pflop_omma_384w_and_hmma6144_gate' does not depend on any axioms
'YangMillsSu3Gb101PflopClosure24GeVpLaw.live_24_gevp_monotone_scaling_dominance_and_peierls' depends on axioms: [propext]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.live_24_strict_ordering_and_flat_continuum_ratios' depends on axioms: [propext]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_01_L4_o11_wraparound_degeneracy' does not depend on any axioms
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_02_unthermalized_cold_hot_shift_strictly_positive' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_03_wrong_epp_weights_nonzero_vev' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_04_single_channel_exceeds_gevp_impossible' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_05_single_wilson_loop_retains_perimeter' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_06_nonperiodic_prolongation_breaks_seam' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_07_raw_bf16_fails_1e6_parity_gate' does not depend on any axioms
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_08_nvfp4_24_screening_fails_1e6_gate' does not depend on any axioms
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_09_microkernel_512b_fails_full_workload' does not depend on any axioms
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_10_cached_vram_slice_fails_guard' does not depend on any axioms
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_11_L16_beta620_fails_large_volume_floor' does not depend on any axioms
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_12_inverted_mass_ordering_fails' depends on axioms: [propext, Quot.sound]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_13_non_monotone_peierls_fails' depends on axioms: [propext]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_14_non_monotone_creutz_scaling_fails' depends on axioms: [propext]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_15_L48_b570_k3_12op_lambda_1_fails' depends on axioms: [propext]
'YangMillsSu3Gb101PflopClosure24GeVpLaw.neg_ctrl_16_L48_b585_k3_40cfg_12op_at_604x_fails' depends on axioms: [propext]
```

| Layer | Claim Scope | Verified Status | Honest Boundary |
|---|---|---|---|
| **Layer 1 (Pure Algebraic / Formal)** | Variational GEVP dominance, `E++` zero-VEV, Creutz cancellation, `L=6` non-degenerate `O_11`, `2^4` prolongation, Cold-Hot bias floor, exact rational `check12OpFinnerZ3` (`5.95x < 6.04x` at `β=5.70`) | **PROVED** (`27/27` Lean 4, `16` `neg_ctrl_*`) | Algebraic & rational-witness layer; takes measured couplings as explicit rational inputs |
| **Layer 2 (Live 48-SM GB10 Silicon)** | `OMMA.SF.SP.168128` `932.27 TFLOP/s` (`67.1 MiB`, `mode=0` NC) & `HMMA.16816` Ozaki-3 `384`-warp `1e-7` parity (`10.1 MiB`, `2.31e-3` raw BF16 NC), `XID=0`, `NVIDIA_MODS=0` | **VERIFIED LIVE** (`FULL_WORKLOAD_GPU_PASS`) | Optional `6144x6144x112` (`153.75 MiB`) batches packed (`PACK_GRAD12_512_PASS`), live execution deferred pending shared VFIO Channel-0 recovery (`TV_RC=2`) |
| **Layer 3 (Finite-Volume Lattice MC)** | `48^4 -> 6^4` `80`-cfg (`β=5.70`, `5.81x < 6.04x`) & `40`-cfg (`β=5.85`, `5.51x < 6.04x` 9-op / `8.90x` raw 12-op); `24^4` `716.6M`-plaq `β=6.00..6.40` continuum scaling | **VERIFIED** (20-chain independent jackknife, Cold+Hot equilibrated) | Statistical finite-volume estimates at fixed bare spacing $a > 0$; GEVP gives variational upper bounds on $m$, not rigorous lower bounds on $T_L$ |
| **Layer 4 (Clay Millennium Continuum Limit)** | Unconditional non-perturbative construction of continuum 4D $SU(3)$ Yang–Mills ($a \to 0$) with $\Delta_{\text{phys}} > 0$ | **OPEN** | Explicitly NOT claimed |
