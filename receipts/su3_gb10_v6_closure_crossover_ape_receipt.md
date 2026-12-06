---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "su3_gb10_v6_closure_crossover_ape"
  gpu_verification:
    scope: "FULL_WORKLOAD_GPU_PASS"
    workload_kind: "gemm"
    payload_bytes: 67108864
    max_payload_bytes: 67108864
    gemm_shape: "4x1536x1536x112"
    hardware: "NVIDIA GB10 Grace Blackwell (SM121, 48 SMs, 384 Warps, 192 Tensor Cores)"
    driver_mode: "Zero-CUDA pure seeded OM-2 userspace self-healing 8-channel VFIO v6 (PID=163659/163673 untouched, SLICE_UNCACHED=0x7c0000000 disjoint 31 GiB, wrapped in gb10-vfio-guard)"
    nvidia_mods: 0
    xid_delta: 0
    dmesg_base: 1520
    dmesg_after: 1520
    fault: "0x00000000"
    pre_tv: 0
    post_tv: 0
    total_launches: 124
    gemm_shapes:
      - "omma_sf_sp_168128_48sm_384w"
      - "4x1536x1536x112"
      - "6144x6144x112"
  lean4:
    files:
      - "proofs/SU3Gb10GroupClosureAndCrossoverApeLaw.lean"
    theorems_checked: 26
    sorry_count: 0
    native_decide_count: 0
    axioms:
      - "propext"
      - "Quot.sound"
    negative_control: "refuted (15/15 broken-model controls refuted identically on MacBook Lean 4.32.2 and Spark Lean 4.36.0; zero Classical.choice)"
    broken_model_controls:
      - name: "neg_ctrl_01_wrong_complex_embed_sign_fails"
        refuted: true
      - name: "neg_ctrl_02_tile_1024_splits_12op_links"
        refuted: true
      - name: "neg_ctrl_03_monolithic_153mib_exceeds_67mib_cap"
        refuted: true
      - name: "neg_ctrl_04_old_30gib_slice_collides_with_qwen4"
        refuted: true
      - name: "neg_ctrl_05_raw_bf16_breaks_su3_unitarity_gate"
        refuted: true
      - name: "neg_ctrl_06_raw_bf16_breaks_su3_det_gate"
        refuted: true
      - name: "neg_ctrl_07_raw_bf16_breaks_12op_gram_gate"
        refuted: true
      - name: "neg_ctrl_08_nvfp4_screening_fails_1e6_gate"
        refuted: true
      - name: "neg_ctrl_09_omma_peak_below_402_false"
        refuted: true
      - name: "neg_ctrl_10_tiled_slower_than_monolithic_false"
        refuted: true
      - name: "neg_ctrl_11_chained4_raw_bf16_under_1pct_false"
        refuted: true
      - name: "neg_ctrl_12_drift32_raw_bf16_under_10pct_false"
        refuted: true
      - name: "neg_ctrl_13_monotone_m0_over_sig33_across_554_fails"
        refuted: true
      - name: "neg_ctrl_14_monotone_m2_over_m0_across_554_fails"
        refuted: true
      - name: "neg_ctrl_15_tensor_dip_below_4_at_554_fails"
        refuted: true
---

# Verification Receipt: `su3_gb10_v6_closure_crossover_ape` (Zero-CUDA Live 48-SM Blackwell GB10 `v6` Direct $SU(3)$ Lie-Group Closure, `K=2..32` Manifold Drift Law, `989.85 TFLOP/s` 1-PFLOP `OMMA`, & `566.2M`-Plaquette $16^4$ APE-Smeared Physical $0^{++}$ Scalar Crossover Dip)

- **Sole Human Author:** M. Drake Stapleton (AIEN, ORCID `0009-0002-6890-7111`)
- **Date:** 2026-12-06
- **Execution Stack:** 100% pure seeded `OM-2` (compiled via `/home/drakestapleton/canon/omega-mv/seed/out/omc`, zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`, zero Python, zero Wolfram) on DGX Spark (`spark-b87b`):
  - **Live 48-SM Blackwell GB10 SM121 GPU (`FULL_WORKLOAD_GPU_PASS`):** Self-healing 8-channel `omega-vfio-compute-32g-v6` (`PID=163659/163673` untouched, `NVIDIA_MODS=0`, `XID_DELTA=0`, `DMESG_BASE=1520 == DMESG_AFTER=1520`, `pre_tv=0`, `post_tv=0`, `fault=0x00000000`, `SLICE_UNCACHED=0x7c0000000` disjoint 31 GiB, wrapped in `~/.local/bin/gb10-vfio-guard`).
  - **DGX Spark Grace CPU (`20`-core ARM64):** `566,231,040`-plaquette $16^4$ spatially APE4/8/12-smeared $3\times 3$ variational $0^{++}$ & $2^{++}$ GEVP + full-volume $6\times 6$ APE8 Creutz string-tension scan (`β ∈ {5.30, 5.40, 5.50, 5.54, 5.60, 5.70}`, `20` Cold/Hot chains each).
- **Source & Formal SHA-256s:**
  - `src/su3_gb10_1pflop_engine.om`: `fd7029afd3315173353b7176fb9f5e2909540c3bd080ca2c7b245c3ff2901a8e`
  - `src/su3_crossover_ape_gevp16.om`: `49c67c0e42f53a998c4e8af9007fe95abff6961adf4a30ba2f1f7f4db6817cd4`
  - `proofs/SU3Gb10GroupClosureAndCrossoverApeLaw.lean`: `e835f1f9807857807f7916855c39df0659d8bc206ec3beac1a6ea5fe3405b502`

---

## 1. Live 48-SM Blackwell GB10 SM121 Silicon Receipts (`FULL_WORKLOAD_GPU_PASS`)

- **Audit Scope Telemetry:** `scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=67108864 gemm_shape=4x1536x1536x112 XID_DELTA=0 NVIDIA_MODS=0 fault=0x00000000 pre_tv=0 post_tv=0`

### 1A. Live 1-PFLOP `OMMA.SF.SP.168128` (`receipts/gb10_6144/gb10_pflop.txt`)
- `48 SMs`, `384 Warps`, `67,108,864 B` (`64 MiB`), `fault=0x00000000`, `mode=0` zero negative control `d0=0x00000000`:
  - `iters=1024`: `947.83 TFLOP/s` (`0.435 ms`)
  - `iters=65536`: **`989.79 TFLOP/s`** (`26.660 ms`) and **`989.85 TFLOP/s`** (`26.659 ms`, **`99.0%` of 1.0 PFLOP/s**, `+57.58 TFLOP/s` over Paper `#402`'s `932.27 TFLOP/s`).

### 1B. Anti-Wedge `4×1536×1536×112` Tiled Ozaki-3 on All Four Real $48^4$ `512`-Link Batches (`receipts/gb10_6144/gb10_tiled_*.txt`)
Partitioning `6144 = 4 × 1536` (`128` 12-op links/tile, `10.125 MiB` max launch `<< 67 MiB`, `40.50 MiB` total tiled payload) achieved a **`60×` wall-clock speedup** over monolithic `6144×6144×112` (`881.8 ms` $\to$ `13.5–14.8 ms`), matching monolithic `fisher12_tr_gpu` to all `7` decimals with `pre_tv=0, post_tv=0`:

| Batch (`48^4`, `512` links) | `fisher12_tr_cpu` | `fisher12_tr_gpu` | Ozaki-3 `max_abs` / `diag_rel` | Raw BF16 NC `rel_err` | NVFP4 2:4 NC `rel_err` | GPU Time (`4×1536`) |
|---|---:|---:|---:|---:|---:|---:|
| `L48_b570_k2_512` (`12^4`) | `28.1918446` | `28.1918433` | `7e-7` / `1e-7` | `0.0043885` (`43,885×`) | `34.57%` (`top3=1`) | `13.46 ms` |
| `L48_b570_k3_512` (`6^4`) | `26.5226110` | `26.5226098` | `6e-7` / `1e-7` | `0.0048660` (`48,660×`) | `31.65%` (`top3=1`) | `14.54 ms` |
| `L48_b585_k2_512` (`12^4`) | `30.6476246` | `30.6476232` | `7e-7` / `1e-7` | `0.0045516` (`45,516×`) | `33.43%` (`top3=1`) | `14.74 ms` |
| `L48_b585_k3_512` (`6^4`) | `26.5670308` | `26.5670296` | `6e-7` / `1e-7` | `0.0059729` (`59,729×`) | `42.97%` (`top3=1`) | `14.80 ms` |

### 1C. Live 8-Channel `v6` `12,288`-MatMul 2-Link & 4-Link Chained $SU(3)$ Lie-Group Manifold Closure (`receipts/gb10_6144/gb10_v6_su3_chain4_all3.txt`)
Executed across `β ∈ {1.00, 5.54, 6.40}` (`48` live launches, `1,015` `v6` IPC ops `seq 32 -> 1047`, `4.0 s` wall clock, `pre_tv=0, post_tv=0, fault=0x0`):

| $\beta$ | Step (`2,048` matmuls each) | Ozaki-3 `mat / unit / det` | Raw 1-Limb BF16 NC `mat / unit / det` | Unitarity Ratio | GPU Time |
|---:|---|---:|---:|---:|---:|
| `1.00` | 2-link (`U·V, U·V^\dagger`) | `1e-7 / 3e-7 / 2e-7` | `0.00667 / 0.01237 / 0.00813` | `41,240×` | `15.51 ms` |
| `1.00` | 4-link chained (zero reunit) | `3e-7 / 6e-7 / 5e-7` | `0.01174 / 0.02200 / 0.01751` | `36,672×` | `15.19 ms` |
| `5.54` | 2-link (`U·V, U·V^\dagger`) | `1e-7 / 3e-7 / 2e-7` | `0.00655 / 0.01111 / 0.00849` | `37,047×` | `15.25 ms` |
| `5.54` | 4-link chained (zero reunit) | `3e-7 / 6e-7 / 5e-7` | `0.01294 / 0.02350 / 0.01837` | `39,167×` | `15.36 ms` |
| `6.40` | 2-link (`U·V, U·V^\dagger`) | `1e-7 / 2e-7 / 2e-7` | `0.00662 / 0.01194 / 0.00838` | `59,694×` | `15.21 ms` |
| `6.40` | 4-link chained (zero reunit) | `3e-7 / 6e-7 / 5e-7` | `0.01295 / 0.02325 / 0.01736` | `38,744×` | `15.19 ms` |

### 1D. Live 8-Channel `v6` `K = 2..32`-Link Chained $SU(3)$ Wilson-Path Manifold Drift Curve (`receipts/gb10_6144/gb10_v6_su3_drift32.txt`)
Zero re-unitarization across `K = 2, 4, 8, 16, 32` (`seq 3232 -> 4077`, `pre_tv=0, post_tv=0, fault=0x0`):

| Path Length `K` | Ozaki-3 `||W^\dagger W - I_3||_F` | Ozaki-3 `|det W - 1|` | Raw BF16 `||W^\dagger W - I_3||_F` | Raw BF16 `|det W - 1|` | Ozaki-3 Gain | GPU Time |
|---:|---:|---:|---:|---:|---:|---:|
| `2` | `0.0000003` | `0.0000002` | `0.0119726` (`1.20%`) | `0.0085413` (`0.85%`) | `39,908×` | `21.86 ms` |
| `4` | `0.0000006` | `0.0000005` | `0.0241358` (`2.41%`) | `0.0175076` (`1.75%`) | `40,226×` | `20.41 ms` |
| `8` | `0.0000013` | `0.0000011` | `0.0452634` (`4.53%`) | `0.0360832` (`3.61%`) | `34,818×` | `20.18 ms` |
| `16` | `0.0000027` | `0.0000023` | `0.0872641` (`8.73%`) | `0.0731542` (`7.32%`) | `32,320×` | `18.01 ms` |
| **`32`** | **`0.0000054`** (`< 1e-5`) | **`0.0000047`** | **`0.1808120` (`18.08%`)** | **`0.1540393` (`15.40%`)** | **`33,484×`** | `21.17 ms` |

---

## 2. `566.2M`-Plaquette $16^4$ APE4/8/12-Smeared $0^{++}$ & $2^{++}$ GEVP + Creutz Crossover-Ridge Scan (`receipts/gevp16/agg_L16_ape_b*.txt`)

All `6` ensembles (`20` Cold/Hot chains × `12` decorrelated cfgs = `94,371,840` plaqs/beta = **`566,231,040` total plaquettes**, temporal links strictly unsmeared, `max_uerr = 0.00000000`, `|⟨E^{++}⟩| <= 4.3e-5`):

| $\beta$ | $P_3$ ($|\Delta P_3^{\mathrm{hc}}|$) | $a m_{0^{++}}(0\to 1)$ (`SNR`) | $a m_{0^{++}}(1\to 2)$ | $a m_{2^{++}}(0\to 1)$ | $a\sqrt{\sigma}(3,3)$ | $a\sqrt{\sigma}(4,3)$ | $m_{0^{++}}/\sqrt{\sigma}(3,3)$ | $m_{0^{++}}/\sqrt{\sigma}(4,3)$ | $m_{2^{++}}/\sqrt{\sigma}(4,3)$ | $m_{2^{++}}/m_{0^{++}}$ | Peierls `d100` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `5.30` | `0.450189(66)` (`7.7e-5`) | `2.142(133)` (`7.55σ`) | `1.054(457)` | `3.349(390)` | `0.7737(184)` | `0.7670(1246)` | `2.768` | `2.792(433)` | `4.367(803)` | `1.564(241)` | `5.295%` |
| `5.40` | `0.471438(74)` (`2.7e-5`) | `1.821(104)` (`9.55σ`) | `1.609(549)` | `3.664(300)` | `0.7524(81)` | `0.7929(461)` | `2.421` | `2.297(203)` | `4.621(430)` | `2.012(203)` | `4.253%` |
| `5.50` | `0.496915(91)` (`4.0e-6`) | `1.425(46)` (`21.56σ`) | `1.120(163)` | `3.008(219)` | `0.6577(32)` | `0.6497(113)` | `2.166` | **`2.193(85)`** | `4.630(370)` | `2.111(160)` | `3.143%` |
| **`5.54`** | `0.507895(83)` (`2.4e-5`) | `1.325(53)` (`18.85σ`) | `1.033(151)` | `3.094(313)` | `0.6161(23)` | `0.5973(74)` | **`2.150` (MIN)** | `2.218(87)` | **`5.179(538)`** | **`2.335(255)` (PEAK)** | `2.715%` |
| `5.60` | `0.524620(98)` (`3.5e-4`) | `1.229(63)` (`16.02σ`) | `1.143(215)` | `2.756(210)` | `0.5570(14)` | `0.5216(42)` | `2.206` | `2.356(116)` | **`5.284(411)`** | `2.243(232)` | `2.125%` |
| `5.70` | `0.549162(69)` (`1.6e-4`) | `1.044(62)` (`16.04σ`) | `0.884(150)` | `2.236(101)` | `0.4647(9)` | `0.4306(16)` | `2.246` | `2.423(149)` | **`5.193(232)`** | `2.143(167)` | `1.400%` |

---

## 3. Pure Seeded `OM-2` Static Hazard Audit (`omega-inspector scan --strict`)

```json
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":177,"edges":390,"max_regs":12,"reg_warn":9,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":23,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
{"tool":"omega-inspector","command":"scan","engine":"pnp","rc":0,"verdict":"CLEAN","functions":108,"edges":192,"max_regs":13,"reg_warn":3,"reg_over":0,"spill_regs":0,"param_over6":0,"decl_after_fn":0,"nested_new":0,"long_ident":0,"eager_bounds":0,"unbounded_while":0,"witt_xor_guard":0,"call_cycles":0,"zeon_retry_trap":0,"err16_syntax":0,"err11_ambig":0,"err9_params":0,"err25_target":0}
```

---

## 4. Dual-Node Lean 4 Formal Verification Gate (`proofs/SU3Gb10GroupClosureAndCrossoverApeLaw.lean`)

- **Toolchains:** MacBook Lean `4.32.2` == DGX Spark Lean `4.36.0`, byte-identical `#print axioms` output (`DUAL_NODE_EXACT_MATCH=PASS`).
- **Verdict:** `PASS` (`26/26` declarations = `11` positive + `15` broken-model negative controls, **`21/26` axiom-free `[]`**, **ZERO `Classical.choice`**, `0 sorry`, `0 native_decide`).

```text
'SU3Gb10GroupClosureAndCrossoverApeLaw.su3_complex_to_real_hmma_embedding_exact' depends on axioms: [propext,
 Quot.sound]
'SU3Gb10GroupClosureAndCrossoverApeLaw.anti_wedge_4x1536_tiling_and_disjoint_31gib_slice_exact' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.su3_identity_unitarity_and_det_exact' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.live_gb10_1pflop_omma_989_85_tflops_verified' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.live_gb10_all4_48L_tiled_ozaki3_and_60x_speedup' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.live_gb10_direct_su3_group_closure_2048_matmuls' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.live_gb10_v6_phase_diagram_12288_chained4_closure' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.live_gb10_v6_32link_su3_manifold_drift_law' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.live_L16_ape_566M_monotone_plaq_creutz_and_peierls_drop' depends on axioms: [propext]
'SU3Gb10GroupClosureAndCrossoverApeLaw.live_L16_ape_beta554_physical_scalar_crossover_dip_and_m2_over_m0_peak' depends on axioms: [propext]
'SU3Gb10GroupClosureAndCrossoverApeLaw.live_L16_ape_tensor_flat_control_and_strict_mass_ordering' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_01_wrong_complex_embed_sign_fails' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_02_tile_1024_splits_12op_links' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_03_monolithic_153mib_exceeds_67mib_cap' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_04_old_30gib_slice_collides_with_qwen4' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_05_raw_bf16_breaks_su3_unitarity_gate' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_06_raw_bf16_breaks_su3_det_gate' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_07_raw_bf16_breaks_12op_gram_gate' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_08_nvfp4_screening_fails_1e6_gate' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_09_omma_peak_below_402_false' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_10_tiled_slower_than_monolithic_false' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_11_chained4_raw_bf16_under_1pct_false' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_12_drift32_raw_bf16_under_10pct_false' does not depend on any axioms
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_13_monotone_m0_over_sig33_across_554_fails' depends on axioms: [propext]
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_14_monotone_m2_over_m0_across_554_fails' depends on axioms: [propext]
'SU3Gb10GroupClosureAndCrossoverApeLaw.neg_ctrl_15_tensor_dip_below_4_at_554_fails' does not depend on any axioms
```

---

## 5. Explicit Four-Layer Honesty Boundary

| Claim Layer | Status | Exact Scope & Limitation |
|---|---|---|
| Complex-to-real `HMMA.16816` `SU(3)` embedding, `4×1536` anti-wedge tiling, and `0x7c0000000` disjointness | **FORMALLY PROVED (Lean 4)** | Unconditional over `Int`/`Nat` in `proofs/SU3Gb10GroupClosureAndCrossoverApeLaw.lean` (`0 sorry`, `0 native_decide`, zero `Classical.choice`). |
| Live 48-SM GB10 `v6` `989.85 TFLOP/s` `OMMA`, `4×1536` Ozaki-3 `48^4` Gram parity (`<= 7e-7`), `12,288`-MatMul chained `SU(3)` closure, and `K=2..32` drift curve | **LIVE SILICON MEASURED (`FULL_WORKLOAD_GPU_PASS`)** | Measured directly on live 48-SM Blackwell GB10 (`v5`/`v6`, `XID_DELTA=0`, `NVIDIA_MODS=0`, `fault=0x0`, `pre_tv=0, post_tv=0`). `2:4` Sparse NVFP4 is strictly a screening negative control (`31.7%..43.0%` error) and never passes precision gates. |
| `566.2M`-plaquette $16^4$ APE4/8/12 $0^{++}$ scalar crossover dip (`m_{0++}/\sqrt{\sigma}` trough at `5.50–5.54`, `m_{2++}/m_{0++}` peak `2.335(255)` at `5.54`) & flat `2^{++}` control | **FINITE-VOLUME STATISTICAL MC (Spark Grace CPU)** | Fixed lattice spacing $a$, periodic $16^4$ torus, `20`-chain independent jackknife statistical estimates. |
| Infinite-volume $L \to \infty$ analyticity across the middle canyon and Clay Millennium 4D $SU(3)$ continuum limit ($a \to 0$) mass gap | **OPEN** | Not claimed by this fixed-$a$ empirical & GPU-engineering study. |
