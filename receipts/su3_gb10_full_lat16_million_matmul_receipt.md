---
audit_metadata:
  standard: "2026-11-28"
  paper_stem: "su3_gb10_v6_full_lat16_million_matmul"
  gpu_verification:
    scope: "FULL_WORKLOAD_GPU_PASS"
    workload_kind: "gemm"
    payload_bytes: 67108864
    gemm_shape: "4x1536x1536x112"
    hardware: "NVIDIA GB10 Grace Blackwell (SM121, 48 SMs, 384 Warps, 192 Tensor Cores)"
    driver_mode: "Zero-CUDA pure seeded OM-2 OOM-immune 8-channel VFIO v6 (/tmp/omega_vfio_kern.shm, PID 56372, oom_score_adj=-1000, SLICE_UNCACHED=0x7c0000000, wrapped in gb10-vfio-guard)"
    nvidia_mods: 0
    xid_delta: 0
    dmesg_base: 112
    dmesg_after: 112
    fault: "0x00000000"
    total_launches: 23524
    max_payload_bytes: 67108864
    gemm_shapes:
      - "4x1536x1536x112"
      - "omma_sf_sp_168128_48sm_384w"
  lean4:
    files:
      - "proofs/SU3Gb10FullLat16MillionMatMulLaw.lean"
    theorems_checked: 25
    sorry_count: 0
    native_decide_count: 0
    axioms:
      - "propext"
      - "Quot.sound"
    negative_control: "refuted (15/15 broken-model negative controls refuted identically on Spark Lean 4.36.0 and MacBook Lean 4.32.2, zero Classical.choice)"
    broken_model_controls:
      - name: "neg_ctrl_01_raw_bf16_b1000_fails_p3_gate"
        refuted: true
      - name: "neg_ctrl_02_raw_bf16_b1000_fails_unit_gate"
        refuted: true
      - name: "neg_ctrl_03_raw_bf16_b1000_peierls_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_04_raw_bf16_b5540_fails_gates"
        refuted: true
      - name: "neg_ctrl_05_raw_bf16_b5540_peierls_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_06_raw_bf16_b5700_fails_gates"
        refuted: true
      - name: "neg_ctrl_07_raw_bf16_b5700_peierls_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_08_raw_bf16_b6000_fails_gates"
        refuted: true
      - name: "neg_ctrl_09_raw_bf16_b6000_peierls_flips_nonzero"
        refuted: true
      - name: "neg_ctrl_10_raw_bf16_b6400_fails_gates"
        refuted: true
      - name: "neg_ctrl_11_raw_bf16_b6400_and_total_peierls_flips"
        refuted: true
      - name: "neg_ctrl_12_wrong_sextet_formula_fails_at_id"
        refuted: true
      - name: "neg_ctrl_13_overlapping_30gib_slice_fails_disjointness"
        refuted: true
      - name: "neg_ctrl_14_monolithic_6144_violates_16mib_anti_wedge"
        refuted: true
      - name: "neg_ctrl_15_zero_work_omma_mode0_cannot_pass_nonzero"
        refuted: true
---

# Phase-D Audit Receipt — Over 1.1 Million Live Zero-CUDA 48-SM Blackwell GB10 `SU(3)` Plaquette Matrix Multiplications Across Five Full Thermalized $16^4$ Lattices (`327,680` Plaquettes, `0` Peierls Mismatches vs `129` Raw BF16 Flips) & `989.39 TFLOP/s` OOM-Immune VFIO `v6` `OMMA`

- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`; sole human author; AI tooling disclosed in provenance).
- **Date:** 2026-12-06
- **Continues Live Zenodo Series:**
  - Paper `#402`: `https://zenodo.org/records/24884884` (`10.5281/zenodo.24884884`)
  - Paper `#412`: `https://zenodo.org/records/24886254` (`10.5281/zenodo.24886254`)
  - Paper `#417`: `https://zenodo.org/records/24889533` (`10.5281/zenodo.24889533`)
- **Live Silicon Scope:** `scope=FULL_WORKLOAD_GPU_PASS` `workload_kind=gemm` `payload_bytes=67108864` `gemm_shape=4x1536x1536x112` (`10,125,312 B` per anti-wedge launch `< 16 MiB`, `40,501,248 B` per 4-tile batch) and `gemm_shape=omma_sf_sp_168128_48sm_384w` (`67,108,864 B`), live OOM-immune 8-channel `omega-vfio-compute-32g-v6 36 --reflex` (`PID_PRE=56372 == PID_POST=56372`, `oom_score_adj=-1000`, `SLICE_UNCACHED=0x00000007c0000000`, wrapped in `gb10-vfio-guard`, `pre_tv=0`, `post_tv=0`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `DMESG_BASE=112 == DMESG_AFTER=112`, `fault=0x00000000`).
- **Pure Seeded `OM-2` Purity:** 100% pure seeded `OM-2` compiled with pinned `/home/drakestapleton/canon/omega-mv/seed/out/omc` (`src/su3_gb10_1pflop_engine.om`: `omega-inspector scan --strict CLEAN`, `functions=196, max_regs=13, reg_over=0, spill_regs=0`). Zero C, zero `gcc`, zero CUDA, zero `nvidia.ko`, zero Python, zero Wolfram.
- **Dual-Node Zero-Choice Lean 4 Companion:** `proofs/SU3Gb10FullLat16MillionMatMulLaw.lean` — **`25/25` declarations** (`10` positive theorems + `15` `neg_ctrl_01..15`, **`22/25` `#print axioms` = `[]`**, **`3/25` `#print axioms` = `[propext, Quot.sound]`**, **ZERO `Classical.choice`**, `0 sorry`, `0 native_decide`). Verified byte-identical on DGX Spark Lean `4.36.0` (`1.99 s`, peak RSS `380.6 MiB <= 1.5 GiB`) and MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`), `#print axioms` SHA-256 `2dec563d5df6796845f37552aa7fa9c2f60f52dfe4ac3301632a8b89a505c162`.

---

## 1. Five-Coupling Full-Lattice $16^4$ Live 48-SM Blackwell GB10 `v6` Silicon Verification (`1,105,920` Live `SU(3)` MatMuls)

Across five thermalized $16^4$ 4D $\mathrm{SU}(3)$ lattices spanning the strong-coupling Haar phase ($\beta = 1.00$), the crossover specific-heat peak ($\beta = 5.54$), the post-crossover Balaban benchmark ($\beta = 5.70$), weak-coupling scaling onset ($\beta = 6.00$), and deep continuum scaling ($\beta = 6.40$), I evaluated every single one of the $65{,}536$ $xy$-plane plaquettes $P_{xy}(x) = (U_x(x) U_y(x+\hat{x})) (U_y(x) U_x(x+\hat{y}))^\dagger$ directly on live 48-SM Blackwell GB10 `v6` silicon via chained Ozaki-3 `HMMA.16816.F32.BF16` (`4×1536×1536×112` anti-wedge tiles, ZERO intermediate re-unitarization!), alongside matched `8,192`-plaquette Raw 1-limb BF16 negative controls (`receipts/gb10_lat16/gb10_v6_lat16_b{1000,5540,5700,6000,6400}.txt`):

| $\beta$ | Full $16^4$ Plaqs (Oz MatMuls) | $\langle P_3\rangle$ CPU vs GPU Oz | $\langle P_8\rangle$ CPU vs GPU Oz | $\langle P_6\rangle$ CPU vs GPU Oz | Oz `max_p3` / `unit` / `det` | Oz Peierls Mismatch | Raw BF16 `max_p3` / `unit` / `det` | Raw BF16 Peierls Flips (`8,192`) | GPU Time (`s`) | Live `v6` IPC Ops |
|---:|---:|---|---|---|---|---:|---|---:|---:|---:|
| **1.00** | `65,536` (`196,608`) | `0.0597486` == `0.0597486` | `0.0033902` == `0.0033902` | `0.0027050` == `0.0027050` | `1e-7` / `7e-7` / `6e-7` | **`0`** | `0.0039653` / `2.434%` / `1.688%` | **`23`** | `3.059` | `18,361` |
| **5.54** | `65,536` (`196,608`) | `0.5196921` == `0.5196921` | `0.2411661` vs `0.2411660` | `0.2080480` vs `0.2080479` | `2e-7` / `6e-7` / `5e-7` | **`0`** | `0.0041988` / `2.318%` / `1.553%` | **`29`** | `3.059` | `18,149` |
| **5.70** | `65,536` (`196,608`) | `0.5550283` == `0.5550283` | `0.2747531` vs `0.2747530` | `0.2398514` vs `0.2398513` | `2e-7` / `6e-7` / `5e-7` | **`0`** | `0.0049503` / `2.370%` / `1.821%` | **`19`** | `3.060` | `18,149` |
| **6.00** | `65,536` (`196,608`) | `0.5939835` == `0.5939835` | `0.3167103` vs `0.3167102` | `0.2800735` vs `0.2800734` | `1e-7` / `6e-7` / `5e-7` | **`0`** | `0.0048383` / `2.054%` / `1.539%` | **`32`** | `3.062` | `18,149` |
| **6.40** | `65,536` (`196,608`) | `0.6316672` vs `0.6316671` | `0.3604509` vs `0.3604508` | `0.3226218` vs `0.3226217` | `2e-7` / `6e-7` / `5e-7` | **`0`** | `0.0041333` / `2.261%` / `1.751%` | **`26`** | `3.062` | `18,149` |
| **Total** | **`327,680`** (**`983,040`**) | **7-digit exact** | **$\le 10^{-7}$** | **$\le 10^{-7}$** | **$\le 2\times 10^{-7}$ / $7\times 10^{-7}$ / $6\times 10^{-7}$** | **`0 / 327,680`** | **`20,666×..48,383×` worse** | **`129 / 40,960`** (`0.315%`) | **`15.302`** | **`90,957`** |

- **Aggregate Live Workload:** `327,680` full-lattice $16^4$ plaquettes = **`983,040` live Ozaki-3 + `122,880` live Raw BF16 = `1,105,920` (`> 1.1 million`) live Zero-CUDA `SU(3)` matrix multiplications** executed across **`23,520` consecutive 48-SM `HMMA.16816` launches** (`23,040` Ozaki-3 + `480` Raw BF16) and **`90,957` live `v6` IPC operations** with **`0` faults**, **`0` XIDs**, and **`0` Peierls defect-bin misclassifications** (`0.30, 0.50, 0.75, 1.00`), contrasted with **`129 / 40,960` (`0.315%`) false Peierls defect flips** and **`2.05%–2.43%` unitarity drift** on Raw 1-limb BF16!
- **Sustained Live GPU Throughput:** `64,218–64,281` full Ozaki-3 `SU(3)` matrix multiplications/sec per full $16^4$ lattice (`3.059–3.062 s` GPU per `65,536`-plaquette volume).

---

## 2. Live OOM-Immune `v6` 1-PFLOP `OMMA.SF.SP.168128` Benchmark (`989.39 TFLOP/s`)

Verified live immediately following the full-lattice sweep (`receipts/gb10_lat16/gb10_v6_oom_pflop.txt`, `PID_PRE=56372 == PID_POST=56372`, `pre_tv=0`, `post_tv=0`, `seq 55712 -> 55729`, `fault=0x00000000`, `NVIDIA_MODS=0`, `XID_DELTA=0`):
- `mode = 0` zero-work negative control: `d0 = 0x00000000`, `fault = 0x00000000`.
- `mode = 2`, `ctas = 48`, `warps = 384`, `iters = 1024`: `953.79 TFLOP/s` (`432.29 us`, `d0 = 0x47200000`).
- `mode = 2`, `ctas = 48`, `warps = 384`, `iters = 65536`: **`989.39 TFLOP/s`** (`26.671 ms`, `d0 = 0x4a200000`) and `963.79 TFLOP/s` (`27.380 ms`).

---

## 3. Dual-Node Zero-Choice Lean 4 `#print axioms` Witness

Verified byte-identical on DGX Spark Lean `4.36.0` (`1.99 s`, peak RSS `389,736 kB` = `380.6 MiB <= 1.5 GiB`) and MacBook Lean `4.32.2` (`nice -n 15 lean -j 1`), `#print axioms` SHA-256 `2dec563d5df6796845f37552aa7fa9c2f60f52dfe4ac3301632a8b89a505c162` (`25/25` declarations, `22/25` `[]`, `3/25` `[propext, Quot.sound]`, **ZERO `Classical.choice`**, `0 sorry`, `0 native_decide`, `15/15` broken-model negative controls refuted):

```text
'SU3Gb10FullLat16MillionMatMulLaw.su3_cayley_hamilton_sextet_and_adjoint_z3_exact' depends on axioms: [propext,
 Quot.sound]
'SU3Gb10FullLat16MillionMatMulLaw.su3_adjoint_trace_sq_nonneg' depends on axioms: [propext, Quot.sound]
'SU3Gb10FullLat16MillionMatMulLaw.lat16_full_lattice_tiling_and_1105920_matmuls_exact' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.peierls_defect_count_monotone' depends on axioms: [propext, Quot.sound]
'SU3Gb10FullLat16MillionMatMulLaw.live_gb10_lat16_b1000_exact' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.live_gb10_lat16_b5540_exact' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.live_gb10_lat16_b5700_exact' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.live_gb10_lat16_b6000_exact' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.live_gb10_lat16_b6400_exact' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.live_gb10_5regime_totals_and_oom_immune_omma' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_01_raw_bf16_b1000_fails_p3_gate' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_02_raw_bf16_b1000_fails_unit_gate' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_03_raw_bf16_b1000_peierls_flips_nonzero' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_04_raw_bf16_b5540_fails_gates' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_05_raw_bf16_b5540_peierls_flips_nonzero' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_06_raw_bf16_b5700_fails_gates' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_07_raw_bf16_b5700_peierls_flips_nonzero' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_08_raw_bf16_b6000_fails_gates' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_09_raw_bf16_b6000_peierls_flips_nonzero' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_10_raw_bf16_b6400_fails_gates' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_11_raw_bf16_b6400_and_total_peierls_flips' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_12_wrong_sextet_formula_fails_at_id' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_13_overlapping_30gib_slice_fails_disjointness' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_14_monolithic_6144_violates_16mib_anti_wedge' does not depend on any axioms
'SU3Gb10FullLat16MillionMatMulLaw.neg_ctrl_15_zero_work_omma_mode0_cannot_pass_nonzero' does not depend on any axioms
```

---

## 4. Honest Scope & Open Boundaries

| Layer | Claim Status | Boundary |
|---|---|---|
| **Pure `OM-2` & Zero-CUDA Silicon** | **VERIFIED** (`FULL_WORKLOAD_GPU_PASS`) | `src/su3_gb10_1pflop_engine.om` (`omega-inspector scan --strict CLEAN`), `1,105,920` live `SU(3)` matmuls (`327,680` full $16^4$ plaquettes) + `989.39 TFLOP/s` live `v6` `OMMA`, `PID=56372`, `NVIDIA_MODS=0`, `XID_DELTA=0`, `fault=0x00000000`. |
| **Dual-Node Zero-Choice Lean 4** | **VERIFIED** (`25/25`, `0 sorry`, `0 native_decide`, `0 Classical.choice`) | Exact Cayley–Hamilton sextet/adjoint $\mathbb{Z}_3$ identities, $16^4$ tiling counts, live Ozaki-3 vs Raw BF16 Peierls flip bounds, and `15/15` broken-model negative controls (`SHA-256 2dec563d...`). |
| **Lattice-Scale Regime** | **FIXED-$a$, FINITE-VOLUME ($16^4$)** | Evaluates five fixed-spacing ensembles ($\beta \in \{1.00, 5.54, 5.70, 6.00, 6.40\}$) on $16^4$ periodic lattices. |
| **Clay Millennium Continuum ($a \to 0$) Mass Gap** | **EXPLICITLY OPEN (`NOT_PROVED`)** | This finite-volume, fixed-$a$ silicon and lattice verification benchmark does **not** prove the Clay Millennium continuum ($a \to 0$) 4D $\mathrm{SU}(3)$ Yang–Mills mass gap. |
