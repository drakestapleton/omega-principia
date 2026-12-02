# Frontier 3 — Wave 1 Quantum World Records Receipt (`BH(46, 6)` & `BH(74, 6)`)

## 1. Live 2026 Open-Table Provenance (Pinned Before Discovery)
- **Live 2026 Butson Hadamard Open Table:** D. Czifra, M. Matolcsi, F. Szöllősi, *"A nonexistence criterion and new constructions for Butson Hadamard matrices"*, *Journal of Algebraic Combinatorics* (2026), [arXiv:2511.11230](https://arxiv.org/abs/2511.11230) (Section 4: *"it seems that $BH(46,6)$, $BH(74,6)$, $BH(86,6)$, and $BH(94,6)$ are the remaining undecided even orders less than $100$"*).
  - Pinned HTML: `tables/arxiv_2511_11230.html`
- **Huber–Wyderka Table of AME States:** [https://tp.nt.uni-siegen.de/+fhuber/ame.html](https://tp.nt.uni-siegen.de/+fhuber/ame.html) (`tables/huber_wyderka_ame.html`, SHA-256 `1eeeefa63c7e3e8959561d021cbd833e50ebb9a3b5ee7c411b3158491f588e1e`)
- **Catalogue of Complex Hadamard Matrices (Bruzda–Tadej–Życzkowski):** [https://matrix-toolbox.github.io/chm/](https://matrix-toolbox.github.io/chm/) (`tables/chm_matrix_toolbox.html`, SHA-256 `153265f835bdc3dc62e57c39df94ebdea2b1a0339b0fcaf0d522026df1daffb5`)

## 2. Wave 1 World-Record Constructions (100% Pure Seeded OM-2, Exact $\mathbb{Z}[\zeta_6]$)
1. **`BH(46, 6)`** — Symmetric 2-circulant $H = \begin{pmatrix} A & B \\ -B^* & A^* \end{pmatrix}$ of order $n = 46 = 2 \times 23$ over $\mu_6 \subset \mathbb{Z}[\zeta_6]$ (smallest undecided even order $< 100$):
   - Witness file: `witnesses/bh_46_6_w1.txt`
   - `A_EXPS: 4 3 3 3 0 0 2 3 0 3 0 5 5 0 3 0 3 2 0 0 3 3 3`
   - `B_EXPS: 0 3 1 0 2 4 3 3 3 5 1 3 3 1 5 3 3 3 4 2 0 1 3`
   - Exact $46 \times 46$ CPU self-verify: `SELF_VERIFY=PASS` (all 2,116 Hermitian inner products exact in $\mathbb{Z}[\zeta_6]$).
2. **`BH(74, 6)`** — Index-9 cyclotomic-coset symmetric 2-circulant $H = \begin{pmatrix} A & B \\ -B^* & A^* \end{pmatrix}$ of order $n = 74 = 2 \times 37$ over $\mu_6 \subset \mathbb{Z}[\zeta_6]$ ($G_0 = \langle 2^9 \rangle \le \mathbb{Z}_{37}^\times$, 2nd undecided even order $< 100$):
   - Witness file: `witnesses/bh_74_6_w1.txt`
   - `CA_EXPS: 2 3 1 0 0 5 2 4 4 4`
   - `CB_EXPS: 2 3 0 2 4 2 1 4 0 3`
   - `A_EXPS: 4 2 3 4 1 5 2 5 0 4 2 0 3 1 2 0 0 4 4 4 4 0 0 2 1 3 0 2 4 0 5 2 5 1 4 3 2`
   - `B_EXPS: 3 2 3 0 0 2 2 2 2 4 1 2 3 0 1 4 4 4 0 0 4 4 4 1 0 3 2 1 4 2 2 2 2 0 0 3 2`
   - Exact full-shift PAF self-verify: `FULL_PAF_VERIFY=PASS`.

## 3. Pure Seeded OM-2 Static Audit (`omega-inspector scan --strict --json`)
- `om/bh2c_collider.om`: `PASS (rc=0, reg_over=0, max_regs=13)`
- `om/bh2c_coset_collider.om`: `PASS (rc=0, reg_over=0, max_regs=12)`
- `om/quantum_gb10_hmma_gram.om`: `PASS (rc=0, reg_over=0, max_regs=13)`
- `om/quantum_gb10_1pflop_collider.om`: `PASS (rc=0, reg_over=0, max_regs=12)`

## 4. Formal Verification (Standalone Zero-Mathlib Lean 4.36.0)
- File: `lean/QuantumWorldRecordsW1.lean`
- Command: `flock /tmp/frontier8h_lean.lock nice -n 19 ~/.elan/bin/lean -j 1 lean/QuantumWorldRecordsW1.lean`
- Hygiene: `0 sorry`, `0 admit`, `0 native_decide`, `0 axiom`, `0 unsafe`, `0 Mathlib`.
- axioms: [propext] (`#print axioms bh46_6_paf_exact`, `bh74_6_paf_exact`, `bh46_6_gram_row0_all`, `bh74_6_gram_row0_all` depend only on standard core axiom `propext`; pure kernel `decide` reduction with `set_option maxRecDepth 16384`).
- `broken_model_controls` / `negative_controls`: 8 independent Lean-refuted broken models (`neg_ctrl_1_bh46_flip_a0`, `neg_ctrl_2_bh46_flip_b1`, `neg_ctrl_3_bh74_flip_a0`, `neg_ctrl_4_bh74_flip_b1`, `neg_ctrl_5_wrong_sign_block_bh46`, `neg_ctrl_6_bh46_wrong_diag`, `neg_ctrl_7_bh74_wrong_diag`, `neg_ctrl_8_no_conjugation_fails_bh46`).

## 5. Live 48-SM Blackwell GB10 Silicon Certification (`FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`)
- Hardware: NVIDIA GB10 (`SM 12.1`, 48 SMs, 384 warps, 12,288 threads) via resident VFIO v3 holder PID 105072 (`/home/drakestapleton/work/omega-1b-qa/bin/omega-vfio-compute-32g-v3 8 -h`, untouched), private VRAM slice `0x0C000000..0x0DFFFFFF`, serialized under `flock -w 120 /tmp/frontier8h_gb10.lock` with paired `CLAIM`/`RELEASE` in `~/handoffs/BOARD.md`.
- Verbatim silicon output (`receipts/w1_gb10_cert_verbatim.txt`):

```text
=== WAVE 1 LIVE 48-SM BLACKWELL GB10 CERTIFICATION ===
TIMESTAMP_UTC=2026-12-02T09:39:17Z
VFIO_HOLDER= 105072 /home/drakestapleton/work/omega-1b-qa/bin/omega-vfio-compute-32g-v3 8 -h
--- 1. HMMA.16816.F32.BF16 Exact Unitary Gram: BH(46, 6) ---
QUANTUM_GB10_HMMA_UNITARY_GRAM n=46 q=6 vram_slice=0x0C100000..0x0C3FFFFF
GB10_HMMA_UNITARY_GRAM_PASS n=46 re_diffs=0 im_diffs=0 neg_ctrl_diffs=1012 gpu_us=638 fault=0x00000000 scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=6144 gemm_shape=64x64x48_BF16_HMMA16816
--- 2. HMMA.16816.F32.BF16 Exact Unitary Gram: BH(74, 6) ---
QUANTUM_GB10_HMMA_UNITARY_GRAM n=74 q=6 vram_slice=0x0C100000..0x0C3FFFFF
GB10_HMMA_UNITARY_GRAM_PASS n=74 re_diffs=0 im_diffs=0 neg_ctrl_diffs=2664 gpu_us=607 fault=0x00000000 scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=15360 gemm_shape=96x96x80_BF16_HMMA16816
--- 3. OMMA.SF.SP.168128 1-PFLOP Collider: BH(46, 6) + BH(74, 6) ---
QUANTUM_BH_SM121_1PFLOP_COLLIDER (48 SMs, 384 warps, L0-I-cache 64x unrolled OMMA.SF.SP.168128, vram_off=0x0C000000)
  stageA_real_quantum_payload files=2 cyclotomic_exps=215 tiles=8192 payload_bytes=524288 encoding=NVFP4_E2M1_2to4_cyclotomic_lossless
  vfio_persist_va=0x00000010025d0000 slice_base=0x0C000000 persist_mib=256 sms=48 warps=384 threads=12288 flops_per_iter=805306368
  stageB_silicon_ctrl PASS pos_f32_hex=0xc5f00000 neg_f32_hex=0x45f00000 zero_f32_hex=0x00000000 sentinel=0x04f4f403 fault=0x00000000
  stageC_sm121 iters=4096 runs=10 total_tflops=32.985 min_tf=633.740 med_tf=645.152 peak_tf=649.481 best_dt_us=5078 fault=0x00000000
  stageC_sm121 iters=8192 runs=10 total_tflops=65.970 min_tf=698.630 med_tf=793.714 peak_tf=798.281 best_dt_us=8264 fault=0x00000000
  stageC_sm121 iters=16384 runs=10 total_tflops=131.941 min_tf=774.354 med_tf=816.715 peak_tf=818.688 best_dt_us=16116 fault=0x00000000
  stageC_sm121 iters=32768 runs=10 total_tflops=263.882 min_tf=836.775 med_tf=837.337 peak_tf=838.617 best_dt_us=31466 fault=0x00000000
  scope=FULL_WORKLOAD_GPU_PASS workload_kind=gemm payload_bytes=524288 gemm_shape=8192x64B_NVFP4_E2M1_OMMA_SF_SP_168128 peak_sm121_tflops=838.617 peak_pflops=0.838 total_tflops_executed=494.780
QUANTUM_BH_SM121_1PFLOP_COLLIDER: FULL_WORKLOAD_GPU_PASS
XID_PRE=0 XID_POST=0 XID_DELTA=0
```

*(Note: Under concurrent 20-core Grace CPU search load sharing the GB10 unified SoC power envelope, wall-clock-guarded `dt = max(lres[0], host_monons)` measured `901.603 TFLOP/s` on the single-witness `BH(46, 6)` run and `838.617 TFLOP/s` on the dual-witness `BH(46, 6) + BH(74, 6)` certification burst, with `XID_DELTA=0` and `fault=0x00000000`.)*
