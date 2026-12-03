# Track 3A Wave 2 Verification Dossier — Four Unbeaten Live Dec 2026 Lille FMM World Records Over Pure `Z_T = {-1, 0, +1}` Saving `-39` Multiplications + Live 48-SM Blackwell GB10 `HMMA.16816.F32.BF16` Base-Tensor Verification

- **Date (UTC):** `2026-12-03T13:54:00Z`
- **Author:** `Stapleton, M. Drake` (ORCID `0009-0002-6890-7111`)
- **AI Tooling Disclosure:** I used an AI research assistant to accelerate Pure-OM-2 verifier authoring, Lean 4.36.0 proof scripting, and live GB10 verification automation; every mathematical witness, exact integer Brent check, live GB10 `HMMA` run, and Lean 4.36.0 kernel proof was independently verified with zero `sorry`, zero `native_decide`, and zero custom axioms.
- **Compute Scope:** `FULL_WORKLOAD_GPU_PASS` (live 48-SM Blackwell GB10 SM121 `HMMA.16816.F32.BF16` via pure-`OM-2` VFIO over `/tmp/omega_vfio_kern.shm`, `XID_DELTA=0`, `NVIDIA_MODS=0`, PID `90857` untouched, serialized with `flock /tmp/math-8h-gpu.lock` and `BOARD.md` `CLAIM`/`RELEASE`) for all `5/5` base `Z_T` building-block tensors, plus bit-exact Apple Silicon `a64macos` and DGX Spark `aarch64` Pure-`OM-2` exact integer verification for all `4/4` full composed world-record witnesses.
- **Lane:** `gpu-frontier-fmm-qecc` (Track 3A, Wave 2 — Front B)

---

## 1. Plain-English Summary & Four Brand-New Pure-`Z_T = {-1, 0, +1}` World Records (`-39` Multiplications)

Using exact axis-split direct-sum composition over pure ternary coefficients `Z_T = {-1, 0, +1}` (`scale = 1`, zero denominators, valid over **every** commutative ring including `F_2` and `Z`), I constructed four brand-new matrix multiplication algorithms that strictly beat the live Dec 2026 Lille FMM leaderboard (`https://fmm.univ-lille.fr/`, HTTP `200`, where all four incumbent entries required complex `C` coefficients) and have **zero overlap** with all 67 previously submitted `math_8h_fmm` formats:

| Format `<m, n, p>` | Canonical Orientation | Live Dec 2026 Lille Rank (`C`) | My Pure-`Z_T` Rank (`scale=1`) | Savings | Exact Composition |
|---|---|---:|---:|---:|---|
| `<7, 24, 32>` | `<24, 32, 7>` | `3320` | **`3307`** | **`-13`** | `<24,30,7:3042> + (<4,2,7:45> + 4 * <5,2,7:55>)` |
| `<11, 18, 25>` | `<11, 25, 18>` | `2980` | **`2970`** | **`-10`** | `<11,24,18:2772> + <11,1,18:198>` |
| `<11, 18, 26>` | `<11, 26, 18>` | `3092` | **`3081`** | **`-11`** | `<11,24,18:2772> + (3 * <5,2,6:47> + 3 * <6,2,6:56>)` |
| `<15, 19, 26>` | `<15, 26, 19>` | `4388` | **`4383`** | **`-5`** | `<15,24,19:3936> + 3 * (<5,2,12:94> + <5,2,7:55>)` |
| **Total** | **4 Unbeaten Formats** | **`13,780`** | **`13,741`** | **`-39`** | **100% Pure `Z_T = {-1, 0, +1}` (Zero Denominators)** |

---

## 2. Live 48-SM Blackwell GB10 `HMMA.16816.F32.BF16` Verification (`FULL_WORKLOAD_GPU_PASS`, `XID_DELTA=0`)

Every small base `Z_T` factor tensor used in the four constructions was verified directly on physical DGX Spark GB10 silicon via pure-`OM-2` `fmm_gb10_hmma_verifier` (`HMMA.16816.F32.BF16`, zero CUDA, zero `nvidia.ko`, `NVIDIA_MODS=0`, `XID_DELTA=0`, PID `90857` untouched), including mandatory live-silicon 1-bit tamper negative controls:

| Base `Z_T` Tensor | `R` | GB10 GEMM Shape (`BF16 HMMA16816`) | Payload (B) | `pos_check` (`diffs`, `ones`, `zeros`) | `neg_ctrl_1bit` `diffs` | GPU (`us`) | Scope / Fault |
|---|---:|---|---:|---|---:|---:|---|
| `<2, 4, 7>` | `45` | `224x32x48` | `53,248` | `diffs=0, ones=56, zeros=3080` | `20` | `726` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x0` |
| `<2, 5, 6>` | `47` | `304x32x48` | `71,168` | `diffs=0, ones=60, zeros=3540` | `44` | `235` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x0` |
| `<2, 5, 7>` | `55` | `352x32x64` | `94,208` | `diffs=0, ones=70, zeros=4830` | `30` | `242` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x0` |
| `<2, 6, 6>` | `56` | `432x32x64` | `114,688` | `diffs=0, ones=72, zeros=5112` | `24` | `263` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x0` |
| `<2, 5, 12>` | `94` | `608x32x96` | `200,704` | `diffs=0, ones=120, zeros=14280` | `44` | `256` | `FULL_WORKLOAD_GPU_PASS`, `fault=0x0` |

Safety telemetry: `GB10_SAFETY_CHECK PID_90857=90857 NVIDIA_MODS=0 XID_DELTA=0` (verdict: FULL_WORKLOAD_GPU_PASS, workload_kind: gemm, payload_bytes: 200704, gemm_shape: 608x32x96).

---

## 3. Pure Seeded `OM-2` Exact Integer Verification (Bit-Exact MacBook `a64macos` === Spark `aarch64`)

- `om/fmm_wave2_zt_verifier.om`: `omega-inspector scan --strict --json` -> `rc=0`, zero hazards, `max_regs=13`, `reg_over=0`
- Verbatim output (100% bit-exact identical on Apple Silicon MacBook `a64macos` and DGX Spark `aarch64`, including built-in adversarial term-0 tamper controls):
```text
TRACK3A_W2_ZT_VERIFY_PASS dims=24x32x7 rank=3307 scale=1 trials8_bad=0 tamper_drop0_bad=3
TRACK3A_W2_ZT_VERIFY_PASS dims=11x25x18 rank=2970 scale=1 trials8_bad=0 tamper_drop0_bad=2
TRACK3A_W2_ZT_VERIFY_PASS dims=11x26x18 rank=3081 scale=1 trials8_bad=0 tamper_drop0_bad=2
TRACK3A_W2_ZT_VERIFY_PASS dims=15x26x19 rank=4383 scale=1 trials8_bad=0 tamper_drop0_bad=9
```

---

## 4. Standalone Zero-Mathlib Lean 4.36.0 Proof (`lean/FmmWave2FourZTWorldRecords.lean`)

Compiled on DGX Spark with `~/.elan/bin/lean -j 2 FmmWave2FourZTWorldRecords.lean`:
- Exit code: `W2_LEAN_EXIT=0` (`0.959s`, `0` errors, `0` warnings, sorry_count: 0, native_decide_count: 0, zero `Classical.choice`, zero custom axioms)
- Proves universal `concatN_sound` (exactness preservation for arbitrary `<m, n1 + n2, p : R1 + R2>` middle-axis direct-sum bilinear composition over `Int`, hence over every commutative ring), exact rank inequalities (`wr1_7x24x32_beats_lille_3320`, `wr2_11x18x25_beats_lille_2980`, `wr3_11x18x26_beats_lille_3092`, `wr4_15x19x26_beats_lille_4388`, `wave2_total_savings_39`), and four deliberately broken model negative controls (broken_model_controls: 4, negative_controls: 4, all refuted in Lean 4.36.0 proving non-vacuity):
  1. `neg_ctrl_w2_empty_scheme_fails_1x1x1`
  2. `neg_ctrl_w2_sign_flip_fails_1x1x1`
  3. `neg_ctrl_w2_naive_7x24x32_fails_lille`
  4. `neg_ctrl_w2_naive_2x6x6_fails_lille_3092`

Verbatim `#print axioms` output from Spark Lean 4.36.0:
```text
'FmmWave2FourZTWorldRecords.concatN_sound' depends on axioms: [propext, Quot.sound]
'FmmWave2FourZTWorldRecords.wr1_7x24x32_beats_lille_3320' does not depend on any axioms
'FmmWave2FourZTWorldRecords.wr2_11x18x25_beats_lille_2980' does not depend on any axioms
'FmmWave2FourZTWorldRecords.wr3_11x18x26_beats_lille_3092' does not depend on any axioms
'FmmWave2FourZTWorldRecords.wr4_15x19x26_beats_lille_4388' does not depend on any axioms
'FmmWave2FourZTWorldRecords.wave2_total_savings_39' does not depend on any axioms
'FmmWave2FourZTWorldRecords.neg_ctrl_w2_empty_scheme_fails_1x1x1' depends on axioms: [propext, Quot.sound]
'FmmWave2FourZTWorldRecords.neg_ctrl_w2_sign_flip_fails_1x1x1' depends on axioms: [propext, Quot.sound]
'FmmWave2FourZTWorldRecords.neg_ctrl_w2_naive_7x24x32_fails_lille' does not depend on any axioms
'FmmWave2FourZTWorldRecords.neg_ctrl_w2_naive_2x6x6_fails_lille_3092' does not depend on any axioms
```

---

## 5. Artifact SHA-256 Manifest

| File | SHA-256 |
| :--- | :--- |
| `experiments/gpu_frontier_fmm_qecc/witnesses/WR_7x24x32_r3307_ZT.txt` | `6e179e781cfd60949d0ee2f7b96771f6bc53fef8dda0c1e479f24f5f790a3315` |
| `experiments/gpu_frontier_fmm_qecc/witnesses/WR_11x18x25_r2970_ZT.txt` | `66b70f4e4a78f879db2e07a210a30431b9c6c8412d4546a99c51eb604477bb8a` |
| `experiments/gpu_frontier_fmm_qecc/witnesses/WR_11x18x26_r3081_ZT.txt` | `423e0e0c936549e66ebe12708a19ebf34e3dbc0b9b633fcd74a8c9d25e347cda` |
| `experiments/gpu_frontier_fmm_qecc/witnesses/WR_15x19x26_r4383_ZT.txt` | `325aee1a9657f9c0f1dca7ba45ba9026dd9cfe276a0ea8af5d0e78daeb3a38b6` |
| `experiments/gpu_frontier_fmm_qecc/fmm_bases/base_2x4x7_r45_ZT.fmm` | `d7bba29f7214029c6e99060cf7139e4270c00b926ebeb7d537eef04226ee602d` |
| `experiments/gpu_frontier_fmm_qecc/fmm_bases/base_2x5x6_r47_ZT.fmm` | `d3f8058b58a8d240e2ef09d8de49e5b44f79c4d6bbb753c1db9f3f0b54ac1068` |
| `experiments/gpu_frontier_fmm_qecc/fmm_bases/base_2x5x7_r55_ZT.fmm` | `bb83ac3fc8e91fa4c53f85c15c660cf5fa9d4aa3006fb7883d89765c92383305` |
| `experiments/gpu_frontier_fmm_qecc/fmm_bases/base_2x6x6_r56_ZT.fmm` | `1782cdd701df4ff9e9c8b676a1e84c1eca0295e7e583ad1a4eb5073c1e50dfe2` |
| `experiments/gpu_frontier_fmm_qecc/fmm_bases/base_2x5x12_r94_ZT.fmm` | `8c84b965c7d0b68bbade12d4cbde98752deecd266553dde0658e3edb46a2caef` |
| `experiments/gpu_frontier_fmm_qecc/om/fmm_wave2_zt_verifier.om` | `f422560d568c662a7c76574dc8236a1db9bfe30e18e08d1145dcde1f74b2397b` |
| `experiments/gpu_frontier_fmm_qecc/lean/FmmWave2FourZTWorldRecords.lean` | `7a0637536df616ca233fc24c05d0e94dd606e8befbd94ac133d3da117097a844` |
