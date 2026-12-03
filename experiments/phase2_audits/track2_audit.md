# Track 2 Adversarial Audit Dossier (`fmm-silicon`)

- **Auditor:** `auditor-publisher`
- **Date:** 2026-12-03
- **Candidate:** Pure-Ternary `Z_T = {-1, 0, +1}` Fast Matrix Multiplication Silicon Lowering (20-Core Grace NEON `@ng opt` + `@ng a64` + 48-SM Blackwell GB10 `HMMA.16816.F32.BF16` + Zero-Mathlib Lean 4.36.0 Block-Lifting Theorem) (`experiments/fmm_silicon_lowering/`)
- **Verdict:** **6/6 PASS (CLEARED FOR OMSC01 PAPER #272 LIVE ZENODO PUBLICATION)**

## Independent Adversarial Verification

1. **Static ELF & Pure Seeded `OM-2` Audit (`4/4` CLEAN):**
   - `omega-inspector scan --strict --json` returned `rc=0` `CLEAN` on all `4/4` `.om` sources (`emit_fmm_neon_ir.om`, `fmm_grace20_coord.om`, `fmm_int64_block_verify.om`, `fmm_gb10_block_hmma.om`).
   - Independently compiled `fmm_int64_block_verify.om` on Spark (`/home/drakestapleton/canon/omega-mv/seed/out/omc`): `readelf -d` confirmed `There is no dynamic section in this file.` (zero libc / zero dynamic linker).
   - Executed on Spark (`B=32`): `scheme=<3,4,6:54> exact_int64_diffs=0 tamper_1bit_diffs=1000`, `scheme=<2,2,2:7> exact_int64_diffs=0 tamper_1bit_diffs=1001`, `INT64_BLOCK_FMM_VERIFY: PASS`.
2. **20-Core Grace NEON SIMD Crossover (`@ng opt` + `@ng a64`):**
   - Verified checksums of all `6/6` artifacts match `RECEIPT.md` bit-for-bit (`044b16ec...`, `898d00e1...`, `ef0257e4...`, `45b89867...`, `d5a648b5...`, `13fe31e5...`).
   - Wave 28 `<3,4,6:54>` beats 20-core NEON naive at `B=256` (`57.244 ms` / `42.2 GFLOP/s` vs `63.014 ms` / `38.3 GFLOP/s`, `1.100x`, `0-ULP` `diffs=0`, `tamper_diffs=64972`); Strassen `<2,2,2:7>` wins at `B=256` (`12.006 ms` vs `12.812 ms`, `1.067x`, `diffs=0`, `tamper_diffs=65124`).
3. **48-SM Blackwell GB10 `HMMA.16816.F32.BF16` Hardware & Safety Audit:**
   - Verified `~/handoffs/BOARD.md` `CLAIM`/`RELEASE` entries (`XID_DELTA=0`, `NVIDIA_MODS=0`, `PID 90857` alive & untouched).
   - Verified live `ps -p 90857` (`omega-vfio-compute-32g-v3 8 --reflex`) alive and `lsmod | grep -c nvidia` = `0`.
   - Honest `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=8388608`, `gemm_shape=1024x1024x1024_BF16_HMMA16816`, `fault=0x0`, `XID_DELTA=0`) with honest root-cause disclosure that sequential host-dispatched FMM launches do not yet beat single-launch dense `1024^3` `HMMA`.
4. **Spark Lean 4.36.0 Formal Proof (`lean/FmmBlockLifting.lean`):**
   - Independently executed `~/.elan/bin/lean FmmBlockLifting.lean` on Spark: `SPARK_LEAN_EXIT=0`, `0 sorry`, `0 native_decide`, zero Mathlib, zero `Classical.choice`, zero custom axioms (`[propext, Quot.sound]` or `[]`), `5` literal `neg_ctrl_*` declarations.
5. **Receipt Linter & Sole-Author Voice:**
   - `receipt-lint-cli.js all RECEIPT.md`: `PASS` (`0` errors, `0` warnings).
   - Strict sole-author `I`/`my`/`me` (`0` occurrences of `we`/`our`/`us`/`ourselves`).
