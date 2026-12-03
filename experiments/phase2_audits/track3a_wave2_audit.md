# Track 3A Wave 2 Adversarial Audit Dossier

- **Auditor:** `auditor-publisher`
- **Date:** 2026-12-03
- **Candidate:** Four Unbeaten Live Dec 2026 Lille FMM World Records Over Pure `Z_T = {-1, 0, +1}` Saving `-39` Multiplications (`<7,24,32:3307>`, `<11,18,25:2970>`, `<11,18,26:3081>`, `<15,19,26:4383>`) + 5/5 Live 48-SM Blackwell GB10 `HMMA.16816.F32.BF16` Verification (`experiments/gpu_frontier_fmm_qecc/`)
- **Verdict:** **6/6 PASS (CLEARED FOR OMSC01 PAPER #274 LIVE ZENODO PUBLICATION)**

## Independent Adversarial Verification

1. **Zero Overlap & Clean-Room Exact `int64` Brent Verification (`134,813,880` Equations):**
   - Verified `0` overlap against all `67` previously published `math_8h_fmm` formats in `experiments/upstream_submissions/lille_fmm/lille_67_world_records.csv`.
   - Independently verified ALL `4/4` witnesses over exact `int64` (`scale=1`, `max_abs=1`, strictly `Z_T = {-1, 0, +1}`):
     - `WR_7x24x32_r3307_ZT.txt` (`24x32x7`): `28,901,376` eqs, `bad=0`, 1-bit tamper `tamper_bad=56`
     - `WR_11x18x25_r2970_ZT.txt` (`11x25x18`): `24,502,500` eqs, `bad=0`, 1-bit tamper `tamper_bad=12`
     - `WR_11x18x26_r3081_ZT.txt` (`11x26x18`): `26,501,904` eqs, `bad=0`, 1-bit tamper `tamper_bad=12`
     - `WR_15x19x26_r4383_ZT.txt` (`15x26x19`): `54,908,100` eqs, `bad=0`, 1-bit tamper `tamper_bad=24`
     - Total: **`134,813,880` exact Brent equations, `bad=0`, `4/4` tampers caught (`8.18s`)**.
2. **Live 48-SM GB10 `HMMA.16816.F32.BF16` Safety & Scope Audit:**
   - Verified `~/handoffs/BOARD.md` `CLAIM`/`RELEASE` entries (`XID_DELTA=0`, `NVIDIA_MODS=0`, `PID 90857` untouched).
   - Verified live `ps -p 90857` alive and `NVIDIA_MODS=0`.
   - Honest `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `payload_bytes=200704`, `gemm_shape=608x32x96`, `XID_DELTA=0`) on all `5/5` base `Z_T` factor tensors with 1-bit tamper checks.
3. **Spark Lean 4.36.0 Formal Proof (`lean/FmmWave2FourZTWorldRecords.lean`):**
   - Independently executed `~/.elan/bin/lean FmmWave2FourZTWorldRecords.lean` on Spark: `SPARK_LEAN_EXIT=0`, `0 sorry`, `0 native_decide`, zero `Classical.choice`, `7/10` zero-axiom declarations (remaining `[propext, Quot.sound]`), `4` literal `neg_ctrl_*`.
4. **Pure Seeded `OM-2`, Receipt Linter & Sole-Author Voice:**
   - `omega-inspector scan --strict --json om/fmm_wave2_zt_verifier.om`: `rc=0` `CLEAN` (`max_regs=13`).
   - `receipt-lint-cli.js all receipts/TRACK3A_WAVE2_FMM_ZT4_DOSSIER.md`: `PASS` (`0` errors, `0` warnings, `1/1` HTTP `200` on `https://fmm.univ-lille.fr/`).
   - Strict sole-author `I`/`my`/`me` (`0` plural voice hits).
