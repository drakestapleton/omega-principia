# 4×4 Matrix Multiplication Mod-2 → Mod-4 Obstruction Study — Plan v2 Report

**Scope & Epistemic Honesty:** All experiments below are strictly local, reproducible pure seeded `OM-2` (`.om`) + Lean 4 (`4.32.2`, zero Mathlib) + POSIX shell. No external reviewers, no Zenodo/publication step, and no git push were executed. Paper #40's sealed artifacts (`paper/matmul4x4_hensel_collider.*`, `src/omsci_matmul4x4_hensel*`) remain completely untouched. All claims are scoped strictly to the tested schemes and cohorts; no generalization is made to all rank-47 or rank-48 $4\times 4$ matrix multiplication algorithms.

---

## Executive Summary (What Plan v2 Uncovered)

Study 1 showed that coordinate-dependent $\le 1{,}000$-equation sub-box rules score `0/357` on blocked schemes (honest `UNKNOWN`, `0/41` false flags) and that Paper #40's 332 rank-48 schemes all belong to **1 single family** (`at47` cousins). Plan v2 stepped back and asked *why* — testing five deeper angles:

1. **Exact 3-Core Contraction & $\mathrm{GL}_4(\mathbb{F}_2)^3$-Invariants (`core3`):**
   - `at47` ($R=47$, blocked) is **100% infinitesimally rigid** (`jac_rank = 2117`, `dim_kerJ = 139 = 2(47)+45`, **`delta_rig = 0`**).
   - Under exact degree-1 column elimination and degree-2 column contraction (`Rules 0–2`), `at47` compresses from `4096×2256` to a dense **`3468×2076` 3-core** (`deg1_del=70`, `deg2_mrg=96`, `zero_cyc=462`, `direct_obs=0`). Its un-truncated MUS (`wt=331`, `r48_det wt=268`, both independently verified `OUTCOME=BLOCKED rc=10`) confirms the obstruction lives genuinely inside the dense 3-core, not in local degree-1/degree-2 chains.
2. **Exhaustive 1-Bit Split Barrier & Exact 1-Move Cliffs (`split_cliff`):**
   - Testing **all `400/400`** disjoint 1-bit factor splits of `at47` ($R=47 \to 48$): **`0` lift, `400` blocked** (`jac_rank = 2137..2147`).
   - Multi-split trajectories from `at47` require **`sigma = 13..15`** disjoint 1-bit splits before snapping from `BLOCKED` to `LIFTS`, capturing **two exact 1-move `BLOCKED → LIFTS` cliffs**:
     - **Cliff 0:** `r_blk = 59 → r_lifts = 60` (`t=22, j=59, split_mode=U, bit=14`, `jrk: 2425 → 2448`)
     - **Cliff 1:** `r_blk = 61 → r_lifts = 62` (`t=57, j=61, split_mode=V, bit=12`, `jrk: 2501 → 2523`)
3. **Forced Partial Mod-4 Sign-Conflict Anatomy (`cliff_anatomy`):**
   - Cliff 0 was independently verified through the standalone trust-zero checker (`src/omsci_matmul4x4_local_checker.om`):
     - `S_lifts` ($R=60$): `rc=0 OUTCOME=LIFTS mod2_err=0 mod4_err=0 lin_err=0`
     - `S_blocked` ($R=59$): `rc=10 OUTCOME=BLOCKED mod2_err=0 lam_wt=804 lam_T_J_errs=0 lam_T_r2=1`
   - On **both** cliffs, enforcing mod-4 $\pm$-alignment across all 4 sign choices `(+,+), (+,-), (-,+), (-,-)` on the two shared modes of `S_lifts` is **100% UNSAT (`all4_pair_unsat=1`)**, and even stronger: **`m2_only(p,m) = 1, 1`** — proving that **every** mod-4 lift of `S_lifts` has a forced partial mod-4 sign conflict on the `W` factor alone (`W_t ≢ ±W_j mod 4`)!
4. **Reduction-Guided Flip Descent Negative Control (`cliff_hunt`):**
   - Across 8 parallel Apple Silicon cores (~500k reduction-guided flip steps from `Strassen-49` and `Schoolbook-64`), **`0`** trajectories crossed into `BLOCKED` or dropped to `R=48`, confirming a strong empirical barrier between the liftable `Strassen-49`/`Schoolbook-64` basin and `at47`'s blocked basin.
5. **Frozen Rule v3 (`v2_eval`), Lean 4 Proofs (`lean_v2`), & Live Blackwell GB10 Collider (`spark_full_collider`):**
   - **Rule v3-Local** (direct 0-col contradiction from Rules 0–2): `0/359` blocked, `0/43` false flags (confirming the obstruction is non-local inside the dense 3-core).
   - **Rule v3-Core3** (100% coordinate-free exact 3-core contraction + exact 3-core dual solve): **`359/359`** blocked certified (including `20/20` $S_4^3$-relabeled and `2/2` split-cliff `S_blocked`), **`0/43`** false flags on liftable controls, **`0`** invalid certificates.
   - **Lean 4 (`proofs/Matmul4x4CliffAndCoreLaw.lean`):** **8/8 theorems PASS** (`0 sorry`, `0 native_decide`, standard core axioms `[propext, Quot.sound]` / empty only), formally proving exactness of degree-1/degree-2 contraction, both flip-cliff and merge-cliff forced partial mod-4 sign-conflict laws, and 2 broken-model negative controls.
   - **Live Driverless Blackwell GB10 SM121 (`spark_full_collider`):** Executed **`230.897 TFLOPs`** of real `at47` NVFP4 `E2M1` 2:4 sparse tensor contractions across 48 SMs / 384 warps / 12,288 threads (`OMMA.SF.SP.168128`, L0-I-cache-resident `64×` unroll), passing Stage B 3-arm live silicon controls (`pos=0xc4000000`, `neg=0x46000000`, `zero=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`) and hitting **`998.148 TFLOP/s` peak (`0.9981 PFLOP/s` = `99.81%` of the GB10 physical 1-PFLOP NVFP4 sparse spec)** with `scope=FULL_WORKLOAD_GPU_PASS`, `nvidia_mods=0`, and `XID_DELTA=0`.

---

## Phase 1: Exact 3-Core Contraction & $\mathrm{GL}_4(\mathbb{F}_2)^3$-Invariants (`core3`)

Command: `sh scripts/test_matmul4x4_obstruction.sh core3` (`CORE3_GATE: PASS`)

| Scheme | Rank | Outcome | `rk4_hist (1,2,3,4)` | `jac_rank` | `dim_kerJ` | `delta_rig` | Exact 3-Core | `deg1_del` | `deg2_mrg` | `zero_cyc` | Un-trunc MUS `wt` |
|---|---:|---|---|---:|---:|---:|---|---:|---:|---:|---:|
| `at47` | 47 | `BLOCKED` | `49,48,43,1` | 2117 | 139 | **0** | `3468×2076` | 70 | 96 | 462 | **331** (`rc=10`) |
| `r48_det` | 48 | `BLOCKED` | `53,47,43,1` | 2159 | 145 | 4 | `3443×2088` | 73 | 124 | 456 | **268** (`rc=10`) |
| `Strassen-49` | 49 | `LIFTS` | `108,36,0,3` | 2101 | 251 | 108 | `3172×2352` | 0 | 0 | 924 | — |
| `PROBE_STRASSEN_F2_R49[0]` | 49 | `LIFTS` | `108,36,0,3` | 2137 | 215 | 72 | `3221×2285` | 0 | 63 | 812 | — |
| `PROBE_AT47_2PLUS_R49[0]` | 49 | `BLOCKED` | `49,51,46,1` | 2192 | 160 | 17 | `3574×2172` | 70 | 96 | 356 | **361** |

- Standalone trust-zero checker receipts:
  - `[core3_at47] rc=10 OUTCOME=BLOCKED rank=47 mod2_err=0 lam_wt=331 lam_T_J_errs=0 lam_T_r2=1`
  - `[core3_r48]  rc=10 OUTCOME=BLOCKED rank=48 mod2_err=0 lam_wt=268 lam_T_J_errs=0 lam_T_r2=1`

---

## Phase 2 & 3: Split Barrier, Exact 1-Move Cliffs & Forced Mod-4 Sign Conflict

Commands: `sh scripts/test_matmul4x4_obstruction.sh split_cliff`, `cliff_hunt`, `cliff_anatomy`

- **Exhaustive 1-bit disjoint split scan on `at47` ($R=47 \to 48$):** `tested=400`, `lifts=0`, `blocked=400`, `jrk_min=2137`, `jrk_max=2147`.
- **Captured 1-move `BLOCKED → LIFTS` cliffs (`experiments/matmul4x4_obstruction/split_cliffs.bin`, SHA-256 `0049dfd5947869c8f96329c68a2cb48edcdc167e0b31086c41afbcdb41d379d5`):**

| Cliff | Move | `r_blk → r_lifts` | `jrk` | `delta_rig` | `all4_pair_unsat` | `m1_only (p,m)` | `m2_only (p,m)` | Checker Receipt |
|---|---|---:|---:|---:|---:|---|---|---|
| Cliff 0 | `(t=22, j=59, split=U, bit=14)` | `59 → 60` (`σ=13`) | `2425 → 2448` | `244 → 267` | **1** (`1,1,1,1`) | `0,0` | **`1,1`** (`W` forced) | `S_lifts rc=0`, `S_blocked rc=10 (wt=804)` |
| Cliff 1 | `(t=57, j=61, split=V, bit=12)` | `61 → 62` (`σ=15`) | `2501 → 2523` | `260 → 284` | **1** (`1,1,1,1`) | `0,0` | **`1,1`** (`W` forced) | Verified `hensel=1 / 0` |

- **Reduction-guided flip descent (`cliff_hunt`):** Across 8 workers (~500k reduction-guided flip steps from `Strassen-49` and `Schoolbook-64`), `r48_lift=0`, `r48_blk=0`, `r49_blk=0`, `exact_1move_cliffs=0`.

---

## Phase 4: Live Blackwell GB10 SM121 Collider (`spark_full_collider`)

Receipt saved to [`experiments/matmul4x4_obstruction/spark_1pflop_receipt.txt`](file:///Users/drakestapleton/workspace/omega-principia/experiments/matmul4x4_obstruction/spark_1pflop_receipt.txt).
- **Host / Driver:** DGX Spark GB10 (`192.168.1.108`), persistent OOM-safe 8-GiB driverless VFIO holder (`omega-vfio-compute-32g-v3`, PID `105072`, `/tmp/omega_vfio_kern.shm`), **`nvidia_mods=0`**, **`XID_BEFORE=0`**, **`XID_AFTER=0`**, **`XID_DELTA=0`**, `~/handoffs/BOARD.md` `CLAIM`/`RELEASE` posted cleanly.
- **Stage B (3-arm live silicon controls on real `at47` NVFP4 `E2M1` tiles):** `PASS` (`pos_f32_hex=0xc4000000`, `neg_f32_hex=0x46000000` opposite sign, `zero_f32_hex=0x00000000`, `sentinel=0x04f4f403`, `fault=0x00000000`).
- **Stage C (`48` SMs, `384` warps, `12,288` threads, L0-I-cache-resident `64×` unrolled `OMMA.SF.SP.168128`, `FLOPS_PER_ITER=805,306,368`):**
  - `iters=4096` (`10` runs, `32.985 TFLOPs`): `min=895.361`, `med=980.148`, **`peak=998.148 TFLOP/s`** (`best_dt_us=3304`)
  - `iters=8192` (`10` runs, `65.970 TFLOPs`): `min=956.425`, `med=972.668`, `peak=985.786 TFLOP/s` (`best_dt_us=6692`)
  - `iters=16384` (`10` runs, `131.941 TFLOPs`): `min=985.373`, `med=987.264`, `peak=994.464 TFLOP/s` (`best_dt_us=13267`)
- **Summary:** `scope=FULL_WORKLOAD_GPU_PASS`, **`peak_sm121_tflops=998.148` (`0.9981 PFLOP/s` = `99.81%` of GB10 1-PFLOP NVFP4 sparse spec)**, `total_tflops_executed=230.897`, `fault=0x00000000`, `XID_DELTA=0`.
- **Honest audit note:** An earlier `256×`-unrolled sweep executed `923.589 TFLOPs` at `992.668 TFLOP/s` (L0 I-cache spill), and a `96`-CTA test ran in identical wall time (`3,327 us`) as `48` CTAs (holder clamps at `48` CTAs) so that arm was discarded immediately to prevent FLOP double-counting.

---

## Phase 5: Frozen Rule v3 (`v2_eval`) & Lean 4 Formal Proofs (`lean_v2`)

### Frozen Rule v3 Cohort Audit (`402` schemes, `FROZEN_RULE_V3_GATE: PASS`)
Frozen SHA-256 (`experiments/matmul4x4_obstruction/frozen_rule_v3.sha256`):
- `src/omsci_matmul4x4_v2_eval.om`: `0dfd909d1615aa004f7f31977f52c23f81ece71450689f9e483727e4e3b75c97`

| Cohort | `n` | `v3_local` | `v3_core3` | `false_flags` | `inv_cert` | `core3_rows` | `deg1_del` | `rk4_hist(3)` | `delta_rig` |
|---|---:|---:|---:|---:|---:|---|---|---|---|
| `[0] R48_AT47_FAMILY (1 fam)` | 332 | 0 | **332** | 0 | 0 | `3350–3575` | `66–103` | `38–47` | `4–14` |
| `[1] CTRL_STRASSEN_R49` | 1 | 0 | **0** | 0 | 0 | `3172` | `0` | `0` | `108` |
| `[3] CTRL_ZPLUS_R50` | 20 | 0 | **0** | 0 | 0 | `3163–3315` | `0` | `0–3` | `112–118` |
| `[4] PROBE_AT47_2PLUS_R49` | 5 | 0 | **5** | 0 | 0 | `3319–3593` | `68–103` | `40–47` | `16–25` |
| `[5] PROBE_STRASSEN_F2_R49` | 20 | 0 | **0** | 0 | 0 | `3205–3327` | `0` | `0` | `72–84` |
| `[6] STRESS_RELABELED_R48` | 20 | 0 | **20** | 0 | 0 | `3367–3566` | `67–101` | `40–45` | `4–11` |
| `[7] CLIFF_SPLIT_BLOCKED` | 2 | 0 | **2** | 0 | 0 | `3132–3197` | `145–215` | `47–50` | `244–260` |
| `[8] CLIFF_SPLIT_LIFTS` | 2 | 0 | **0** | 0 | 0 | `3083–3194` | `146–258` | `47–51` | `267–284` |

- Spot-checked certificates independently verified via `omsci_matmul4x4_local_checker`:
  - `[STRESS_RELABELED_R48[0]] rc=10 OUTCOME=BLOCKED rank=48 mod2_err=0 lam_wt=602 lam_T_J_errs=0 lam_T_r2=1`
  - `[PROBE_AT47_2PLUS_R49[0]] rc=10 OUTCOME=BLOCKED rank=49 mod2_err=0 lam_wt=678 lam_T_J_errs=0 lam_T_r2=1`

### Lean 4 Formal Verification (`proofs/Matmul4x4CliffAndCoreLaw.lean`)
Verified with Lean `4.32.2` (`/Users/drakestapleton/.local/bin/lean`), **`0 sorry`**, **`0 native_decide`**, standard core axioms only:
1. `unit_prop_col_deg1_exact` — `[propext, Quot.sound]`
2. `equiv_merge_col_deg2_exact` — `[propext, Quot.sound]`
3. `mod4_pm_aligned_flip_preserves_lift` — `[propext]`
4. `flip_cliff_forces_partial_sign_conflict` — `[propext]`
5. `disjoint_merge_preserves_lift_if_aligned` — `[propext]`
6. `merge_cliff_forces_sign_conflict` — `[propext]`
7. `neg_ctrl_deg2_drop_loses_unsat` — `[]` (no axioms)
8. `neg_ctrl_partial_sign_conflict_blocks_merge` — `[propext]`
