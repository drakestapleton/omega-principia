# $4\times 4$ Matrix Multiplication: From Mod-4 Lift Obstruction to Structural Boundary

**Local Verification Receipt · 2026-12-01 · Pure Seeded `OM-2` + Lean 4.32.2**
**Scope:** Internal empirical and formal study (no push, no Zenodo/publication step, no external reviewer; Paper #40's sealed artifacts remain untouched).

---

## Executive Summary

**What this establishes:** Starting from the Fawzi et al. rank-47 $\mathbb{F}_2$ scheme (`at47`) and the 332 unique Moosbauer–Poole rank-48 deformations from Paper #40, I tested whether their failure to lift from $\mathbb{F}_2$ to $\mathbb{Z}/4\mathbb{Z}$ is caused by a **small, local, relabeling-invariant equation cluster** that can be detected directly from scheme coefficients without running the full $4{,}096 \times 48R$ Hensel solver.

**Bottom line (boundary documented, no overclaiming):**
1. **No simple local obstruction exists in the tested classes:**
   - **Rank-1 dual witnesses ($\alpha \otimes \beta \otimes \gamma$):** **0** found across a **100% exhaustive** search of all $65{,}535^3 \approx 2.81 \times 10^{14}$ triples (`skipped_hi_dim = 0`) on both `at47` and `r48_det`.
   - **Natural slices & matrix minors:** **0** obstructions on the 64 diagonal $T=1$ equations alone, **0** on $\mathrm{supp}(r_2)$ alone, and **0/64** on all $\binom{4}{3}^3 = 64$ $3\times 3\times 3$ matrix-minor sub-tensors (`729` equations each) of `at47`.
   - **Frozen coefficient-only local rules ($\le 1{,}000$-equation sub-boxes, $< 25\%$ of $4{,}096$):** Both Frozen Rule v1 (lowest-degree indices) and Frozen Rule v2 (highest-degree / highest-$r_2$ indices) returned **`0/357`** on blocked schemes (`357` `UNKNOWN`, never falsely claiming `LIFTS`) and **`0/41`** false flags on liftable controls (`0` invalid certificates).
2. **Smallest witness found (not proved optimal) is mesoscopic/near-global:**
   - Multi-pass mode-slice deletion + 40 rounds of ISD coset weight reduction shrank both `at47` (`wt=560` $\to$ **`wt=173`**) and `r48_det` (`wt=606` $\to$ **`wt=173`**) into a **`10×10×9` sub-box (`900` equations, 22% of 4,096)** containing a verified inclusion-minimal MUS (`is_MUS = 1`, `T1 = 8`, `T0 = 165`, `r2_1 = 19`, `r2_0 = 154`, full multilinear Tucker rank `tucker_ABC = (10, 10, 9)`, **`active_terms = 43/47` (`91.5%`)**, `active_cols = 419`, column-weight histogram `2:354, 4:60, 6:5, 8+:0`), independently verified `BLOCKED` by the standalone checker.
3. **The 332 Paper #40 rank-48 schemes are ONE single connected family (`num_families = 1`):**
   - Deterministic replay of all 18 worker trajectories shows `distinct_parent_r47 = 1` (all 332 descend directly from `at47`), `shared_with_at47 = 41..45` (mean `43.3`), and **100% of all 54,946 pairs** share $\ge 36/48$ identical rank-1 triples (`min = 36, max = 46`).
   - Under frozen neighborhood rules (`thresh = 36` and `thresh = 42`), **all 332 schemes merge into 1 connected family**. There is therefore **no independent multi-family holdout within the 332 Paper #40 schemes**.
   - Even `at47`'s exact unmodified `wt=173` witness transfers to only **`4/332`** close cousins (the 4 whose local flip pocket missed all 43 active terms) and **`0/20`** $S_4^3$-relabeled copies.
4. **No generalization beyond tested schemes:** These results describe only the tested schemes and their flip/plus neighborhoods; they do **not** establish that all rank-47 or rank-48 $4\times 4$ $\mathbb{F}_2$ schemes are obstructed or non-local.

---

## Step 1: Standalone Trust-Zero Checker Gate

- **Binary:** `src/omsci_matmul4x4_local_checker.om` (zero Gaussian elimination, zero solver code, zero embedded schemes; rebuilds all $4{,}096$ Brent equations and all $48R$ lift columns from `(U0, V0, W0)`).
- **Compiler Pin:** `omc` (`Darwin/arm64`) SHA-256 `68a590c37dfb1ec37a183f0032e02db1570db299266f574f65556edfc70feb9c`.

| Case | Input | Exit | Exact Outcome |
|---|---|---:|---|
| 0 | `at47` + $\lambda_{47}$ ($\mathrm{wt}=560$) | `10` | `OUTCOME=BLOCKED rank=47 mod2_err=0 lam_wt=560 lam_T_J_errs=0 lam_T_r2=1` |
| 1 | Strassen-squared ($R=49$) + mod-4 lift | `0` | `OUTCOME=LIFTS rank=49 mod2_err=0 mod4_err=0 lin_err=0` |
| 2 | Corrupt $\lambda_{47}$ (1-bit flip) | `20` | `OUTCOME=INVALID_INPUT reason=CERT_J_NONZERO lam_wt=561 lam_T_J_errs=5 lam_T_r2=1` |
| 3 | Corrupt $v \in \ker(J^T)$ with $v^T r_2 = 0$ | `20` | `OUTCOME=INVALID_INPUT reason=CERT_RESIDUAL_ZERO lam_wt=2 lam_T_J_errs=0 lam_T_r2=0` |
| 4 | Zero certificate $\lambda = 0$ | `20` | `OUTCOME=INVALID_INPUT reason=CERT_RESIDUAL_ZERO lam_wt=0 lam_T_J_errs=0 lam_T_r2=0` |
| 5 | Corrupt $W_0$ (mod-2 Brent fail) | `20` | `OUTCOME=INVALID_INPUT reason=MOD2_BRENT_FAIL mod2_err=16` |
| 6 | Corrupt $W_1$ (mod-4 lift fail) | `20` | `OUTCOME=INVALID_INPUT reason=MOD4_LIFT_FAIL mod4_err=16 lin_err=16` |
| 7 | Truncated malformed frame | `20` | `OUTCOME=INVALID_INPUT reason=MALFORMED_FRAME` |

---

## Step 2: Checked Two-Case Pilot (`at47` & `r48_det`)

| Metric | `at47` ($R=47$) | `r48_det` ($R=48$, +171 flips) |
|---|---:|---:|
| Shared rank-1 triples with `at47` | `47 / 47` | `45 / 47` |
| Exhaustive rank-1 witnesses ($\alpha \otimes \beta \otimes \gamma$) | `0` (`skipped_hi_dim=0`) | `0` (`skipped_hi_dim=0`) |
| Obstructed on 64 $T=1$ rows / $\mathrm{supp}(r_2)$ / 64 $3\times 3$ minors | `0 / 0 / 0` | `0 / 0 / —` |
| Multi-pass greedy sub-box | `10×10×9` (`900` eqs) | `10×10×9` (`900` eqs) |
| Initial $\to$ smallest witness found | `560 → 173` (`is_MUS=1`) | `606 → 173` (`is_MUS=1`) |
| Fingerprint `(T1, T0; r2_1, r2_0)` | `(8, 165; 19, 154)` | `(8, 165; 19, 154)` |
| Mode support / Tucker rank `ABC` | `(10, 10, 9)` / `(10, 10, 9)` | `(10, 10, 9)` / `(10, 10, 9)` |
| Active terms / active cols / col-wt `(2,4,6,8+)` | `43 / 419 / (354,60,5,0)` | `43 / 419 / (354,60,5,0)` |
| Standalone checker verdict on exported `.bin` | `BLOCKED (rc=10)` | `BLOCKED (rc=10)` |

---

## Step 3: Corpus Lineage, Family Graph & Matched-Rank Controls (`398` Schemes)

- **Corpus SHA-256 (`experiments/matmul4x4_obstruction/corpus.bin`):** `41238b0f6386f14d483fb804fac4379fb51db91d82f2d4913b488e2b391ec94a`
- **332 Rank-48 Family Graph (Frozen Rules):**
  - `unique = 332`, `distinct_parent_r47 = 1`, `shared_with_at47 = 41..45` (mean `43.3`).
  - Pairwise triple overlap across all `54,946` pairs: `min = 36`, `max = 46`, `pairs_ge36 = 54,946` (`100%`).
  - Connected families: `thresh=36 → 1 family (size 332)`, `thresh=42 → 1 family (size 332)`, `thresh=44 → 34 clusters (largest 246)`.

| Group | Description | Schemes | Families | Ground Truth (`LIFTS` / `BLOCKED`) | $\mathrm{rank}_{\mathbb{F}_2}(J)$ |
|---|---|---:|---:|---:|---:|
| `[0]` | `R48_AT47_FAMILY` (Paper #40 replay) | `332` | `1` | `0 / 332` | `2,149–2,159` |
| `[1]` | `CTRL_STRASSEN_R49` (canonical) | `1` | `1` | `1 / 0` | `2,101` |
| `[3]` | `CTRL_ZPLUS_R50` ($\mathbb{Z}/4\mathbb{Z}$ plus from Strassen) | `20` | `1` | `20 / 0` | `2,137–2,143` |
| `[4]` | `PROBE_AT47_2PLUS_R49` (double-plus + flips from `at47`) | `5` | `1` | `0 / 5` | `2,184–2,193` |
| `[5]` | `PROBE_STRASSEN_F2_R49` (Strassen $\to 50 \to 49$ $\mathbb{F}_2$ bridge) | `20` | `1` | `20 / 0` | `2,125–2,137` |
| `[6]` | `STRESS_RELABELED_R48` ($S_4^3$ index-relabeled copies) | `20` | `1` (relabeled) | `0 / 20` | `2,152–2,159` |

*Note:* Groups `[1]`, `[4]`, and `[5]` provide a matched-rank $R=49$ cohort containing **21 liftable** and **5 blocked** irreducible $R=49$ schemes.

---

## Steps 4 & 5: Frozen Local Rule Evaluation & Boundary Audit

- **Frozen Rule v1 (`src/omsci_matmul4x4_local_rule.om`, SHA-256 `49dfbb98ad56e1fafd9370607ee15f1e588a7103dc8817479f96d01b87fcdf3a`):** Lowest-degree $\le 1{,}000$-eq sub-boxes.
- **Frozen Rule v2 (`src/omsci_matmul4x4_local_rule_v2.om`, SHA-256 `3bd7102fa77b0b975606f00bbdbeba2db7c25038ef9bf0e9e3344c5de383ef12`):** Highest-degree & highest-$r_2$ $\le 1{,}000$-eq sub-boxes.

| Group | `n` | GT Blocked / Lifts | Rule v1 Valid / Miss / False-Flag | Rule v2 Valid / Miss / False-Flag | Unmodified `at47` `wt=173` Transfer |
|---|---:|---:|---:|---:|---:|
| `[0] R48_AT47_FAMILY` (`1` family) | `332` | `332 / 0` | `0 / 332 / 0` | `0 / 332 / 0` | `4 / 332` |
| `[1] CTRL_STRASSEN_R49` | `1` | `0 / 1` | `0 / 0 / 0` | `0 / 0 / 0` | `0 / 1` |
| `[3] CTRL_ZPLUS_R50` | `20` | `0 / 20` | `0 / 0 / 0` | `0 / 0 / 0` | `0 / 20` |
| `[4] PROBE_AT47_2PLUS_R49` | `5` | `5 / 0` | `0 / 5 / 0` | `0 / 5 / 0` | `0 / 5` |
| `[5] PROBE_STRASSEN_F2_R49` | `20` | `0 / 20` | `0 / 0 / 0` | `0 / 0 / 0` | `0 / 20` |
| `[6] STRESS_RELABELED_R48` | `20` | `20 / 0` | `0 / 20 / 0` | `0 / 20 / 0` | `0 / 20` |
| **Total** | **`398`** | **`357 / 41`** | **`0 / 357 / 0`** (`0` inv certs) | **`0 / 357 / 0`** (`0` inv certs) | **`4 / 398`** |

---

## Step 6: Lean 4 Verification (`proofs/Matmul4x4LocalObstruction.lean`)

Verified locally with Lean `4.32.2` (`lean proofs/Matmul4x4LocalObstruction.lean`, `exit 0`, `0` warnings, `0 sorry`, `0 native_decide`, standard core axioms only):

| Theorem | Axioms | Role |
|---|---|---|
| `r2_eq_half_floor_mod2` | `[propext, Quot.sound]` | Links $((T - S_0)/2) \bmod 2 = \lfloor S_0/2 \rfloor \bmod 2$ |
| `half_floor_eq_binom2_mod2` | `[propext, Quot.sound]` | Links $\lfloor S_0/2 \rfloor \bmod 2 = \binom{S_0}{2} \bmod 2$ (pairwise overlaps) |
| `rank1_two_even_factors_mod4` | `[propext, Quot.sound]` | $\ge 2$ even factors $\implies P Q S \equiv 0 \pmod 4$ |
| `rank1_dual_obstruction_mod4` | `[propext, Quot.sound]` | Soundness of exhaustive rank-1 criterion |
| `local_subbox_obstruction_sound` | `[propext, Quot.sound]` | Soundness of zero-extended bounded-support sub-box certificates |
| `neg_ctrl_one_even_factor_insufficient` | `[]` | Broken-model control: 1 even factor allows $2 \pmod 4$ |
| `neg_ctrl_local_even_residual_admits_lift` | `[propext, Classical.choice, Quot.sound]` | Broken-model control: local $\lambda^T r_2 = 0$ admits a lift |

---

## Reproducibility Commands

```sh
sh scripts/test_matmul4x4_obstruction.sh all
```
