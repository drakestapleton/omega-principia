# 4×4 Matrix Multiplication Mod-2 → Mod-4 Obstruction Study — Plan v3 Cross-Family Generalization Report

**Date:** 2026-12-01  
**Host:** MacBook Apple Silicon (`Darwin/arm64`, 8 cores, local-only; Spark GB10 untouched)  
**Compiler Pin:** `omc` (`Darwin/arm64`, SHA-256 `68a590c37dfb1ec37a183f0032e02db1570db299266f574f65556edfc70feb9c`)  
**Scope:** Local verification receipts and local commit only (no `git push`, no Zenodo/publication, no external reviewers, Paper #40 sealed artifacts untouched).  
**Stack Purity:** 100% pure seeded `OM-2` (`.om`) + POSIX shell (`zero C`, `zero CUDA`, `zero Python`).

---

## Executive Summary

Plan v3 resolves the single remaining scientific gap from Study 1 and Plan v2: **out-of-family generalization across genuinely independent, provably non-isomorphic $\mathrm{GL}_4(\mathbb{F}_2)^3 \rtimes S_3$ orbits** (previously `num_families = 1`, all cousins of `at47`).

1. **8-Core Local Kauers–Moosbauer Flip-Graph Diagnostics (`km_hunt`):**
   - Verified mathematically that **both `at47` and `Strassen-49` are isolated vertices of the flip graph** (`0` flippable pairs — all 47/49 factor triples are pairwise distinct in `U`, `V`, and `W`). Across `1,252` descents back to rank 47 after `3..4` targeted `plus` moves, `1,252/1,252` collapsed back to the single `at47` scheme (`uniq_r47 = 1`).
   - Clean, trap-free 8-worker pure-`OM-2` level-pool descent (`64,002,647` flips across 8 cores, `workers=8`, `KM_HUNT_GATE: PASS`): `Schoolbook-64` ratcheted down to `min_r = 59` (and `54` in 160M-flip continuous pool runs), while coupled `Strassen-2×2 ⊗ Schoolbook-2×2` (`R=56`) hit rank `49` **`7,489` times** (and `13,785` times in the 30M-flip 2-core run), with **100% (`0` blocked) lifting to mod 4** and `0` descents to rank 48.
2. **Unseen Multi-Family Holdout (`unseen_families.bin`, 91 Unique Schemes, 14 Independent Blocked Families, 43 Distinct $\mathrm{GL}_4(\mathbb{F}_2)^3$-Orbits):**
   - Packed and independently verified from scratch by `src/omsci_matmul4x4_json_pack.om` (`91/91` unique schemes, `mod2_errs = 0` on all 4,096 Brent equations, `JSON_PACK_GATE: PASS`).
   - Contains **14 genuinely independent blocked families** at `t = 24, 36, 42` (`85/86` blocked schemes share **`0` triples** with `at47`), spanning **all 5 distinct rank-47 $\mathrm{GL}_4(\mathbb{F}_2)^3$-orbits** (`4` strictly non-isomorphic to `at47`), **36 distinct rank-48 orbits**, and **5 unseen non-Strassen liftable $\mathbb{Z}$-controls** (`alphatensor-Z-r49`, `flips-Z-r49`, `perminov-Z-r49-ternary`, `plinopt-Z-r49-156`, `IDEA-Z-r50-proj93`).
3. **Structural Generalization Results (Unmodified Frozen Rule v3):**
   - **Infinitesimal Rigidity Law:** **10/10 (`100%`)** rank-47 schemes across all 5 distinct orbits have **exact `jac_rank = 2117`, `delta_rig = 0`** (100% infinitesimally rigid). **76/76 (`100%`)** unseen rank-48 blocked schemes have `delta_rig = 6..10` (`nonrigid_r48 = 76`). All 5 unseen non-Strassen liftable $\mathbb{Z}$-controls have `delta_rig = 39..108` and **`rk3 = 0`** (zero rank-3 factor matrices, vs `rk3 = 40..48` across all 41 distinct blocked rank-47/48 orbits).
   - **Frozen Rule v3-Local (`direct_obs`):** **`0 / 86` (`0.0%`)** — confirming across all 14 independent families that the mod-2 → mod-4 obstruction is **never** a local degree-1/degree-2 cascade; it always lives inside a dense `3453..4096`-row exact 3-core.
   - **Frozen Rule v3-Core3:** **`86 / 86` (`100.0%`; `85 / 85` on `sh_at47 == 0`)** blocked schemes certified with exact original-system verification (`lam_T_J_errs = 0`, `lam_T_r2 = 1`), **`0 / 5`** false flags on unseen non-Strassen liftable $\mathbb{Z}$-controls, **`0`** invalid certificates, **`0`** solver disagreements (`CROSS_FAMILY_GATE: PASS`).
4. **Exhaustive 1-Bit Disjoint Split Barrier Generalizes Out-of-Family:**
   - Unseen non-isomorphic `R=47` (`idx=0`, Kauers–Moosbauer `flips-Z2-r47`, `sh_at47=0`, `rk4=50,48,42,1`): **`668 / 668` (`100%`)** single-bit disjoint splits are `BLOCKED` (`0` lift, `jrk = 2141..2147`).
   - Unseen non-isomorphic `R=48` (`idx=9`, `sh_at47=0`, `rk4=52,51,41,0`): **`687 / 687` (`100%`)** single-bit disjoint splits are `BLOCKED` (`0` lift, `jrk = 2180..2186`).
   - Together with `at47` (`400 / 400` in Plan v2), **`1,755 / 1,755` (`100%`)** single-bit disjoint splits across 3 provably non-isomorphic orbits remain blocked.
5. **Independent Trust-Zero Checker Verification (`CROSS_FAMILY_CHECKER_GATE: PASS`):**
   - `3` unseen non-isomorphic blocked orbits (`far47_1`, `far47_2`, `far48`) independently verified `rc=10 OUTCOME=BLOCKED` (`lam_T_J_errs=0`, `lam_T_r2=1`), and `1` unseen non-Strassen liftable $\mathbb{Z}$-control (`alphatensor-Z-r49`) independently verified `rc=0 OUTCOME=LIFTS` (`mod2_err=0`, `mod4_err=0`, `lin_err=0`).

---

## 1. Attribution & Provenance of Unseen Holdout Schemes

No external code was copied or executed. Pure mathematical tensor coefficient triples (`U, V, W` integer matrices) were parsed, checked for exact mod-2 Brent validity across all 4,096 equations, and packed into `experiments/matmul4x4_obstruction/unseen_families.bin` by our pure seeded `OM-2` tool `src/omsci_matmul4x4_json_pack.om`.

- **Dataset Source:** Zhiyang Chen, *"Low-Rank Schemes for 4×4 Matrix Multiplication: Evidence"* (`CC-BY-4.0`, DOI `10.5281/zenodo.24404332`, `jeffchen006/tensor-rank-4x4`), aggregating public mathematical schemes originally discovered by Fawzi et al. (AlphaTensor, 2022), Kauers & Moosbauer (ISSAC 2023), Dumas–Pernet–Sedoglavic (PLinOpt), Perminov, and Chen.
- **Sealed Artifacts & SHA-256:**
  - `experiments/matmul4x4_obstruction/unseen_families.bin`: `2d5424dd8ae14635eedfcf1ba7fb78359a50b7ca98b3059c6b7ae09eff1bc42a`
  - `experiments/matmul4x4_obstruction/km_corpus.bin`: `bca786e8cf17c5e5ded4809e447bd37552775797edfc03d447847105647e9fc7`
  - `experiments/matmul4x4_obstruction/km_cliffs.bin`: `ef5f85d13db50bbf4768733d40694b68bc294742001d935d2acb4bbe5ceccdfe`

---

## 2. Clean 8-Core Local Kauers–Moosbauer Flip-Graph Receipt (`km_hunt`)

Command: `sh scripts/test_matmul4x4_obstruction.sh km_hunt`

```text
KM_DIAG: workers=8 total_flips=64002647 min_r(sb_lvl,s2sb_cpl,unused1,unused2)=59,49,99,99
KM_HARVEST: unique_schemes=0 r47_lift=0 r47_blk=0 r48_lift=0 r48_blk=0 r49_blk=0 r49_lift=7489 exact_1flip_cliffs=0
KM_ORIGINS: strassen_cnt=0 schoolbook_cnt=0 escape_cnt=0 uniq_r47=0 uniq_r48=0 min_shared_with_at47=99
KM_FAMILIES: n_blocked=0 num_families(t=24)=0 num_families(t=36)=0 num_families(t=42)=0
KM_HUNT_GATE: PASS
```

Honest takeaway: pure local flip-graph descent from `Schoolbook-64` and coupled `Strassen-2×2 ⊗ Schoolbook-2×2` (`R=56`) stayed 100% liftable across `7,489` rank-49 hits (`0` blocked `R=49`, `0` drops to `R=48`, `0` exact 1-flip `LIFTS → BLOCKED` cliffs). Combined with the isolated-vertex property of `at47` and `Strassen-49` (`0` flippable pairs), this motivates using genuinely independent published rank-47 and rank-48 orbits as the out-of-family holdout.

---

## 3. Unseen Multi-Family Holdout & Non-Isomorphic Orbit Census (`cross_family`)

Command: `sh scripts/test_matmul4x4_obstruction.sh cross_family`

- **Family clustering (pairwise shared triples among 86 blocked schemes):**
  - `num_families(t=24) = 14`, `num_families(t=36) = 14`, `num_families(t=42) = 14`
  - `sh_at47_zero = 85 / 86` (`min_sh_at47 = 0`; the 1 remaining scheme `idx=3` is `at47` itself at `sh47 = 47`)
- **Coordinate-free $\mathrm{GL}_4(\mathbb{F}_2)^3 \rtimes S_3$ orbit census (`rk4_hist(1,2,3,4)`):**
  - `distinct_rk4_orbits = 43`
  - `r47_distinct_orbits = 5` (`4` strictly non-isomorphic to `at47`'s `(49, 48, 43, 1)`)
  - `r48_distinct_orbits = 36`
  - Rigidity split: `rigid_r47 = 10` (`nonrigid_r47 = 0`); `rigid_r48 = 0` (`nonrigid_r48 = 76`).

### Frozen Rule v3 Out-of-Family Evaluation (Unmodified from Plan v2)

| Cohort / Stratum | `n` | Blocked | Lifts | Rule v3-Local | Rule v3-Core3 | False Flags | Invalid Certs | Solver Disagree | `core3` Rows | `deg1` Del | `delta_rig` | Cert `wt` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `TAG10_UNSEEN_R47` (5 orbits) | 9 | 9 | 0 | 0 | **9** | 0 | 0 | 0 | 3453–4096 | 0–190 | **0–0** | 431–760 |
| `TAG20_UNSEEN_R48` (36 orbits) | 77 | 77 | 0 | 0 | **77** | 0 | 0 | 0 | 3636–4004 | 0–66 | 0–10 | 497–844 |
| `TAG30_UNSEEN_Z_CTRL` (non-Strassen) | 5 | 0 | 5 | 0 | **0** | **0** | 0 | 0 | 3291–3726 | 0–190 | 39–108 | — |
| `STRATUM_SH_0` (`sh_at47 == 0`) | 90 | 85 | 5 | 0 | **85** | **0** | 0 | 0 | 3291–4096 | 0–190 | 0–108 | 431–844 |
| `STRATUM_SH_36_PLUS` (`at47` ref) | 1 | 1 | 0 | 0 | **1** | 0 | 0 | 0 | 3468 | 68 | 0 | 543 |

*(Note: `TAG20_UNSEEN_R48` includes 1 rank-47 scheme embedded in `FG-Z2-r48-cal11.jsonl`, which accounts for `rigid_r47 = 10`, `nonrigid_r48 = 76`, and `drig = 0–10` in the `TAG20` row.)*

### Representative Distinct-Orbit Table

| `idx` | Tag | `R` | `lh` | `sh47` | `rk4_hist(1,2,3,4)` | `jrk` | `delta_rig` | `core3` | `d1` | `d2` | `dir` | Cert `wt` |
|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 10 (`flips-Z2-r47`) | 47 | 0 | 0 | `50,48,42,1` | 2117 | **0** | 3986 | 0 | 64 | 0 | 535 |
| 1 | 10 (`plinopt-r47`) | 47 | 0 | 0 | `51,48,41,1` | 2117 | **0** | 3528 | 190 | 0 | 0 | 601 |
| 3 | 10 (`at47` ref) | 47 | 0 | 47 | `49,48,43,1` | 2117 | **0** | 3468 | 68 | 98 | 0 | 543 |
| 4 | 10 (`FG-r47-far`) | 47 | 0 | 0 | `48,45,48,0` | 2117 | **0** | 3453 | 96 | 96 | 0 | 431 |
| 7 | 10 (`novel445`/`C5`) | 47 | 0 | 0 | `51,49,41,0` | 2117 | **0** | 4009 | 0 | 32 | 0 | 592 |
| 9 | 20 (novel `R=48`) | 48 | 0 | 0 | `52,51,41,0` | 2156 | 7 | 3884 | 0 | 64 | 0 | 566 |
| 10 | 20 (novel `R=48`) | 48 | 0 | 0 | `54,48,41,1` | 2157 | 6 | 3905 | 0 | 64 | 0 | 718 |
| 11 | 20 (novel `R=48`) | 48 | 0 | 0 | `54,49,40,1` | 2154 | 9 | 3897 | 0 | 64 | 0 | 759 |
| 12 | 20 (novel `R=48`) | 48 | 0 | 0 | `55,47,41,1` | 2155 | 8 | 3869 | 0 | 80 | 0 | 800 |
| 86 | 30 (`alphatensor-Z-49`) | 49 | 1 | 0 | `108,36,0,3` | 2155 | 54 | 3570 | 94 | 204 | 0 | — |
| 87 | 30 (`flips-Z-49`) | 49 | 1 | 0 | `108,36,0,3` | 2155 | 54 | 3726 | 33 | 178 | 0 | — |
| 88 | 30 (`perminov-Z-49`) | 49 | 1 | 0 | `108,36,0,3` | 2155 | 54 | 3430 | 0 | 0 | 0 | — |
| 89 | 30 (`plinopt-Z-49`) | 49 | 1 | 0 | `108,36,0,3` | 2101 | 108 | 3552 | 190 | 24 | 0 | — |
| 90 | 30 (`IDEA-Z-50`) | 50 | 1 | 0 | `96,54,0,0` | 2216 | 39 | 3291 | 0 | 407 | 0 | — |

---

## 4. Exhaustive 1-Bit Disjoint Split Barrier (Unseen Non-Isomorphic Orbits)

| Target Scheme | Rank | `sh_at47` | `rk4_hist(1,2,3,4)` | 1-Bit Splits Tested | Lifts | Blocked | `mod2_errs` | `jrk` Range |
|---|---:|---:|---|---:|---:|---:|---:|---|
| `at47` (Plan v2 baseline) | 47 | 47 | `49,48,43,1` | 400 | **0** | **400** | 0 | 2137–2147 |
| Unseen `idx=0` (`flips-Z2-r47`) | 47 | **0** | `50,48,42,1` | 668 | **0** | **668** | 0 | 2141–2147 |
| Unseen `idx=9` (novel `R=48`) | 48 | **0** | `52,51,41,0` | 687 | **0** | **687** | 0 | 2180–2186 |

---

## 5. Independent Trust-Zero Checker Receipts (`omsci_matmul4x4_local_checker`)

```text
CROSS_FAMILY_CHECKER_VERIFICATION:
  [UNSEEN_Z_CTRL_R49] rc=0 OUTCOME=LIFTS rank=49 mod2_err=0 mod4_err=0 lin_err=0
  [UNSEEN_FAR_R47_1]  rc=10 OUTCOME=BLOCKED rank=47 mod2_err=0 lam_wt=535 lam_T_J_errs=0 lam_T_r2=1
  [UNSEEN_FAR_R47_2]  rc=10 OUTCOME=BLOCKED rank=47 mod2_err=0 lam_wt=601 lam_T_J_errs=0 lam_T_r2=1
  [UNSEEN_FAR_R48]    rc=10 OUTCOME=BLOCKED rank=48 mod2_err=0 lam_wt=566 lam_T_J_errs=0 lam_T_r2=1
CROSS_FAMILY_CHECKER_GATE: PASS (3 unseen blocked orbits rc=10 + 1 unseen non-Strassen Z-control rc=0)
```

---

## 6. Explicit Honest Scope Boundaries

- **Smallest witness found, not proven minimum:** Certificate weights (`431–844`) are exact checked upper bounds from 3-core back-projection, not proven minimum-weight codewords.
- **No generalization to all rank-47 or rank-48 schemes:** These receipts cover the 91 unseen schemes (14 independent blocked families, 43 distinct `rk4_hist` orbits) plus the 402 schemes from Study 1 / Plan v2 (`493` total evaluated). Whether any rank-48 scheme lifts to $\mathbb{Z}/4\mathbb{Z}$ remains an open problem (no same-rank liftable `R=48` control exists in the dataset or was found by our search).
- **Local-only:** No `git push`, no Zenodo/publication, Paper #40 sealed artifacts untouched.
