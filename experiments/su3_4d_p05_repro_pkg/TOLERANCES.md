# Numerical Tolerances & Verification Gates (`P05` Test 1 Reproducibility Package)

This document defines the exact verification gates and acceptable numerical tolerances for reproducing Stages 1–3 of the 4D $SU(3)$ `P05` scalar glueball probe lineage, grounded directly in the pinned pure seeded `OM-2` sources (`src/*.om`) and repository audit baselines.

---

## 1. Same-Architecture `OM-2` Deterministic Replay (Strict Byte-Exact)

When compiled with an allowlisted pinned `omc` compiler (`dbc6fed8c` 3-platform fixpoint or verified local `eaa0563de`) and executed on IEEE-754 `f64` hardware (`aarch64` Darwin / `aarch64` Linux / `x86_64` Linux), all outputs use fixed decimal formatters (`pF64_9`, `pF64_6`, `pF64_4`) and deterministic arithmetic.

**Required agreement against `expected/`:** **Exact byte-for-byte match (`diff -u` = 0 bytes, exit code `0`)** on every reference file:

| Stage | Replayed Output File | Expected Reference File | Required Diff |
|---|---|---|---|
| Stage 1 (Haar $\beta=0, L=8$) | `build/out/haar_b0_L8/discovery_select.txt` | `expected/haar_b0_L8/discovery_select.txt` | `0` bytes |
| Stage 1 ($\beta=5.85, L=12$ Discovery) | `build/out/su3_b585_L12/discovery_select.txt` | `expected/su3_b585_L12/discovery_select.txt` | `0` bytes |
| Stage 1 (Freeze SHA-256) | `build/out/su3_b585_L12/freeze_sha256.txt` | `expected/su3_b585_L12/freeze_sha256.txt` | `0` bytes |
| Stage 1 ($\beta=5.85, L=12$ Holdout) | `build/out/su3_b585_L12/holdout_eval_P03_vs_P05.txt` | `expected/su3_b585_L12/holdout_eval_P03_vs_P05.txt` | `0` bytes |
| Stage 2 ($\beta=5.85, L=12$, `16x200`) | `build/out/b585_L12/summary_16x200.txt` | `expected/b585_L12/summary_16x200.txt` | `0` bytes |
| Stage 3 ($\beta=6.00, L=16$, `16x120`) | `build/out/b600_L16/summary_b600_16x120.txt` | `expected/b600_L16/summary_b600_16x120.txt` | `0` bytes |

---

## 2. Cross-Implementation / Cross-Architecture Numerical Tolerances

When cross-checking the Stage 1–3 analysis tables using an independent external implementation (e.g., Python/NumPy oracle) or a different host architecture with minor `fma`/transcendental rounding differences, acceptable absolute deviations are bounded as follows:

| Quantity | Max Absolute Tolerance | Grounding / Rationale |
|---|---|---|
| Lattice effective mass `a*m`, `SE`, and paired `delta_am` | `<= 3e-5` | Covers `pF64_4` (`5e-5` half-ULP at 4 decimals) / `pF64_6` rounding plus golden-section $\cosh$ solver convergence (`48` steps on `[0.01, 4.00]`) |
| `r0`-scaled columns (`r0*d_m`, `r0_CIlo`, `r0_CIhi` with $r_0/a = 5.368$) | `<= 3e-4` | Covers $5.368 \times 3\times 10^{-5} \approx 1.61\times 10^{-4}$ plus 4-decimal `pF64_4` formatting rounding |
| Paired `z_pair` (`delta_am / SE_pair`) | `<= 6e-4` | Covers ratio sensitivity from `delta_am` and `SE_pair` rounding + `pF64_4` formatting |
| Connected correlators $C_p(\tau)$, jackknife $\mathrm{SE}_p(\tau)$, and eigenvalues | `<= 2e-5` | Covers IEEE-754 summation order across $K$ chains and `pF64_9` / `pF64_6` formatting |

---

## 3. Engine Self-Test Tolerances (Exact Source Thresholds)

`sh verify_repro.sh` executes the `self-test` suite of all three compiled `OM-2` gauge engines before replaying any data. Every threshold below is enforced directly inside the pinned `.om` sources:

| Self-Test Check | Stage 1 (`su3_multiprobe_time_sep.om`) | Stage 2 (`su3_frozen_p03_p05.om`) | Stage 3 (`su3_b600_L16_matched.om`) |
|---|---|---|---|
| $SU(3)$ link unitarity `unit_err` | `<= 1e-9` (line 1352) | `<= 1e-9` (line 1278) | `<= 1e-9` (line 1337) |
| Exact temporal locality `temporal_loc` | `<= 1e-14` (line 1339) | `<= 1e-14` (lines 1263, 1266) | `<= 1e-14` (lines 1319, 1322, 1325) |
| $\beta=0$ Haar spatial plaquette `|mean_p3|` | `<= 0.04` (line 1380) | `<= 0.04` (line 1306) | `<= 0.04` (line 1365) |
| Spatial APE gauge invariance `gauge_inv` | `<= 1e-8` (line 1309, all 8 probes $R=1..3$) | `<= 1e-8` (line 1239, `P03` & `P05`) | **`<= 1e-9`** (line 1294, $R=1,2,4$, `nApe=10,17`) |
