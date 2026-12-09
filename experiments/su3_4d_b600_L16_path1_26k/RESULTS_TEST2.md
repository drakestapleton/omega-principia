# Test 2 Results: Fresh 26,000-Config Validation of `P05` vs. `B1` & `B2` at $\beta = 6.00, L = 16$

- **Verdict:** **`TEST2_VERDICT = WIN`** (`PREGATE_STATUS = PASS`)
- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`)
- **Date Completed (UTC):** `2026-12-09`
- **Pre-Registration Anchor:** `PREREGISTRATION_TEST2.md` (SHA-256 `04d78bf24959f08dd3b4e3226a93ff34f7820a73a0aeffbfe59f94cc718e50f4`), committed and publicly tagged **prior** to execution at commit `d3bb2c9f689ca35a25472c5e8d14d649fa811645` (`prereg-p05-test2-20261209-v2`, `2026-12-09T11:05:03Z`).
- **Execution Provenance (Disjoint Seed Block & Artifact Isolation):** Because a concurrent run (`su3-path1-26k`, Paper #575, commit `f08a9b6d`) used seeds `20269000..20269025` and pinned its root `src/su3_path1_*.om` and `raw_logs/SHA256SUMS.txt` under `SHA256SUMS.txt` for Zenodo `10.5281/zenodo.25011364`, this Test 2 validation executed our pre-registered **Provenance Guard** (`PREREGISTRATION_TEST2.md` §1.1), generated an independent, completely disjoint `26,000`-configuration batch (`26 × 1,000`) using seeds **`20269100..20269125`** (13 even `HOT` + 13 odd `COLD`) on DGX Spark's 48-SM Blackwell GB10 (`su3_path1_gb10_vfio.om`, VFIO v6, zero C / zero CUDA / zero `nvidia.ko`), and isolates all Test 2 sources (`test2/src/su3_path1_{analyze,cpu_ref16,gb10_vfio}.om`, byte-identical to tag `prereg-p05-test2-20261209-v2` at `d3bb2c9f`), disjoint logs (`test2/raw_logs/chain_{0..25}.txt`), and summaries under `experiments/su3_4d_b600_L16_path1_26k/test2/` so Paper #575's `main` files remain untouched.

---

## Plain-English Takeaway

Think of measuring a heavy particle's cleanest signal at short distances like listening for a low bass note right after plucking a string: a tiny `1×1` or `2×2` probe (`B1`, `B2`) picks up lots of high-pitched overtones (excited states), making the signal drop too fast at early times (`0.093–0.279 fm`). Across **`26,000` fresh, independently seeded 4D $SU(3)$ configurations** at $\beta = 6.00, L = 16$, our larger `4×4`, `17`-step spatially smoothed probe **`P5` (`P05_R4`) cleanly beats BOTH baselines (`B1` at $10.3\sigma$, `B2` at $14.3\sigma$)** in the pre-registered early-time window `fit_[1..3]` (`0.093–0.279 fm`) and passes every single pre-gate (`N = 26,000`, unitarity $\le 8.1\times 10^{-7}$, hot/cold parity $z = 0.37$, Madras–Sokal drift $z = 1.72$, Arvesen independent-pair null $z \le 1.37$, and `XID_DELTA = 0`). At longer distances ($\tau \ge 5$, $\ge 0.466\ \mathrm{fm}$), all three probes are resolved out to $\tau = 8$ (`0.745 fm`) and converge onto the same slower asymptotic rate—confirming `P5` suppresses early excited-state contamination without distorting the underlying physics.

> **Explicit Scope Statement:** A **`WIN`** verdict supports `P05` (`P5`) as a superior early-time spatial measurement probe relative to `B1` and `B2` on this finer $\beta = 6.00, L = 16$ lattice, while leaving the **continuum Yang–Mills mass-gap question explicitly OPEN**.

---

## 1. Pre-Gates & Ensemble Audit (`N = 26,000`, Seeds `20269100..20269125`)

| Pre-Gate Check | Threshold | Measured Value | Status |
|---|---|---|---|
| Complete sample & balance | `K = 26`, `N = 26,000` (`13 HOT / 13 COLD`) | `K = 26`, `N = 26,000` (`13 HOT / 13 COLD`) | **PASS** |
| Average spatial plaquette $P_3$ | Reference `~0.59367` | `0.593678 +/- 0.000005` | **PASS** |
| GPU link unitarity (`max_unit_err`) | `<= 5e-5` | `0.000001` (exact max `8.11e-7`) | **PASS** |
| `HOT_VS_COLD` parity (`\|z\|`) | `<= 3.0` | `0.374455` (`P3_hot=0.593676`, `P3_cold=0.593680`) | **PASS** |
| Madras–Sokal autocorrelation-corrected drift (`max\|z_drift_corr\|`) | `<= 4.0` | `1.7226` (`max_tau_int = 0.9412`, naive `max_therm_z = 1.5525`) | **PASS** |
| Arvesen U-statistic independent-pair null (`max\|z_indep\|`) | `<= 4.0` across 325 pairs | `B1=1.0263`, `B2=1.1586`, `P5=1.3703` | **PASS** |
| Early resolution & positivity (`tau=1..3`, all 26 JK replicates) | `RESOLVED_TAU_MAX >= 3`, `0` nonpositive replicates | `B1=8`, `B2=8`, `P5=8`; `0/26` failed replicates | **PASS** |

**`PREGATE_STATUS = PASS`**

---

## 2. Primary Narrow Early-Time Verdict (`fit_[1..3]`, `0.093–0.279 fm`) & Early Sensitivity

All paired comparisons use leave-one-chain-out jackknife with fixed full-sample inverse-variance weights ($w_p(\tau) = 1/\mathrm{SE}_{p,\mathrm{full}}(\tau)^2$) and Student-$t_{25, 0.975} = 2.059539$ ($r_0/a = 5.368$, $a = 0.09314\ \mathrm{fm}$, $\Delta m = m_{\mathrm{base}} - m_{\mathrm{P5}} > 0 \implies \mathrm{P5}$ slower).

### 2.1 Primary & Sensitivity Window Summary

| Comparison | Window | $a m_{\mathrm{base}} \pm \mathrm{SE}$ | $a m_{\mathrm{P5}} \pm \mathrm{SE}$ | $\Delta(am) \pm \mathrm{SE}_{\mathrm{pair}}$ | $z_{\mathrm{pair}}$ | `CI95` ($a m$) | $r_0 \Delta m$ | `r0_CI95` |
|---|---|---|---|---|---|---|---|---|
| **`B1` vs `P5`** | **`fit_[1..3]` (PRIMARY)** | `0.791521 +/- 0.008842` | `0.719562 +/- 0.008800` | `+0.071959 +/- 0.007003` | **`10.2749`** | `[0.057535, 0.086383]` | **`+0.3863`** | **`[0.3088, 0.4637]`** |
| **`B2` vs `P5`** | **`fit_[1..3]` (PRIMARY)** | `0.782104 +/- 0.008933` | `0.719562 +/- 0.008800` | `+0.062542 +/- 0.004367` | **`14.3219`** | `[0.053548, 0.071536]` | **`+0.3357`** | **`[0.2874, 0.3840]`** |
| `B1` vs `P5` | `fit_[1..4]` (sensitivity) | `0.789459 +/- 0.009979` | `0.722131 +/- 0.010109` | `+0.067328 +/- 0.006613` | `10.1815` | `[0.053709, 0.080947]` | `+0.3614` | `[0.2883, 0.4345]` |
| `B2` vs `P5` | `fit_[1..4]` (sensitivity) | `0.780955 +/- 0.010351` | `0.722131 +/- 0.010109` | `+0.058824 +/- 0.004600` | `12.7868` | `[0.049349, 0.068299]` | `+0.3158` | `[0.2649, 0.3666]` |

### 2.2 Early Step-Wise Effective Masses (`step_0->1` .. `step_3->4`) & Split-Half Repeatability

- **`B1` vs `P5` steps:** `step_0->1` `r0*d_m = 1.4475 [1.4067, 1.4884]` ($z=73.04$); `step_1->2` `0.4534 [0.3847, 0.5222]` ($z=13.59$); `step_2->3` `0.2175 [0.0436, 0.3914]` ($z=2.58$); `step_3->4` `0.1587 [-0.1396, 0.4569]` ($z=1.10$).
- **`B2` vs `P5` steps:** `step_0->1` `r0*d_m = 0.7049 [0.6768, 0.7330]` ($z=51.62$); `step_1->2` `0.4035 [0.3499, 0.4570]` ($z=15.52$); `step_2->3` `0.1783 [0.0863, 0.2703]` ($z=3.99$); `step_3->4` `0.1935 [0.0124, 0.3746]` ($z=2.20$).
- **Split-half repeatability (`K/2 = 13` vs `13` on `fit_[1..3]`):**
  - `B1 vs P5`: `SPLIT_A = +0.078780 +/- 0.009142`, `SPLIT_B = +0.064979 +/- 0.010724`
  - `B2 vs P5`: `SPLIT_A = +0.067727 +/- 0.005934`, `SPLIT_B = +0.057215 +/- 0.006407`
- **Primary Decision Rule Result:** Both `r0_CI95_lo(B1 - P5) = +0.3088 > 0.0` AND `r0_CI95_lo(B2 - P5) = +0.2874 > 0.0` with all pre-gates passing $\implies$ **`TEST2_VERDICT = WIN`**.

---

## 3. Strictly Separated Longer-Distance Analysis ($\tau \ge 5$, $\ge 0.466\ \mathrm{fm}$)

*(Per `PREREGISTRATION_TEST2.md` §2, all separations and windows touching $\tau \ge 5$ are evaluated in this separate section and **do NOT alter** the primary early-time verdict.)*

### 3.1 Signal Resolution Horizon (`RESOLVED_TAU_MAX B1=8 B2=8 P5=8`)

| $\tau$ | Distance ($\mathrm{fm}$) | $C_{\mathrm{B1}} \pm \mathrm{SE}$ | $\mathrm{SNR}_{\mathrm{B1}}$ | $C_{\mathrm{B2}} \pm \mathrm{SE}$ | $\mathrm{SNR}_{\mathrm{B2}}$ | $C_{\mathrm{P5}} \pm \mathrm{SE}$ | $\mathrm{SNR}_{\mathrm{P5}}$ |
|---|---|---|---|---|---|---|---|
| `5` | `0.466` | `0.000000001 +/- 0.000000000` | `10.2283` | `0.000000131 +/- 0.000000012` | `10.8163` | `0.000009311 +/- 0.000000883` | `10.5486` |
| `6` | `0.559` | `0.000000000 +/- 0.000000000` | `5.2141` | `0.000000077 +/- 0.000000012` | `6.3117` | `0.000005106 +/- 0.000000868` | `5.8843` |
| `7` | `0.652` | `0.000000000 +/- 0.000000000` | `3.4192` | `0.000000052 +/- 0.000000016` | `3.3165` | `0.000003108 +/- 0.000001091` | `2.8490` |
| `8` | `0.745` | `0.000000000 +/- 0.000000000` | `2.3733` | `0.000000046 +/- 0.000000017` | `2.7299` | `0.000002562 +/- 0.000001079` | `2.3753` |

### 3.2 Longer-Distance Paired Decay Rates (`0.466–0.745 fm`, `0/26` Nonpositive Replicates)

| Comparison | Window | $a m_{\mathrm{base}} \pm \mathrm{SE}$ | $a m_{\mathrm{P5}} \pm \mathrm{SE}$ | $\Delta(am) \pm \mathrm{SE}_{\mathrm{pair}}$ | $z_{\mathrm{pair}}$ | `r0*d_m` | `r0_CI95` |
|---|---|---|---|---|---|---|---|
| `B1` vs `P5` | `step_4->5` | `0.632637 +/- 0.065002` | `0.653490 +/- 0.053101` | `-0.020852 +/- 0.037351` | `-0.5583` | `-0.1119` | `[-0.5249, 0.3010]` |
| `B1` vs `P5` | `fit_[3..5]` | `0.729493 +/- 0.043675` | `0.719684 +/- 0.035765` | `+0.009809 +/- 0.017764` | `+0.5522` | `+0.0527` | `[-0.1437, 0.2490]` |
| `B1` vs `P5` | `fit_[4..6]` | `0.630100 +/- 0.068216` | `0.653020 +/- 0.059451` | `-0.022920 +/- 0.039494` | `-0.5803` | `-0.1230` | `[-0.5597, 0.3136]` |
| `B1` vs `P5` | `fit_[5..7]` | `0.588428 +/- 0.117320` | `0.655218 +/- 0.115550` | `-0.066789 +/- 0.062480` | `-1.0690` | `-0.3585` | `[-1.0493, 0.3322]` |
| `B1` vs `P5` | `fit_[4..8]` | `0.613539 +/- 0.079564` | `0.654053 +/- 0.074553` | `-0.040514 +/- 0.037246` | `-1.0878` | `-0.2175` | `[-0.6293, 0.1943]` |
| `B2` vs `P5` | `step_4->5` | `0.660621 +/- 0.057164` | `0.653490 +/- 0.053101` | `+0.007131 +/- 0.029329` | `+0.2431` | `+0.0383` | `[-0.2860, 0.3625]` |
| `B2` vs `P5` | `fit_[3..5]` | `0.745211 +/- 0.037074` | `0.719684 +/- 0.035765` | `+0.025527 +/- 0.015425` | `+1.6549` | `+0.1370` | `[-0.0335, 0.3076]` |
| `B2` vs `P5` | `fit_[4..6]` | `0.637045 +/- 0.056860` | `0.653020 +/- 0.059451` | `-0.015975 +/- 0.027770` | `-0.5753` | `-0.0858` | `[-0.3928, 0.2213]` |
| `B2` vs `P5` | `fit_[5..7]` | `0.586386 +/- 0.110482` | `0.655218 +/- 0.115550` | `-0.068831 +/- 0.058921` | `-1.1682` | `-0.3695` | `[-1.0209, 0.2819]` |
| `B2` vs `P5` | `fit_[4..8]` | `0.620767 +/- 0.069660` | `0.654053 +/- 0.074553` | `-0.033286 +/- 0.034170` | `-0.9741` | `-0.1787` | `[-0.5564, 0.1991]` |

---

## 4. Section 5 CPU-vs-GPU Parity Gate, Telemetry & Oracle Verification

- **Section 5 $16^4$ CPU-vs-GPU Parity Gate (`test2/section5_gate.txt`):** **`SECTION5_GATE_PASS scope=FULL_WORKLOAD_GPU_PASS`** (`workload_kind=full_workload`, `payload_bytes=18874368`, `XID_DELTA=0`, all 10 checks far tighter than tolerances):
  - `S5_P3_16x4`: `abs = 6.0e-9`, `rel = 1.02e-8` (limit `<= 2e-5` / `<= 5e-5`)
  - `S5_STAPLES_K1`: `max_abs = 8.089e-7` (limit `<= 5e-5`)
  - `S5_OR_K3`: `max_abs = 8.769e-7` (limit `<= 5e-5`)
  - `S5_APE10_K4`: `max_abs = 3.278e-7` (limit `<= 2e-4`)
  - `S5_B1_SLICES` & `S5_B2_SLICES`: `max_abs = 2.526e-7` (`rel=2.538e-7`) & `4.950e-7` (`rel=5.202e-7`) (limit `<= 5e-5` / `<= 1e-4`)
  - `S5_APE17_K4`: `max_abs = 4.447e-7` (limit `<= 5e-4`)
  - `S5_P5_SLICES`: `max_abs = 7.574e-7` (`rel=1.0418e-6`) (limit `<= 1e-4` / `<= 5e-4`)
  - `S5_HB_B600_6x4`: `mean = 0.594358 +/- 0.000416`; `S5_HB_B600_16x4`: `mean = 0.593826 +/- 0.000103`
  - `S5_INVARIANTS`: `unit16 = 7.331e-7`, `gauge_inv = 1.67e-8`, `temporal_loc = 0.0000000000`
- **GPU Hardware Health (`test2/gpu_telemetry_test2.txt`):**
  - `PID_PRE = 201107`, `PID_POST = 201107`, `NVIDIA_MODS = 0`, `DMESG_BASE = 0`, `DMESG_AFTER = 0`, **`XID_DELTA = 0`**, `POST_TEST_VEC_RC = 0`, `RUN_RC = 0`, `chains_ok = 26/26`.
- **Replay & Independent Python Oracle Parity (`test2/summary_path1_26x1000.txt`):**
  - `sh scripts/run_su3_path1_replay.sh` (defaults to `test2/src` and `test2/raw_logs`): **`PATH1_REPLAY_OK`**
  - `scripts/verify_path1_oracle.py`: **`ORACLE_OK L=16 K=26 total_cfgs=26000 P3=0.593678+/-0.000005 max|z_drift_corr|=1.7226 PREGATE_STATUS=PASS TEST2_VERDICT=WIN PARITY=EXACT`** (all lattice `a*m`/`SE`/`delta_am` within `<= 3e-5`, `r0`-scaled within `<= 3e-4`, `z_pair` within `<= 6e-4`).
