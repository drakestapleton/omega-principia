# Path 1: Frozen `B2` vs. `P5` Late-Window Rate Test at $\beta = 6.00, L = 16$ (`N = 26,000`)

**What this unlocks:** Before this run, our finest-lattice (`a = 0.09314 fm`) `B2` vs. `P5` comparison at `N = 1,920` configurations lost signal before `0.559 fm` ($\tau = 6$). Scaling to `N = 26,000` independent configurations on the live 48-SM Blackwell GB10 GPU (100% pure seeded `OM-2`, zero C/GCC/CUDA/`nvidia.ko`) resolves **both** frozen probes cleanly at `0.559 fm` (`SNR_B2(6) = 6.04`, `SNR_P5(6) = 7.00`, `0/26` failed jackknife replicates) and shows that `P5`'s strong early-time excited-state suppression (`Delta(r_0 m) = +0.3038`, `z = +11.33` on `[0.093, 0.373] fm`) has converged onto the same late-window rate as `B2` (`Delta(r_0 m) = -0.0356`, `z = -0.25` on `[0.373, 0.559] fm`). Under our strictly frozen `±0.25` equivalence margin, the 95% confidence interval `[-0.3231, +0.2520]` straddles the margin, so `EQUIVALENCE_VERDICT` is honestly reported as `EQUIVALENCE_INCONCLUSIVE`.

- **Preregistration:** [PREREGISTRATION.md](PREREGISTRATION.md) (frozen SHA-256 `fd47a167a408a564d0227f48c5cbb9e0cd3476f8de6c67dd6d4934e775f31d14`, unmodified).
- **Execution Hardware:** Live 48-SM NVIDIA GB10 (`SM121`) over Linux `vfio-pci` + ARM SMMUv3 (`omega-vfio-compute-32g-v6`, `PID_PRE = PID_POST = 201107`, `RUN_RC = 0`, `POST_TEST_VEC_RC = 0`, `NVIDIA_MODS = 0`, `XID_DELTA = 0`).

---

## 1. Predeclared Final Verdicts (`N = 26,000`, Late Window `[0.373, 0.559] fm`, $\tau \in \{4, 5, 6\}$)

| Predeclared Gate / Verdict | Checkpoint (`N = 20,000`, `K = 20`) | Final (`N = 26,000`, `K = 26`) |
|---|---|---|
| `LATE_FIT_STATUS` | `ALL_POSITIVE` (`0/20` failed) | `ALL_POSITIVE` (`0/26` failed) |
| `VISIBILITY_VERDICT` (`0.559 fm`, $\tau = 6$) | `BOTH_VISIBLE_AT_0559FM` (`SNR 5.16 / 5.74`) | **`BOTH_VISIBLE_AT_0559FM`** (`SNR 6.04 / 7.00`) |
| `EQUIVALENCE_VERDICT` (margin `±0.25` in $r_0 m$) | `EQUIVALENCE_INCONCLUSIVE` (`[-0.4290, +0.2491]`) | **`EQUIVALENCE_INCONCLUSIVE`** (`[-0.3231, +0.2520]`) |
| `DIRECTION_VERDICT` | `NO_RESOLVED_DIRECTION` (`z = -0.5551`) | **`NO_RESOLVED_DIRECTION`** (`z = -0.2547`) |
| `INDEP_NULL_GATE` (Arvesen `max |z| <= 4.0`) | `PASS` (`max |z| = 1.2360`, `190` pairs) | **`PASS`** (`max |z| = 1.1159`, `325` pairs) |

---

## 2. Ensemble Health, Thermalization & Madras–Sokal Drift Audit

| Metric | Checkpoint (`K = 20`, `20,000` cfgs) | Final (`K = 26`, `26,000` cfgs) |
|---|---|---|
| Mean spatial plaquette `P3` | `0.593688 +/- 0.000005` | `0.593684 +/- 0.000004` |
| `HOT` vs `COLD` (`13/13` balance) | `0.593695` vs `0.593680` (`z = 1.4877`) | `0.593690` vs `0.593678` (`z = 1.4676`) |
| Half-split thermalization (`|z| <= 3`) | `20/20` (`max |z| = 2.2634`) | `26/26` (`max |z| = 2.2634`) |
| Lag-1 autocorrelation `mean rho1` | `0.1270` | `0.1230` |
| Madras–Sokal `tau_int(P3)` (mean / max) | `0.7070` / `0.8759` | `0.6965` / `0.8759` |
| Max SU(3) unitarity error (`16^4` links) | `8.01e-7` (`<= 5e-5`) | `8.01e-7` (`<= 5e-5`) |

---

## 3. Paired `B2` vs. `P5` Decay-Rate Scorecard (`N = 26,000`, `t_{25, 0.975} = 2.059539`)

| Physical Window | Lattice $\tau$ | $a m_{\mathrm{B2}}$ | $a m_{\mathrm{P5}}$ | $\Delta(a m)$ | $z_{\mathrm{pair}}$ | $\Delta(r_0 m)$ | 95% CI in $r_0 m$ |
|---|---|---|---|---|---|---|---|
| Common early `[0.093, 0.373] fm` (`FRESH`) | `1..4` | `0.7441 ± 0.0115` | `0.6875 ± 0.0106` | `+0.0566 ± 0.0050` | `+11.33` | `+0.3038` | `[+0.2486, +0.3591]` |
| Interior early `[0.186, 0.373] fm` (`FRESH`) | `2..4` | `0.7000 ± 0.0181` | `0.6694 ± 0.0136` | `+0.0306 ± 0.0088` | `+3.49` | `+0.1641` | `[+0.0672, +0.2611]` |
| Mid-late `[0.279, 0.559] fm` | `3..6` | `0.6410 ± 0.0366` | `0.6334 ± 0.0287` | `+0.0076 ± 0.0163` | `+0.47` | `+0.0409` | `[-0.1398, +0.2216]` |
| **Primary late `[0.373, 0.559] fm` (`FRESH`)** | **`4..6`** | **`0.5957 ± 0.0604`** | **`0.6023 ± 0.0498`** | **`-0.0066 ± 0.0260`** | **`-0.25`** | **`-0.0356`** | **`[-0.3231, +0.2520]`** |

---

## 4. Section 5 Pre-Production CPU-vs-GPU Validation Gate (`16^4` Identical Field)

Every pre-production gate check in [PREREGISTRATION.md](PREREGISTRATION.md) Section 5 passed on live 48-SM GB10 silicon before any production chain was started (`raw_logs/section5_gate.log`):

| Check | Measured | Pre-Declared Tolerance | Status |
|---|---|---|---|
| Raw spatial plaquette `P3` (`16^4`) | `abs = 6.0e-9`, `rel = 1.02e-8` | `abs <= 2e-5`, `rel <= 5e-5` | PASS |
| Checkerboard 6-staples (`k1`) | `max_abs = 8.089e-7` | `<= 5e-5` | PASS |
| Deterministic Cabibbo–Marinari OR (`k3`) | `max_abs = 8.769e-7` | `<= 5e-5` | PASS |
| 10-step spatial APE links (`k4`, `16^4`) | `max_abs = 3.278e-7` | `<= 2e-4` | PASS |
| `B1` (`R=1`) slices (`nApe=10`) | `abs = 2.526e-7`, `rel = 2.538e-7` | `abs <= 5e-5`, `rel <= 1e-4` | PASS |
| `B2` (`R=2`) slices (`nApe=10`) | `abs = 4.950e-7`, `rel = 5.202e-7` | `abs <= 5e-5`, `rel <= 1e-4` | PASS |
| 17-step spatial APE links (`k4`, `16^4`) | `max_abs = 4.447e-7` | `<= 5e-4` | PASS |
| `P5` (`R=4`) slices (`nApe=17`) | `abs = 7.574e-7`, `rel = 1.042e-6` | `abs <= 1e-4`, `rel <= 5e-4` | PASS |
| HB thermalization `6^4` ($\beta=6.00$) | GPU `0.595199 ± 0.000446` vs CPU `0.595655 ± 0.000471` (`z = 0.70`) | within `2σ` | PASS |
| HB thermalization `16^4` ($\beta=6.00$) | GPU `0.593505 ± 0.000083` vs CPU `0.593671 ± 0.000018` (`z = 1.96`) | within `2σ` | PASS |
| Unitarity / Gauge Inv (`B1,B2,P5`) / Temporal Locality | `7.67e-7` / `2.93e-8` / `0.0` | `<= 5e-5` / `<= 5e-5` / `<= 1e-6` | PASS |
| GPU Hardware Health | `PID_PRE=PID_POST=201107`, `NVIDIA_MODS=0`, `XID_DELTA=0` | `XID_DELTA=0` | PASS |

---

## 5. Live 48-SM GB10 GPU & Formal Verification Receipts

### GPU Silicon Telemetry (`src/su3_path1_gb10_vfio.om` via VFIO v6)
- scope: FULL_WORKLOAD_GPU_PASS
- workload_kind: full_workload
- domain: lattice_qcd
- lattice_shape: 16^4x4_links
- payload_bytes: 18874368
- total_configurations: 26000 (26 independent chains x 1,000 configs, 13 HOT / 13 COLD, seeds 20269000..20269025)
- section5_gate: SECTION5_GATE_PASS (16^4 identical field: P3 abs=6.0e-9, staples=8.09e-7, OR=8.77e-7, APE10=3.28e-7, APE17=4.45e-7, unit16=7.67e-7, gauge_inv=2.93e-8, temporal_loc=0.0)
- XID_DELTA=0
- nvidia_mods: 0
- post_test_vec_rc: 0
- vfio_daemon_pid: 201107 (unchanged pre/post; BOARD.md CLAIM 2026-12-09T11:27:17Z -> RELEASE 2026-12-09T12:08:19Z)

### Pure Seeded `OM-2` Audit (`omega-inspector scan --strict --json`)
- `src/su3_path1_cpu_ref16.om`: `rc=0 CLEAN`, `functions=110`, `max_regs=17`, `param_over6=0`
- `src/su3_path1_gb10_vfio.om`: `rc=0 CLEAN`, `functions=218`, `max_regs=17`, `param_over6=0`
- `src/su3_path1_analyze.om`: `rc=0 CLEAN`, `functions=72`, `max_regs=14`, `param_over6=0`
- Zero C, zero GCC, zero CUDA, zero `nvidia.ko`.

### Lean 4 Formal Verification Receipt
- file: `../../proofs/Su3Path1B600L16Law.lean`
- verified_with: `lean -DwarningAsError=true`
- theorem_count: 24
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Classical.choice, Quot.sound]
- negative_controls: 6 broken-model negative controls refuted/rejected in Lean kernel (`neg_ctrl_1_imbalanced_hot_cold`, `neg_ctrl_2_duplicate_seed`, `neg_ctrl_3_archival_late_window_leak`, `neg_ctrl_4_nonpositive_replicate_refutes_claims`, `neg_ctrl_5_wide_ci_refutes_equivalence`, `neg_ctrl_6_negative_weight_breaks_chi2_nonneg`)

### Single-Command Reproduction
```sh
sh experiments/su3_4d_b600_L16_path1_26k/verify_all.sh
```
