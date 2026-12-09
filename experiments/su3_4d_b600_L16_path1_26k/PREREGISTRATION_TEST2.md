# Pre-Registration: Test 2 — Fresh 26,000-Config Validation of `P05` vs. `B1` & `B2` at $\beta = 6.00, L = 16$

- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`)
- **Date Frozen (UTC):** `2026-12-09` (committed, hashed, and publicly tagged **prior** to any fresh GPU data generation or inspection)
- **Repository:** `drakestapleton/omega-principia` (Interplane primary `spark:git/omega-principia.git` + GitHub mirror `github.com/drakestapleton/omega-principia.git`)
- **Prior Anchors (Committed on `main`):**
  - **Stage 1 — Blinded 8-Probe Discovery & Holdout ($\beta = 5.85, L = 12$, `640 + 640` configs):** commit `ce1634a55248f27b9304ef8e7b10c45d64dfb2e4`
  - **Stage 2 — Long-Warmup Frozen `P03` vs. `P05` ($\beta = 5.85, L = 12$, `3,200` configs):** commit `dc09e2c37b49aa465bc408a96d6436c8994fd3dc`
  - **Stage 3 — Initial Finer-Lattice Scaling Check ($\beta = 6.00, L = 16$, `1,920` configs):** commit `5914b2336911c8b85c4bdaf9138c96b2b51785c3`
- **Supersession Note:** This document replaces and supersedes an earlier untracked draft `PREREGISTRATION.md` (SHA-256 `fd47a167a408a564d0227f48c5cbb9e0cd3476f8de6c67dd6d4934e775f31d14`), which was removed prior to any Test 2 execution because it tested late-window `[0.37, 0.56] fm` equivalence on `B2` vs `P5` alone rather than the carried early-time `P05` advantage claim against both `B1` and `B2`.

---

## 1. Ensemble, Scale, Seeds, and Fixed Probes

### 1.1 Lattice Ensemble & Markov Chain Schedule
- **Action & Lattice:** 4D pure $SU(3)$ Wilson plaquette action at **$\beta = 6.00, L = 16$** ($16^4 = 65,536$ sites).
- **Physical Scale (Necco–Sommer 2002, $r_0 = 0.50\ \mathrm{fm}$, $\hbar c / r_0 = 394.65\ \mathrm{MeV}$):**
  - $r_0 / a = 5.368$, lattice spacing $a = 0.09314\ \mathrm{fm}$, physical box $L \cdot a = 1.490\ \mathrm{fm}$.
- **Fixed Total Sample Size:** **`N = 26,000` fresh configurations** (`K = 26` independent Markov chains $\times$ `M = 1,000` saved configurations per chain).
- **Update Schedule:** `nTherm = 150` warm-up sweeps, `nSep = 3` sweeps between saved configurations, `nOr = 2` Cabibbo–Marinari overrelaxation sweeps per heatbath sweep.
- **Exact Frozen Seed List (`26` chains, exact 13 `HOT` / 13 `COLD` balance):**
  - **Even seeds (`HOT` start, 13 chains):** `20269000, 20269002, 20269004, 20269006, 20269008, 20269010, 20269012, 20269014, 20269016, 20269018, 20269020, 20269022, 20269024`
  - **Odd seeds (`COLD` start, 13 chains):** `20269001, 20269003, 20269005, 20269007, 20269009, 20269011, 20269013, 20269015, 20269017, 20269019, 20269021, 20269023, 20269025`
  - **Provenance Guard:** If any pre-timestamp `202690xx` artifacts were ever detected before launch, those runs are discarded and the seed block shifts cleanly to disjoint `20269100..20269125` (even=`HOT`, odd=`COLD`).

### 1.2 Frozen Probe Bank & APE Projection Convention
All three observables are measured simultaneously on every saved gauge configuration using strictly 3D spatial APE smearing ($\alpha = 0.50$, zero temporal extent):
1. **Baseline `B1` (`P03_R1`):** `1×1` square spatial Wilson loop (`0.093 fm`) at `nApe = 10` ($a\sqrt{10} = 0.295\ \mathrm{fm}$).
2. **Baseline `B2` (`P03_R2`):** `2×2` square spatial Wilson loop (`0.186 fm`) at `nApe = 10` ($a\sqrt{10} = 0.295\ \mathrm{fm}$).
3. **Candidate `P5` (`P05_R4`):** `4×4` square spatial Wilson loop (`0.373 fm`) at `nApe = 17` ($a\sqrt{17} = 0.384\ \mathrm{fm}$).

> **APE Polar Projection Note (`16`-pass vs. Stage 3 `12`-pass):** Test 2 uses **16-pass exact $SU(3)$ polar projection** in both the CPU reference (`experiments/su3_4d_b600_L16_path1_26k/src/su3_path1_cpu_ref16.om`) and the 48-SM GB10 GPU engine (`experiments/su3_4d_b600_L16_path1_26k/src/su3_path1_gb10_vfio.om`), matching Stage 2 (`src/su3_frozen_p03_p05.om`). Stage 3 (`src/su3_b600_L16_matched.om`) used 12 passes and remains untouched for Test 1 archival reproducibility. Both Test 2 binaries implement 16 passes identically and are parity-gated before production.

---

## 2. Definition of Advantage & Physical Fit Windows

- **Advantage Definition:** For baseline $b \in \{\mathrm{B1}, \mathrm{B2}\}$, `P5` exhibits an advantage over $b$ if and only if `P5` yields a strictly smaller effective decay rate (slower correlator falloff / stronger excited-state suppression) on the identical gauge configurations in the primary early-time window:
  $$\Delta(am)_b = a m_b - a m_{\mathrm{P5}} > 0 \qquad \bigl(\text{equivalently } \Delta(r_0 m)_b = 5.368 \cdot (a m_b - a m_{\mathrm{P5}}) > 0\bigr)$$
  with the two-sided 95% Student-$t$ paired confidence interval lower bound strictly above zero (`CI95_lo > 0.0`).
- **Primary Early-Time Window:**
  - Carried from the coarser lattice ($\beta = 5.85, L = 12$, `fit_[1..3]` = $0.123\text{--}0.369\ \mathrm{fm}$) to $\beta = 6.00, L = 16$ ($a = 0.09314\ \mathrm{fm}$):
  - **Primary window:** **`fit_[1..3]` ($\tau \in \{1, 2, 3\} \iff 0.093\text{--}0.279\ \mathrm{fm}$)**, evaluated for **both** `B1 vs P5` and `B2 vs P5`.
- **Early-Span Sensitivity Window (Secondary, strictly inside early domain):**
  - **`fit_[1..4]` ($\tau \in \{1, 2, 3, 4\} \iff 0.093\text{--}0.373\ \mathrm{fm}$)** and step-wise effective rates `step_0->1`, `step_1->2`, `step_2->3`, `step_3->4`.
- **Separated Longer-Distance Domain ($\tau \ge 5$, $\ge 0.466\ \mathrm{fm} \approx 0.47\ \mathrm{fm}$):**
  - At $\beta = 6.00$, $\tau = 5 \iff 5 \cdot 0.09314 = 0.4657\ \mathrm{fm} \approx 0.47\ \mathrm{fm}$, where the prior `1,920`-config run lost baseline resolution (`RESOLVED_TAU_MAX B1=4 B2=4 P5=5`).
  - All separations and windows touching $\tau \ge 5$ ($\tau \in \{5, 6, 7, 8\}$, `step_4->5`, `fit_[3..5]`, `fit_[4..6]`, `fit_[5..7]`, `fit_[4..8]`) MUST be reported in a **strictly separated longer-distance section** and NEVER alter the primary early-time verdict.
  - Whenever `checkBothPosWindow` (or amplitude positivity $A_p^{(-j)} > 0$) fails on any longer-distance window or step, the analyzer and Python oracle MUST emit an explicit `NONPOSITIVE_REPLICATE` / `UNRESOLVED` row with exact failed replicate counts (`failed_base=<c>/26`, `failed_p5=<c>/26`) rather than silently omitting the row or dropping/re-seeding chains.

---

## 3. Uncertainty Calculation Method

1. **Connected Correlator:** Averaged over all $L = 16$ time slices and $M = 1,000$ configurations per chain across $K = 26$ chains:
   $$C_p(\tau) = \frac{1}{K}\sum_{r=0}^{K-1} \langle O_p(t) O_p(t + \tau \bmod L) \rangle_r - \bar{O}_p^2.$$
2. **Leave-One-Chain-Out Jackknife:** Recompute $\bar{O}_p^{(-j)}$ and $C_p^{(-j)}(\tau)$ omitting chain $j \in \{0,\dots,K-1\}$:
   $$\mathrm{SE}_p(\tau) = \sqrt{\frac{K-1}{K}\sum_{j=0}^{K-1} \left(C_p^{(-j)}(\tau) - \overline{C_p^{(-)}}\right)^2}, \qquad \mathrm{SNR}_p(\tau) = \frac{C_p(\tau)}{\mathrm{SE}_p(\tau)}.$$
3. **Periodic $\cosh$ Fitting:** Fit $C_p(\tau) = A_p(m)\cosh(m(\tau - L/2))$ over $m \in [0.01, 4.00]$ via a 200-point grid scan followed by 48-step golden-section refinement, with exact closed-form weighted amplitude $A_p(m)$ and **fixed full-sample inverse-variance weights** $w_p(\tau) = 1 / \mathrm{SE}_{p,\mathrm{full}}(\tau)^2$ across all $K$ jackknife deletions.
4. **Paired Confidence Intervals:** On identical $K-1$ deletions, form $\Delta(am)_b^{(-j)} = a m_b^{(-j)} - a m_{\mathrm{P5}}^{(-j)}$, paired jackknife standard error $\mathrm{SE}_{\mathrm{pair}}$, and two-sided 95% Student-$t$ interval:
   $$\Delta(am)_b \pm t_{25, 0.975}\,\mathrm{SE}_{\mathrm{pair}}, \qquad t_{25, 0.975} = 2.059539, \qquad r_0\,\mathrm{CI95} = 5.368 \cdot \mathrm{CI95}.$$

---

## 4. Pre-Gates & Mutually Exclusive Verdict Rules (`fit_[1..3]`)

### 4.1 Mandatory Pre-Gates (Any Failure Yields `INCONCLUSIVE`)
1. **Completeness, Unitarity, & Drift:**
   - Complete `26 × 1,000 = 26,000` configurations.
   - FP32 GPU link unitarity `max_unit_err <= 5e-5` (CPU reference `<= 1e-9`).
   - `HOT_VS_COLD |z| <= 3.0`.
   - Madras–Sokal autocorrelation-corrected chain drift `max|z_drift_corr| <= 4.0` (computed identically in `su3_path1_analyze.om` and `verify_path1_oracle.py`; naive `therm_z` is logged diagnostically only).
2. **Independent-Pair Null Control:**
   - Arvesen U-statistic across all $\binom{26}{2} = 325$ chain pairs satisfies `max|z_indep| <= 4.0` for `B1`, `B2`, and `P5`.
3. **Early-Time Positivity & Resolution:**
   - All three probes satisfy `C_p(tau) > 0` and `SNR_p(tau) >= 2.0` (`RESOLVED_TAU_MAX >= 3`) for $\tau \in \{1, 2, 3\}$, and strictly positive $C_p^{(-j)}(\tau) > 0$, $A_p^{(-j)}(m) > 0$ across all $K = 26$ jackknife deletions.

### 4.2 Mutually Exclusive & Exhaustive Verdict Partition
Margin grounding from Stage 3 `fit_[1..3]` (`summary_b600_16x120.txt`): prior early-time advantages were `r0*d_m(B1-P5) = +0.5584 [0.2927, 0.8241]` and `r0*d_m(B2-P5) = +0.5031 [0.2403, 0.7659]`. Half of this `~0.50 r0 m` baseline advantage (`0.25` in $r_0 m$, $\approx 98.7\ \mathrm{MeV}$) defines the minimum meaningful advantage upper-bound threshold distinguishing a tight null from an underpowered inconclusive outcome.

Evaluate in exact order on `fit_[1..3]` (`0.093–0.279 fm`):
1. **`WIN`:** All pre-gates pass **AND** `r0_CI95_lo(B1 - P5) > 0.0` **AND** `r0_CI95_lo(B2 - P5) > 0.0`.
2. **`LOSS`:** All pre-gates pass, not `WIN`, **AND** either:
   - `(r0_CI95_hi(B1 - P5) < 0.0 OR r0_CI95_hi(B2 - P5) < 0.0)` (at least one baseline is significantly slower than `P5` at 95% confidence), **OR**
   - `(r0_CI95_lo(B1 - P5) <= 0.0 AND r0_CI95_hi(B1 - P5) < 0.25)` **AND** `(r0_CI95_lo(B2 - P5) <= 0.0 AND r0_CI95_hi(B2 - P5) < 0.25)` (neither baseline beats `0` and both 95% CI upper bounds rule out `0.25 r0 m`).
3. **`INCONCLUSIVE`:** Any pre-gate/positivity check fails, **OR** neither `WIN` nor `LOSS` holds (at least one baseline fails `r0_CI95_lo > 0.0`, neither has `r0_CI95_hi < 0.0`, and at least one non-winning interval still reaches `r0_CI95_hi >= 0.25`).

---

## 5. Mandatory Pre-Production CPU-vs-GPU Parity Gate ($16^4$ on GB10)

Before generating any of the 26 production chains, `su3_path1_gb10_vfio --gate-section5 <ref_dir>` MUST pass all 10 pre-declared gates against `su3_path1_cpu_ref16 --gen-ref <ref_dir>` on identical stored $16^4$ fields and live 48-SM GB10 silicon:

| Validation Check | Test Input | Pre-Declared Tolerance |
|---|---|---|
| Raw spatial plaquette `P3` (`16^4`) | Identical stored thermalized $16^4$ field | `abs <= 2e-5` and `rel <= 5e-5` |
| 10-step spatial APE links (`16^4`) | Identical stored $16^4$ field | `max link abs <= 2e-4` |
| `B1` (`R=1`) & `B2` (`R=2`) slices (`16^4`, `nApe=10`) | Identical stored $16^4$ field | `max slice abs <= 5e-5` and `rel <= 1e-4` |
| 17-step spatial APE links (`16^4`) | Identical stored $16^4$ field | `max link abs <= 5e-4` |
| `P5` (`R=4`) slices (`16^4`, `nApe=17`) | Identical stored $16^4$ field | `max slice abs <= 1e-4` and `rel <= 5e-4` |
| Checkerboard 6-staples (`k1`) | Identical stored field | `max entry abs <= 5e-5` |
| Deterministic Cabibbo–Marinari OR update (`k3`) | Identical stored field | `max link abs <= 5e-5` |
| Controlled-RNG HB thermalization ($\beta = 6.00$) | `6^4` & `16^4` CPU vs. GPU independent chains | Plaquette agreement within `2σ` (`~0.59367`) |
| Unitarity, local gauge inv (`B1,B2,P5`), temporal locality | Live 48-SM GB10 | `unit <= 5e-5`, `gauge_inv <= 5e-5`, `temporal_loc <= 1e-6` |
| GPU hardware health | `sudo dmesg` pre/post | `XID_DELTA = 0`, `FULL_WORKLOAD_GPU_PASS` |

---

## 6. Publication Commitment & Interpretation Scope

- **Deterministic Replay & Oracle:** All results MUST replay via `sh scripts/run_su3_path1_replay.sh` and match the independent pure-Python oracle `scripts/verify_path1_oracle.py` within `<= 3e-5` (`a*m`, `SE`, `delta_am`), `<= 3e-4` (`r0`-scaled), and `<= 6e-4` (`z_pair`).
- **Mandatory Public Publication:** Upon completion of the `26,000`-configuration run, `RESULTS_TEST2.md`, `raw_logs/chain_{0..25}.txt`, `raw_logs/SHA256SUMS.txt`, and GPU telemetry (`XID_DELTA=0`) MUST be published publicly to both Interplane and GitHub **regardless of whether the verdict is `WIN`, `LOSS`, or `INCONCLUSIVE`**.
- **Explicit Scope Boundary:** A `WIN` outcome supports `P05` as a superior early-time spatial measurement probe relative to `B1` and `B2` at $\beta = 6.00, L = 16$, while **explicitly leaving the continuum Yang–Mills mass-gap question OPEN**.
