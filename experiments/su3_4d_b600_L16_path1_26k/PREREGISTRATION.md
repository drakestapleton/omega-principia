# Preregistration: Path 1 — Frozen `B2` vs. `P5` Late-Window Rate Test at $\beta = 6.00, L = 16$ (`N = 26,000`)

- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`)
- **Date Frozen (UTC):** `2026-12-08` (hashed prior to production code execution or data collection)
- **Repository:** `drakestapleton/omega-principia`
- **Prior Anchors:**
  - Blinded 8-probe discovery & holdout ($\beta = 5.85, L = 12$): commit `ce1634a55248f27b9304ef8e7b10c45d64dfb2e4`
  - High-statistics frozen `P03` vs. `P05` ($\beta = 5.85, L = 12$, `3,200` configs, **ARCHIVAL**): commit `dc09e2c37b49aa465bc408a96d6436c8994fd3dc`
  - Initial finer-lattice scaling check ($\beta = 6.00, L = 16$, `1,920` configs): commit `5914b2336911c8b85c4bdaf9138c96b2b51785c3`

---

## 1. Ensemble, Scale, and Frozen Probes

- **Action & Lattice:** 4D pure $SU(3)$ Wilson plaquette action at **$\beta = 6.00$, $L = 16$** ($16^4 = 65,536$ sites).
- **Physical Scale (Necco–Sommer 2002 Eq. 2.6, $r_0 = 0.50\ \mathrm{fm}$, $\hbar c / r_0 = 394.65\ \mathrm{MeV}$):**
  - $r_0 / a = 5.368$, $a = 0.09314\ \mathrm{fm}$, physical box $L \cdot a = 1.490\ \mathrm{fm}$.
- **Strictly Frozen Probes (simultaneously measured on every saved gauge configuration via strictly 3D spatial APE smoothing $\alpha = 0.50$, 16-pass exact $SU(3)$ polar projection, zero temporal extent):**
  - **Primary Baseline (`B2`):** `2×2` square spatial Wilson loop (`0.186 fm`) at `nApe = 10` ($a\sqrt{10} = 0.295\ \mathrm{fm}$).
  - **Primary Candidate (`P5`):** `4×4` square spatial Wilson loop (`0.373 fm`) at `nApe = 17` ($a\sqrt{17} = 0.384\ \mathrm{fm}$).
  - **Secondary Diagnostic (`B1`):** `1×1` square spatial Wilson loop (`0.093 fm`) at `nApe = 10` ($0.295\ \mathrm{fm}$), logged for completeness; primary inference is strictly **`B2` vs. `P5`**.

---

## 2. Fixed Sample Size, Seed List, and Balanced Informational Checkpoint

- **Fixed Total Production Sample Size:** **`N = 26,000` fresh configurations** (`K = 26` independent Markov chains × `M = 1,000` saved configurations per chain).
- **Markov Chain Schedule:** `nTherm = 150` sweeps warm-up, `nSep = 3` sweeps between saved configurations, `nOr = 2` Cabibbo–Marinari overrelaxation sweeps per heatbath sweep (`450` warm-up lattice updates per chain; `9` lattice updates between saved configurations).
- **Exact Frozen Seed List (`26` independent chains, exact 13 `HOT` / 13 `COLD` balance):**
  - Even seeds (`HOT` start, 13 chains): `20269000, 20269002, 20269004, 20269006, 20269008, 20269010, 20269012, 20269014, 20269016, 20269018, 20269020, 20269022, 20269024`
  - Odd seeds (`COLD` start, 13 chains): `20269001, 20269003, 20269005, 20269007, 20269009, 20269011, 20269013, 20269015, 20269017, 20269019, 20269021, 20269023, 20269025`
- **Balanced `20,000`-Configuration Informational Checkpoint:**
  - Defined strictly as the first **`20` chains (`20269000..20269019`: exact 10 `HOT` + 10 `COLD` = `20,000` configs)**.
  - Strictly **non-stopping and informational**: the production sample size stays locked at `N = 26,000` regardless of the checkpoint result. At `N = 26,000`, the predeclared outcome is reported as-is even if the confidence interval remains too wide for equivalence.

---

## 3. Physical Fit Windows & Equivalence Margin Rationale

- **Primary Outcome — Fresh Late-Window Rate Over `[0.37, 0.56] fm`:**
  - Lattice separations at $\beta = 6.00$: **$\tau \in \{4, 5, 6\}$** (`0.373, 0.466, 0.559 fm`).
  - Scope note: SNR at $\tau = 6$ establishes visibility **at `0.559 fm`**; the periodic-$\cosh$ fit estimates the late-window decay rate **over `0.373–0.559 fm`**. This late primary comparison is strictly fresh at $\beta = 6.00$ (the archival $\beta = 5.85$ point at `0.369 fm` falls outside the `[0.37, 0.56] fm` lower bound).
  - Primary estimand: paired rate difference $\Delta(r_0 m) = r_0 (m_{\mathrm{B2}} - m_{\mathrm{P5}}) = 5.368 \cdot (a m_{\mathrm{B2}} - a m_{\mathrm{P5}})$, where positive values indicate `P5` decays more slowly than `B2`.
- **Pre-Registered Equivalence Margin (`±0.25` in $r_0 m$):**
  - Rationale: with $r_0 = 0.50\ \mathrm{fm}$ ($\hbar c / r_0 = 394.65\ \mathrm{MeV}$), **$\pm 0.25$ in $r_0 m$ corresponds to $\pm 98.7\ \mathrm{MeV}$ (~6% of the `~4.1` / `1.65 GeV` reference $0^{++}$ scalar mass)**—the smallest difference that would materially alter our physical interpretation of whether `B2` and `P5` track the same late-window rate.
  - Scope of equivalence claim: *these two probes' fitted rates over `[0.373, 0.559] fm` agree within $\pm 0.25$ in $r_0 m$ on this ensemble*.
- **Common Early Physical Window Across Spacings (`[0.09, 0.38] fm`):**
  - At $\beta = 5.85, L = 12$ ($a = 0.1231\ \mathrm{fm}$, **explicitly labeled `ARCHIVAL`**): lattice times inside `[0.09, 0.38] fm` are **$\tau \in \{1, 2, 3\}$** (`0.123, 0.246, 0.369 fm`).
  - At $\beta = 6.00, L = 16$ ($a = 0.09314\ \mathrm{fm}$, **`FRESH`**): lattice times inside `[0.09, 0.38] fm` are **$\tau \in \{1, 2, 3, 4\}$** (`0.093, 0.186, 0.279, 0.373 fm`).
  - Secondary interior early check (`[0.18, 0.38] fm`): $\tau \in \{2, 3\}$ (`ARCHIVAL`) vs. $\tau \in \{2, 3, 4\}$ (`FRESH`).

---

## 4. Frozen Numerical Rules & Three Separate Verdicts

### Numerical Fitting & Uncertainty Rules
1. **Correlator Estimator:** Connected same-configuration correlator $C_p(\tau) = \langle O_p(t) O_p(t+\tau) \rangle - \langle O_p \rangle^2$ averaged over all $L = 16$ starting times and all $M$ configurations per chain, with $K$-chain leave-one-chain-out jackknife standard errors $\mathrm{SE}_p(\tau)$.
2. **Fit Model:** Periodic-time hyperbolic cosine $C_p(\tau) = A_p(m) \cosh(m (\tau - L/2))$ minimized over $m \in [0.01, 4.00]$ via 200-point grid scan followed by 48-step golden-section refinement, with exact closed-form weighted amplitude $A_p(m)$.
3. **Jackknife Weighting Rule:** **Fixed full-sample inverse-variance weights** $w_p(\tau) = 1 / \mathrm{SE}_{p,\mathrm{full}}(\tau)^2$ computed once from the full $K$-chain jackknife correlator SE and held fixed across all $K$ leave-one-chain-out fit replicates (same rule applied identically to `B2` and `P5`).
4. **Paired Confidence Interval:** For each leave-one-chain-out replicate $j \in \{0..K-1\}$, fit both `B2` and `P5` on the identical $K-1$ chains, compute $\Delta m^{(-j)} = a m_{\mathrm{B2}}^{(-j)} - a m_{\mathrm{P5}}^{(-j)}$, compute the paired jackknife standard error $\mathrm{SE}_{\mathrm{paired}}$, and form the two-sided 95% confidence interval using the exact Student-$t$ critical value:
   - $K = 26$ (final): $t_{25, 0.975} = 2.059539$
   - $K = 20$ (informational checkpoint): $t_{19, 0.975} = 2.093024$
5. **Fit-Failure Rule:** If the central correlator or any leave-one-chain-out replicate $j$ has $C_p(\tau) \le 0$ for any $\tau$ in the fit window or produces $A_p(m) \le 0$, flag `LATE_FIT_STATUS=NONPOSITIVE_REPLICATE`, report the exact number of failed replicates out of $K$, and **never** drop, substitute, or re-seed chains.
6. **Independent-Pair Null Control:** Exact Arvesen leave-one-chain-out U-statistic jackknife across all $\binom{K}{2}$ distinct chain pairs (`325` pairs at $K = 26$; `190` pairs at $K = 20$) for `B2`, `P5`, and `B1` across $\tau = 0..8$. Gate: `max |z_indep| <= 4.0`.

### Three Separate Pre-Declared Verdicts (Final `N = 26,000`, Late Window `[0.373, 0.559] fm`)
1. **`VISIBILITY_VERDICT` (at `0.559 fm`, $\tau = 6$):**
   - `BOTH_VISIBLE_AT_0559FM` iff `SNR_B2(6) >= 3.0`, `SNR_P5(6) >= 3.0`, and `LATE_FIT_STATUS=ALL_POSITIVE`.
   - `VISIBILITY_UNRESOLVED_AT_0559FM` otherwise (numerical paired 95% CI is always reported if `LATE_FIT_STATUS=ALL_POSITIVE`).
2. **`EQUIVALENCE_VERDICT` (over `0.373–0.559 fm`, $\tau \in \{4, 5, 6\}$, margin `±0.25` in $r_0 m$):**
   - `EQUIVALENT_WITHIN_025` iff `r0_CI95_lo > -0.25` AND `r0_CI95_hi < +0.25`.
   - `EXCEEDS_TOLERANCE_P5_SLOWER` iff `r0_CI95_lo > +0.25`.
   - `EXCEEDS_TOLERANCE_B2_SLOWER` iff `r0_CI95_hi < -0.25`.
   - `EQUIVALENCE_INCONCLUSIVE` otherwise (interval straddles tolerance or is too wide).
3. **`DIRECTION_VERDICT` (over `0.373–0.559 fm`, $\tau \in \{4, 5, 6\}$):**
   - `P5_STATISTICALLY_SLOWER` iff `r0_CI95_lo > 0.0`.
   - `B2_STATISTICALLY_SLOWER` iff `r0_CI95_hi < 0.0`.
   - `NO_RESOLVED_DIRECTION` otherwise.

---

## 5. Fixed-Input GB10 GPU vs. Grace CPU Validation Gate (Pre-Production Mandatory)

The GB10 GPU port uses FP32 link storage & SM121 SASS arithmetic with FP64 host time-slice accumulation, validated against our verified FP64 Grace CPU reference (`src/su3_b600_L16_matched.om`) on **identical stored $16^4$ gauge fields** and **controlled deterministic inputs** before collecting any production data:

| Validation Check | Test Input | Pre-Declared Tolerance (Abs / Rel) |
|---|---|---|
| Raw spatial plaquette `P3` (`16^4`) | Identical stored thermalized $16^4$ field | `abs <= 2e-5` and `rel <= 5e-5` |
| 10-step spatial APE links (`16^4`) | Identical stored $16^4$ field | `max link abs <= 2e-4` |
| `B1` (`R=1`) & `B2` (`R=2`) slices (`16^4`, `nApe=10`) | Identical stored $16^4$ field | `max slice abs <= 5e-5` and `rel <= 1e-4` |
| 17-step spatial APE links (`16^4`) | Identical stored $16^4$ field | `max link abs <= 5e-4` |
| `P5` (`R=4`) slices (`16^4`, `nApe=17`) | Identical stored $16^4$ field | `max slice abs <= 1e-4` and `rel <= 5e-4` |
| Checkerboard 6-staples (`k1`) | Identical stored field | `max entry abs <= 5e-5` |
| Deterministic Cabibbo–Marinari OR update (`k3`) | Identical stored field | `max link abs <= 5e-5` |
| Controlled-RNG HB thermalization check ($\beta = 6.00$) | `6^4` & `16^4` CPU vs. GPU independent chains | Plaquette agreement within `2σ` (`~0.59367`) |
| Unitarity, local gauge invariance (`B1,B2,P5`), temporal locality | Live 48-SM GB10 | `unit <= 5e-5`, `gauge_inv <= 5e-5`, `temporal_loc <= 1e-6` |
| GPU hardware health | `sudo dmesg` pre/post | `XID_DELTA = 0`, `FULL_WORKLOAD_GPU_PASS` |
