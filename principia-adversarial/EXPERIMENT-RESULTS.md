# EXPERIMENT-RESULTS — what was run, with what, and what came out

All runs: one cloud container, `Linux 6.18 x86_64`, 4 CPU cores, 16 GB (15.7 GiB) RAM, **no GPU**
(`nvidia-smi` absent). Base repository commit `694c74b85d1f4c0380ee3e7a2717dad80cbe5101`.
Date 2026-12-06 (UTC). Raw outputs are in `receipts/`; nothing in this file is quoted from memory.

## Tool provenance — read this first

| Tier | Tool | Used for | Evidential weight |
|---|---|---|---|
| Formal | Lean 4.32.0 + Mathlib `81a5d257` | new theorems; rebuild of upstream modules | proof of the stated theorem in its stated model |
| Exact | seeded Omega (OM-2), compiler `omc` SHA-256 `3a37688c…05d9` | integer certificate of the abstract counterexample | exact 64-bit integer arithmetic; independent of Lean |
| Cross-check | Wolfram Language | recomputation of derived constants | independent numerical agreement |
| **Exploratory** | python3 3.13.18, numpy 2.5.3, scipy 1.18.1 | all spectra, quadratures, threshold searches | float64 numerics; evidence only, **not verification** |

The brief prefers pure Omega for experiments. Only the exact-integer certificate was written in
Omega. The spectral and quadrature experiments need dense/sparse eigensolvers and special
functions; they were done in Python and are labelled exploratory throughout. Porting them to
Omega is NOT_RUN.

GPU execution: **NOT_RUN** (no hardware in this environment). No GPU result is reported anywhere.

## E1. Lean: new modules — QUALIFIED (builds, axioms audited)

```
cd principia-adversarial/lean && lake exe cache get && lake build
```

Receipt `receipts/lean_principia_build.txt`: `LAKE_BUILD_RC=0`, 8658 jobs (Mathlib pre-built; the
first full build of the three modules took 477 s). 26 `#print axioms` lines, every one
`[propext, Classical.choice, Quot.sound]`. Source scan for `sorry`, `admit`, `axiom` declarations
and `native_decide`: 0 code matches (the scan and its result are in the receipt).

| File | Theorems (axiom-audited) | Level |
|---|---|---|
| `HiddenSlowMode.lean` | 10 | real sequences (spectral data of one observable) |
| `DenseDecayBridge.lean` | 6 | bounded symmetric operators on a real Hilbert space |
| `KnabeGibbsBridge.lean` | 10 | vectors and orthogonal projections, finite index set |

File hashes are in the receipt. Negative controls and sharpness lemmas proved in Lean:
`neg_ctrl_contraction_fails_at_t1`, `neg_ctrl_finite_horizon`, `neg_ctrl_kappa_one_no_gap`,
`pair_bound_attained`. An earlier "negative control" (`neg_ctrl_pair_equality`) was an algebraic
identity true for every `c` and proved nothing about sharpness; the independent review caught it
and it was replaced.

## E2. Lean: rebuild of upstream headline modules — EXERCISED (completed, exit code 0)

```
lake build SU3CasimirW1TightGap SU3MakeenkoMigdalCerts SU3MakeenkoMigdalMathlib SU3BalabanTwoLoopUVBridge
```

in a reconstructed project (the suite is not buildable from `omega-principia` alone; audit finding
R1). Receipt `receipts/lean_headline_rebuild.txt`. Run 1 was cut off by a machine restart (418
axiom lines, 0 errors). Run 2, resumed from cached objects: `LAKE_BUILD_RC=0`, 1203 s, 611 axiom
lines, 0 errors; all four headline modules built. Only `propext`, `Classical.choice`, `Quot.sound`
occur in either log. A rebuild certifies the proofs against the stated theorems only; what those
theorems mean is the subject of `ADVERSARIAL-AUDIT.md`.

## E3. Omega: exact certificate of the abstract counterexample — QUALIFIED

```
OMC=/path/to/omc sh principia-adversarial/experiments/run_omega_cert.sh
```

Source `experiments/hidden_slow_mode_cert.om` (SHA-256 `8b57bb1b…97e3`), compiled binary
`677de235…7202`. With `N(t) = 4·50^t + 99^t` (so `C(t) = N(t)/(5·100^t)`), in unsigned 64-bit
integers:

| Check | Result |
|---|---|
| `N(0..8)` | 5, 299, 19801, 1470299, 121059601, 10759900499, 1003980149401, 96331534790699, 9383696944279201 |
| ratio ×1000, `t = 0..7` | 598, 662, 742, 823, 888, 933, 959, 974 |
| P1 initial ratio = 299/500 | pass |
| P2 `C(1) ≤ 0.60·C(0)` | pass |
| **N1 negative control**: `C(2) ≤ 0.60·C(1)` must fail | fails as required |
| P3 log-convexity `t = 0..3` | pass |
| P4 ratios below 0.99, P5 above 0.96 at `t = 7` | pass |
| Overall | `FAILS=0`, `status=PASS` |

Agrees with the Lean theorems on every shared quantity.

## E4. `Z_N` gauge theory transfer spectra — EXERCISED (exploratory)

```
python3 experiments/zn_gauge_transfer.py <N> <L> [betas...]
```

2+1 dimensions, `L×L` periodic slice, full gauge-invariant Hilbert space, all flux sectors.
Receipts `zn_Z3_L2.txt`, `zn_Z3_L3.txt`, `zn_Z2_L2.txt`, `zn_Z2_L3.txt`, `zn_Z2_L4.txt`.
`r_t = C(t+1)/C(t)` for the centered plaquette.

`Z_3`, `3×3`:

| β | `q_vac` | `q_torelon` | `r₀` |
|---|---|---|---|
| 0.30 | 0.000717 | 0.004096 | 0.000715 |
| 0.50 | 0.006447 | 0.022106 | 0.006240 |
| 0.70 | 0.031603 | 0.083445 | 0.025674 |
| 0.90 | 0.166326 | 0.329052 | 0.075665 |
| 1.10 | 0.238913 | 0.833521 | 0.102526 |
| 1.30 | 0.079676 | 0.961491 | 0.038856 |
| 1.60 | 0.018025 | 0.992377 | 0.011116 |
| 2.00 | 0.003696 | 0.998852 | 0.002819 |
| 2.50 | 0.000663 | 0.999882 | 0.000583 |
| 3.00 | 0.000134 | 0.999988 | 0.000126 |

`Z_2`, `4×4`:

| β | `q_vac` | `q_torelon` | `r₀` |
|---|---|---|---|
| 0.30 | 0.006980 | 0.007929 | 0.006764 |
| 0.50 | 0.053342 | 0.095380 | 0.041638 |
| 0.70 | 0.330127 | 0.702710 | 0.117 (then 0.161, 0.217, 0.271) |
| 0.90 | 0.116735 | 0.985617 | 0.044367 |
| 1.10 | 0.031032 | 0.998313 | 0.014896 |
| 1.30 | 0.010050 | 0.999720 | 0.005985 |
| 1.60 | 0.002286 | 0.999977 | 0.001701 |
| 2.00 | 0.000386 | 0.999999 | 0.000337 |

In every row `q_full = max(q_vac, q_torelon) = q_torelon`. Internal consistency checks: `r_t` is
non-decreasing in `t` and never exceeds `q_vac` in any receipt (as log-convexity and the sector
argument require).

Limits: small tori; float64 eigensolver; a discrete gauge group, not SU(3).

## E5. Free lattice photon — EXERCISED (exploratory; exact for the Gaussian model)

```
python3 experiments/u1_free_photon.py
```

Receipt `u1_free_photon.txt`. `32³×128`: `β·C_F(0) = 0.499999`, `β·C_F(1) = 0.068874`;
`r_F(t)`, `t = 0..9`: 0.1377, 0.1619, 0.2028, 0.2674, 0.3515, 0.4367, 0.5081, 0.5633, 0.6057, 0.6390.
`16³×64` gives 0.1377, 0.1618, 0.2023 for `t = 0..2`. Cosine-plaquette ratio at large β: 0.019 at
`t = 0`, 0.026 at `t = 1`, 0.19 at `t = 5`. `t⁴·β·C_F(t)` = 0.1056, 0.1029, 0.1003, 0.0977 at
`t = 8..11`: still drifting down through the continuum value `1/π² = 0.1013`, no clean plateau
(power law, with finite-size distortion).

Limits: Gaussian (non-compact) model; the drift at large `t` comes from the finite spatial extent
(lowest momentum `2π/32`).

## E6. Finite-size criterion, 2D Ising calibration — EXERCISED (exploratory)

```
python3 experiments/knabe_ising.py table
python3 experiments/knabe_ising.py thresholds
python3 experiments/knabe_ising.py t23
python3 experiments/knabe_ising.py t33      # NOT_RUN to completion
```

Receipts `knabe_ising_table.txt`, `knabe_ising_thresholds.txt`, `knabe_ising_t33.txt`.

| `J` | pair `ρ` | bound `1−4ρ` | true gap 3×3 | true gap 4×4 |
|---|---|---|---|---|
| 0.05 | 0.04983 | +0.80066 | 0.80171 | 0.80166 |
| 0.10 | 0.09869 | +0.60525 | 0.61377 | 0.61308 |
| 0.15 | — | +0.41737 | 0.44614 | 0.44316 |
| 0.20 | — | +0.24010 | 0.30659 | 0.29919 |
| 0.25 | — | +0.07577 | 0.19884 | 0.18612 |
| 0.30 | — | −0.07410 | 0.12181 | 0.10530 |
| 0.35 | — | −0.20874 | 0.0707 | 0.0537 |
| 0.40 | — | −0.32807 | 0.0391 | 0.0246 |

(— : see the receipt for the value.) Thresholds: pair and `2×2` block `J* = 0.27465`
(`= atanh(1/2)/2`); `2×3 ∪ 3×2` blocks (`m = 12`, `m₂ = 7`, need `γ > 5/12`) `J* = 0.28163`; exact
`J_c = 0.440687`. Whenever the bound is positive it lies below both true gaps: no violation.

Recorded mistake, corrected before use: the first `2×3` run used the target `γ > 1/3`; the correct
count for `2×3` and `3×2` together gives `5/12`. The wrong line was removed and the run repeated.

The `3×3` block search was interrupted by a machine restart after about 25 CPU-minutes and not
rerun: **NOT_RUN**.

## E7. U(1) in four dimensions — EXERCISED (exploratory)

```
python3 experiments/knabe_u1.py pair
python3 experiments/knabe_u1.py block
```

Receipts `knabe_u1_pair.txt`, `knabe_u1_block.txt`.

* Pair: on the grid of boundary fields, sup of the maximal correlation = zero-field value
  `I₁(β)/I₀(β)` for every β in {0.02, …, 1.0}. Threshold `18ρ = 1`: β = 0.1113 (Wolfram: 0.111283).
* Plaquette block (need `γ > 5/6`; bound `1 − 6(1−γ)`):

| β | `γ` zero field | `γ` min found | bound |
|---|---|---|---|
| 0.05 | 0.99906 | 0.99789 | +0.9873 |
| 0.10 | 0.99627 | 0.98740 | +0.9244 |
| 0.20 | 0.98526 | 0.93336 | +0.6002 |
| 0.30 | 0.96752 | 0.85865 | +0.1519 |
| 0.40 | 0.94389 | 0.79072 | −0.2557 |
| 0.50 | 0.91537 | 0.73658 | — |
| 1.00 | 0.73596 | 0.51191 | — |

The minimum is over 24 random + 25 structured boundary fields on a 12-point angular grid. It is a
**sampled** infimum: the true infimum can only be lower, so the threshold `β ≈ 0.33` is an upper
estimate of what the criterion can certify, not a certified value.

## E8. SU(2) and SU(3) link quantities — EXERCISED (exploratory; cross-checked)

```
python3 experiments/su3_link_coeffs.py
python3 experiments/knabe_su2_pair.py
python3 experiments/tilt_counterexample.py
```

Receipts `su3_link_coeffs.txt`, `knabe_su2_pair.txt`, `tilt_counterexample.txt`,
`wolfram_crosscheck.txt`.

SU(3) fundamental coefficient `u₃(β)`:

| β | 0.1 | 0.25 | 0.451 | 0.5 | 0.75 | 1.0 | 2.0 | 4.0 | 5.7 | 6.0 | 8.0 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `u₃` | 0.005602 | 0.014178 | 0.025995 | 0.028932 | 0.044253 | 0.060127 | 0.128628 | 0.279619 | 0.402717 | 0.422532 | 0.535754 | 0.677672 |

`18·u₃ = 1` at β = 0.92888. Wolfram (independent method: 240×240 periodic rule on the maximal
torus, 30 digits): `u₃(0.451) = 0.0259949`, `u₃(1) = 0.0601266`, `u₃(6) = 0.4225317`,
`18·u₃(0.92888) = 1.0000003`. Agreement to all printed digits.

SU(2) two-link maximal correlation, grid over boundary fields (600 quadrature nodes on `S³`):

| β | exact zero-field `I₂/I₁` | numeric sup over fields | maximizer |
|---|---|---|---|
| 0.5 | 0.12372 | 0.12372 | zero field |
| 1.0 | 0.24019 | 0.24019 | zero field |
| 2.0 | 0.43313 | 0.43313 | zero field |
| 4.0 | 0.65805 | 0.65807 | zero field |

(The β = 4 discrepancy in the fifth digit is quadrature error.) Wolfram confirms the exact column.

Generic product tilts can increase maximal correlation: explicit 3×3 kernel, 0.250 → 0.332; in
2000 seeded random 3×3 trials the tilt increased it in 204. So zero-field extremality is not a
general fact about tilts — and E9 shows it fails for SU(3) itself.

## E9. SU(3) pair correlation with central boundary fields — EXERCISED; refutes the zero-field shortcut

```
python3 experiments/su3_central_field.py
```

Receipt `su3_central_field.txt`. Central fields make every factor a class function, so the
maximal correlation restricted to class functions is an exact two-dimensional torus computation
(Weyl integration, orbital integral by characters) and a lower bound on the true value.

| β | `u₃` = ρ(zero field) | ρ, worst admissible central field | ratio | `18·ρ` | maximizing staples (link 1 / link 2) |
|---|---|---|---|---|---|
| 0.05 | 0.002789 | 0.002905 | 1.041 | 0.0523 | (5,0,0) / (5,0,0) |
| 0.10 | 0.005602 | 0.006063 | 1.082 | 0.1091 | (5,0,0) / (5,0,0) |
| 0.20 | 0.011296 | 0.013103 | 1.160 | 0.2358 | (5,0,0) / (5,0,0) |
| 0.30 | 0.017083 | 0.020987 | 1.229 | 0.3778 | (5,0,0) / (5,0,0) |
| 0.451 | 0.025995 | 0.033923 | 1.305 | 0.6106 | (5,0,0) / (5,0,0) |
| 0.60 | 0.034993 | 0.046774 | 1.337 | 0.8419 | (0,0,5) / (0,5,0) |
| 0.75 | 0.044253 | 0.058877 | 1.330 | 1.0598 | (1,0,4) / (1,4,0) |
| 0.9289 | 0.055557 | 0.075315 | 1.356 | 1.3557 | (0,2,3) / (0,3,2) |

`(n₀,n₁,n₂)` = number of the five staples equal to `1, ω, ω²`. `18·ρ = 1` is crossed near β ≈ 0.71
(linear interpolation between 0.60 and 0.75).

Checks in the receipt: zero field reproduces `u₃` to all digits; values identical to seven digits
on 18², 24², 30², 36² grids; Haar moments `E[(Re tr U)²] = 0.500000`, `E[(Re tr U)³] = 0.250000`
(exact 1/2, 1/4); strong field `−s·1` at β = 0.451 gives 0.0382, 0.0493, 0.0814, 0.1420, 0.2340,
0.2836 for `s = 1, 2, 5, 10, 20, 40`, approaching `tanh(3β/4) = 0.3259` from below.

Limits: central fields only (a lower bound on the supremum over all admissible fields); the
maximizer over the 231 pairs of central staple configurations is located on an 18² grid and
re-evaluated on 30². Non-central fields and SU(3) block gaps: **NOT_RUN**.

## Status summary

| Item | Status |
|---|---|
| New Lean modules (3 files, 26 audited theorems) | QUALIFIED |
| Omega exact certificate | QUALIFIED |
| Upstream headline rebuild (4 modules) | EXERCISED: exit code 0, standard axioms only |
| `Z_N`, photon, Ising, U(1), SU(2), SU(3)-coefficient and SU(3) central-field numerics | EXERCISED (exploratory) |
| Zero-field extremality for SU(3) (own hypothesis) | FAIL — refuted by E9 |
| Zero-field extremality for U(1), SU(2) | PROPOSED (numerical support only) |
| Ising `3×3` block threshold; SU(3) non-central field search; SU(3) block gaps; Omega ports of numerics | NOT_RUN |
| Any GPU run | NOT_RUN (no hardware) |
| Independent reproduction by a second party | NOT_RUN |
| Publication to Interplane | NOT_RUN (no credentials in this session) |
