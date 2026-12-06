# OPERATOR-BRIDGE — from finite checks to a full-Hilbert-space gap

Goal (Phase 4): replace "a finite family of correlators decays for one step" by an inequality that
controls every omitted channel:

```
‖Q T Q‖ ≤ q < 1     uniformly in the spatial volume.
```

This document gives a route in three links, states exactly which links are machine-checked, which
are standard mathematics not formalized here, and which are open.

| Link | Statement | Status |
|---|---|---|
| A | all-time, uniform-rate decay on a dense family ⇒ operator-norm bound; constants drop out | **PROVED** (Lean, `DenseDecayBridge.lean`) |
| B | finite local "angle" checks ⇒ gap of a sum of orthogonal projections, for any finite index set | **PROVED** abstractly (Lean, `KnabeGibbsBridge.lean`); the identification with the heat-bath generator and with maximal correlation is prose, not Lean |
| B→A | heat-bath gap ⇒ exponential clustering ⇒ hypothesis of A for the transfer operator | standard (finite propagation speed); **NOT formalized here** |
| C | verifying the local hypothesis of B for the SU(3) Wilson measure | rigorous only for β < 0.0742 here; the proposed zero-field shortcut was tested and **FAILED** |

Honest position: this does **not** extend the rigorous SU(3) range beyond the repository's
`β ≤ 0.451` (Paper #392). What it adds is the correct shape of the missing statement, a proof that
this shape suffices, a finite criterion whose hypothesis is a compact-group integral, and
numerical evidence on where that criterion can and cannot reach — including the refutation of a
shortcut proposed in the course of this work.

---

## Link A — dense all-time decay is enough (and one step is not)

`lean/DenseDecayBridge.lean`, for a symmetric bounded operator `T` on a real Hilbert space.

* **`finite_horizon_bound`**: `‖T x‖^(n+1) ≤ ‖x‖^n · ‖T^(n+1) x‖`.
  Decay information at time `n+1` bounds the *one-step* norm, by log-convexity. This is the
  quantitative converse of the hidden-slow-mode counterexample: late times control early times,
  never the reverse.
* **`norm_le_of_corr_decay`**: if `|⟨x, T^n x⟩| ≤ C·q^n` for **all** `n` (any `C`, depending on `x`),
  then `‖T x‖ ≤ q·‖x‖` — with constant exactly 1.
* **`opNorm_le_of_dense_decay`**: if that holds for every `x` in a dense set `S`, each with its own
  constant, then `‖T‖ ≤ q`.
* **`neg_ctrl_finite_horizon`**: "all `n`" cannot be weakened to "all `n ≤ N`": a mode `s > q`
  satisfies decay at rate `q` through any finite horizon with a horizon-dependent constant.

Applied to `T` restricted to the vacuum complement this is the bridge "finite family → full Hilbert
space": the family must be dense in `Q𝓗`, the rate must be uniform over the family, and the decay
must hold for all times. Prefactors may grow arbitrarily with the size of the observable; they
disappear. This is why volume-dependent prefactors (`L³` in #392) are harmless, and why the
`t = 0 → 1` ratio of one plaquette is not.

In infinite volume there are no eigenvectors to quantify over; this norm formulation is the one
that survives the limit.

## Link B — a finite criterion for an operator gap

Let `μ` be the lattice Gibbs measure on space-time, and `E_ℓ` the conditional expectation given all
links except `ℓ` (one heat-bath update). Each `E_ℓ` is an orthogonal projection on `L²(μ)`. Put

```
P_ℓ = 1 − E_ℓ,      H = Σ_ℓ P_ℓ .
```

`H ≥ 0`, `H f = 0` iff `f` is constant (for a connected single-site dynamics): `H` is a
frustration-free "parent Hamiltonian" of the Gibbs state, and its gap is the Poincaré constant of
the heat-bath dynamics. Two finite criteria, both proved abstractly for families of orthogonal
projections (`lean/KnabeGibbsBridge.lean`):

* **Pair form** (`pair_criterion`, `gap_of_pair_criterion`). If for all `i ≠ j`
  `2⟨P_i x, P_j x⟩ ≥ −c_ij (‖P_i x‖² + ‖P_j x‖²)` and `Σ_j c_ij ≤ κ`, then
  `‖H x‖² ≥ (1 − κ)⟨x, H x⟩`, and on the range of `H`: `⟨Hy, H·Hy⟩ ≥ (1 − κ)‖Hy‖²`.
  That form bound is what Lean proves; it is equivalent to `spec(H) ⊂ {0} ∪ [1 − κ, ∞)` by the
  spectral theorem (not formalized).
  For conditional expectations, the best `c_ij` is the cosine of the Friedrichs angle between the
  two projections, i.e. the **maximal correlation** of the two links under their joint conditional
  law, worst case over the surrounding configuration; `c_ij = 0` when the links share no plaquette.
  (Derivation, not in Lean: the pair inequality is `S² ≥ (1 − c)S` for `S = P_i + P_j`, whose
  spectrum by the two-projection decomposition is `{0, 1, 2} ∪ {1 ± cos θ}`. Check: for Ising it
  gives `ρ = tanh(2J)/2` and reproduces Glauber's exact one-dimensional gap `1 − tanh 2J`.)
* **Block form** (`block_criterion_vec`, `block_criterion`, `gap_of_block_criterion`). Cover the
  lattice by translates of a finite block. If every link lies in exactly `m` blocks, every
  **interacting** pair lies in **exactly** `m₂` blocks and every other pair in at most `m₂`, and
  each block's local generator has gap `γ` (worst case over boundary conditions), then
  `m₂·‖H x‖² ≥ (m₂ − m + γ m)·⟨x, H x⟩`: the global gap is at least `1 − (m/m₂)(1 − γ)`.
  The Lean hypothesis is `n_ij·⟨P_i x, P_j x⟩ ≤ m₂·⟨P_i x, P_j x⟩`; "at most" suffices only where
  the inner product is nonnegative, which holds for commuting projections (that step is not
  formalized). Getting this count wrong is exactly the mistake recorded in
  `EXPERIMENT-RESULTS.md` E6.
* **Sharpness** (`neg_ctrl_kappa_one_no_gap`, `pair_bound_attained`): at `κ = 1` no positive gap
  follows (`p = (1, −1)` meets the hypothesis and has `‖Σp‖ = 0`); and for two vectors of equal norm
  at angle `arccos(−c)` the conclusion holds with equality at `κ = c`, so the bound `1 − κ` cannot
  be improved for a single pair.

These are finite-size criteria in the sense of Knabe: a statement about **one block** — a compact
integral over finitely many copies of SU(3) with arbitrary boundary links — implies a gap in every
volume, with a rate independent of the volume.

Geometry for the 4D Wilson action (derived by counting):

| Block | `m` | `m₂` | local gap needed |
|---|---|---|---|
| pair of links sharing a plaquette | — | — | `κ = 18·ρ < 1` (each link has 18 such neighbours) |
| plaquette (4 links) | 6 | 1 | `γ > 5/6` |
| 3-cube (12 links) | 12 | 4 | `γ > 2/3` |
| hypercube (32 links) | 8 | 4 | `γ > 1/2` |

## Link B → A — from the generator gap to `‖QTQ‖`

Not formalized here; each step is standard, with the assumptions listed.

1. A gap `λ` of `H`, uniform in volume, gives `‖e^{−tH}f − μ(f)‖₂ ≤ e^{−λt}‖f‖₂`.
2. The heat-bath dynamics has bounded range and bounded rates, hence finite propagation speed:
   for bounded observables `f`, `h` supported at distance `d`, `e^{−tH}(fh)` and
   `e^{−tH}f · e^{−tH}h` differ in **sup norm** by `O(‖f‖_∞‖h‖_∞·|supp|·e^{kt − d})`.
3. Choosing `t ∝ d` gives `|Cov_μ(f, h)| ≤ C(f, h)·e^{−m·d}` with `m > 0` depending only on `λ` and
   the range — not on the volume, and with all the support dependence in the prefactor.
4. For a bounded gauge-invariant slice observable `f` and its time translate,
   `Cov_μ(f, τ_n f) = ⟨ψ, T^n ψ⟩` with `ψ = (f − μf)·Ω`, `T` normalized and `Ω` the ground state.
   This needs the limit of infinite temporal extent (so the clustering bound must be uniform in the
   temporal size, which it is) and `Ω > 0` almost everywhere, so that the vectors `fΩ` are dense.
   Link A then gives `‖QTQ‖ ≤ e^{−m}`, uniformly in the spatial volume.

Because `H` acts on all of `L²(μ)`, every sector is covered, including the electric-flux sectors
that contractible loops cannot see (`COUNTEREXAMPLES.md` §3a). Nothing is assumed about which
channel is slowest.

## Link C — can the local hypothesis be verified? Calibration and SU(3)

All numbers in this section are exploratory float64 numerics (Python, see `EXPERIMENT-RESULTS.md`),
not proofs.

### C1. Calibration on the 2D Ising model (true gap computable)

`J_c = 0.4407`. Pair criterion bound `1 − 4ρ(J)` against the exact gap of `H` on tori:

| `J` | bound (pair = 2×2 block) | true gap, 3×3 torus | true gap, 4×4 torus |
|---|---|---|---|
| 0.05 | 0.8007 | 0.8017 | 0.8017 |
| 0.10 | 0.6053 | 0.6138 | 0.6131 |
| 0.20 | 0.2401 | 0.3066 | 0.2992 |
| 0.25 | 0.0758 | 0.1988 | 0.1861 |
| 0.30 | −0.0741 | 0.1218 | 0.1053 |
| 0.40 | −0.3281 | 0.0391 | 0.0246 |

The bound is valid and nearly sharp at small `J`; it turns negative at `J* = 0.2747`, 62% of `J_c`.
Enlarging the block helps slowly: `2×3 ∪ 3×2` blocks give `J* = 0.2816` (64%). A `3×3` computation
was started and had not finished at the time of writing (**NOT_RUN to completion**).

Lesson: these criteria are sound and cheap, but worst-case boundary conditions make them
conservative, and block enlargement converges slowly toward the critical point. They are a tool
for a definite coupling window, not a route to criticality.

### C2. U(1) in four dimensions (a theory that must fail at weak coupling)

* Pair criterion `18·ρ < 1`: holds for `β < 0.111`. On a grid of boundary fields the worst case was
  always **zero boundary field**, where `ρ = I₁(β)/I₀(β)`.
* Plaquette-block criterion (`γ > 5/6`): sampled worst case gives a threshold near `β ≈ 0.33`; the
  worst fields found are frustrated (strong fields on all four links with a phase `π` on one). This
  is a sampled supremum, hence optimistic; with zero field only it would read `≈ 0.74` (linear
  interpolation of the zero-field column of the receipt).
* Both are below the deconfinement transition (`β_c ≈ 1.01`, a numerical value), as they should be:
  U(1) is expected to be massless beyond it (rigorous at sufficiently weak coupling, Villain form). The criterion passes the abelian sanity check — it never certifies a gap where none exists.

### C3. SU(3): the zero-field shortcut is false

At zero boundary field the two-link conditional law is a convolution kernel on SU(3); its maximal
correlation is the largest non-trivial normalized character coefficient, `u₃(β)` (fundamental
representation; numerically `u₃ ≥ u₈, u₆, u₁₀, u₁₅` on `0.05 ≤ β ≤ 30`). In U(1) and SU(2) the zero
field was the worst case in every test, which suggested the one-line criterion `18·u₃(β) < 1`
(`β < 0.9289`) for SU(3).

**That hypothesis was tested and is refuted** (`experiments/su3_central_field.py`, receipt
`su3_central_field.txt`). For central boundary fields the problem reduces exactly to class
functions on the maximal torus, which gives a lower bound on the true maximal correlation `ρ`:

| β | `u₃` (zero field) | `ρ` at the worst admissible central field | ratio | `18·ρ` |
|---|---|---|---|---|
| 0.05 | 0.002789 | 0.002905 | 1.04 | 0.052 |
| 0.20 | 0.011296 | 0.013103 | 1.16 | 0.236 |
| 0.451 | 0.025995 | 0.033923 | 1.31 | 0.611 |
| 0.60 | 0.034993 | 0.046774 | 1.34 | 0.842 |
| 0.75 | 0.044253 | 0.058877 | 1.33 | 1.060 |
| 0.9289 | 0.055557 | 0.075315 | 1.36 | 1.356 |

"Admissible" means the field is `(β/3)·(sum of five staples)` with each staple a centre element —
configurations that actually occur. Values are converged to seven digits across four grid sizes.

* **Cause (derived, checked numerically).** `3 ⊗ 3 ⊗ 3` contains the singlet, so under Haar measure
  `E[(Re tr U)³] = 1/4 ≠ 0`. A central field therefore changes the variance of `Re tr U` at first
  order, and a positive field increases it. U(1) and SU(2) have no cubic invariant, which is why
  their numerics did not show the effect. The simplest boundary — all five staples equal to the
  identity, i.e. an ordered neighbourhood — is already worse than zero field.
* **Unbounded fields saturate the classical bound.** A field `−s·1` concentrates each link on the
  two non-trivial centre elements; as `s → ∞` the pair becomes a two-state system with
  `ρ → tanh(3β/4)` (derived). Measured at β = 0.451: `ρ = 0.038, 0.081, 0.234, 0.284` for
  `s = 1, 5, 20, 40`, against `tanh(3β/4) = 0.326`. So the Hopf–Birkhoff bound is sharp for
  arbitrary product tilts, and any improvement must use the bound `|S| ≤ 5β/3` on the field.

* **Non-central fields were searched** (`EXPERIMENT-RESULTS.md` E10; Monte Carlo, exploratory).
  Two findings. (i) For β > 0.65 the worst *real* scalar field is not the fully ordered boundary
  but an interior one, `S = (β/3)·t·1` with `t·β/3 ≈ 1.07` (`t` = 4.6 at β = 0.70); it is admissible
  only through non-central staples. By deterministic quadrature of the class-function lower bound
  (three values at β = 0.70 reproduced in Wolfram; Monte Carlo ratios of the full `ρ` agree) it
  lies 0.2% above the fully ordered value (5,0,0)/(5,0,0) at β = 0.70 and 0.9% above it at
  β = 0.75. From β ≈ 0.745 the central pair (4,0,1)/(4,1,0) is worse still, by under 0.1%.
  (ii) Beyond that family — 231 central pairs with the full `ρ`, torus-aligned and Haar-random
  staples, local climbs from random and from structured starts — no configuration visited
  exceeded the best scalar/central one. Apparent gains of 1–3% from long climbs turned out to be
  fits to the fixed search sample: on independent samples no endpoint exceeded the scalar
  optimum. The search is weak — from random starts the climbs did not even reach the known
  maximum — so this is an absence of a counterexample among the fields tried, not a bound.
* **Zero field is not the worst boundary and lies below every random one.** Every one of 500
  Haar-random staple sets gave a larger `ρ` than zero field on the same sample (7.5–13% larger on
  average), and ordered boundaries give 31–34% more. Whether zero field is the minimum was not
  investigated.

Consequences, with the three statements kept apart:

| Statement | Range | Status |
|---|---|---|
| Worst-case `ρ ≤ tanh(3β/4)` (Hopf–Birkhoff) ⇒ `18ρ < 1` | `β < 0.0742` | rigorous (classical inequality; not formalized here) |
| Repository Paper #392 (Dobrushin/Wasserstein) | `β ≤ 0.451` | Lean-verified upstream |
| `18·u₃(β) < 1` as a sufficient condition | — | **FAIL**: the hypothesis (zero-field extremality) is false for SU(3) |
| Best the pair criterion could possibly certify | `β < 0.709` at most | measured upper limit: an admissible scalar field gives `18ρ ≥ 1` from β = 0.7090 (deterministic quadrature of a lower bound on `ρ`, not a proof; 0.7113 with central staples only). The true limit may be lower |
| Pair criterion on `0.451 < β < 0.709` | — | **open**: the search found no admissible field with `18ρ ≥ 1` there (largest value found: `18ρ = 0.917` at β = 0.65, `0.988` at β = 0.70), but no upper bound on `ρ` was proved |

At β = 0.451 the worst value found is `18ρ = 0.61 < 1`, consistent with the repository's theorem
there. Whether the pair criterion holds for **all** admissible fields on `0.451 < β < 0.709` is
open; it needs a bound on `ρ` over fields with `|S| ≤ 5β/3`. The numerics indicate the size such a
bound would need: `ρ ≤ 1.34·u₃(β)` would carry the criterion to β ≈ 0.70. For β ≤ 0.75 the
quadrature ratios found stay at or below 1.337 and the three-seed Monte Carlo means at or below
1.339, so the margin to 1.34 is smaller than the Monte Carlo resolution (single seeds reach
1.343), and at β = 0.9289 the ratio is 1.36. No such bound was attempted.

The zero-field statement remains numerically supported for U(1) (β ∈ [0.02, 1.0]) and SU(2)
(β ∈ {0.5, 1, 2, 4}; exact value `I₂/I₁` reproduced), where it is still only a conjecture.
For general kernels product tilts can raise the maximal correlation (explicit 3×3 example:
0.250 → 0.332, `receipts/tilt_counterexample.txt`).

### C4. What the block form would need

For plaquette blocks one needs the 4-link conditional gap `γ(β) > 5/6` for **all** boundary
configurations; for 3-cubes `γ > 2/3`. The U(1) experiment shows the infimum is attained at
frustrated boundary fields, far from zero field, so a zero-field character computation is not
enough. No SU(3) block computation was done (**NOT_RUN**).

## Survival under renormalization

* The pair form does not need nearest-neighbour or Wilson-form interactions. For a quasi-local
  effective action it needs only `sup_i Σ_j ρ_ij < 1`. In principle it can be applied to a blocked
  measure, provided the blocked conditional laws are controlled — which is exactly the analytic
  input (polymer expansion of the effective action with summable tails) that Paper #414 models
  abstractly and does not derive from the Wilson measure.
* The criterion certifies a gap of order one **in units of the lattice it is applied on**. A
  physical mass gap follows only if it is applied on a lattice whose spacing is a fixed physical
  length, i.e. to the effective measure after `~log(1/aΛ)` blocking steps. Applied at the bare
  scale it can only succeed at strong coupling.
* Nothing here shows that a spectral bound is preserved by a blocking step. Blocking is a
  conditional expectation; it does not increase the correlation length in physical units, but
  proving that for the Hilbert-space gap requires the relation between the blocked transfer
  operator and the original one, which is not available for the Balaban-type averaging used in the
  repository.

See `CONTINUUM-OBSTRUCTIONS.md`.

## Summary of what Phase 4 established

* PROVED (Lean): the operator-level bridge from dense all-time decay to a norm bound, and the two
  finite-size criteria for sums of orthogonal projections (operator form), with sharpness lemmas.
  Their application to the Wilson heat-bath generator is argued in prose.
* EXERCISED (numerics): the criteria are valid and conservative on Ising; they correctly fail for
  weakly coupled U(1).
* FAIL (own hypothesis, refuted): zero-field extremality does not hold for SU(3); the criterion
  `18·u₃(β) < 1` is not sufficient. Cause: the cubic invariant of SU(3). The pair criterion cannot
  certify anything beyond `β ≈ 0.71` (0.709 once non-central fields are included).
* EXERCISED (numerics, a weak search and not a bound): among the admissible non-central fields
  visited nothing worse than the best scalar/central configuration was found, so the criterion is
  not ruled out on
  `0.451 < β < 0.709`; proving it there needs an upper bound on `ρ` that was not attempted.
* NOT established: any SU(3) gap beyond the repository's `β ≤ 0.451`; any statement at the
  crossover; any continuum statement.
