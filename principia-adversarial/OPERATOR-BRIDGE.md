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
| B | finite local "angle" checks ⇒ gap of the heat-bath generator, in any volume | **PROVED** as abstract operator theorems (Lean, `KnabeGibbsBridge.lean`) |
| B→A | heat-bath gap ⇒ exponential clustering ⇒ hypothesis of A for the transfer operator | standard (finite propagation speed); **NOT formalized here** |
| C | verifying the local hypothesis of B for the SU(3) Wilson measure | rigorous only for β < 0.0742 here; larger range **PROPOSED**, not proved |

Honest position: this does **not** extend the rigorous SU(3) range beyond the repository's
`β ≤ 0.451` (Paper #392). What it adds is the correct shape of the missing statement, a proof that
this shape suffices, a finite criterion whose hypothesis is a compact-group integral, and
numerical evidence on where that criterion can and cannot reach.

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
  So `spec(H) ⊂ {0} ∪ [1 − κ, ∞)`.
  For conditional expectations, the best `c_ij` is the cosine of the Friedrichs angle between the
  two projections, i.e. the **maximal correlation** of the two links under their joint conditional
  law, worst case over the surrounding configuration; `c_ij = 0` when the links share no plaquette.
* **Block form** (`block_criterion_vec`). Cover the lattice by translates of a finite block. If
  every link lies in `m` blocks, every interacting pair lies in at most `m₂`, and each block's local
  generator has gap `γ` (worst case over boundary conditions), then
  `m₂·‖Σ p‖² ≥ (m₂ − m + γ m)·Σ‖p‖²`: the global gap is at least `1 − (m/m₂)(1 − γ)`.
* **Negative controls** (`neg_ctrl_kappa_one_no_gap`, `neg_ctrl_pair_equality`): at `κ = 1` the
  conclusion fails (`p = (1, −1)`), and the pair constant is attained, so neither can be improved
  in general.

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

Not formalized here; each step is standard.

1. A gap `g` of `H`, uniform in volume, gives `‖e^{−tH}f − μ(f)‖₂ ≤ e^{−gt}‖f‖₂`.
2. The heat-bath dynamics has bounded range and bounded rates, hence finite propagation speed:
   for observables supported at distance `d`, `e^{−tH}(fg)` and `e^{−tH}f · e^{−tH}g` differ by
   `O(|supp|·e^{kt − d})`.
3. Choosing `t ∝ d` gives `|Cov_μ(f, g)| ≤ C(f, g)·e^{−m·d}` with `m > 0` depending only on `g` and
   the range — not on the volume, and with all the support dependence in the prefactor.
4. For a slice observable `f` and its time translate, `Cov_μ(f, τ_n f) = ⟨f, T^n f⟩` on the vacuum
   complement. Local gauge-invariant slice functions are dense. Link A then gives
   `‖QTQ‖ ≤ e^{−m}`, uniformly in the spatial volume.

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
  is a sampled supremum, hence optimistic; with zero field only it would read `≈ 0.73`.
* Both are below the deconfinement transition `β_c ≈ 1.01`, as they must be: U(1) has no gap beyond
  it. The criterion passes the abelian sanity check — it never certifies a gap where none exists.

### C3. SU(3)

At zero boundary field the two-link conditional law is a convolution kernel on SU(3); its maximal
correlation is the largest non-trivial normalized character coefficient, `u₃(β)` (fundamental
representation; numerically `u₃ ≥ u₈, u₆, u₁₀, u₁₅` on `0.05 ≤ β ≤ 30`).

| β | `u₃(β)` | `18·u₃` |
|---|---|---|
| 0.451 | 0.02600 | 0.468 |
| 0.75 | 0.04425 | 0.797 |
| 0.9289 | 0.05556 | 1.000 |
| 1.0 | 0.06013 | 1.082 |
| 6.0 | 0.42253 | 7.6 |

Three different statements must be kept apart:

| Statement | Range | Status |
|---|---|---|
| Worst-case `ρ ≤ tanh(3β/4)` (Hopf–Birkhoff oscillation bound) ⇒ `18ρ < 1` | `β < 0.0742` | rigorous (classical inequality; not formalized here) |
| Repository Paper #392 (Dobrushin/Wasserstein, sharper constants) | `β ≤ 0.451` | Lean-verified upstream; reproduced in the audit |
| `18·u₃(β) < 1`, **if** zero boundary field maximizes the two-link maximal correlation | `β < 0.9289` | **PROPOSED**; conditional on the conjecture below |

**Zero-field extremality conjecture.** For `G = U(1), SU(2), SU(3)` and the two-link law
`∝ exp(β·Re tr(U₁U₂)/N + Re tr(U₁S₁) + Re tr(U₂S₂))`, the maximal correlation is largest at
`S₁ = S₂ = 0`.

Evidence: U(1), all β tested in `[0.02, 1.0]`; SU(2), β ∈ {0.5, 1, 2, 4} on a grid of field
strengths and relative orientations (zero field was the maximizer in every case, matching the exact
value `I₂(β)/I₁(β)`). Not tested for SU(3) (a 16-dimensional quadrature; **NOT_RUN**).

Caveats that keep this a conjecture: (i) arbitrary product tilts *can* increase maximal correlation
(explicit 3×3 example: 0.250 → 0.332, `receipts/tilt_counterexample.txt`), so any proof must use the specific `exp(Re tr(U S))` form;
(ii) the grids are finite; (iii) even if true, `β < 0.93` is still deep in the strong-coupling
regime — the pair criterion cannot reach the crossover (`β ≈ 5.7–6`), where `18·u₃ ≈ 7`.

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

* PROVED (Lean): the logical bridge from dense all-time decay to `‖QTQ‖ ≤ q`, and the two
  finite-size criteria for sums of projections, with negative controls.
* EXERCISED (numerics): the criteria are valid and conservative on Ising; they correctly fail for
  weakly coupled U(1).
* PROPOSED: zero-field extremality, which would give a clean SU(3) window `β < 0.9289` with a
  one-line criterion `18·u₃(β) < 1`.
* NOT established: any SU(3) gap beyond the repository's `β ≤ 0.451`; any statement at the
  crossover; any continuum statement.
