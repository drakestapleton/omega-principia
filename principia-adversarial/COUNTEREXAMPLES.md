# COUNTEREXAMPLES — what one-step correlator contraction does and does not prove

Target: the inference behind Paper #404's "`β = 0.5` single-plaquette one-step contraction
`|C_c(1)| ≤ 0.60·C_c(0)`", read as evidence for a mass gap.

**Result.** The inference is invalid, at three levels of concreteness:

1. an exact abstract counterexample (machine-checked in Lean, and in seeded Omega);
2. scalar spectral-data theorems (Lean): a one-step ratio fixes nothing about the asymptotic
   rate, and a slow mode of arbitrarily small weight changes no correlator value by more than ε;
3. two gauge-theory realizations that satisfy reflection positivity, gauge invariance and loop
   equations of the same type, where the one-step plaquette ratio is tiny while the full-space
   contraction constant is ≈ 1 (finite `Z_3`/`Z_2` gauge theory, full-spectrum float64 numerics) or the theory is
   exactly massless (free lattice photon, model calculation).

None of this is a counterexample to the SU(3) theory having a gap. It shows that the listed
constraints do not imply one.

---

## 1. The abstract counterexample

Normalized positive transfer operator `T = diag(1, 1/2, 99/100)`, vacuum `e₀`, centered observable
with spectral weights `4/5` on the `1/2` mode and `1/5` on the `99/100` mode:

```
C(t) = (4/5)(1/2)^t + (1/5)(99/100)^t
```

| Quantity | Value | Where verified |
|---|---|---|
| `C(1)/C(0)` | `299/500 = 0.598` exactly | Lean `prompt_instance_initial_ratio`; Omega `P1` |
| `C(1) ≤ 0.60·C(0)` | true | Lean `prompt_instance_satisfies_060_contraction`; Omega `P2` |
| `C(2) ≤ 0.60·C(1)` | **false** (`0.39602 > 0.3588`) | Lean `neg_ctrl_contraction_fails_at_t1`; Omega `N1` |
| `C(t+1)/C(t)`, `t = 0..7` | 0.598, 0.662, 0.742, 0.823, 0.888, 0.933, 0.959, 0.974 | Omega `ratio_permille` |
| `lim C(t+1)/C(t)` | `99/100` | Lean `prompt_instance_asymptotic_ratio` |
| effective mass at `t = 0` | `-ln 0.598 = 0.514` | derived |
| true mass | `-ln 0.99 = 0.01005` | derived; ratio 51× |

The `0.60` contraction holds for exactly one step and already fails at the next.

## 2. The general statements (Lean, `lean/HiddenSlowMode.lean`)

All unconditional; axioms `[propext, Classical.choice, Quot.sound]` only. Scope: these are
statements about real sequences `C(t) = Σ w_k λ_k^t` (spectral data of one observable), not about
operators or several observables at once. The operator-level versions of log-convexity and ratio
monotonicity are `log_convex` and `ratio_mono` in `lean/DenseDecayBridge.lean`.

* **`one_step_ratio_no_gap`.** For every `0 < q < s < 1` there is a two-mode correlator with
  nonnegative weights, nonnegative spectrum, `C(0) = 1`, one-step ratio **exactly** `q`, and
  asymptotic ratio `s` (the witness has modes `0` and `s`, so the transfer operator has a kernel). Letting `s → 1` at fixed `q` makes the mass arbitrarily small.
* **`ratio_tendsto_hidden`.** Take *any* correlator decaying at rate `a`. Adding spectral weight
  `ε > 0` at `s > a` forces the asymptotic ratio to `s`, however small `ε` is.
* **`hidden_mode_uniformly_small`.** That perturbation changes every `C(t)` by at most `ε`. So any
  finite set of correlator values, known to any finite precision, is consistent with a slow mode
  arbitrarily close to 1. (The perturbation changes `C(0)` by ε too; it does not preserve exact
  identities among the values.)
* **`corr_log_convex`** (two-mode case; the general case is Cauchy–Schwarz for a positive spectral
  measure). `C(t+1)² ≤ C(t)·C(t+2)`: ratios are non-decreasing. An upper bound on the
  first ratio is the weakest of all the ratio bounds.
* **`one_step_ratio_le_top`** (two-mode case). What a one-step ratio does give: `C(1)/C(0)` is a *lower* bound on
  the top of the spectral support, hence an *upper* bound on the mass.

Paper #404 itself proves the log-convexity (`C_c(1)² ≤ C_c(0)·C_c(2)` on the torus), so within its
own framework the `t = 0` ratio can only underestimate later ratios.

**Consequence.** The direction of the inequality matters. `|C(1)| ≤ 0.60·C(0)` says
`m_eff(0) ≥ 0.51`; since `m_eff(t)` decreases to the true mass, this is a statement about a
quantity that sits *above* the mass. It carries no lower bound on the mass at all.

## 3. Do the existing Yang–Mills constraints exclude hidden slow modes?

The constraints actually available in the audited formalization are: reflection positivity,
gauge invariance, Schwinger–Dyson (Makeenko–Migdal) identities for low-order loops, pointwise
bounds on characters, and translation invariance on the torus. The test is whether a theory can
satisfy all of them and still have a slow mode invisible to the single-plaquette channel.

### 3a. Exact finite example: `Z_3` gauge theory (the centre of SU(3))

Wilson action `-β Σ_p Re ω^{U_p}`, 2+1 dimensions, `L×L` spatial torus, temporal gauge. The
transfer operator on the full gauge-invariant slice Hilbert space was diagonalized
(`experiments/zn_gauge_transfer.py`, float64; receipts `zn_*.txt`). Columns: `q_vac` = second
eigenvalue ratio in the zero-flux sector; `q_torelon` = top eigenvalue of the electric-flux
(Polyakov-loop) sectors relative to the vacuum; `q_full = ‖QTQ‖` on the whole space; `r₀` = one-step
ratio of the centered single-plaquette operator.

`Z_3`, `3×3` torus (6561 states per flux sector):

| β | `r₀` (plaquette, one step) | `q_vac` | `q_torelon` | `q_full = ‖QTQ‖` |
|---|---|---|---|---|
| 0.50 | 0.0062 | 0.0064 | 0.0221 | 0.0221 |
| 0.90 | 0.0757 | 0.1663 | 0.3291 | 0.3291 |
| 1.10 | 0.1025 | 0.2389 | 0.8335 | 0.8335 |
| 1.30 | 0.0389 | 0.0797 | 0.9615 | 0.9615 |
| 2.00 | 0.0028 | 0.0037 | 0.99885 | 0.99885 |
| 3.00 | 0.00013 | 0.00013 | 0.999988 | 0.999988 |

`Z_2`, `4×4` torus (32768 states per sector), same pattern: at β = 2.0, `r₀ = 0.00034` and
`q_full = 0.999999`.

Reading:

* At every coupling the one-step plaquette ratio satisfies a "contraction" far stronger than 0.60.
* On the deconfined side the full-space contraction constant approaches 1: `1 − q = 0.17` at
  β = 1.1, `0.04` at 1.3, `10⁻³` at 2.0, `10⁻⁵` at 3.0. The slow modes are the
  **electric-flux sectors**: states carrying centre flux around the torus. Every contractible
  Wilson loop commutes with the centre symmetry, so acting on the vacuum it never leaves the
  zero-flux sector. These modes are invisible to *every* local loop observable, not just the
  plaquette — an exact gauge-theory realization of the hidden mode of §1.
* Their degeneracy with the vacuum sharpens with `L` (compare `2×2`: 0.985 at β = 2; `3×3`: 0.99885),
  the finite-volume signature of deconfinement.
* **Small-torus caveat.** On the confined side (β ≲ 0.9) the flux sector also has the larger
  eigenvalue in these tables, but that is an artefact of `L ≤ 4`: at strong coupling a winding loop
  costs `u^L` and a plaquette `u⁴`, so for `L < 4` the torelon is trivially lighter. It is not
  evidence of a hidden slow mode at large `L`, where the torelon decays like `exp(−σL)`. The
  hidden-mode statement rests on the deconfined-side rows.
* Even inside the zero-flux sector, near the transition (β ≈ 0.9–1.1) the plaquette ratios climb
  with `t` (0.076, 0.092, 0.114, 0.135 at β = 0.9) toward `q_vac = 0.166`: slow modes hidden from the
  one-step ratio exist within the vacuum sector too.

This model has reflection positivity, exact gauge invariance, centre symmetry and (discrete) loop
identities. It shows those properties are compatible with `‖QTQ‖ → 1`.

### 3b. A gapless theory with a tiny one-step ratio: the free lattice photon

Gaussian lattice Maxwell theory in 4 dimensions (`experiments/u1_free_photon.py`; a model
calculation, exact for the Gaussian measure). For the spatial plaquette at time separation `t`:

| `t` | 0 | 1 | 2 | 3 | 5 | 9 |
|---|---|---|---|---|---|---|
| field-strength ratio `C_F(t+1)/C_F(t)` | 0.138 | 0.162 | 0.203 | 0.267 | 0.437 | 0.639 |
| cos-plaquette ratio (β → ∞) | 0.019 | 0.026 | 0.041 | 0.072 | 0.191 | 0.408 |

(`32³×128`; on `16³×64` the first three field-strength ratios are 0.1377, 0.1618, 0.2023.)
`t⁴·β·C_F(t)` falls slowly from 0.106 to 0.098 over `t = 8..11` around the continuum value
`1/π² = 0.1013` (no clean plateau; the drift is a finite-spatial-size effect): power-law decay,
zero mass. The one-step ratio is 0.019 — thirty times stronger than the
0.60 of #404 — in a theory with **no gap**. Compact U(1) in four dimensions is rigorously known to
have a massless phase at weak coupling in the Villain form (Guth 1980; Fröhlich–Spencer 1982) and
is expected to for the Wilson form; the numbers here are the Gaussian-model values and are not
claimed as theorems about the compact theory.

### 3c. Answer

No. Reflection positivity, gauge invariance, low-order loop equations and character bounds do not
exclude hidden slow modes. They hold in abelian and discrete gauge theories that are gapless or
have `‖QTQ‖ → 1`. Any valid argument for SU(3) must use something these models lack — the
non-abelian structure — and must control the whole vacuum complement, including centre-flux
sectors, for all times. The U(1) test is the standard sanity check: an argument that would also
"prove" a gap for weakly coupled U(1) is wrong.

## 4. Boundary conditions, completeness and other hidden assumptions

* **Which reflection positivity.** #404 proves site-plane RP on the torus (even side) and both
  site-plane and diagonal RP only on the free-boundary box. The transfer operator of #392 is the
  link-plane (half-integer) reflection structure on a periodic spatial torus with infinite time.
  These are three different settings; results do not transfer between them without proof.
* **Free vs periodic boundaries.** The free-boundary box has no translation invariance and no
  electric-flux sectors; the periodic torus has both. A bound proved in one says nothing about the
  slow modes of §3a in the other.
* **Spectral completeness.** In finite volume the transfer operator is compact, so "every
  eigenvalue ≤ q" does give `‖QTQ‖ ≤ q` (as in #392). In infinite volume the spectrum is continuous
  and eigenvector statements are empty; the right formulation is a norm bound, obtained as in
  `lean/DenseDecayBridge.lean` from uniform-rate decay on a dense family.
* **Which family is dense.** Contractible Wilson loops generate only the zero-flux sector. On a
  periodic torus a "full Hilbert space" statement needs winding loops too. #392 handles this
  (its `excitedSpace` is all gauge-invariant functions); any extension that tracks only local loop
  observables would silently drop the sectors of §3a.
* **Order of limits.** At fixed lattice size the flux-sector splitting vanishes as β → ∞, so the
  finite-volume gap closes in lattice units. A continuum statement must take volume to infinity
  in physical units first. See `CONTINUUM-OBSTRUCTIONS.md`.

## 5. Reproduce

```
# Lean (Lean 4.32.0, Mathlib 81a5d257)
cd principia-adversarial/lean && lake exe cache get && lake build

# seeded Omega, exact integers
OMC=/path/to/omc sh principia-adversarial/experiments/run_omega_cert.sh

# numerics (exploratory: python3 + numpy + scipy)
python3 principia-adversarial/experiments/zn_gauge_transfer.py 3 3
python3 principia-adversarial/experiments/zn_gauge_transfer.py 2 4 0.3 0.5 0.7 0.9 1.1 1.3 1.6 2.0
python3 principia-adversarial/experiments/u1_free_photon.py
```
