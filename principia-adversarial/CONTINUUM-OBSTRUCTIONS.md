# CONTINUUM-OBSTRUCTIONS — what stands between a lattice gap and a continuum mass

A continuum mass gap is not "a positive lattice gap at some β". It is a positive mass in physical
units as the lattice spacing goes to zero. This document lists the obstructions between the
repository's verified results and that statement, ordered from most to least fundamental, and
says for each whether it is a missing proof, a missing link between existing objects, or an
impossibility of the current method.

Labels: **verified** (checked in the audit or by Lean), **derived** (short calculation, inputs
given), **literature**, **open**.

---

## The numbers that set the scale (derived; cross-checked in Wolfram)

One-loop asymptotic freedom for SU(3), `β = 6/g²`, `b₀ = 11/(16π²)`:

| Quantity | Value |
|---|---|
| Change of β per factor-2 change of scale, `12·b₀·ln 2` | `0.5794` |
| Lattice spacing, `a(β)·Λ ∝ exp(−β/(12 b₀))` | `exp(−1.196·β)` |
| Blocking steps from β = 990 down to β ≈ 6 | `≈ 1700` |
| Rigorous full-Hilbert-space gap (Paper #392) | `β ≤ 0.451` |
| Scaling region of the Wilson action (literature) | `β ≳ 5.7–6` |

So the lattice gap that a continuum proof must control is of order `exp(−1.196·β)`: at β = 990 it is
below `10⁻⁵⁰⁰` in lattice units. Any bound of the form "gap ≥ c > 0 uniformly in β" is expected to be false (asymptotic scaling;
not itself a theorem), and any
method whose natural output is an order-one lattice gap can only apply after the lattice has been
coarsened to the physical scale.

## O1. The strong-coupling result does not continue (open; fundamental)

Paper #392 is a theorem about `β ≤ 0.451`. Nothing connects it to larger β:

* There is no proof that the Wilson SU(3) theory has no phase transition between β = 0.451 and
  β = ∞. The numerical evidence is a smooth crossover near β ≈ 5.6; that is evidence, not proof.
* The gap is not known to be monotone or analytic in β.
* At β = 0.451 the certified rate is `−log 0.9995 ≈ 5·10⁻⁴`, while the leading strong-coupling
  estimate of the true mass is `−4·ln u₃ ≈ 14.6` (derived from `u₃(0.451) = 0.0260`). The method is
  at the edge of its range there; it has no margin to extend.

Every argument of Dobrushin / cluster-expansion / pair-criterion type treats the plaquette term
as a perturbation of the product measure (`COLLECTIVE-DYNAMICS.md` §3). Such arguments cannot
cross the crossover, because beyond it the vacuum is not close to a product state. The pair
criterion of `OPERATOR-BRIDGE.md` is subject to the same limit (its reach is at most `β ≈ 0.71`).

## O2. The ultraviolet analysis is not attached to the Wilson measure (missing link; verified)

Audit finding for Paper #414: the two-loop "Balaban" stability theorem is about a hand-written
recursion on a coupling and two site-activity norms (`su3TwoLoopBalaban33Op`). The blocked Wilson measure
(`multiBlockedWilsonLaw`) is defined in the same development and is never related to that
recursion; `wilsonLaw` appears in the stability module only in comments.

What a real link requires (literature: Balaban's programme):

1. a representation of the blocked measure as `exp(−S_k)` with `S_k` = Wilson-type leading term at
   running coupling `g_k` + irrelevant terms + large-field contributions;
2. bounds on the irrelevant terms that hold on the small-field region and analytic control of
   the large-field region;
3. a proof that the recursion for `(g_k, irrelevant norms)` is the one assumed.

The repository formalizes a consequence of (3) with (1)–(2) as unstated background. Balaban's
published results give ultraviolet stability bounds for the partition function; the control of
observables and of the infinite-volume limit along the flow is not a finished theorem in the
literature either. So this is a missing link of the first kind: the hypothesis is the hard part.

## O3. The effective action leaves the Wilson family (verified as a gap in the argument)

After one blocking step the action is no longer a single-plaquette Wilson action. Therefore:

* "β_eff ≤ 0.451" has no meaning for the blocked theory; the strong-coupling theorem is proved
  for the Wilson action only.
* A matching step needs a gap criterion for general quasi-local gauge-invariant actions with
  explicit dependence on the norms of the extra couplings. The pair criterion of
  `OPERATOR-BRIDGE.md` has the right form (`sup_i Σ_j ρ_ij < 1` needs no specific action), but its
  hypothesis for an effective action is unverified.

## O4. The intermediate region (open; this is where the physics is)

Between the scale where `g_k` is small (perturbative control) and the scale where the effective
lattice theory is strongly coupled, neither expansion applies. From the scaling region
(`a ≈ 0.1 fm` at β ≈ 6) to the scale where strong-coupling expansions converge
(`a ≈ 1 fm`) is roughly three to four factor-2 blockings. Papers #415 and #417 probe this
region numerically; the audit found the Lean content to be arithmetic on recorded numbers and
the statistics low. They are evidence about where the crossover is, not a bound.

No rigorous technique is known that controls a non-abelian gauge theory through this region. A
proof must supply one. This is the dominant obstruction.

## O5. Worst-case boundary conditions (limitation of the method; measured for U(1))

Finite-size criteria and Dobrushin-type conditions are uniform over **all** boundary
configurations (complete-analyticity type hypotheses). This is stronger than a mass gap of the
infinite-volume state. In the U(1) block experiment the infimum of the block gap is attained at
frustrated boundary fields that are atypical under the Gibbs measure (probability not quantified)
(β = 0.3: `γ = 0.968` at zero field, `0.859` at the worst field found).

At weak coupling, worst-case boundaries are expected to defeat any such condition even if the
theory is gapped. A method that reaches further must average over boundary conditions (a
"typical boundary" or multiscale criterion). No such criterion is proved here.

## O6. Order of limits and the meaning of "full Hilbert space" (derived; measured in `Z_N`)

* At fixed lattice size `L`, as β → ∞ the electric-flux sectors become degenerate with the vacuum
  (measured in `Z_3`: `q = 0.999988` at β = 3 on `3×3`). A gap in lattice units at fixed `L` closes.
  The physically relevant limit takes `L·a(β)` to infinity first, i.e. `L ≳ exp(1.196·β)` sites.
* Hence uniformity in `L` at each β is indispensable, and the bound must be of the form
  `q(β) ≤ exp(−c·a(β)Λ)` with `c > 0` independent of β. Paper #392 has the uniformity in `L`; the
  β-dependence is exactly what is missing.
* On a periodic torus a full-Hilbert-space gap also asserts that centre symmetry is unbroken
  (`COLLECTIVE-DYNAMICS.md` §1). The Clay formulation concerns the theory on `ℝ⁴` and its vacuum
  sector. The two should be kept as separate targets: glueball gap, and flux-sector energies.

## O7. Spectral bounds are not obviously preserved by blocking (open; hidden assumption)

* The blocked theory has no nearest-slice transfer operator: its action couples many time
  slices. "The gap of the effective theory" has to be read as a decay rate of correlations of
  blocked observables in the original theory.
* Blocked observables are a small subfamily of the fine-lattice Hilbert space — not dense. Decay
  of their correlations is exactly the "finite family" situation of `COUNTEREXAMPLES.md`. To
  conclude a gap of the fine theory one needs decay for a dense family (`DenseDecayBridge`),
  i.e. also for fine observables that the blocking averages out. That requires bounds on the
  fluctuation integrals conditioned on the blocked field, uniformly in the blocked configuration
  — again a statement about the actual blocked Wilson measure (O2).
* Reflection positivity with respect to coarse-lattice planes survives only for blocking kernels
  compatible with the reflection; this must be checked for the averaging actually used, and is
  not addressed in the audited modules.

## O8. Nonuniform constants (verified where they occur)

| Constant | Where | Effect |
|---|---|---|
| Volume prefactor (`L³`-type) in the decay bound | #392 | Harmless for the rate (Link A removes prefactors); but no infinite-volume object is constructed |
| Certified rate `≈ 5·10⁻⁴` at β = 0.451, negative control at 0.46 | #392 | The estimate degenerates at the edge of its own range; not uniform in β |
| Constants of the abstract polymer recursion | #414 | Chosen as parameters; not derived from β, block size or dimension |
| Per-step errors over ≈ 1700 steps | implied by #414 | Must be summable. With `g_k² ∝ 1/k`, `Σ g_k²` diverges and `Σ g_k⁴` converges, so two-loop accuracy of the flow is necessary, and every irrelevant direction needs a contraction factor strictly below 1 with step-independent constants (derived) |
| Free-boundary box vs torus | #404 | Bounds proved on the free box do not transfer to the periodic torus or to infinite volume |

## O9. Lattice gap versus the continuum theory (open; outside the scope of all audited papers)

Even a bound `m(β) ≥ c·Λ_lat(β)` for all β would not finish the problem. One still needs:
existence of the continuum limit of the correlation functions (possibly along subsequences),
the Osterwalder–Schrader axioms for the limit including Euclidean rotation invariance,
non-triviality, and persistence of the gap in the limit (a uniform exponential bound passes to
limits; existence and the axioms do not come for free). None of the audited modules addresses
these.

---

## Which obstruction is dominant?

O4, with O2 as its technical face. Everything verified in the repository lives at one of the two
ends (strong coupling: a genuine theorem; ultraviolet: a model of the expected recursion).
Nothing rigorous spans the region in between. The local criteria studied here do not span it
either: their hypothesis is uniform over boundary conditions, it already fails for SU(3) near
β ≈ 0.71 (pair form; 0.709 from a quadrature of a scalar-field lower bound, and a Monte Carlo
search found nothing worse among the non-central fields it visited), and the same hypothesis fails for U(1) well before its
massless phase — as it must, which is a consistency check on the criteria, not a route forward.

## What would count as real progress

1. A theorem relating the actual blocked Wilson measure to an effective action with explicit
   norms after **one** blocking step at small `g` — in Lean, with the Wilson measure in the
   statement, not in a comment.
2. A gap criterion for quasi-local effective actions that is not worst-case in the boundary
   condition.
3. A separate treatment of flux sectors (centre symmetry) and the vacuum sector.
4. An argument that fails for U(1) at weak coupling, for an identifiable non-abelian reason.

None of these was achieved in this work. The contributions here are the identification of the
invalid inference in #404, the correct operator-level target, proved abstract bridges, and
calibration of what finite-size criteria can deliver.
