# COLLECTIVE-DYNAMICS — the gluon field as a coupled system

Phase 3 asks whether treating the field as a collective, coupled system reveals structure that
single-observable estimates miss. Findings are labelled **measured** (numerics in this branch),
**derived** (follows by a short argument from definitions), or **literature** (standard, cited, not
re-proved here).

## 1. Sector structure: the full Hilbert space is not one channel

On a periodic spatial torus the transfer operator `T` commutes with the centre (1-form) symmetry
`Z_3³`: multiply every link crossing a fixed plane by a centre element. The slice Hilbert space
splits into 27 electric-flux sectors,

```
𝓗 = ⊕_{e ∈ Z_3³} 𝓗_e ,      ‖QTQ‖ = max( q_vac , max_{e≠0} q_e ).
```

* Every contractible Wilson loop is centre-invariant. Acting on the vacuum, the algebra of
  contractible loops generates only `𝓗_0`. (derived)
* `q_e` for `e ≠ 0` is set by the energy of a flux tube wrapping the torus ("torelon"). In a
  confining phase it is `≈ exp(−σ L)`; in a centre-broken phase it tends to 1. (literature)
* **Measured** in `Z_3` and `Z_2` gauge theory (`COUNTEREXAMPLES.md` §3a): the largest non-vacuum
  eigenvalue of `T` belongs to a flux sector at every coupling tested; beyond the transition it is
  `0.999988` (`Z_3`, `3×3`, β = 3) while the plaquette channel shows ratios of `10⁻⁴`.

Consequence (derived): a full-Hilbert-space gap on the periodic torus, uniform in the volume, is
**strictly stronger** than a mass gap for local observables. It also forces the flux-sector
energies to stay bounded away from the vacuum, i.e. it excludes centre-symmetry breaking. The
deconfined phase of `Z_3` gauge theory has a mass gap for local observables in infinite volume and
no gap on the torus Hilbert space. So Paper #392's theorem at `β ≤ 0.451` contains two physical
statements at once — a glueball gap and unbroken centre symmetry — and any extension to weak
coupling must prove both.

## 2. Confinement and the mass gap are logically independent

"Avoid assuming that confinement alone implies a mass gap." Concretely:

| Example | Area law / centre symmetry | Gap for local observables | Gap on torus Hilbert space |
|---|---|---|---|
| `Z_3` gauge theory, weak coupling (measured, finite volume) | no (perimeter law) | yes (discrete group, no massless mode) | **no** (`q → 1`) |
| 4D compact U(1), weak coupling (literature: Guth; Fröhlich–Spencer) | no | **no** (photon) | no |
| Pure gauge theory × decoupled massless scalar (trivial construction) | yes | **no** | no |
| SU(3) Wilson, `β ≤ 0.451` | yes (literature: Osterwalder–Seiler strong-coupling area law; not in the Lean suite) | yes | yes (the Lean-verified statement of #392) |

The first row is a gap without confinement; the third is confinement (of the gauge factor) without
a gap. Neither implication holds without using more of the structure. For pure SU(3) the two are
expected to hold together, but they are separate theorems: one about `q_vac`, one about `q_e`.

## 3. Electric and magnetic parts: where the difficulty sits

In temporal gauge `T = M K M` with `M` multiplication by `exp(½·β·Σ_p Re tr U_p / 3)` (spatial
plaquettes) and `K` the product over links of convolution with the one-link heat-bath kernel.

* In the spin-network (character) basis `K` is **diagonal**: a network with representation `λ_ℓ` on
  link `ℓ` has eigenvalue `∏_ℓ u_{λ_ℓ}(β)`, where `u_λ` is the normalized character coefficient of
  `exp(β Re tr U / 3)`. (derived)
* The largest non-trivial gauge-invariant eigenvalue of `K` is `u₃(β)^min(4, L)`: a single
  fundamental plaquette (`u₃⁴`) for `L ≥ 4`, a fundamental winding loop (`u₃^L`) on smaller tori —
  assuming `u₃ = max_λ u_λ`, which was checked numerically against four other representations only. **Measured**: `u₃(6.0) = 0.4225`, so `u₃⁴ = 0.0319`; `u₃ ≥ u₈, u₆, u₁₀, u₁₅` on
  `0.05 ≤ β ≤ 30`.
* `M` is a bounded multiplication operator. In the same basis it is a hopping operator: it adds or
  removes a fundamental loop around a plaquette (fusion rules).

So `K` alone would give `‖QKQ‖ = 0.032` at β = 6 (for `L ≥ 4`), a mass of 3.4 in lattice units, while the actual
lattice glueball mass there is below 1 and decreases like `exp(−1.196 β)`. The closing of the gap
toward the continuum is therefore **not** visible in either factor separately. It is a collective
effect: the true vacuum is a coherent superposition of arbitrarily many loops, and the lowest
excitation is a long-wavelength modulation of that condensate.

This explains the range of every "contraction of `K` beats growth of `M`" argument — Dobrushin,
Wasserstein, cluster expansion, and the pair criterion of `OPERATOR-BRIDGE.md` alike. They treat
`M` as a perturbation of a product state. They work while the vacuum is close to the product
(strong-coupling) vacuum and are expected to fail before the crossover. The repository's `β ≤ 0.451` is of this
type, and so is the pair criterion studied here, whose reach is at most `β ≈ 0.71` (0.709 with
non-central boundary fields included).

## 4. Makeenko–Migdal as a coupled hierarchy

The lattice loop equation for a link `ℓ` on a loop `C` reads schematically (derived from invariance
of Haar measure under translation of `U_ℓ`):

```
(Casimir term) · ⟨W(C)⟩ = (β/2N) Σ_{p∋ℓ} [ ⟨W(C·p)⟩ − ⟨W(C·p⁻¹)⟩ ] + (splitting/joining terms at self-intersections).
```

Three structural facts:

1. **It is an infinite linear system on multi-loop space, not on single loops.** At finite `N` the
   splitting terms are `⟨W(C₁)W(C₂)⟩`, not products of expectations; closing the system on single
   loops is the large-`N` factorization, unavailable at `N = 3`. Paper #404's finite systems
   (`FeasibleSysA/B`) are a truncation of this hierarchy; a feasible point of SysA is constructed for
   the free-boundary box, none for SysB (see `ADVERSARIAL-AUDIT.md`).
2. **Diagonal and off-diagonal parts both scale with the loop length.** The Casimir term is
   `∝ |C|`; the deformation term is `∝ β·|C|·2(d−1)/2N`. The hierarchy is a contraction, and
   determines the expectations, only when `β` is small compared with the Casimir — the radius of
   the strong-coupling expansion. Beyond it the equations remain true but no longer determine the
   solution by iteration; positivity constraints must be added (the loop-equation bootstrap in the
   literature does exactly this, and obtains bounds on loop expectations, not on spectral gaps).
3. **Loop equations are stationarity conditions, and stationarity carries no rate.** They state
   `⟨𝓛 F⟩ = 0` for the Langevin generator `𝓛` and all loop functionals `F`: the measure is invariant.
   A mass gap is a statement about the *spectrum* of a dynamics on the complement of the
   constants, not about its invariant state. The `Z_3` and free-photon examples of
   `COUNTEREXAMPLES.md` satisfy their own loop equations exactly and have `‖QTQ‖ → 1` or no gap.

The natural strengthening is therefore to pass from "`μ` is invariant" to "a local reversible
dynamics with invariant measure `μ` has a gap on `L²(μ)`" — a Poincaré inequality. Two such dynamics
should be kept apart: the Langevin diffusion (whose stationarity gives the loop equations; no
strict finite propagation speed) and the single-link heat-bath dynamics (bounded jumps, finite
propagation speed). The finite-size criteria of `OPERATOR-BRIDGE.md` bound the heat-bath generator;
its gap implies exponential clustering and hence a transfer gap in every sector, flux sectors
included. No statement about the Langevin gap is made here.

## 5. Variational bounds point the wrong way

Finite families of loops (single channel or coupled, any number of operators) yield Rayleigh–Ritz
estimates. For the transfer operator these are rigorous **lower** bounds on the top eigenvalue of
a sector, i.e. **upper** bounds on the mass (`one_step_ratio_le_top`). A lower bound on the mass
needs control of the orthogonal complement of the family. Classical complement bounds (Temple,
Weinstein) need an a-priori lower bound on the *next* level, which is the same problem again.
A generalized-eigenvalue analysis over more loop operators improves the upper bound and never
produces a lower bound.

## 6. Finite-volume collective effects seen in the experiments (measured)

* Inside the zero-flux sector the gap also dips near the transition: `Z_2`, `4×4`, β = 0.7:
  `q_vac = 0.330` with plaquette ratios `0.117, 0.161, 0.217, 0.271` climbing toward it;
  `Z_3`, `3×3`, β = 1.1: `q_vac = 0.239`. The slow mode is a collective (order-parameter-like)
  excitation with small overlap on a single plaquette.
* The flux-sector eigenvalue rises with `L` on the deconfined side (`Z_3`, β = 2: `0.985` at `2×2`,
  `0.99885` at `3×3`) and is small on the confined side, the expected `exp(−σ L)` versus tunnelling
  behaviour.

## 7. Candidate mechanisms worth pursuing — and their status

| Idea | Why it might work | Status |
|---|---|---|
| Sector-resolved gap: prove `q_vac` and `q_e` separately | They have different physics (glueball vs string tension); `q_e` is accessible to centre-vortex / 't Hooft-loop duality arguments | PROPOSED |
| Poincaré inequality on loop space (gap of `𝓛`) | Upgrades loop equations from stationarity to dynamics; has a finite-size criterion | abstract criterion PROVED; SU(3) hypothesis open beyond strong coupling |
| Criteria restricted to typical rather than worst-case boundary conditions | Worst-case (frustrated) boundaries are what kills the block criterion (U(1) experiment) while being atypical (their probability was not quantified) | PROPOSED; no formulation proved. **Measured** for the SU(3) pair (E10): Haar-random staples give a correlation 11–16% above the zero-field value `u₃` on average (uncorrected 40 000-point Monte Carlo), the worst boundary found 31–34% above — a margin of roughly 15–20%, with the worst case found being the ordered or nearly ordered neighbourhood. The Gibbs distribution of boundaries was not sampled |
| Cubic invariant of SU(3) (`3 ⊗ 3 ⊗ 3 ∋ 1`, `E[(Re tr U)³] = 1/4`) | A structure U(1) and SU(2) lack; it couples the centre-like part of a neighbourhood to link fluctuations at first order | **measured** (`EXPERIMENT-RESULTS.md` E9, E10): it makes ordered and centre-valued neighbourhoods *more* correlated than disordered ones, so it works against local criteria rather than for them; within the real scalar family `S₁ = S₂ = s·1`, `s > 0`, the effect saturates at `s ≈ 1.07`, beyond which more order lowers the correlation again (not so for other directions: for `−s·1` it grows monotonically) |
| Using non-abelian structure explicitly | Every tool above also applies to U(1), where the conclusion is false at weak coupling; a successful argument must fail for U(1) | necessary condition; no such argument found here |

No new mechanism for the weak-coupling gap was established in this work.
