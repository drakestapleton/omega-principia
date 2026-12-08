# Find the measurement that breaks the tie

Development research exploration, pure continuum SU(2) Yang–Mills on the Euclidean plane. The single-loop summary loses information about the placement of a loop relative to a second instrument. One additional circular probe suffices. All curves below are exact. The only enumeration is over instrument parameters. No spacetime discretization, mesh, sampled curve, stochastic simulation or refinement limit enters the calculation.

Run from the repository root with Python 3.8+ and the repository's Lean 4.36.0 toolchain (the local lean-toolchain matches proofs/MatmulUniversalLB/lean-toolchain):

    sh experiments/su2_plane_probe/reproduce.sh

The command checks Checks.lean with warnings as errors, runs the three controls, reproduces the selected witness, then checks the separate holdout. search.py can also run alone. The fixed expected witness and holdout occur only on the verification side. See witness.txt for the reference run.

## Experiment and Paper 7

[Paper 7, section “The Continuation-Equivalence Law”](../../paper/continuation_collider.tex) defines equivalence relative to histories H, allowed continuations C, and outcome O, by equality of O for every member of C. Its [Lean development](../../proofs/ContinuationCollider.lean) includes a finite-group holonomy example. Here H consists of descriptions of oriented, simple, piecewise analytic loops; C consists of a baseline (no probe) and circular probes of positive radius in the same physical coordinate frame. Set O(h,empty)=E W(h) and O(h,P)=Cov(W(h),W(P)), using the joint field law. A continuation is an additional measurement on the same realization. Resampling the gauge field independently for the two readings would destroy the signal. Any one unequal outcome refutes the universal equivalence relation. Minimality here is in number of added probes, with zero tied and one sufficient. We make no claim about a globally smallest radius. The finite Q8 model and graph-complexity conclusions of Paper 7 supply no continuum gauge dynamics or coupling convention.

## Imported theory and conventions

The following are the continuum inputs. Checks.lean introduces no axioms for them and does not claim to construct the continuum field.

* **YM1 — planar simple-loop law.** In a based description, a simple loop of area A has central heat-kernel holonomy at time t=g²A, with normalized Haar measure and generator Δ/2. Choose the SU(2) metric so −Δ on spin j has eigenvalue j(j+1). Thus E D_j(U_t)=exp(−t j(j+1)/2) I. We use W=Tr(U)/2 in the fundamental representation. Metric rescalings can be absorbed into g²; matching the Casimir-times-coupling exponent, rather than an unadjusted numerical coupling, fixes the convention.
* **YM2 — planar joint holonomy law.** With paths to a common basepoint and compatible positively oriented boundary generators, holonomies assigned to distinct bounded faces are independent, central heat-kernel increments with their respective area times. For disjoint simple interiors this gives independent trace readings. For nested loops join their boundaries by one exact connector in the annular region. Cutting along it presents the annulus as one face of area A−b; opposite connector traversals carry no area. With a suitable choice of boundary words the two readings have the law W(U), W(VU), with U and V independent at times g²b and g²(A−b). Changes of basepoint conjugate holonomies; cyclic order and orientation choices leave the trace calculation invariant. Crucially YM2 is a joint law; independent face increments cannot be inferred from the one-loop mean alone.
* **YM3 — path composition and planar invariance.** Holonomy respects oriented concatenation and increasing reparameterization, with transport along a reversed connector inverted. The planar law is invariant under common area-preserving Euclidean translations. This also follows for the pair calculations from YM2 and unchanged region areas.

Sources: Ashtekar, Lewandowski, Marolf, Mourão and Thiemann, [SU(N) quantum Yang–Mills theory in two dimensions: A complete solution](https://pure.mpg.de/rest/items/item_152944/component/file_152943/content), especially IV.17–19 and IV.26, and section VI on invariance. We take the resulting continuum law as input. For the joint face/connector formulation see Thierry Lévy, [The master field on the plane](https://arxiv.org/abs/1112.2452), section on the finite-rank Yang–Mills holonomy field and lasso bases. Only the exact paths needed by the observables are used; there is no large-N assumption.

Other mathematical inputs are elementary Euclidean geometry (including π < 22/7), positivity of exp, conditional expectation, and the SU(2) representation identity χ_(1/2)²=χ_0+χ_1. The latter also follows from eigenvalues e^{±iθ} in the fundamental and 1,e^{±2iθ} in spin one.

## Baseline and covariance calculation

Use the counterclockwise unit circle (cos 2πs,sin 2πs), 0≤s≤1. Let h=√π/2 and traverse the four line segments between successive vertices (h,h), (−h,h), (−h,−h), (h,−h), (h,h). The enclosed areas are π and (2h)²=π. YM1 at j=1/2 gives exactly the same mean exp(−3g²π/8) for both. In fact the one-loop trace distributions agree.

Fix the very same P in both experiments. Write A=π, b=πr². For disjoint interiors YM2 gives E[W_outer W_P]=E[W_outer]E[W_P], hence zero covariance. For strict nesting use YM2 and condition on U. By YM1,
E[Tr(VU)/2 | U]=k Tr(U)/2, k=exp(−3g²(A−b)/8).
Subtracting the product of the means therefore gives k Var(W_P).

Put t=g²b and u=exp(−t/4). By the character identity and YM1,
E W_P²=(1+3 exp(−t))/4, while (E W_P)²=exp(−3t/4). Consequently

    4 Var(W_P) = 1+3u⁴−4u³ = (1−u)²(1+2u+3u²).

At g²>0 and r>0 we have 0<u<1 and k>0. This proves strict positivity even for tiny probes where direct floating-point subtraction is unreliable. At zero coupling the variance vanishes. These are exact predictions of the adopted law, not sampled covariance estimates.

## Search and geometric certificates

The family contains centers (i/64,0), 0≤i≤64, and radii k/64, 1≤k≤63. We search in descending radius and ascending x, using exact fractions. This one-axis family is sufficient to exhibit a separator. The classifier uses strict sufficient comparisons and can return unknown. It never treats lack of a certificate as independence. For the discovered and benchmark probes, every point z of the closed probe disk satisfies |z|≤x+r and z.x≥x−r>0. Checking x+r<1 and 4(x−r)²>22/7>π certifies the *whole* disk is inside the circle and strictly right of the square.

| Case | Center | Radius | x+r | x−r | 4(x−r)² | b |
|---|---|---|---|---|---|---|
| Search result | (15/16,0) | 3/64 | 63/64 | 57/64 | 3249/1024 | 9π/4096 |
| Held-out benchmark | (47/50,0) | 1/50 | 24/25 | 23/25 | 2116/625 | π/2500 |

Both rows give (k Var(W_P), 0) in the order circle, square, with each row's own b. The different radii give different magnitudes. The benchmark is an independently specified input to the same mathematically derived test.

## Controls and verification scope

1. **Two descriptions, every probe.** Parameterize by turns t. The full turn reads angle 2πt. The split reads 2πt up to t=1/2 and 2π(1/2+(t−1/2)) thereafter. They agree pointwise, including the join and endpoints. YM3 gives identical W on each realization, hence identical covariance with every admissible P, even an intersecting probe whose covariance our search does not compute. The harness checks endpoints of the two affine pieces. Lean checks the all-parameter identity and universal substitution.
2. **Exterior.** P at (2,0), r=1/8, has x≥15/8>1>h throughout. Both joint laws factor by YM2. The unchanged tie is a control against reporting separation for every added reading.
3. **Translate everything.** Translate both outer loops, the probe and the coordinate origin by (7/3,−5/4). Relative coordinates, area and each placement inequality stay identical. YM2–3 yield exactly the same covariance magnitudes. The harness reclassifies the translated arrangement.

Checks.lean proves the disk-offset and scaled containment implications over an arbitrary linearly ordered field, the integer margins (including the exterior case), the squared comparison, translation cancellation, affine turn identity, variance factorization and sign, conditional-moment algebra, and the continuation implication. The real interpretation of π, Euclidean area, the probabilistic conditional-moment step and YM1–3 are documented mathematical inputs or arguments. The kernel does not evaluate heat kernels or certify the Python interpreter.

## Four dimensions: where the argument first breaks

Already at the *baseline*, 4D continuum Yang–Mills has no corresponding simple-loop heat kernel with time determined solely by enclosed area. A spanning surface is not a canonical interior in four dimensions. Even a planar circle and square with equal area have no resulting exact tie. In a continuum comparison, Wilson loops can also require regulator-dependent perimeter and cusp renormalization; the square has corners. The next failure is YM2: separated supports can remain correlated through propagating gauge fields. Cutting an intervening region out does not produce an independent group increment with time equal to its area.

A replacement question with direct relevance to the mass gap uses two fixed-size, gauge-invariant localized observables and translates one by physical Euclidean time R. Seek |Cov(F,τ_R G)| ≤ C(F,G) exp(−mR) with m>0 in physical units, uniformly in volume and in any UV regulator before removal. Use identically defined/smeared observables, control their continuum normalization and require nonzero overlap with the states being tested. Reflection positivity and a reconstructed transfer semigroup identify autocorrelations with Laplace transforms of positive spectral measures. An exponential bound for a sufficiently rich vacuum-orthogonal family, with a common m and suitable density/domain control, could exclude spectral weight below m. One probe can miss an entire low-energy sector. A fitted decay rate for one pair, or a static-quark area law, cannot supply that uniform spectral statement.

Two candidate routes are a volume-uniform multiscale connected-cluster estimate and a transfer-operator contraction at physical time intervals. For the latter the needed scale is liminf[−log(q_a)/a]>0 as the spacing a tends to zero, with convergence of the relevant correlations to a nontrivial reconstructed theory. See the explicit hScale and hWords premises in the repository's [continuum bridge](../../proofs/yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean). This is a proposed 4D target; the 2D witness supplies neither estimate.
