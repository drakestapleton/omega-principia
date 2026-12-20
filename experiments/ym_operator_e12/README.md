# E12. Can operator positivity rule out E11?

**The proposed gap test detects E11's particular slow spectrum on every grid. The archive does not establish that the true operator passes the test.** A smaller gapless spectrum and a gapped one can actually give identical predictions for the entire recorded set of matrices.

Drake Stapleton asked for this cross-resolution test. [E11](../ym_cross_scale_e11/) supplied the spectra and the scalar tolerance. The [plan](PLAN.md) specifies the initial checks. The optimizations and bounds below are retrospective.

## Three different questions

1. **Does the original example obey the proposed gap inequality?** No. At a dimensionless gap $g=1$, a one-step test is positive for the periodic E11 spectrum on all three grids. Taking two time translates and the fixed filter $4-z$ gives a strictly negative quadratic form on all three. A positive matrix must be positive on every direction, including this one. The forward examples also fail their appropriate translated test. This is an algebraic separation.
2. **Does the measured operator have the required positivity?** The eight-probe one-step tests pass. The measured 16 by 16 Gram matrices have negative eigenvalues even before a positive gap is requested. The sign of the preselected local filter changes between grids. The observed matrices cannot serve as exact premises for the exclusion.
3. **Would perfect knowledge of the recorded lags suffice?** In general, no. We construct one common normalized matrix measure with support in $x\ge1$ and another with continuous weight arbitrarily close to zero. They predict exactly the same matrices at every available lag on all three grids, including all off-diagonal entries. This equality is between two model predictions. Their common predictions approximate the measured matrices.

## What the numbers mean

We use $x=r_0m$, a positive matrix measure and the normalized periodic image kernel. The slow fraction $q$ is the local probability in $[0,10^{-6}]$. Gapless witnesses use a uniform open interval there, with no vacuum atom. A scalar error of 0.0175 refers to each of 27 normalized holdout readings. A matrix radius $r$ permits $-r C(0)\preceq\widehat C(t)-C(t)\preceq r C(0)$ for each nonzero lag, with the rounded observed $C(0)$ held fixed. The scalar restriction is also imposed. These are deterministic tolerances without statistical coverage.

| Question at the scalar tolerance | Result |
|---|---:|
| E11 periodic example, original $q$ | 0.013469019 |
| Supremum of $q$ with no gap inequality | between 0.016524296 and 0.016561109 |
| Supremum of $q$ if all available single-grid shifted tests at $g=1$ pass | between 0.006718626 and 0.006794562 |
| Supremum of $q$ with an exactly matching common $x\ge1$ partner | between 0.000015800 and 0.000015802 |
| Achieved $q$ with such an exact partner and an eight-probe fit at $r=0.038363$ | greater than 0.000014540 |

The first three optimization intervals concern the common scalar law. The last line is a construction with a matrix constraint. The scalar upper bound on exact agreement still applies to that local projection. The distinction between a separate gapped partner on each grid and a single partner for all grids is essential.

**A direct matrix exclusion is possible conditionally.** At $r=0.03975$ the rounded Grid 2 matrices rule out the exact periodic E11 mixture using only lags 1 and 9. Changing the two fast masses lets the same slow fraction fit all three grids at $r=0.038063$ and pass the matched 16 by 16 test. The measured separation margin for the original example is much smaller than its leave-one-chain-out variation. This gives a sensitivity threshold, with no physical exclusion claimed.

**How much precision would distinguish the original spectrum?** Across all 27 normalized lags, the least possible worst-lag error for a common gapped spectrum approximating the periodic E11 predictions lies between 0.000196623 and 0.000196624. Three readings suffice for the lower bound. Their weighted contrast has a holdout chain jackknife standard error of 0.004949. The archive does not resolve that separation.

**What happens as the time mesh shrinks?** If both ordinary and gap-shifted tests become positive on every fixed physical subdivision, the normalized operator weight below any fixed $a<g$ must tend to zero. This conditional result allows different spectral measures at each resolution and requires a bounded physical half-period separated from zero. Three grids cannot verify these assumptions.

## Evidence

- [Measurements and operator tests](METHODS.md) gives the estimators, signs, uncertainty diagnostics and Grid 2 exclusion.
- [Conditional weight bounds](BOUNDS.md) gives the polynomial inequalities, single-grid extension argument and positive counterexamples.
- [Exact agreement](TWINS.md) constructs the two common spectra, proves the archive-dependent upper bound and gives a prospective longer-period test.
- [Three-reading separation](PRECISION.md) bounds the distance to every common gapped law and compares it with the measured variation.
- [Refinement](REFINEMENT.md) proves the conditional limiting statement and quantifies one conservative finite bound.
- [Numerical checks](NUMERICS.md) explains integer enclosures, matrix repairs and which implications are checked by Evidentia.
- [Reproduction](REPRODUCE.md) lists the commands, raw outputs, controls, tool identities and limits. [Checksums](SHA256SUMS.txt) bind the experiment and its inputs.

This study reuses 60 archived chains and 10,000 configurations. It supplies neither a renormalization map between the physical operators nor a Wilson measure realizing the constructed spectra. Thermal transitions, scale error, finite-volume effects and the continuum limit remain open. In particular, a bound on a small amount of spectral weight does not prove that it vanishes. We make no claim to a Yang-Mills mass gap.

Drake Stapleton posed the research question. Codex designed the tests and constructions, wrote the native Omega and Evidentia units, ran the CPU replays and drafted the notes. The result is a research experiment. No new lattice simulation, GPU qualification, paper or DOI is included.
