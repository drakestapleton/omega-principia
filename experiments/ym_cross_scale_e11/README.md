# E11. Can one spectrum fit three SU(3) grids?

**Both a gapped model and a gapless model fit all 27 normalized observations** at absolute error 0.0175 per observation, even with periodic time. These are constructed spectra. The data do not establish that either describes Yang-Mills theory.

This experiment tests identifiability. Does positivity plus compatibility across resolutions force a gap? A common scalar spectrum is a deliberately strong version of compatibility. It can fail even if the grids share a Hilbert space, since different vectors can have different spectral weights.

## Inputs and error model

The source is the [three-grid blind holdout](../su3_4d_grid3_blind/raw_logs/su3_3grid_phys_matched_live_bundle.txt) at Principia revision `f97dcddfe1e31e7d69c7fdd25a545aebe183a800`. The calculation uses the printed numbers as exact rational inputs. For each grid divide column C_local by its own lag-zero value. The first run takes lags 1 through 4 as in [E8](../ym_wave_20261217/e8_hankel_mm_spectral_exclusion/). The extended run includes every remaining positive lag through half the temporal period, including low signal-to-noise values.

| Grid | Temporal extent | R = r0/a | Lines including lag zero | Holdout configurations |
|---|---:|---:|---:|---:|
| 1 | 12 | 4.060395 | 138 to 144 | 2000 |
| 2 | 18 | 6.090945 | 273 to 282 | 2000 |
| 3 | 24 | 8.121250 | 426 to 438 | 1000 |

Lines 674 to 676 supply R. The raw grid 2 label is B60754. The code uses R directly and does not use the differing beta label in E8. Grid 3's second transfer evaluation reuses the ensemble and does not add independent local data. The frozen local combinations differ by grid. There is no measured operator matching error or joint covariance in this test.

Write x = r0 m, t = lag/R, T = extent/R. Each model uses one probability measure on nonnegative x. The forward model averages exp(-xt). The periodic sensitivity test averages

    K(x,t,T) = [exp(-xt) + exp(-x(T-t))] / [1 + exp(-xT)].

This is a normalized image model, with common weights after normalization. It omits general thermal transitions. Treating the output as a connected correlator assumes that the vacuum has been removed.

**Exact pooling already fails in the forward model.** Grid 1 lag 2 occurs later than grid 2 lag 3, yet their normalized observations are approximately 0.172554 and 0.139459. Monotonicity and the triangle inequality require a maximum absolute error at least 0.016547636. The scan uses 0.0175 after exploring fits near this limit. It is a sensitivity parameter in normalized correlation units, with no confidence level. The test neither propagates Monte Carlo uncertainty nor assumes that normalization cancels discretization errors.

## What fits

The [raw output](logs/host.txt) contains outward intervals for each row. Rows 0 to 11 run through the three grids in blocks of four. Rows 12 to 26 append the remaining lags in grid order. A nano unit means 1e-9 and a micro unit means 1e-6.

**All 27 lags, periodic time.** A gapped example puts weight 0.147814477 at x=2 and the rest at 4.3336. A second example puts weight 0.013469019 anywhere in [0, 0.000001]. Of its remaining weight, 40 per thousand goes at 2 and the rest at 4.086. Each row passes for the entire slow interval. The earlier two-atom search with one near-zero atom found no witness on this scan. Search failure alone cannot exclude such a model.

In particular, distribute the slow weight uniformly on the open interval (0, 0.000001). There is no atom at zero, yet every positive neighborhood of zero carries weight. This is **one gapless measure** fitting the same boxes. For fixed t in [0,T/2], K decreases with x. Its log derivative is

    (T/2-t) tanh(x(T/2-t)) - (T/2) tanh(xT/2) <= 0.

Thus the two endpoints bound any average on that interval. The forward kernel also decreases. Each kernel gives positive time-reflection Gram matrices because at summed times each exponential is an outer product with a positive coefficient. The backward image uses exp(+xt) and a positive prefactor. This establishes scalar positivity only. No SU(3) measure, Wilson loop equations, spatial locality or continuum reconstruction follow from it.

**All 27 lags, forward model.** The three-component witness allows 0.019079347 in the same slow interval, with 6 per thousand of the remainder at 2 and the balance at 4.0325. The two-atom scans with fixed slow mass 2 or a near-zero band found no fit on their finite grids.

**First 12 lags, forward model.** Each line below brackets the supremum of probability in [0,cut] over all compatible common spectra. The left side comes from an explicit two-component witness, the right side from the tangent inequality below. Each cut has its own optimizing candidate. These caps do not apply to the periodic model.

| Cut in r0 m | Achieved weight | Upper bound | Fast mass |
|---:|---:|---:|---:|
| 0.000001 | 0.024688275 | 0.024688445 | 4.056387 |
| 1 | 0.057235457 | 0.057235855 | 4.151857 |
| 2 | 0.156927656 | 0.156928522 | 4.361975 |

## Why the upper bound works

Set H(x) = exp(-x/R1), M(x) = exp(-3x/R2), p = 3R1/R2 > 1. Then M = H^p exactly, without rounding the ratio of lattice spacings. At the fast mass f define A = (p-1)M(f), B = p M(f)/H(f). Convexity gives

    D(x) = M(x) + A - B H(x) >= 0.

For x <= cut < f, H(x) >= H(cut) > H(f), so the tangent remainder is at least D(cut) > 0. Integrate. Use the upper observation endpoint for M and lower endpoint for H. With radius e and normalized readings y,

    probability[0,cut] <= (y23 + e + A - B (y11 - e)) / D(cut).

This uses two grids and normalization. All other rows constrain the constructive witness. The method is an instance of the classical moment bound by a pointwise majorant. No novelty claim is made.

## What to test next

For a proposed physical gap g and a fixed physical time step h, let s = exp(-gh) and take a vacuum-subtracted transfer operator V at step h. A useful target is positivity of the matrices with entries

    s C_ij((a+b)h) - C_ij((a+b+1)h)

for arbitrary time shifts a,b and a growing, consistently transported family of observables. This tests the sign of sI - V on their time translates. If their span is dense in the non-vacuum sector, boundedness passes the inequality to the closure. The required uniform bound in physical units, the matching maps, density, volume control and a nontrivial continuum limit are open. A finite positive Gram matrix or a small upper bound on weight alone does not supply them.

The next input should be a common renormalized operator basis, cross-correlators and paired uncertainty estimates at matched physical times. Include a deliberately injected slow mode as a negative control. A single optimized scalar on each grid cannot verify coverage.

## Scope and authorship

Drake Stapleton proposed the cross-resolution investigation. Codex implemented and checked this research experiment and drafted this note. See [reproduction and proof limits](REPRODUCE.md). No hardware qualification, paper, DOI or change to a published Yang-Mills claim is part of this experiment.
