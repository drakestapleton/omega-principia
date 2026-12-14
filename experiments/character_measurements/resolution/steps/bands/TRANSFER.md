# Test the fixed decoder on new integers

We have seen the Linux result on 15,361 through 20,352. Its two-band classification has no errors there. Those positions and their arithmetic labels were familiar. Fix an additional test now, before generating the new observations or arithmetic keys.

## Which positions count

The previous reconstruction ran through 20,608 including context. Begin at 20,609 and end at 30,848. Report 20,609 through 25,728 and 25,729 through 30,848 separately, as well as their union. These are two consecutive sets of 5,120. Retain 30,849 through 30,976 solely as right context. No point in the new score range enters any earlier calibration or score in this experiment.

Extend the low measurement through 30,976. Check the repeated 128 old readings at 20,481 through 20,608 before joining. Extend the new band from 20,481 through 30,848. Use both bands at every integer from 15,233 through 30,848 and the low band elsewhere. Apply the fixed estimator to the full extended vector. The original and extended endpoints can yield different estimates near the boundary.

## Unchanged choices

Use the same zero heights, frequency windows, rounding and area weights in [the first plan](PLAN.md). Retain the radius of 128, all 96 projected half steps with the same momentum schedule, the strict decision threshold of 346,573,590 billionths and the shifted high control. Only storage, loop extents and the check on the largest allowed low-band scale expand. Compare the original low measurement sums with a separate reverse calculation on the extension. As in the first test, both decoder orders use the primary low readings. Reverse the matrix accumulation and supply the independently computed high band to the reverse decoder.

Save the low-only, combined and shifted-control estimates from both orders on **both hosts** before generating new labels with either a sieve or trial division. Require the two label lists to agree exactly. The decoder receives no labels, parity test, divisibility information, list of allowed amplitudes or target count. Count only the two new intervals for transfer. Report the first and largest errors, confusion counts, the mean absolute weight errors and any cross-order decisions that change.

## Falsifiable expectations

Expect no classification error in the first block. Expect at least one error in the second, where the relative resolution will have fallen further. In each block predict that the two-band estimator will have fewer false alarms, no additional misses and smaller mean absolute weight error than the low-only estimator. Expect the shifted high control to increase the number of errors relative to the combined estimator in each block. Report all of these comparisons even if the low-only method becomes unstable. An arithmetic bound failure is a failed computation. No threshold, number of iterations, stopping rule, or weight may be chosen using these outcomes.

This test is deterministic. We know the definition of the arithmetic target. Separating the computations and freezing their outputs establishes the ordering of the evidence. It cannot show that a rule learned from this particular range generalizes indefinitely.
