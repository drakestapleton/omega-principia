# Can the neighboring readings explain a false alarm?

14 December 2026, after the 32,768-height results through 10,240. At 8,668 the value is 0.363895735, just over the cutoff. Its neighbor 8,669 has a large positive reading. The first two experiments used only a single reading at a time. This third experiment tests an extra assumption about the thing being measured. Its weights at integers are nonnegative. It can use nearby readings, including readings on both sides. It receives no factor data, parity, divisibility, prime lists, permitted amplitudes or true locations.

## Input and prediction

Extend the same raw trapezoid and shifted frequency control to 15,488 with the same 32,768 heights. Reuse every original row through 10,240. Compare the new rows with the same alternative calculation. Retain the last 128 rows as context only. Test all remaining integers from 2 through 15,360.

Let y be the recorded raw scores in original units. Model the contribution from integer k to the reading at n by

$$K(n,k)=\sqrt{n/k}\,{\rm sinc}\left(C_n\log(k/n)\right)
                       {\rm sinc}\left(D_n\log(k/n)\right),\qquad
 {\rm sinc}(v)=\sin(v)/v,\quad {\rm sinc}(0)=1.$$

This is a local model suggested by the Fourier transform of the window. The log locations are unequal. The response on the diagonal is one. Keep neighbors at distances 1 to 128 within 2 through 15,488. Write H for this matrix with the diagonal omitted. No identity with an infinite series of prime weights is assumed.

Start from the positive part of y. Update all positions together by taking the positive part of y minus H times the previous estimate. Use exactly 12 updates. Keep the same billionth rounding and strict cutoff. Use binary64 between steps. Save the following comparisons alongside the principal estimate.

1. Raw y and the first update alone.
2. Twelve linear updates with the positive-part operation removed, starting from y.
3. Twelve positive-part updates on the shifted-frequency readings.
4. A second evaluation in reverse neighbor order using log(k) minus log(n), compared with the ratio logarithm used in the main evaluation. Keep all discrepancies. Verify that no decision changes.

## Expectations and scoring

- In 2 through 10,240, already seen, the new estimate should fix 8,668, reduce the 697 false alarms, and preserve all positives. Report 2 through 8,583 separately from 8,584 through 10,240.
- The forward range is 10,241 through 12,288. Predict fewer false alarms than the raw score, no additional misses and lower mean absolute error. On 12,289 through 15,360 test the same prediction under greater stress. A reduction in mistakes alone does not establish perfect recovery.
- Preserve every output, including any new counterexample. Hash the original and alternative extended inputs and all simultaneous estimates on the first host before computing any key beyond 10,240. Compare independent trial and sieve keys. Keep the earlier tables unchanged.
- No parameter selection after scoring this test. The scheme uses a prior and neighboring observations. It is a different measurement from each preceding single-site decoder and is neither a primality algorithm with guarantees nor a theorem of convergence.
