# Does a smaller step recover a faint signal?

14 December 2026, after the three experiments in revision `e440fe88eb31b8b7e2f5fa31342c33a19983fb73`. Twelve simultaneous corrections with nonnegative weights left 411 false alarms in 2 through 15,360. The first is 10,938. The stronger question is whether the observations already contain enough information to do better. This plan fixes the comparison before computing any arithmetic key past 15,360.

## Keep the measurement fixed

Use the very same 32,768 positive heights, the trapezoid, the two accumulation checks, the local response $K$, a radius of 128, the nine-place rounding, and the strict cutoff above 346,573,590 billionths. Use the same raw scores through 15,488 and continue through 20,608. Verify the overlap in block 15. Widen the input and angle tables and the guard on the scale from 2 to 3. Retain the same limit of four on individual contributions. The last 128 readings are context only. Use every integer from 2 through 20,480 for scoring. The programs only see the densities and the fixed geometry. No parity, divisibility, factors, permissible amplitudes, target counts, or adaptive choice of the stopping point may enter prediction.

## One rule and its controls

Let $H$ be the old off-diagonal matrix and let $A=I+H$. For an input vector $y$ start with $z_0=\max(y,0)$ and $z_{-1}=z_0$. Update all sites simultaneously. With $r$ starting at zero, use

$$
u_r=z_r+\frac{r}{r+3}(z_r-z_{r-1}),\qquad
z_{r+1}=\max(0,u_r+\tfrac12(y-Au_r)).
$$

The primary reading is $z_{96}$. Momentum uses a difference of consecutive estimates. It can increase the error, and neither convergence nor uniform improvement is assumed. Save the following methods in order.

0. The original raw observation.
1. Twelve old simultaneous projected updates with unit step and no momentum.
2. Twelve projected half steps with no momentum.
3. Ninety-six projected half steps with no momentum.
4. Ninety-six projected half steps with momentum, the primary method.
5. The same momentum calculation with no projection, starting at $y$.
6. The primary method on the height shift of one, with the old weights.

Check the old twelve-step rule against every original reading in a separate run with the original endpoint. Enlarging the context can change some edge outputs. Keep this distinction visible. The primary evaluation uses ratio logarithms and ascending neighbors. Compare with reverse order and differences of logarithms on the same saved inputs. Report all decision discrepancies. Pin both sets of predictions before generating new keys. Use a sieve and trial division separately.

## Predictions that can fail

- With the original context, method 4 should fix 10,938, keep 14,641 and reduce the 411 false alarms without missing a prime power. Report how often the old twelve steps change their answer when the context grows.
- On the first new interval, 15,361 through 18,432, and separately on 18,433 through 20,480, predict fewer false alarms and lower absolute mean error for method 4 than method 1. Require no additional misses. Report the first false alarm, first miss, largest error, and every method on both ranges even if these expectations fail.
- Treat additional rounds, damping and momentum as different choices. Claim an advantage from momentum on a range only if method 4 has fewer errors than method 3 with no extra misses there. Report any tradeoff with absolute mean error. A better score of the full procedure cannot identify which choice caused it.
- Score the old and new intervals separately. Preserve all failures. A better finite reconstruction cannot prove that all solutions are unique, that the analytic formula is exact after truncation, or that an algorithm will succeed beyond this range.
