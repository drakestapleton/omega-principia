# Can a frequency window separate nearby jumps?

Plan for 14 December 2026. The existing 16,384-pair sharp and averaged results through 4,096 are known. In particular 4,092 outscores 4,096 under the average, and 2,541 is its first false alarm. This is an exploratory redesign using those observations. Positions 4,097 through 8,192 have not been graded in this experiment. The locations themselves are public integers. This protocol is a separation of inputs, not a claim of blindness to elementary arithmetic.

## One fixed rule

Use the same published search output (SHA-256 362202457fa3f1cd847eefa65152c6c0dd2426567f6abf315b53a038a94e3ee6) and no labels or arithmetic oracle for prediction. Heights have nine decimal places. Assume real part one half as before. Write G for the largest of the 16,384 heights. For each integer n from 2 through 8,192 set

$$m=\max(1,\lfloor 2G/(3\pi n)\rfloor),\qquad
C=\min(m\pi n,31G/32),\qquad D=\min(C/2,G-C).$$

The trapezoid w(t) has height one through C minus D and falls linearly to zero at C plus D. For each n predict the von Mangoldt weight with

$$\frac{\pi n}{C}\left[1-\frac{1}{n(n^2-1)}
 -\frac{2}{\sqrt n}\sum_j w(t_j)\cos(t_j\log n)\right].$$

The local log spacing between adjacent integers is about 1/n. A trapezoid with center bandwidth an integer multiple of pi times n has a Fourier response that vanishes at the other points of the idealized local lattice. Forcing a positive rolloff width limits that choice at the upper end of the range. The real log spacings are unequal. No exact recovery theorem is assumed.

Keep the original strict decision rule above 346,573,590 billionths, with scores rounded to nearest billionth. The principal score uses a native OM-3 sum of signed contributions rounded individually to trillionths. Check the decisions against another accumulation before interpreting them. The rounding error of this last fixed-point step alone is at most 16,385 half-trillionths. This is not a bound on the search or the infinite tail.

## Comparisons and separation

- Compare the fixed rule with the original averaged half-integer jump, a rectangular window through C with the same normalization, and the trapezoid with every cosine height shifted up by exactly one, retaining the original weights.
- Freeze and hash all predictions before producing the extended factor file. Require the original average through 4,096 to match the earlier table byte for byte. Check the second half using the same inputs and arithmetic. No fitting, change in threshold or correction by factoring is permitted.
- Score 2 through 2,048 and 2,049 through 4,096 separately. The main forward test is 4,097 through 4,608. Also report 4,609 through 8,192 as a stress test, including the first failure and the first location where the cap changes C. Retain all positions. Report hits, false alarms, misses, correct negatives and mean absolute error in the original log units. Preserve examples that contradict the hope of exact recovery.
- Use two independent ways to generate the factor labels and verify the overlapping earlier labels. Test altered input, incomplete data, a broken window and a wrong prediction record. Keep native proof claims distinct from numerical results and from physical GPU runs. No model inputs enter this test.
