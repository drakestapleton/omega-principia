# Let the two lists predict a different measurement

14 December 2026. Finite follow-up to the reconstruction at revision 15beb5ec. This is a test on known integers using waves we have yet to compute. The arithmetic answers are already public. There is no new sample of integers, no training and no claim of statistical independence.

## Question

At 19,683 the wrong list of weights fits the original observation better than the arithmetic list does. Does it predict a **different** set of waves better too?

Use the consecutive integers 15,361 through 20,352. They include 4,992 points with a complete 128 positions to either side in the saved arithmetic and reconstruction tables. The two intervals are 15,361 through 18,432 and 18,433 through 20,352. Keep all 143 old decision errors in this range and score that fixed subset separately. Include every position in the full comparison. Report 19,683 as the known example and include 33 positions centered there.

## Freeze these predictions before the new search

Take the arithmetic list and the original 96-step estimate, both rounded to billionths, from the previous experiment. Predict the following new observation at every point with each list. Restrict the sum to $|k-n|\le128$. Put $u=\log(k/n)$ and use

$$
B(n,k)=\sqrt{n/k}\,\cos(40960u)\operatorname{sinc}^2(6144u).
$$

Here $\operatorname{sinc}(x)=\sin(x)/x$ with the value one at zero. Round each **complete** prediction to billionths. Freeze both prediction streams and a copy of the old tapered prediction errors before searching for any heights above 28,672. Use a second calculation with reversed order and differences of logarithms as a numerical check.

## What to measure

Search in unit intervals across the 24 blocks of length 1,024 from 28,672 to 53,248. These begin after every height in the earlier search, including the unused tail. We assume critical-line pairs. Match the detected candidates to independent decimals after the search and keep the actual comparison. Do not repair the search with a lookup table. The measurement is

$$
h_n=\frac{-2\pi\sqrt n}{12288}\sum_j
\max(0,1-|t_j-40960|/12288)\cos(t_j\log n).
$$

The triangular band on positive frequencies has area 12,288 and vanishes at zero. Its normalized cosine transform gives the two trigonometric factors above. Do not add the low-band smooth term. The local formula and finite support are approximations. They may leave residuals even with the true weights. Round each primary contribution to trillionths. Keep nonnegative totals for both signs before computing the difference. Round to billionths at the end. Repeat in reverse with a different computation of the triangular weight and a compensated floating sum. Record the alternative with each height raised by one and the original weights kept. This is a control, and it may fail to distinguish the lists.

## Predictions that can fail

1. The arithmetic list should win by absolute error at 19,683, across the 33 positions in total and at a strict majority of the 143 old errors individually. Its total absolute error across all 4,992 should be smaller. Tabulate ties and both intervals. The original measurement favored the fit at 126 of the 143 errors.
2. A separate reconstruction should benefit from combining both bands. On 15,233 through 20,480 use the positive half-window areas $C_n$ and 12,288 to average the old and new readings and their two local response matrices. Keep the previous observation and matrix elsewhere, retain positions 2 through 20,608 and radius 128, and run the original 96 projected half steps with momentum. Give this program only the observations and the geometry. A control uses shifted high frequencies with unchanged low data. Compare to the previous method at the same endpoint. Predict recovery of 19,683 and fewer false alarms with no additional misses and lower mean absolute weight error on **each** interval. Keep failures. No tuning or changing the cutoff of 346,573,590 billionths.
3. Give the same comparisons for both numerical orders. Separate candidate-list agreement from recovery of a weight. A win between two lists establishes neither uniqueness nor the reliability of a general inverse.
