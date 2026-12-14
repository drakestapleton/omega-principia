# Reading prime powers from the zeros

**Can we tell which integers are powers of a single prime by using the heights of zeros of the zeta function?** In a bounded experiment we got every decision right from 2 through 2,048. Keeping the calculation fixed gave the first false alarm at 2,541. A pair of examples at 4,092 and 4,096 proves that changing just the final threshold cannot fix every error.

## A staircase with an answer key

Look at 8, 9 and 10. Eight is made entirely of twos, nine entirely of threes, and ten mixes twos and fives. Assign 8 the weight $\log 2$, assign 9 the weight $\log 3$, and give 10 zero weight. The logarithm is the natural logarithm throughout. A prime itself counts, with exponent one. This assignment is called the **von Mangoldt function**.

$$
\Lambda(n)=
\begin{cases}
\log p & n=p^k,\;p\text{ prime},\; k\ge 1,\\
0 & \text{otherwise}.
\end{cases}
$$

Add those weights in order to make a staircase $\psi(x)=\sum_{n\le x}\Lambda(n)$. That gives us an answer key. To make a prediction, use a separate calculation. Every nontrivial zero supplies an oscillation. Its height determines how quickly the oscillation turns as $\log x$ changes. Add those oscillations to a smooth curve and ask how far the result rises between $n-1/2$ and $n+1/2$.

The least positive weight is $\log 2$, about 0.69315. Our decision rule puts the cutoff halfway between that number and zero. The prediction can have the right sign relative to that cutoff while missing the actual height of the jump.

| Integer | True rise | Estimate using 16,384 pairs | Average over nearby cutoffs |
| ---: | ---: | ---: | ---: |
| 8 | 0.693147181 | 0.693119101 | 0.693144093 |
| 9 | 1.098612289 | 1.098952687 | 1.098609005 |
| 10 | 0 | −0.001371372 | 0.000011945 |
| 1,019 | 6.926577033 | 6.508439867 | 6.653823629 |
| 1,020 | 0 | 0.446285882 | 0.272637410 |
| 1,021 | 6.928537818 | 6.521578807 | 6.659315939 |

At 1,020, averaging changes a false alarm to a correct decision. At 1,867 the averaged estimate is 8.682094278 against a target of 7.532088144. The classification is correct despite an absolute error above one. These numbers come from the [direct estimates](evidence/waves/sharp.tsv), [averages](evidence/waves/taper.tsv) and [factorization](evidence/waves/labels.tsv). The tables store billionths.

## The finite test

Each height stands for a conjugate pair. A single cutoff uses every pair through $N$. An average uses all the partial sums from $N/2+1$ through $N$. The control adds 1 to each positive height and uses its negative for the partner. It leaves the count, coefficients' formula, weighting and threshold unchanged.

| Integers | Method | Hits | False alarms | Misses | Correct negatives | Mean absolute error |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 2–32 | 512 pairs | 18 | 0 | 0 | 13 | 0.034806861 |
| 2–512 | 512 pairs | 116 | 110 | 1 | 284 | 0.679448730 |
| 2–2,048 | 16,384 pairs | 340 | 35 | 0 | 1,672 | 0.152288819 |
| 2–2,048 | Average | 340 | 0 | 0 | 1,707 | 0.112281948 |
| 2–2,048 | Shifted average | 316 | 751 | 24 | 956 | 0.970893160 |
| 2,049–4,096 | 16,384 pairs | 263 | 119 | 1 | 1,665 | 0.362735641 |
| 2,049–4,096 | Average | 264 | 167 | 0 | 1,617 | 0.263397872 |
| 2–4,096 | 16,384 pairs | 603 | 154 | 1 | 3,337 | 0.257537926 |
| 2–4,096 | Average | 604 | 167 | 0 | 3,324 | 0.187858361 |
| 2–4,096 | Shifted average | 418 | 2,107 | 186 | 1,384 | 1.771222722 |

The ranges overlap. Each row is a complete accounting for the stated range. Errors are absolute differences from $\Lambda(n)$, including the zeros. Means are rounded down to whole billionths after summing the differences of rounded values. Compare the [short](evidence/waves/short-scores.tsv), [single-cutoff](evidence/waves/sharp-scores.tsv) and [averaged](evidence/waves/taper-scores.tsv) results.

On the added range, averaging improved mean error and recovered $4096=2^{12}$ but produced more false alarms. The number of heights matters too. With 8,192 averaged pairs there were already 44 false alarms below 2,049. With 4,096 pairs in that range, averaging made the mean error worse. There is no general claim here that smoothing helps.

### A limit no change of threshold can repair

| Integer | Relevant fact | Averaged rise |
| ---: | --- | ---: |
| 2,541 | Has multiple prime divisors | 0.351779169 |
| 4,092 | Divisible by 2 and 3 | 2.157196550 |
| 4,096 | A power of 2 | 0.793891209 |

The first row is the first false positive. Its immediate neighbors, 2,540 and 2,542, had estimated rises of −0.522280138 and −0.525130422, with actual rise zero in both cases. In the last two rows the wrong integer has the larger score. Any rule of the form “accept if score exceeds the cutoff” that accepts 4,096 also accepts 4,092. A divisibility measurement separates them immediately. [The independent check](proofs/WaveAudit.lean) checks the recorded values. [The proof](proofs/Waves.lean) verifies the two arithmetic facts and the impossibility for every real cutoff using those two values. It concerns one finite approximation.

## What the equation does

For $x>1$ away from a prime power, the [explicit formula](https://mathworld.wolfram.com/ExplicitFormula.html) gives

$$
\psi(x)=x-\log(2\pi)-\tfrac12\log(1-x^{-2})
-\lim_{T\to\infty}\sum_{|\Im \rho|\le T}\frac{x^\rho}{\rho}.
$$

Use the two endpoints on either side of $n$. The constant cancels. For a conjugate pair $\rho=1/2\pm i\gamma$, the pair's contribution with the minus sign included is

$$
Q(x,\gamma)=-2\sqrt{x}\,
\frac{\tfrac12\cos(\gamma\log x)+\gamma\sin(\gamma\log x)}{1/4+\gamma^2}.
$$

For a positive cutoff $N$ define $S_N(x)=x-\frac12\log(1-x^{-2})+\sum_{j=1}^N Q(x,\gamma_j)$. The predicted jump is $S_N(n+1/2)-S_N(n-1/2)$. Omega subtracts the lower contribution from the upper one at each term. The average gives the first half of the pairs full weight and each subsequent pair $j$ weight $(N-j+1)/(N/2)$. The independent checker accumulates these weights directly, using the cosine of a phase difference and a magnitude instead of the sine and cosine numerator above.

**The halfway line is an input to this calculation.** Locating zeros on that line and seeing good reconstructions cannot rule out zeros elsewhere. The infinite identity is a mathematical source for the experiment. This calculation does not bound its infinite tail, establish a list of exact zeros or certify that a finite scan found them all.

## Finding heights offline

[The seeded source](waves.om) takes no table of zeros as input to its search. The [alternating series for zeta](https://dlmf.nist.gov/25.2#E3) is useful at real part one half. We add terms of eta with alternating signs, scale 1/√n and phase −t log n. We divide by 1 − 2^(1−s). This denominator has squared magnitude greater than 4/25 on the line, as checked in [Waves.lean](proofs/Waves.lean).

Two numerical searches share that identity. Their approximation errors need not be independent.

1. The direct search starts at 10, scans heights with spacing 1/8 and again with spacing 1/16. It sums through the integer part of the height plus 32 or 96, then applies a 64-term binomial taper. It refines sign changes by bisection, checks the complex residual before rounding against 10⁻⁹ and requires the first 512 heights to agree after rounding.
2. The larger search scans the interval from 10 through 15,360 in 15 chunks. Each unit interval uses an expansion of eta about its midpoint, through degree 36. The unsmoothed sum goes through the left endpoint plus 96. The next 64 terms have weights Pr[Binomial(64, 1/2) ≥ k], with k starting at 1. The step size is 1/128, with 48 bisection steps per detected change. The rotation uses the leading term of the Riemann–Siegel phase. The program rejects a candidate if the approximate complex magnitude exceeds 10⁻⁷ before rounding. A sign-change test could miss close or even-multiplicity roots. The residual is a numerical diagnostic.

The midpoint phases require care. The final search uses four fractional base-2²⁸ digits in the odd-power series for logarithms and in Machin's formula for 2π. It splits the high and low pieces before multiplying by the midpoint. It rounds a root's local position within its unit interval before adding the integer part. An earlier binary64 implementation differed from the high-precision reference by one final unit at 20 heights. This prompted the change in arithmetic. No reference height is copied into the search.

The full [scan](evidence/waves/search.tsv) records 16,628 increasing candidates. The first field is the height in billionths. The second is the approximate magnitude before rounding, in trillionths. A zero in the latter field means the rounded estimate was below half a trillionth. The decoder takes the first 16,384 positive heights, ending at 15,162.369685179. We checked that prefix against two external datasets. The final 244 candidates do not enter the reconstruction or the external comparisons.

- [David Platt's data at LMFDB](https://www.lmfdb.org/zeros/zeta/Source) come with [separate precision and completeness checks](https://www.lmfdb.org/zeros/zeta/Reliability). All 16,384 heights agree when rounded to nine places. This was a development check because the comparison informed the change in rounding.
- [Odlyzko's first table](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/) gives an absolute accuracy of 3 × 10⁻⁹. There are 13,074 exact matches at the displayed precision. The largest difference is three billionths. Repeating both decoders with those measurements changed some numerical estimates. Every binary decision, including the control shifts and the lower cutoffs, agreed across the two inputs.

## How the ranges were chosen

This was an exploratory sequence. The short test used 512 heights and the integers 2 through 512. After that test we added cutoffs through 16,384 using the published Odlyzko file, with no averaging, and extended the integers through 1,024. The false alarms at 1,010 and 1,020 led to the averaging comparison on the next 1,024 integers. On 1,025 through 2,048 the mean absolute error fell from 0.230924487 to 0.196517890, with 33 false alarms removed and all 142 positives retained. The search was then made independent of external inputs. Finally the unchanged methods were extended through 4,096 to look for a failure. All earlier predictions on the same inputs were checked for exact agreement. Estimates were saved before producing the corresponding new labels. We did not change the decision threshold.

## Reproduce

Run either build from the experiment directory. The main replay needs no network or GPU. Invoke the build and the replay in order. A timeout, if used, is per program invocation.

```sh
make wave-mac
make wave-check
```

```sh
make wave-linux OMC=/path/to/seed/out/omc
make wave-check LIMIT="timeout 150"
```

The Linux compiler hash is required by the Makefile. The Mac output is signed ad hoc. See [Mac](evidence/MacWaves.txt) and [Linux](evidence/LinuxWaves.txt) for both compiler hashes, target and output hashes. Negative controls include malformed and duplicate rows, overlarge residuals, a damaged height, a mismatched label and changed order. All generated rows are checked against the saved files. To verify a supplied copy against the saved hashes, use `shasum -a 256 -c experiment.sha256`.

After a build, the reference checks can be run separately with the two original plain-text downloads. The URLs are for data only. They are never consulted by the prediction targets.

```sh
curl -fsSL 'https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros1' -o build/zeros1
curl -fsSL 'https://www.lmfdb.org/zeros/zeta/list?N=1&t=&limit=16384&download=yes' -o build/platt
make compare-both TABLE=build/zeros1 PLATT=build/platt
```

The [Mac comparison](evidence/MacExternal.txt) and [Linux comparison](evidence/LinuxExternal.txt) include SHA-256 values for the first 16,384 rows of zeros1 and the complete LMFDB response. The reference parser expects exactly the published layouts used on 14 December 2026. A format change can cause rejection.

### Program and row conventions

| Operation | Input and output |
| --- | --- |
| `Z`, `B` | One chunk number 0 to 14 with newline gives candidate rows. Concatenate all chunks in order and pass them to B for the fixed-width nine-decimal table. |
| `H`, `C` | The two direct scans give [index and height](evidence/waves/prefix.tsv). C compares those rows followed by 512 fixed-width rows. |
| `Y`, `V` | Y compares two full fixed-width tables. V compares a fixed-width table to the indexed 31-place LMFDB download. |
| `D`, `L`, `A` | D consumes the direct scan. L and A consume it followed by 16,384 fixed-width heights. Outputs give n, then six signed estimates in billionths. No labels enter the decoder. |
| `T`, `U` | Generate labels through 512 or 4,096 in a new process. Fields give n, base prime or zero, and target in billionths. |
| `G`, `J` | Paste prediction and label rows. Each grader checks the integer sequence and the factors before scoring. G grades the short table, J the long ones. |
| `M`, `N`, `P` | M and N output the index and a six-bit mask of disagreements. Bit j corresponds to method j. P gives n, base, target and predicted value at method 4 on misclassified long rows. |

For D, method numbers 0 through 5 refer to smooth terms alone, 8, 32, 128, 512 and shifted 512 pairs. L and A use 1,024, 2,048, 4,096, 8,192, 16,384 and shifted 16,384 pairs. The first column of each score table selects a range.

| Group | Range | Group | Range |
| ---: | --- | ---: | --- |
| 0 | 2 to 32 | 5 | 2 to 1,024 |
| 1 | 33 to 128 | 6 | 1,025 to 2,048 |
| 2 | 129 to 512 | 7 | 2 to 2,048 |
| 3 | 2 to 512 | 8 | 2,049 to 4,096 |
| 4 | 513 to 1,024 | 9 | 2 to 4,096 |

The 12 score fields are group, method, true positives, false positives, false negatives, true negatives, sum of absolute errors, largest absolute error, its first index, integer mean absolute error, smallest |2 × estimate − 693147181|, and its first index. The last distance is in doubled billionths with log 2 rounded to billionths. The decision compares the integer prediction to 346573590 using strict greater-than. The [single-cutoff disagreements](evidence/waves/sharp-misses.tsv) and [averaged disagreements](evidence/waves/taper-misses.tsv) cover the full range at the largest unshifted cutoff.

[The Odlyzko comparison](evidence/waves/odlyzko.tsv) gives the count, exact matches and maximum absolute difference in billionths. [The LMFDB comparison](evidence/waves/platt.tsv) adds the first disagreement index (zero for none), an upper bound on absolute difference from the supplied decimal in units of 10⁻¹⁵ and the first index attaining that bound. Six extra digits are retained and the discarded part is covered by outward rounding. [The reference-to-reference comparison](evidence/waves/cross.tsv) uses the same layout.

## Verification boundary

With the [toolchain and absolute Lean path](EVIDENCE.md) in place, run `make wave-audit`. It checks [13 theorems and their axiom reports](evidence/Waves.txt) and compiles the independent Lean executable with the Lean toolchain. [The data audit](evidence/WaveAudit.txt) checks every factor using a sieve and repeated powers, every error mask and all 144 score rows. It recomputes all 52,206 predictions in polar form, including the controls. The two evaluations differ by at most one unit in the ninth decimal place. Every decision agrees. The audit is a numerical cross-check.

Run `make cut-certificate EV="$EV" EV_BIN="$EV_BIN"` for the [native finite check](proofs/Cut.evp). It covers the Boolean implication used when a lower score passes a monotone threshold. It allows neither score, just the larger, or both scores to pass. It rejects the claim that the smaller can pass alone. [Mac](evidence/MacCut.txt) and [Linux](evidence/LinuxCut.txt) accepted the same 23-declaration [certificate](proofs/Cut.omev2) with no axioms and rejected the [broken extension](proofs/BadCut.evp) with exit 76. The numeric witnesses and the analytic identities are checked independently of that certificate. Execution of the floating-point code, the analytic continuation of zeta and the full explicit formula have no end-to-end proof here.

<details>
<summary>Verification of the local mathematics</summary>

```text
sorry_count=0
native_decide_count=0
axioms=[propext, Classical.choice, Quot.sound]
negative control rejected (Broken.lean, exit 1)
```

[Proof logs and scope](EVIDENCE.md)
</details>
