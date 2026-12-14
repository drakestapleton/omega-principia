# Between two primes

10,937 and 10,939 are prime. At each of them the arithmetic signal is a little over nine. At 10,938 the signal should be zero. Read the heights of 32,768 zeros of the Riemann zeta function as waves, however, and Omega gives that middle integer **5.009963738**. Where did that reading come from?

We tried to predict how much of each reading came from its neighbors. On the **5,120 new integers** from 10,241 through 15,360, this removed most of the false alarms, from **1,972 to 411**, and retained **all 546 prime powers**. The very first remaining mistake is 10,938. Its score fell to 0.359664958, still above the cutoff of 0.346573590.

Run `make -s check` here with the [pinned tools](REPLAY.md). Open `reading.html` in the directory printed by Make. You can switch between the raw observation, the correction and its controls. The plots are generated offline from the checked scores in [local-P.tsv](evidence/local-P.tsv).

The [follow-up experiment](steps/README.md) revisits 10,938. More rounds with smaller corrections resolved it. The new method then missed a power of three at 19,683. Its failure shows how a close fit can conceal a wrong answer.

## What is being measured?

A prime power is a number like $11$, $11^2$ or $11^4$. Give each the weight $\log 11$, using the natural logarithm. Give an integer with two distinct prime factors zero. This is the von Mangoldt function $\Lambda$. The smallest positive weight is $\log 2$. We kept the [earlier decision rule](../WAVES.md) throughout. Round the estimate to nine places and call it positive if it strictly exceeds 0.346573590.

Each positive zero height $t$ contributes a pair of waves. We use the critical-line value $1/2$ for the real part. For intuition, take a **finite** version of the [explicit formula for the weighted prime count](https://mathworld.wolfram.com/ExplicitFormula.html), hold the weights fixed around the evaluation point and differentiate. The conjugate pair gives $-2\cos(t\log n)/\sqrt n$. The smooth terms give $1-1/(n(n^2-1))$. The actual prime count jumps at prime powers. Its jump sizes cannot be read by ordinary differentiation there. The finite expression instead gives a blurred observation whose resolution we can change.

### Choose a window for each integer

Write $G$ for the largest retained positive height and set

$$
m=\max(1,\lfloor 2G/(3\pi n)\rfloor),\quad
C=\min(m\pi n,31G/32),\quad D=\min(C/2,G-C).
$$

Use a weight $w(t)$ of one through $C-D$, falling linearly to zero at $C+D$, and zero beyond. The measurement is

$$
y_n=\frac{\pi n}{C}
\left[1-\frac{1}{n(n^2-1)}-\frac{2}{\sqrt n}
\sum_j w(t_j)\cos(t_j\log n)\right].
$$

The even window is the convolution of two boxes of half-widths $C$ and $D$, divided by $2D$. Its area on the positive half is $C$. Its normalized response at log distance $u$ is $\operatorname{sinc}(Cu)\operatorname{sinc}(Du)$, where $\operatorname{sinc}(v)=\sin(v)/v$ and $\operatorname{sinc}(0)=1$. Near $n$, a step of one changes the log coordinate by approximately $1/n$. On an exactly uniform grid with that spacing, choosing $C=m\pi n$ would put zeros of the first factor at every site except the center. The actual log spacings are unequal. The cap leaves room for the falling edge, and eventually cuts off even the first multiple of $\pi n$.

### Test the effect of the cap

| Heights | Integers | Prime powers found | False alarms | Misses | Correct negatives |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16,384 | 2–4,096 | 604 | 0 | 0 | 3,491 |
| 16,384 | 4,097–4,608 | 60 | 0 | 0 | 452 |
| 16,384 | 4,609–8,192 | 413 | 1,363 | 1 | 1,807 |
| 32,768 | 2–8,192 | 1,078 | 0 | 0 | 7,113 |
| 32,768 | 8,193–8,448 | 29 | 0 | 0 | 227 |
| 32,768 | 8,449–10,240 | 199 | 697 | 0 | 896 |

At 16,384 heights the [previous average](evidence/prior.tsv) gave 4,092 a higher reading than 4,096, a power of two. With the same heights the [new window](evidence/P.tsv) gives them 0.002201134 and 0.688798238. The first cap is at 4,676 and the first false alarm at 4,726. The power $3^8=6{,}561$ is missed. On the whole stress interval the old average actually did better, with 812 false alarms and the same number of misses. A rectangular window also got every decision right on the short forward interval, with larger mean absolute error.

Doubling the number of heights moved the [cap](evidence/caps.tsv) to 8,584 and the first false alarm to 8,668. This agrees with the recorded prediction in [the second protocol](EXTENSION.md). Two examples cannot establish a general boundary. See the [first run](evidence/detail.tsv) and [second run](evidence/detail32.tsv) for all methods.

## Estimate the neighbors

An impulse at $k$ in log coordinates carries weight $\Lambda(k)/\sqrt{k}$. Normalizing at $n$ supplies the factor $\sqrt n$. This suggests the following **local model** for the effect of an impulse at $k$ on the reading at $n$.

$$
K(n,k)=\sqrt{n/k}\,
\operatorname{sinc}(C_n\log(k/n))\,
\operatorname{sinc}(D_n\log(k/n)).
$$

The diagonal equals one. Keep the off-diagonal terms at distances 1 through 128 on either side and call that matrix $H$. Assume $y$ is approximately $\Lambda+H\Lambda$. Each round subtracts the estimated contributions of the neighbors from the original observation. Negative weights are impossible for this target. Set them to zero.

$$
z^{(0)}=\max(y,0),\qquad
z^{(r+1)}=\max(y-Hz^{(r)},0).
$$

All positions update together. We fixed **twelve** rounds and the neighborhood size before extending the score range. No factor table, parity test, list of allowed amplitudes or known locations enters this calculation. It does use observations to the right as well as the left, so it is an offline reconstruction. We processed 2 through 15,488 and used the last 128 readings as context only.

| Integers | Prime powers retained | Raw false alarms | After 12 rounds | Raw mean absolute error | After 12 rounds |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2–10,240, seen | 1,306 / 1,306 | 697 | 0 | 0.158074299 | 0.000948803 |
| 10,241–12,288, forward | 219 / 219 | 808 | 63 | 1.283489839 | 0.067870332 |
| 12,289–15,360, stress | 327 / 327 | 1,164 | 348 | 1.649308228 | 0.307573118 |
| Both new intervals | 546 / 546 | 1,972 | 411 | 1.502980872 | 0.211692004 |

[All five methods](evidence/local-report.tsv) were scored on exactly the same integers. On the new intervals, a single round left 1,291 false alarms and missed $11^4=14{,}641$. Twelve rounds allowing negative estimates left 1,868 false alarms and missed 14,641 again. With nonnegative estimates the final score at 14,641 was 0.420978399. Shifting every height up by one while retaining its original window weight left only 2 of the 546 positives and produced 2,897 false alarms.

## Go back to 10,938

After scoring we gave a [separate diagnostic](diagnose.om) the true weights. How much of that raw reading can the local model account for if it knows the answer next door?

| Contribution at 10,938 | Weight |
| --- | ---: |
| From 10,937 | 2.358168108 |
| From 10,939 | 2.358877360 |
| Other neighbors | 0.289096092 |
| Total from neighbors | 5.006141560 |
| Raw reading minus that total | 0.003822178 |

At 8,668 the story is different. The nearest prime accounts for just 0.089636434 of the raw 0.363895735. More distant neighbors account for 0.265258656. The twelve-round estimate succeeds there, at 0.010610226. See [individual examples](evidence/examples.tsv). Components and totals round separately.

Across the 15,231 positions with a complete right neighborhood in the answer key, the [diagnostic mean absolute error](evidence/leakage.tsv) fell from 0.594292464 to 0.001903274. Reversing the sign of the correction raised it to 1.188516501. **The diagnostic uses the answer key.** It measures how well the local model describes the blur. Only the earlier table measures how well we could recover the weights without the key. Describing an observation accurately and inverting it from limited data are different problems.

## What the checks cover

- The protocols for [the first window](PLAN.md), [more heights](EXTENSION.md) and [neighbor correction](NEIGHBORS.md) separate previously seen intervals from new ones. Each set of new predictions was hashed before producing its extended answer key. This is an exploratory sequence on public integers. The local timestamps are an audit trail with no independent timestamp authority.
- The native search retained 32,768 positive heights through 27,835.686158284. All [agree at nine decimal places](evidence/platt32.tsv) with [David Platt’s data](https://www.lmfdb.org/zeros/zeta/Source). A search on the critical line does not exclude zeros elsewhere. This experiment supplies no proof of the Riemann hypothesis, error bound on the infinite tail or guarantee of convergence.
- OM-3 records positive and negative integer contributions separately. Native Evidentia checks exact identities for the ramp, integer margins and projection. OM-4 binds the formal statements and the numerical report at different evidence levels. [The replay notes](REPLAY.md) explain the distinction and link the raw logs. All results here used Apple Silicon and Linux ARM64 CPUs. Physical GPU execution has status `NOT_RUN`.
- Drake Stapleton posed the question and requested native Omega verification. OpenAI Codex designed and ran the experiments, wrote the Omega programs and proof terms, and prepared this explanation and the interactive guide.
