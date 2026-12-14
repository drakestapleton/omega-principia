# Measurements and file formats

Use [the introduction](LESSON.md) for the physical intuition. [The Makefile](Makefile) gives complete invocations. All streams use decimal integers. A successful run exits zero. Discard the whole output if a run fails, since earlier rows can already have been written.

See [Reading prime powers from the zeros](WAVES.md) for the independent `waves.om` program, equations, inputs, output fields and comparison data.

## Binary measurements

An observation is a list of responses to named switches. In a complete row, column $x$ after the two header fields contains the response at mask $x$. Bit 0 is the first switch. Bit 1 is the second. Continue in ascending bit order. There are $N=2^k$ settings.

For a set of switches $A$, the character $χ_A(x)$ is $-1$ if an odd number of those switches are on and $+1$ otherwise. The **order** of a character is the number of switches in $A$. An order-one term measures one effect. An order-two term measures how the effect of one switch depends on another. The constant has order zero.

$$
W_A=\sum_x f(x)χ_A(x),\qquad
N f(x)=\sum_A W_Aχ_A(x),\qquad
\sum_A W_A^2=N\sum_x f(x)^2.
$$

The programs keep unnormalized coefficients as integers. These are the standard Walsh characters of a Boolean cube. Background on [Fourier analysis of Boolean functions](https://www.cs.cmu.edu/~odonnell/boolean-analysis/lecture2.pdf) and [aliasing in fractional factorial designs](https://itl.nist.gov/div898/handbook/pri/section3/pri3344.htm) is useful here.

### Half the settings

Let $k=2d+1$ and $h=N/2$. A mask is **even** when it has an even number of set bits. This is a parity test on its population, so for example 3 is even in this sense and 4 is odd. A character and its complement agree on every even mask and have opposite signs on every odd mask. The exact forecast of order $j\le d$ using even samples has numerator

$$
P_j(x)=\sum_{|A|\le j} χ_A(x)\sum_{y\ \mathrm{even}} f(y)χ_A(y).
$$

Divide by $h$ to obtain the prediction on odd masks. The inner sum is $(W_A+W_{A^c})/2$. The grader checks each proposed numerator using this formula and a full direct transform. An independent implementation obtains the same forecast using just distances. For two masks at Hamming distance $r$ it adds coefficients of powers 0 through $j$ in $(1+t)^{k-r}(1-t)^r$.

For the maximum allowed order $d$, the omitted terms have a special interpretation.

$$
r(x)=h f(x)-P_d(x)=\sum_{|A|>d} W_Aχ_A(x),\qquad
\sum_{x\ \mathrm{odd}} r(x)^2=h\sum_{|A|>d}W_A^2.
$$

The equation for the sum of squares also holds after switching the training and test halves. Absolute errors and sign counts can differ. The right side uses the complete data and is available only in an audit. It cannot be used as a prospective error bar when the other half is unknown.

### Seven more measurements

Suppose at most one coefficient of order greater than $d$ is nonzero. Probe the $k$ singletons $e_i$. All residual magnitudes must agree. If positive, the majority residual sign is opposite the coefficient sign since its support has more than half the axes. The bits with the majority sign identify the support $A$. Add $W_Aχ_A(x)$ to each forecast numerator. Equal residual magnitudes alone do not establish the assumption.

At $k=7$ there are 64 high masks. With either sign of a fixed nonzero magnitude there are 128 alternatives. The [generated trials](evidence/all-modes.tsv) use $11+3χ_5+s(χ_A-χ_{A^c})$ with $s=±2$. Here 5 denotes the bit mask, so $χ_5$ has order two. All 128 alternatives give identical even readings. On an odd setting each gives one of two possible deviations from the common background. Six binary responses cannot distinguish 128 possibilities, even adaptively. The seven singletons do distinguish them. This lower bound applies to these two-outcome probes. A measurement that encodes several responses at once changes the question.

## Command reference

Run `build/characters COMMAND`. A complete row is `id k v0 v1 ...`, with one ASCII space or tab between fields and LF after every row including the last. Output is tab-separated. IDs are strictly increasing, from 1 through 999999999. Supply 1 through 1024 rows in less than 16 MiB. Each integer has at most 17 digits, with an optional leading minus on signed fields. Use $1\le k\le9$ and $|v_i|\le10^{11}$ except as noted below.

| Command | Input | Output in column order |
| --- | --- | --- |
| `transform` | Complete | ID, k, all $W_A$ in mask order |
| `invert` | Transform, magnitude at most $N·10^{11}$ | Complete row, requires integral bounded values |
| `even`, `odd` | Complete | ID, k, corresponding values in increasing mask order |
| `flip` | Complete | Complete row with first switch toggled, $x\mapsto x\oplus 1$ |
| `predict`, `radial` | Only the even row | ID, k, $h$, then $h$ numerators for odd masks per degree from 0 to $d$ |
| `grade` | Complete row and forecast **on one line**, e.g. via `paste` | Header, one line per degree. Absolute-error sum and peak share the denominator. Earliest mask wins a peak tie. |
| `energy` | Complete | ID, k, $h$, $N\sum f^2$, $\sum W^2$, $h\sum_{\lvert A\rvert>d}W_A^2$, then the two sums of squared residual numerators |
| `probes` | Complete | Even row followed on the same line by $f(1),f(2),f(4),\dots,f(2^{k-1})$ |
| `infer` | Probes only | ID, k, status, mask, signed coefficient, then all odd values if status is 0 or 1 |
| `verify` | Complete | ID, k, status, mask, signed coefficient, true high count, count of unprobed odd settings, errors on those settings or −1 for abstention |
| `count` | Complete, each weight 0 through 250000, positive total | ID, k, support size, sum $S$, square sum $Q$, cube sum, then $S^2,Q,S^2-Q$ |
| `bands` | Complete, signed two-token gaps in billionths | ID, k, $m$, threshold numerator and denominator, then six counts as described below |

The split, forecasting, energy and probe commands require odd $k$. The grade uses the three signs negative, zero, positive. Change is relative to mask zero of the supplied row. For a reversed row, this means the old mask 1. Mean absolute error is `abs_sum_num / (den × n)`.

| Status | Meaning of the inference |
| ---: | --- |
| 0 | No residual on the probes. Assume no high coefficient. |
| 1 | One high candidate. Its integer completion fits the probes. |
| 2 | Incompatible residual magnitudes. |
| 3 | Proposed completion is fractional or outside the input range. |

Statuses 0 and 1 are conditional predictions. See [the fourth small example](evidence/check-three.tsv) for a wrong prediction with status 0. The `verify` command uses all readings for the audit only. The separate `infer` program invocation has no access to hidden settings.

For `bands`, condition on exactly two outcomes at temperature one. A signed logit gap $u$ gives relative weights $1$ and $\exp(-|u|)$ after ordering. The effective count is at least $(1+2^m)^2/(1+4^m)$ precisely when $|u|\le m\log 2$. For each $m$ from 1 through 16, the counts are above with positive gap, above with negative gap, tied scores, indeterminate, below with positive gap, below with negative gap. Strict bounds $693147180 < 10^9\log 2 < 693147181$ leave an explicit undecided band. The stored integer is the input. No additional rounding uncertainty for an earlier model is assumed.

### Limits and failures

All scalars fit signed or unsigned 64-bit words except accumulated square sums, which use five unsigned base-$10^8$ limbs. A forecast numerator is bounded by $h^2·10^{11}$, with $h\le256$. The sum of $h$ absolute residuals fits a signed word. Each limb multiplication in the squaring routine is bounded by $2·512·(10^8-1)^2$ before the small accumulator addition. The largest cube sum in `count` is $512·250000^3$. All-zero mass is rejected before forming any ratio.

Exit 64 means an unknown operation or wrong command length, 65 invalid stream or range, 66 invalid inverse, 67 wrong pairing fields, 68 mismatched forecast and 69 zero total weight. Codes 70 through 73 are internal consistency failures, 74 is an I/O failure, 75 through 80 reject invalid arithmetic fixtures and 81 indicates disjoint thermal intervals. The deliberate X control must exit 81.

## Observation generator

Send one uppercase byte with no newline to `build/observations`. The source is [observations.om](observations.om).

| Byte | Data |
| --- | --- |
| A | Eight complete rows, as in [seven.tsv](examples/seven.tsv) |
| F | Seven moduli, then $n$, exponent and mask for every contributing prime power |
| W | Three pairs of lower and upper histograms in trillionths |
| L | $n,p,e$, mask, lower and upper $\log p$ in billionths, lower and upper weight in trillionths |
| D | Modulus and the directly accumulated lower and upper weighted filter results |
| S | $x,m,m^2,\lfloor m/2\rfloor^2$ on both sides of the power-of-two scale jumps |
| P | Sampled frequency index, classical value, quantum numerator and denominator |
| Z, X | Cutoff, prime count, sum bounds, product bounds, in $10^{-18}$ units. X deliberately drops 2. |
| T, E | All 128 single-mode cases, or their expected `infer` lines |
| B, M | Signed boundary rows for each odd width, or a maximum-weight row |

### Arithmetic

For $j=1,\ldots,2048$, let $n=1+18480j$ and $x=1+18480·2048$. The omitted $n=1$ has zero weight. Keep exactly the prime powers by trial division. Each of the first seven primes $d\equiv9239\pmod{18480}$ contributes one bit, set for a quadratic nonresidue modulo $d$. Enumerating nonzero squares and using Euler’s criterion must agree. A zero residue would be rejected in this finite experiment.

A rows 1 and 2 count primes and all prime powers respectively by signature. Rows 3 and 4 count the first prime in each of the paired signatures in the [lesson](LESSON.md). These are counts of observations at each signature. In the matrix rows the bits instead specify interventions. The ordering and transform work for both meanings.

W rows 9 and 10 enclose the histogram of $\log p\,(x-n)/(nx)$, including every $p^e$ in the progression. Rows 11 and 12 concern the first prime pair, rows 13 and 14 the second. The filter $1-(n/d)$ with Legendre symbol $(n/d)$ is exactly twice the indicator of a set bit in these data. Sum the included bins with that nonnegative weight. Algebraically this is $W_0-W_{2^i}$ on each endpoint separately. Arbitrary signed Walsh components of the lower and upper histograms need not be lower and upper bounds for a component of the true histogram. [The independent check](proofs/Audit.lean) compares all seven filter intervals. This computes the finite sum before the asymptotic main term and constant are subtracted.

Write $p=2^j t$ with $1\le t<2$, set $z=(t-1)/(t+1)$, and evaluate $2\sum_{i=0}^{10}z^{2i+1}/(2i+1)$ with outward rounding at scale $10^9$. Evaluate $\log 2$ using $z=1/3$. The omitted tail is bounded by $2z^{23}/(1-z^2)<10^{-9}$. The weight calculation converts to trillionths by splitting quotient and remainder before multiplying by 1000. The independent audit uses arbitrary-size integers, 21 rational terms and a tighter interval.

### Matrices, thermal sums and limits

A rows 5 and 6 give real and imaginary parts of the unnormalized trace for seven actions of $D=\mathrm{diag}(i,i,-1)$. Rows 7 and 8 use the actions $D,C,D,C,D,C,D$ in that order, where $C$ cycles basis vectors 0, 1, 2. Both matrices are unitary with determinant one. Set bits choose inverses. The first action acts on a column first. The two generators do not commute. Omega follows basis vectors and counts powers of $i$. The independent check uses dense matrices over Gaussian integers. The traces are finite matrix observables with no path integral or lattice limit.

For row 6, $\operatorname{Im}\operatorname{tr}=-2(-1)^{|x|}$. The even-only prediction is $-2$ and every odd value is $+2$. Its only high coefficient is $-256$ at mask 127. The seven additional probes recover all other odd values. The mixed rows have three and six high coefficients respectively and cause abstentions.

For the thermal integral, the direct sum includes all integers up to $M$ and the Euler product includes every prime up to $M$. The latter includes even larger integers whose prime factors are all small. Its missing terms form a subset of the direct sum’s missing terms. In either construction the omitted positive tail of $\zeta(4)$ is at most $1/(3M^3)$ by integral comparison. The product uses $P\leftarrow P+P/(p^4-1)$ with outward rounding. Both enclosures are finally multiplied by six.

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
