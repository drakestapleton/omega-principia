# What was checked

The arithmetic tests are native Omega programs on fixed inputs. The proof kernel checks a separate set of algebraic identities and conditional deductions. It does not run the numerical programs or formalize the Wilson measure. No conclusion in this experiment rests on a floating-point optimizer finding a global optimum.

## Calculation paths

- [archive.om](archive.om), [moment.om](moment.om), [common.om](common.om) and [sensitivity.om](sensitivity.om) reconstruct the observations and explore matrix decompositions, fits and uncertainty in binary64. Treat eigenvalues, resampling and search objective values as numerical diagnostics. The rounded matrix file is the input to the subsequent integer certificates. We have no certified rounding bound from an exact ensemble expectation to that file.
- [witness.om](witness.om) and [separator.om](separator.om) enclose exponentials in billionths. Reduce the nonnegative argument by 64, require at most $1/2$, evaluate the alternating Taylor polynomial through 14 in interval Horner form, subtract one extra unit from the lower value, and square six times with outward rounding. The first omitted term is smaller than that unit. Kernel ratios use opposite denominator endpoints. For band mass the value at $10^{-6}$ is a lower bound and the value at zero an upper bound. In the Grid 2 bilinear forms two signed fixed-point products lose less than 17 trillionths per summand in the indicated order. The extra allowance is 3 billionths per form, covering all 64 terms and final truncation. `KERNEL` lists the upper bound on $(k-\beta)^2/l$ before division by $\gamma$.
- [cap.om](cap.om) uses signed trillionths, splitting at $10^6$ for products and rounding in both directions. The polynomial in [BOUNDS.md](BOUNDS.md) is evaluated after clearing denominators. The machine checks first-factor slack, each covering interval and all data endpoints.
- [exact_pair.om](exact_pair.om) checks the finite factor and error budgets in [TWINS.md](TWINS.md) symbolically. No expansion of the large coefficients is needed.
- [profiles.om](profiles.om) reads the original normalized-table inputs as numerators and denominators. It independently bounds $e^{-x/R}$ using a **positive** Taylor series for $e^{x/(128R)}$ through 14, an outward reciprocal and seven squares in trillionths. The positive tail at argument at most $1/2$ is below one tick. The band uses $[1-2\cdot10^{-12},1]$ for the original lags, since $N/(2R)<1.5$ and $\cosh(1.5\cdot10^{-6})^{-1}>1-2\cdot10^{-12}$. The prospective longer periods are computed directly. Interpolation weights are truncated to millionths and expanded by two millionths before common rescaling. Both sides must enclose the recorded profile up to one tick of output truncation and obey the original observation boxes after mixing. The interval overlap alone would not prove exact equality.
- [precision.om](precision.om) checks the [three-reading bound](PRECISION.md) in ticks of $10^{-14}$ using a chord estimate on the full unbounded mass domain, with a separate monotone tail bound.
- [refinement.om](refinement.om) checks the [finite refinement estimate](REFINEMENT.md) using outward trillionths. Its output is conditional on the approximation errors in that argument.

## From approximate interpolation to exact measures

[interpolate.om](interpolate.om) uses 31 magnitude limbs with base $10^8$, a separate sign and 18 limbs to the right of the radix point. Products use a 62-limb accumulator. Each convolution slot including carry is below $3.1\times10^{17}$. Division by a small positive integer propagates the remainder, with multiplication and division truncated toward zero. The grid sizes, range and term counts are bounded for these inputs. This is a numerical argument about this run.

### Input to the linear systems

1. Each atom up to $x=240$ uses $x/(128R)\le1/2$, the exponential series through degree 118 and seven squarings. Each kernel needs powers through 24. Reciprocals for the denominators are checked by a residual at most $10^{-130}$, with denominators at least one. Errors from $10^{-144}$ truncations, series tails, scaling and powers are below $10^{-120}$ per component.
2. For the open band set $x=10^{-6}v$, $0\le v\le1$. Divide the even cosh series through $v^{26}$. Multiply the candidate polynomial by the truncated denominator and bound the sum of absolute coefficient errors against the truncated numerator by $10^{-130}$, including terms above degree 26. The omitted cosh tails are bounded by $2(3\cdot10^{-6})^{28}$, the quotient polynomial has coefficient 1-norm below 2 by the geometric series for the reciprocal, and the true denominator is at least 1. Integrate the polynomial by dividing coefficients by the exponent plus one. The same $10^{-120}$ input allowance covers the resulting band moments.
3. The initial system is padded with a two-dimensional identity and zero right-hand side. All three solves then have dimension 30. Row reduction and Newton reciprocals propose $B$ and $a$ for the inverse and solution. The acceptance tests recompute the largest entries of $B$, $B A-I$ and $B s-a$, with the appropriate augmented $A,s$. The bounds are $10^{26}$, $10^{-50}$ and $10^{-50}$ respectively. They include no assumption about accuracy of the pivot choices. Bringing in the true inputs adds at most $30\cdot10^{26}\cdot10^{-120}$ and fixed-point multiplication loss below $31\cdot10^{-144}$ per entry.
4. In row-sum norm $\|BA-I\|_\infty<10^{-47}$. The exact $A$ is invertible by the geometric series. With $\|a\|_\infty\le10^5$, the exact solution differs entrywise by less than $10^{-40}$, by applying $(BA)^{-1}$ to $Bs-a+(I-BA)a$. The computed nonzero weights have much larger sign margins. For models 11 and 12 the unit checks each unsigned weight lies between 1 and $10^5$. The correction to their positive sums is below $10^{-30}$. The same allowance covers the original solve. The profiles printed to trillionths differ from their exact values by less than $2\cdot10^{-12}$.

### The continuous dual checks

For a linear combination $p$ of $G$, clear the three denominators by multiplying by $D=\prod_i(1+\exp(-N_i x/R_i))$. We need lower bounds on combinations of $pD$ and $D$, including the switch to the second function in `pricepair`. For each interval $x=c+w v$, $|v|\le1$, the program multiplies the three grid series through order 40. The constant coefficient minus the sum of absolute higher coefficients must exceed $10^{-8}$.

All frequencies lie in $[0,9]$. The total absolute exponential coefficient sum is bounded by $8\cdot28(10^{22}+1000)+8\cdot63500$ for the checked functions. For $w\le0.05$ the error per unit coefficient is bounded by $0.45^{41}/41!$. Otherwise $w/(c-w)\le0.1$. Taylor's theorem bounds the error by $e^{-\lambda(c-w)}(\lambda w)^{41}/41!\le0.1^{41}$, using $e^t\ge t^{41}/41!$. The total remainder is below $10^{-16}$.

The center exponential uses division by 512, degree 118 and nine squares. The absolute rounding loss is negligible at this scale. For example, the center error is below $10^{-136}$ even after powers. Per grid $\lambda w\le12$. A degree-40 exponential recurrence amplifies a unit absolute input error by at most $e^{12}$ in coefficient sum. Bounding the three convolutions by products of those sums, including the 28 coefficients and even $10^6$ local roundings of size $10^{-144}$, leaves less than $10^{-80}$ of rounding error. For $x\ge768$, every nonconstant kernel term decays at least as fast as $2e^{-x/9}$. The remaining function differs from its constant coefficient by less than $10^{-8}$, covered by the explicit tail margins. The absolute bounds on the functions' coefficients and margins apply to the computed rational coefficients themselves.

The `COVER` records keep both successful and attempted subdivision counts. The direct tests at $[0,2\cdot10^{-6}]$ are for the floor on the slow band. The cap without boxes uses covers on either side of 1. The box-dependent certificate uses a separate function on $[1,768]$ after checking the first on $[0,768]$. See [raw interpolation results](logs/interpolate.txt).

### Full native shifted positivity

For models 7 and 8, `checkshift` constructs the shifted Chebyshev matrix from the mixed row at every native lag. A triangular factor and positive diagonal are proposed for the matrix less $10^{-40}I$. Each factor entry has magnitude at most $10^9$. The residual against the proposed $LDL^T$ is at most $10^{-50}$ per entry. The small input and fixed-point errors, even after the bounded products, leave a row-sum error below $10^{-40}$ in dimension at most 6. Thus the exact shifted matrices are positive definite. The single-grid extension is a separate mathematical argument in [BOUNDS.md](BOUNDS.md).

## From proposed frames to exact positive matrix measures

The binary64 searches use projected updates of a frame and adjustable heavy masses. The objective penalizes eigenvalues of the error outside a target interval. The individual-grid fits in [verify.txt](logs/verify.txt) may use different frames and masses on different grids. Only the common fits in [joint.txt](logs/joint.txt) use the same frame and masses everywhere.

The alignment proposed on each grid starts at $v=L^Tf/\|L^Tf\|=(v_0,u)^T$, with $C_0=LL^T$. For the observed $v_0>0$ use

$$O=\begin{pmatrix}v_0&u^T\\-u&I-uu^T/(1+v_0)\end{pmatrix},\qquad Ov=e_0.$$

[verify.om](verify.om) treats the rounded fit entries as rationals. Its floating-point square roots and rotations only propose loadings and triangular factors. The claimed maps are exact corrections to these candidates. There is no external calibration that these alignments represent the physical fields.

### Integer matrix comparisons

Use $Q=10^{14}$ ticks per unit. Signed multiplication splits magnitudes at $10^7$, checks operands at most 16 and discards less than one tick. For each side of each radius test form

$$D_r=r C_0\pm(Y^T\operatorname{diag}(k)Y-C_t).$$

For the rounded goal, propose a lower triangular $L'$ after subtracting $32p$ ticks from the diagonal. Subtract the rational Gram $L'L'^T$. Require strict diagonal dominance with positive diagonal after a further row allowance of $8(p+8)$ ticks, where $p$ bounds the entrywise error and 8 covers eight truncated products. This proves positivity of the intended $D_r$ at the **rounded** kernel values. The minimum remaining row margin is printed in each record.

- Use $p=10$ on $C_0$ and $p=24$ for the separate frame tests. Two truncated products for each of eleven rows plus the radius product cost at most 23 ticks since $0\le k\le1$.
- In the common case, verify a rational eight-row basis $B_i$ padded by zeros at time zero. Verify the shared 11 by 8 matrix $V$ independently. For positive lags use $Y=VB_i$. A composed entry is off by at most 8 ticks and has magnitude below 2. The 11 products together with the radius product cost fewer than 420 ticks per entry, including composition. These bounds refer to the uncorrected rational maps.
- For a pure atom use the Taylor polynomial of degree 18 with argument at most $1/2$, followed by six squares and powers through 24. The Horner error is below 40 ticks including argument truncation, the squared error below 3,000 ticks, and each power error below 72,100 ticks. Denominators are at least one. Even with the mixed rows and division in model 6 the kernel error is below $10^{-8}$. A row at the band is first evaluated at zero. Its periodic change is below $2\cdot10^{-12}$. Models 7 through 12 use the checked profiles for the first row.

### Correcting the rational maps

For a separate frame put $Z=YC_0^{-1/2}$ and $a=C_0^{1/2}f/\sqrt{A}$, $A=f^TC_0 f$. At lag zero the comparison gives $\|Z^TZ-I\|\le\epsilon=10^{-6}$. Check $Z a$ against the prescribed vector $s_k=\sqrt{p_k}$ of local row amplitudes. The dot products have at most 8 ticks of truncation, $A$ has less than 192 ticks on these inputs, and $A>0.9$. The squared-amplitude discrepancies $|(Y f)_k^2-p_k A|$ in the computation are below $5\cdot10^{-9}$ with positive amplitude for nonzero weights. For zero weights test the amplitude directly. All positive weights are at least 0.005. Divide each squared discrepancy by a sum of square roots and combine the 11 coordinate errors. This gives $\|Za-s\|<\epsilon$.

For a common model the same calculation on $B_i$ uses target $e_0$. The shared $V$ has entrywise Gram error at most $6\cdot10^{-9}$ plus eleven ticks, well within $\epsilon$ in operator norm. Its first column is within $\epsilon$ of $s$ by the same amplitude test.

For any such $Z$, its polar isometry $U=Z(Z^TZ)^{-1/2}$ differs by at most $\epsilon$ by the singular-value bound. A rotation in the plane of $Ua$ and $s$ sends one to the other and differs from the identity in norm by $\|Ua-s\|\le2\epsilon$. Use the identity if they agree. This corrects $Z$ within $3\epsilon$ to an exact isometry with the specified local direction. In the common case correct $V$ once and the three bases separately, retaining the same $V$ for every grid. A product then changes by at most $6.00001\epsilon$.

For a diagonal contraction $K$, the quadratic change is bounded by $\|Z-Z'\|(\|Z\|+\|Z'\|)$. Including the kernel error, the final radius additions are 0.000007 for a separate frame and 0.000013 for a common one. These increments are already included in the reported radii. Exact loading and frame correction use the same parameters for both members of any pair.

## Formal coverage

[Operator.evp](Operator.evp) includes the arithmetic foundation used by E11. It encodes one self-contained [OMEV02 slab](Operator.omev2) with 80 declarations and [52 theorem entries](Operator.goals.txt). No parent slab or declared axiom is needed for that positive replay. The controls intentionally load the parent. [Mac](logs/kernel.txt) and [Linux](logs/linux-kernel.txt) report the same payload and root with axiom mask zero. The Mac kernel's self-hash field is unavailable, so [toolchain.txt](logs/toolchain.txt) records its file hash independently.

| Obligation | Scope of the checked statement |
|---|---|
| Squares, periodic and Chebyshev expansion, separator, mixture | Polynomial identities with natural-number operations, differences moved to the other side. The real algebra interpretation is separate. |
| Pullback, frame positivity and rounding | Abstract forms with the pointwise and closure hypotheses supplied explicitly. |
| `E12.cap`, `E12.exclude`, `E12.agreement` | Conditional monotonicity and comparison steps. For the archive cap use the band indicator times 63290, $Y+\delta$ on each side, and the affine upper function plus $2\delta$ on the gapped side. |
| `E12.hankel` and `E12.moment` | Translated entries agree by induction given the sliding relation and indicated common entry. |
| `E12.shadow` and `E12.noIdentification` | Exact summed data equality survives a common loading. A decision rule cannot both accept the gapped instance and be sound on the indistinguishable gapless one. |

The kernel does not check the decimal inputs, program semantics, interval code, real transcendental estimates, polar or spectral theorem, integrals, or the physical premises. The links above document those steps for inspection. [Broken proofs](logs/proof-controls.txt) cover incorrect conclusions, circular dependencies, a damaged header and a stale root. No Yang-Mills theorem follows from a zero-axiom replay of these conditional statements.
