# How much of a slow spectrum can survive?

This note uses the kernel, scales and Loewner error convention from [METHODS.md](METHODS.md). All bounds here use one normalized local law $\rho$ across the three grids. Define $q=\rho([0,10^{-6}])$. Every lower example with $q>0$ puts that weight uniformly on $(0,10^{-6})$. The witnesses have no atom at zero. Their supports accumulate at zero.

## Three outer bounds

Each construction majorizes the indicator of the slow interval. [cap.om](cap.om) checks the inequalities on continuous intervals including the high-mass tail. The coefficients were chosen after examining the data. The inputs are exact decimals with the 0.0175 absolute scalar error from E11.

Write $\mathbb E$ for integration against $\rho$. Use
$A=0.383839720266\le\mathbb E K_{1,1}$,
$B=0.156958501055\ge\mathbb E K_{2,3}$ and
$C=0.022087295780\ge\mathbb E K_{1,6}$.
They come from the local observations and outward rounding. For fixed $t/d_i$, $K_{i,t}$ decreases with $h_i$ because $\cosh((3-t/d_i)h_i x)/\cosh(3h_i x)$ does. The actual ordering is $h_1\ge h_3\ge h_2$.

### With only positivity of the measure

Let $u=\exp(-2x/(3R_1))$ and $J_k=(u^k+u^{18-k})/(1+u^{18})$. Then $J_3=K_{1,2}$, $J_9=K_{1,6}$ and $J_1\le K_{2,1}$. Test 0 uses

$$
 H=0.000030+0.036735061 J_1-0.181068720 J_3+1.144333659 J_9 .
$$

$H$ is nonnegative everywhere and at least 1 on the band. Using the upper bounds on $\mathbb E J_1,\mathbb E J_9$ and the lower bound on $\mathbb E J_3$ gives $q\le0.016561108034$. Model 10 below achieves 0.016524297.

### With shifted positivity at gap 1

Now take $i=1$ or $3$, $m=N_i/2$, $u=e^{-x/R_i}$, $z=(u+1/u)/2$ and $n=(m-2)/2$. Put

$$
 P_i=\frac{(2c_0(z-1)-1)\prod_{j=1}^n(2c_j(z-1)-1)^2}{T_m(z)}.
$$

| Grid | $c_0$ | $c_1$ | $c_2$ | $c_3$ | $c_4$ | $c_5$ |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 16.403730 | 1.012731788 | 0.486527033 | | | |
| 3 | 65.871432 | 7.410109021 | 3.659337253 | 1.146573545 | 0.278174429 | 0.051039533 |

The truncated positive series $t^2+t^4/12+t^6/360$ at $t=1/R_i$ proves $2c_0(\cosh(t)-1)>1$. The first factor in the numerator is $2c_0(z-\cosh(t))$ plus a nonnegative constant. Consequently $\mathbb E P_i\ge0$ follows from Gram and shifted positivity on the degree $n$ polynomial. Only one direction of the matrix test is needed. Its entire eight-probe version has dimension 24 for Grid 1 and 48 for Grid 3.

Test 1 uses the Grid 3 polynomial and

$$
 H=0.088208277-0.484024276 K_{3,2}
      +0.664978489 K_{3,4}-0.730887510 P_3 .
$$

Since $K_{3,2}\ge K_{1,1}$ and $K_{3,4}\le K_{2,3}$, the same majorization gives

$$q\le\mathbb E H\le0.088208277-0.484024276 A+0.664978489 B
 \le0.006794561168.$$

Test 2 uses Grid 1 and

$$H=0.115818951-0.622187733 K_{1,1}+0.829485156 K_{1,2}
    +0.194399178 K_{1,6}-0.482514448 P_1.$$

Here $K_{1,2}\le K_{2,3}$. We obtain $q\le0.011487084492$. Each of the last two bounds excludes even the original E11 **amount** 0.013469019 if its positivity premise holds, regardless of the faster masses. No strictly positive upper bound by itself excludes a gapless tail.

### Checking the majorants

Clear the positive denominators. For the shifted tests, $(1+u^{2m})P_i=2u L_0\prod L_j^2$ with $L_j=c_j(1-u)^2-u$. Each $L_j$ decreases on $[0,1]$. The product bound switches between lower and upper bounds for the squares according to the sign of the current upper bound. Interval subdivision proves nonnegativity on all of $[0,1]$ and again after subtracting 1 on $[0.999999,1]$. That latter interval contains the image of the band since $e^{-t}\ge1-t$. In [cap.txt](logs/cap.txt) the three full covers use 1,102, 3,015 and 2,619 subintervals. The two wrong-coefficient controls fail the majorant or first-factor check.

### Sensitivity of those premises

[sensitivity.om](sensitivity.om) expands the polynomial as a linear combination of normalized observations. The absolute coefficient sums are about 14,751 on Grid 1 and $1.23\times10^{10}$ on Grid 3. The [holdout diagnostic](logs/sensitivity.txt) divided by this sum gives $0.000623\pm0.002330$ and $0.001569\pm0.000707$ respectively for the local direction (chain jackknife SE). The former changes sign under chain deletion. The latter stays positive on these deletes, but a single filter and ten deletes cannot certify the exact sign. The full shifted matrices have negative measured directions.

Replacing 0.0175 by a variable scalar tolerance, the affine upper bounds reach the E11 weight near 0.018704 and 0.023309 for Grids 1 and 3 respectively. The estimated standard errors of the data-dependent portions of the caps are 0.00630 and 0.00468. No coverage guarantee follows. `POLY` and `GAIN` use $10^6$ scaling, `J` and `B` use $10^9$. `J` kind 2 is the normalized polynomial. `B` reports the estimate at zero tolerance, its standard error, the value at 0.0175 and the tolerance for E11.

## Explicit positive matrix models

The model numbers below apply to [common.txt](logs/common.txt), [joint.txt](logs/joint.txt) and the additional spectrum checks. The initial `W` test in [witness.txt](logs/witness.txt) has its own numbering. For each model, all grids use one eleven-row matrix $V$ with orthonormal columns and one set of row laws $\rho_k$. The local direction is aligned with $e_0$. The matrix measure is

$$d\Sigma=V^T\operatorname{diag}(d\rho_k)V,\qquad
 d\rho=e_0^T d\Sigma e_0=\sum_k (Ve_0)_k^2 d\rho_k.$$

This automatically gives positivity of all ordinary Gram matrices. For shifted tests, positivity of each row test suffices by congruence. Rows without local exposure still affect the other probes. Their masses are between 2 and 128. [NUMERICS.md](NUMERICS.md) explains how the rounded parameters yield exact frames, prescribed local weights and the certified upper radii below. The radii are feasible values, with no assertion that the search found their minima.

| ID | Local law or construction | $q$ approximately | Common matrix radius |
|---:|---|---:|---:|
| 0 | E11 periodic. Of the remainder, 4% at 2 and the balance at 4.086 | 0.013469019 | 0.045573 |
| 1 | E11 gapped. 0.147814477 at 2, balance at 4.3336 | 0 | 0.038913 |
| 2 | 0.137246094 at 2, balance at 4.2885 | 0 | 0.039273 |
| 3 | 0.094351131 at 2.5, balance at 4.1695 | 0.013469019 | 0.042193 |
| 4 | 0.825886492 at 3.7, balance at 5.765 | 0.013469019 | 0.037593 |
| 5 | 0.873241311 at 3.8, balance at 5.958 | 0.015693000 | 0.037663 |
| 6 | 0.656647810 at 3.5, balance at 5.14 | 0.013469019 | 0.038063 |
| 7 | Strict native shifted tests with a shared 0.006 component at 32 | 0.006179598 | 0.038393 |
| 8 | Strict native shifted tests with one exposed row | 0.006718627 | 0.059093 |
| 9 | Exact interpolation diluted by two common atoms | 0.000009397 | 0.038303 |
| 10 | 0.305859598 at 4.01088, 0.671965498 at 3.94912 and 0.005650607 at 120 | 0.016524297 | 0.039553 |
| 11 | Archive-constrained exact pair | 0.000015800 | 0.058923 |
| 12 | Archive-constrained exact pair with 0.006 at 32 | 0.000014546 | 0.038363 |

The table gives absolute probabilities unless otherwise stated. In each of 9, 11 and 12 the listed $q$ describes the gapless partner. Its gapped partner has zero slow weight and identical predictions. See [TWINS.md](TWINS.md). All models obey the local tolerance, independently of their matrix radii.

**Why model 6 matters.** The first row has exposure 0.773400227. Its law is proportional to weights $(0.013469019,0.615607321,0.144323887)$ on the band, 3.5 and 5.14. The remaining exposed rows supply the balance at 3.5 and 5.14. `BLOCK` and the following three `P` rows give positive lower bounds on both diagonal entries and determinant of this row's two-translate shifted form at $g=1$. The other rows have support above 1. Thus the full matched shifted matrices are PSD on every grid. The local scalar error is at most 0.017491006.

A degree-two polynomial at native spacing exposes the limitation. For positive heavier masses $a,b$, take
$p(z)=(z-\cosh(a/R))(z-\cosh(b/R))/[(1-\cosh(a/R))(1-\cosh(b/R))]$.
Both faster atoms disappear exactly. Only the strictly negative band contribution remains in the shifted form for $g=1$. The `D2` rows bound this effect for the exact models. The measured versions can be extremely noisy. The sign of a scalar determinant alone, such as `DET` for 4, would not prove an operator bound.

## The stronger counterexamples 7 and 8

The exact input for each mixed row is `makegroup` in [interpolate.om](interpolate.om). Add the following integer weights to nine further atoms of weight 400 each at masses 1.8, 3, 4, 6, 8, 12, 18, 25 and 40. Normalize by the resulting sum. Model 7 then uses 0.994 of this row and 0.006 at 32. Model 8 uses only the normalized row for the local direction.

| Mass | Model 7 | Model 8 |
|---|---:|---:|
| Open band | 6179620 | 6718651 |
| 1.648 | 52074964 | 56233888 |
| 3.94912 | 833395662 | 570222852 |
| 4.01088 | 0 | 236776712 |
| 5.08608 | 46308085 | 122917467 |
| 5.15872 | 49637365 | 0 |
| 10.13952 | 4008022 | 4464410 |
| 18.37248 | 1406687 | 1565249 |
| 36.27168 | 989595 | 1100772 |

The [six LDL checks](logs/interpolate.txt) verify strict positivity of each mixed row's full shifted matrices in dimensions 3, 5 and 6. Along with ordinary positivity this suffices for **a separate gapped representation on each grid**. Here is the argument.

On a single grid put $d\nu=d\rho/T_m(z)$ and $a=\cosh(1/R)$. The Gram inner product on polynomials through degree $d=\lfloor m/2\rfloor$ is positive definite for these rows, since the support contains an interval. Use an orthonormal polynomial basis and the constant vector $1$. For $m=2d+1$, compress multiplication by $z$ to this space. The shifted test says its compression $J$ satisfies $J\ge a I$. For $m=2d$, only the upper-left block of $J-aI$ through degree $d-1$ is tested. It is positive definite, so choose the last diagonal high enough for the full matrix to be positive by the Schur complement.

For both parities $J^j1=z^j$ through $j=d$, because each multiplication acts on degree at most $d-1$ before the last step. Taking inner products reproduces all monomials through degree $2d$. In the odd case $\langle J^d1,J J^d1\rangle$ reproduces the last one too. The finite spectral measure of $J$ at $1$, multiplied back by $T_m(z)$, has total mass one and reproduces every lag. Its spectrum corresponds to $x=R\operatorname{arcosh}(z)\ge1$. Use the same frame and leave pure heavy rows unchanged. This argument allows the substitute spectrum to depend on the grid. Exact agreement with one substitute across all grids is a stronger restriction.
