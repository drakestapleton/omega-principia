# One gapped partner across all resolutions

Let $G(x)$ be a 28-vector. Its first coordinate is 1. The others are $K_{i,t}(x)$ in grid order and then increasing positive lag through $N_i/2$. [METHODS.md](METHODS.md) defines the kernel. Write $\sigma$ for the uniform probability on $(0,10^{-6})$ and $s=\int G\,d\sigma$. A gapped partner here is supported on $[1,\infty)$. We ask how much mass in $[0,10^{-6}]$ can hide in a different nonnegative law **with exactly the same 28 integrals**.

These are statements about integrals at the recorded times. The parameters of the exact measures are defined by real linear systems. The numerical logs give approximations with residual checks. Rounding all atom weights to the displayed digits would in general destroy exact equality.

## First, a construction requiring no matrix inversion

Set $T_i=N_i/R_i$ and $D(x)=\prod_i(1+e^{-T_i x})$. Each coordinate of $DG$ is a sum of exponentials with frequencies $\lambda=\sum_i n_i/R_i$. At most one of the three integers $n_i$ is strictly between 0 and $N_i$. The 212 tuples in this set include every required frequency, counting tuples even if numerical values coincided. Set

$$
 \prod_{\lambda}(1-e^{2\lambda}v)=\sum_{k=0}^{212}(-1)^k b_k v^k ,
 \qquad b_k>0.
$$

For a draw $a$ from $\sigma$, use masses $a+2k$ with weights $b_kD(a+2k)$. Integrate this unnormalized measure in $a$, separately for even and odd $k$. Their difference integrates each $G$ coordinate to zero. Each exponential contributes a factor equal to the polynomial at $v=e^{-2\lambda}$. The constant coordinate gives equal total mass, so both sides can be normalized by the same number. Only the even side has the band at $k=0$. The odd side has support above 2. [exact_pair.om](exact_pair.om) checks all 240 term occurrences and 50,880 formal cancellations. This avoids large floating-point coefficients.

Mix both with model 2 from [BOUNDS.md](BOUNDS.md) using 0.0004 of the corresponding new law on the identity matrix. The scalar error is at most $0.017036825+0.0004=0.017436825$. Both normalized matrix kernels lie between 0 and $I$, so the change in operator norm is at most 0.0004. The total radius is at most 0.039673. The [symbolic check](logs/exact_pair.txt) also quantifies how tiny this first witness is. Since $2<T_i<3$, $1\le D\le8$ and $2\sum\lambda=212\sum T_i$, the even normalizer is at least $b_{212}>2^{1272}$ and less than $8\cdot 2^{212}e^{212\sum T_i}<2^{4031}$. Including the injection, $2^{-4043}<q<2^{-1272}$.

## A much larger pair by interpolation

The 28 nodes in `W` of [interpolate.txt](logs/interpolate.txt) range from 1 to 226, with masses printed in thousandths. Define $A$ to have columns $G(x_j)$ and solve $Aa=s$. Let $Q$ be the sum of the positive $a_j$. Since $\sum a_j=1$,

$$
 \rho_+=Q^{-1}\sum_{a_j>0} a_j\delta_{x_j},\qquad
 \rho_-=Q^{-1}\left(\sigma+\sum_{a_j<0}|a_j|\delta_{x_j}\right)
$$

are probabilities with exactly equal observations. The first is gapped. The second carries $1/Q$ in every band covering $(0,10^{-6})$ and positive weight in every neighborhood of zero. Here $Q$ is approximately 7955.108581 and $1/Q$ is about 0.000125705387.

**An upper bound without an archive fit.** For the approximate inverse $B$ in [interpolate.om](interpolate.om) take $p(x)=\operatorname{sign}(a)^T B G(x)$, using the computed signs. The sign choice only proposes coefficients. Direct interval checks on this particular function give

- $p\ge-1.0001$ on $[0,\infty)$,
- $p\le1.0001$ on $[1,\infty)$,
- $p\ge15909$ on $[0,0.000002]$.

Any pair agreeing on $G$ has equal integrals of $p$. Therefore $15909q-1.0001(1-q)\le1.0001$. Before imposing the observations, the supremum is between 0.000125705 and 0.000125722. The nonconstant coefficient 1-norm is approximately $5.98\times10^{20}$. This bound uses **exact** agreement. Substituting close measurements into that linear combination would be numerically unsound.

To bring the construction into the measured boxes, model 9 uses 0.074754578 of either interpolating law, 0.920245422 at 4.0602 and 0.005 at 32. The slow weight is about 0.000009397053. Both sides are checked independently in [profiles.txt](logs/profiles.txt).

## Optimizing after imposing the observed boxes

Models 11 and 12 improve the last construction. The observation at Grid 1 lag 1 must stay above a lower endpoint and Grid 2 lag 3 below an upper endpoint. The other 25 observations are checked individually after solving. Choose two slightly interior predictions

$$
 A_*=0.3838398202665,\qquad B_*=0.1569584010540.
$$

For model 11 take $d=1$. For model 12 take $d=0.994$ and reserve $1-d$ at 32 on both sides. The `PAIR` records specify 30 nodes $x_j$ in millionths and a side flag, 0 for positive and 1 for negative. Each column of the 30 by 30 system is

$$
 \begin{cases}
 (G(x_j),\ A_*-dK_{1,1}(x_j)-(1-d)K_{1,1}(32),\
       dK_{2,3}(x_j)+(1-d)K_{2,3}(32)-B_*)^T & \text{side 0},\\
 (-G(x_j),0,0)^T & \text{side 1}.
 \end{cases}
$$

Here the vector entries are concatenated into a column. Solve against $(s,0,0)^T$. All 30 exact weights $w_j$ are positive. The support and flags were chosen by a finite search with basis exchanges in interpolation coordinates, followed by local node refinement. Only the explicit checked candidates enter the bounds.

Let $Q$ be the sum of side 0 weights. Side 0 normalized by $Q$ and side 1 plus $\sigma$ normalized by $Q$ have equal predictions. Then mix in the reserved common mass. The gapped side stays gapped. The other has $q=d/Q$. The two added rows impose $A_*,B_*$ on the final normalized predictions. [NUMERICS.md](NUMERICS.md) bounds deviations of the computed coefficients from these exact solutions. For each side [profiles.om](profiles.om) checks the mixed predictions independently against the original decimal holdout tables.

| Model | $Q$ approximately | $q$ approximately | Upper scalar error, independent check | Matrix radius |
|---|---:|---:|---:|---:|
| 11 | 63290.503780 | 0.000015800159 | 0.017499902 | 0.058923 |
| 12 | 68336.682217 | 0.000014545629 | 0.017499902 | 0.038363 |

### A continuous upper bound for every common pair in the boxes

Use the approximate inverse of the first augmented system. Sum its rows indexed by side 0 to give coefficients $(y,-u,-v)$, logged as `H`. Use $Y(x)=y\cdot G(x)$. We verify $0\le u\le72$ and $0\le v\le99$. With $\delta=0.000025$ the checked inequalities are

$$
 \begin{aligned}
 Y(x)&\ge63290 &&(0\le x\le0.000002),\\
 Y(x)&\ge-\delta &&(x\ge0),\\
 Y(x)&\le1+u(A_*-K_{1,1}(x))+v(K_{2,3}(x)-B_*)+\delta &&(x\ge1).
 \end{aligned}
$$

These hold between and beyond the nodes. Their verification is independent of optimality of the search. Both endpoint relaxations are at most $101\times10^{-9}$ using the exact normalized readings. Integrating against two agreeing laws gives

$$
 63290 q\le 1+171\cdot101\cdot10^{-9}+2\delta
   =1.000067271 < 63290\cdot0.000015802 .
$$

Model 11 proves a lower bound above 0.000015800. This brackets the supremum for the **scalar** problem. At matrix radius 0.038363, model 12 certifies a lower bound above 0.000014540, with the same scalar ceiling. We do not assert attainment of either upper endpoint.

### Lifting equality to all eight probes

Each pair replaces just one row law in the common frame. The unexposed heavy rows, other exposed atoms, frame and alignment on every grid are the same on both sides. Equality of the row integrals therefore gives equality of every entry of each matrix. This also covers all polynomials of the measured moments, including the native shifted tests. The full matrix fits use [joint.txt](logs/joint.txt), with error budgets explained in [NUMERICS.md](NUMERICS.md).

One can realize the row measures as multiplication by $x$ on a direct sum of $L^2$ spaces, using the frame columns as the eight vectors. The measures and the associated operators are positive. They need not arise from the SU(3) Wilson action. In particular this construction supplies no spatial locality, field equations, volume scaling or physical matching bound.

## A measurement that separates these alternatives

For the midpoint of a time period enlarged by an integer factor $k$, the kernel is $\operatorname{sech}(kN_i x/(2R_i))$. For support at $x\ge1$, bound it above at 1. For at least $q$ on the slow band, bound it below by $q$ times its value at $10^{-6}$. Take the worst upper and lower bounds across the three grids. A symmetric absolute error strictly less than half their positive difference separates the two ranges.

| Source of the band lower bound | First $k$ with separated ranges | Example error | First $k$ meeting this error |
|---|---:|---:|---:|
| Original E11 periodic, model 0 | 4 | 0.003 | 4 |
| Model 7 | 4 | 0.002 | 5 |
| Model 9 | 9 | 0.000004 | 10 |
| Model 11 | 8 | 0.000006 | 9 |
| Model 12 | 9 | 0.000006 | 10 |

The [midpoint intervals](logs/profiles.txt) use conservative lower weights. For E11 at $k=4$ the gapped upper bound is 0.005422094579, the slow lower bound is 0.013469018968 and the half difference exceeds 0.00402346. This is a prospective check for these alternatives assuming the band-weight lower bound persists when the period changes. No new measurement or assumption of such persistence in the Wilson ensemble is included.
