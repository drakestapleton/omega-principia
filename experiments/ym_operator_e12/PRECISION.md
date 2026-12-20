# A three-reading test for the original E11 spectrum

**How close can a gapped law get to the periodic E11 predictions?** Fix the lag list and scales from [METHODS.md](METHODS.md). Let $e_{i,t}$ denote E11's normalized periodic predictions with 0.013469019 of the weight in $[0,10^{-6}]$, 4% of the remainder at 2, and the balance at 4.086. The following bounds hold for every distribution of the indicated band mass. For each set of grid indices $I$ define

$$
 d_I=\inf_{\nu\text{ a probability on }[1,\infty)}
 \max_{i\in I,\;1\le t\le N_i/2}
 \left|\int K_{i,t}\,d\nu-e_{i,t}\right|.
$$

A common gapped measure is required within $I$. The full eight-probe operator order implies the corresponding inequality along each prescribed direction. Using a single common local law on three grids is an extra matching hypothesis.

| Grids | Lower bound on $d_I$ | Achieved upper bound on $d_I$ |
|---|---:|---:|
| 1 | 0.000180528 | 0.00018052864647 |
| 2 | 0.000195129 | 0.00019512957702 |
| 3 | 0.000194522 | 0.00019452295032 |
| 1, 2, 3 | 0.000196623 | 0.00019662337645 |

Allowing a different gapped partner on each grid costs only the maximum of the first three distances. Requiring the same partner gives a small strict improvement. The joint lower bound already uses just three readings. In particular a worst-case measurement error strictly below 0.0000983115 per normalized reading separates the two joint model classes by the triangle inequality. The explicit upper example shows that once twice the error reaches 0.00019662337645 there exist observations compatible with both. These are prediction-space bounds. They do not model scale drift, thermal transitions or operator-matching error.

## The three coordinates

For any vector of predictions $v$ set

$$
 J(v)=0.420118106214\,v_{2,4}
      -0.358904651573\,v_{1,6}
      -0.220977242213\,v_{3,1}.
$$

The absolute weights sum to 1. The [integer certificate](logs/precision.txt) verifies
$J(K(x))-J(e)>0.000196623$ for every $x\ge1$.
Integrating over a common gapped law and using $|J(v)|\le\|v\|_\infty$ proves the lower bound. The upper bound comes from one atomic law with weights 0.039777267847 at 1, 0.145569184943 at 4.078106 and 0.814653547210 at 4.078101. The two close masses are kept distinct as tested.

For each individual grid the analogous weights and masses are in `DUAL` and `POINT`. In `DUAL` the first term is positive and the other two negative. Index 0 means all grids. A finite search using basis exchanges proposed the weights. The certificate relies on the explicit laws and inequalities alone.

### Why the bound holds between sample points

[precision.om](precision.om) uses outward ticks of $10^{-14}$. Its positive exponential series, reciprocal and powers follow [profiles.om](profiles.om), with the band given a 200-tick downward allowance. It evaluates all proposed atom mixtures and takes the largest absolute deviation from the E11 intervals. To bound the dual function on $[1,240]$, it uses a chord and curvature estimate.

Write $K=\cosh(bx)/\cosh(Hx)$ where $0\le b\le H=N_i/(2R_i)<1.5$. The absolute first derivative of $\log K$ is at most $H$ since it is the difference of two terms between 0 and $H$. The absolute second derivative is at most $H^2$ for the same reason with the terms $b^2\operatorname{sech}^2(bx)$ and $H^2\operatorname{sech}^2(Hx)$. Hence $|K''|\le2H^2<5$. The dual combination has the same bound by its coefficient norm. On an interval of width $w$ the linear interpolation error is at most $5w^2/8$. Both endpoint lower bounds must exceed the target plus this amount. The joint run covers the interval with 1,183 accepted pieces. Above 240 use monotonicity to drop the positive term and bound the negative terms at 240. The exact endpoints, weights, cover margins and tail slacks are recorded for all four cases. Controls raise the claimed lower bound, move a support point below 1 and spoil the upper example.

## What the archived chains can resolve

For the combined direction the exact printed-table check gives $-J(e)$ between 0.10677888692561 and 0.10677888693228. The negated measured local statistic lies between 0.10284428352478 and 0.10284428352481. [sensitivity.om](sensitivity.om) reconstructs each contribution from the connected matrices and repeats it after deleting a chain on that grid. Since just one lag enters on each grid, the variances of the three contributions add for independent chains.

| Split, local direction | $J(v)-J(e)$ | Chain jackknife SE |
|---|---:|---:|
| Discovery | -0.003001268 | 0.005504826 |
| Holdout | 0.003934603 | 0.004948922 |

The two splits even disagree on the sign. The separation of 0.000196623 is much smaller than the holdout standard error. The descriptive standard errors condition on the frozen weights. They carry no confidence guarantee. See `CONTRAST` and `J` kind 5 in [sensitivity.txt](logs/sensitivity.txt), scaled by $10^9$. The local direction is arm 0 and the transported diagnostic is arm 1. No inference about a smaller undetected band follows from separating this one specific mixture.
