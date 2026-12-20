# Eight probes and a gap inequality

## What was measured

[INPUTS.sha256](INPUTS.sha256) identifies the 60 chain files, three trainers and three evaluation tables from the [matched study](../su3_4d_phys_matched_gevp/) and [blind third grid](../su3_4d_grid3_blind/). There are ten discovery and ten holdout chains per grid. The same third-grid ensemble appears in two historical transfer evaluations. We use the Grid 1 transfer version once.

| Grid $i$ | $N_i$ | $R_i=r_0/a$ | $d_i$ | Configurations per chain | Holdout count |
|---|---:|---:|---:|---:|---:|
| 1 | 12 | 4.060395 | 2 | 200 | 2,000 |
| 2 | 18 | 6.090945 | 3 | 200 | 2,000 |
| 3 | 24 | 8.121250 | 4 | 100 | 1,000 |

We retain the scales as printed in [the original bundle](../su3_4d_grid3_blind/raw_logs/su3_3grid_phys_matched_live_bundle.txt). Set $h_i=d_i/R_i$. They are close, but we use each separately. All matrix calculations treat the resulting dimensionless time and mass units as fixed.

For each split and grid, divide each probe by its discovery standard deviation. [archive.om](archive.om) first subtracts a constant per probe for numerical stability. In these coordinates the connected estimator is

$$
 C(t)=\tfrac12\langle Y_s Y_{s+t}^{T}+Y_{s+t}Y_s^{T}\rangle
          -\langle Y_s\rangle\langle Y_s\rangle^T .
$$

Here $s+t$ wraps modulo $N_i$. The averages cover all time origins and retained configurations. The mean is recomputed after each chain deletion. The frozen weights and discovery scales stay fixed. We do not use a new training fit. For the local direction $f$, multiply the saved unstandardized weights by the discovery standard deviations. The transported direction is Grid 1's frozen normalized vector in each standardized basis.

Two checks serve different purposes. To reproduce the 60 archived local and transfer entries, including lag zero, use each file's actual `APPLIED_XFER_WEIGHTS`. The historical transfer back to Grid 1 uses Grid 2's weights. For the planned comparison, use the Grid 1 direction everywhere, including on Grid 1 itself. The final line of [archive.txt](logs/archive.txt) reports 60 checks and a maximum absolute difference rounded to $497\times10^{-12}$. The input for all subsequent matrix tests is the lower triangle of each symmetric matrix rounded to $10^{-12}$. The scalar boxes always refer to the printed local holdout data divided by their printed zero-lag entry.

### Sampling provenance

The 60 `META` lines record the seeds and update schedule. Within each grid, files `chain_00.txt` through `chain_09.txt` are discovery and `chain_10.txt` through `chain_19.txt` are holdout. The seed increases by one with the file index. Even file indices use hot starts (mode 1), odd indices cold starts (mode 0).

| Grid | Coupling | Seed range | Grid mode | Loop sides | Spatial APE depths |
|---|---:|---|---:|---|---|
| 1 | 5.8500 | 90001 to 90020 | 0 | 2, 4 | 4, 8, 12, 16 |
| 2 | 6.0754 | 91001 to 91020 | 1 | 3, 6 | 9, 18, 27, 36 |
| 3 | 6.2662 | 93001 to 93020 | 2 | 4, 8 | 16, 32, 48, 64 |

In the archived generators for [Grids 1 and 2](../su3_4d_phys_matched_gevp/src/su3_gb10_vfio_phys.om) and [Grid 3](../su3_4d_grid3_blind/src/su3_gb10_vfio_grid3.om), each update consists of one heat bath sweep followed by four overrelaxation sweeps. The first measurement follows 200 updates. Subsequent measurements are five updates apart. The metadata and generator sources specify how the chains were sampled. The saved rows give probe values, without the gauge links or their signed derivatives. E12 reproduces the observables from those logs. Regenerating the large lattices from seeds and establishing a trajectory match are NOT_RUN.

## Why the translated filter works

Write $x=r_0 m$. Suppose the forward correlator is a positive matrix mixture of $u^k$, $u=e^{-h_i x}$, with the vacuum projected away. A proposed support bound $x\ge g$ requires the shifted matrix with blocks $e^{-h_i g} C_{a+b}-C_{a+b+1}$ to be positive semidefinite (PSD). Indeed its form on coefficients $v_a$ integrates the square of $\sum_a u^a v_a$ against the nonnegative factor $e^{-h_i g}-u$. For the E11 forward controls we use $64(u-1/8)^2$ as the squared scalar filter.

The actual time direction is periodic. Our explicit model kernel is

$$
 K_{i,t}(x)=\frac{e^{-tx/R_i}+e^{-(N_i-t)x/R_i}}{1+e^{-N_i x/R_i}} .
$$

This models normalized time images. A general finite-temperature correlator may include other transitions. At matched lags $t=k d_i$, $0\le k\le3$, the kernel equals $T_{3-k}(z)/T_3(z)$, with $z=\cosh(h_i x)$ and $T_j(\cosh v)=\cosh(jv)$. Divide the positive measure by $T_3(z)>0$. With $W_k=C(kd_i)$ in any common congruence on this grid, its power moments through degree three are

$$
 M_0=W_3,\quad M_1=W_2,\quad M_2=(W_1+W_3)/2,\quad M_3=(W_0+3W_2)/4 .
$$

Thus the two required forms on two time translates are

$$
 H=(M_{a+b})_{a,b=0,1},\qquad
 L_g=(M_{a+b+1}-\cosh(h_i g) M_{a+b})_{a,b=0,1}.
$$

The second integrates a square times $z-\cosh(h_i g)$. The one-step test is $K_{i,d_i}(g)W_0-W_1\succeq0$ by monotonicity in $x$. Its pass does not imply $L_g\succeq0$. The fixed scalar test uses the block vector $(4f,-f)$, divided in the quadratic form by $f^TC(0)f$. Call this value $Q_g$. Its Gram counterpart uses $H$.

The filter is sensitive to a small slow component because it suppresses fast components near $z=4$. In [witness.txt](logs/witness.txt), `W` reports four times the periodic form and the already scaled forward form, with lower and upper bounds in billionths. The periodic E11 model gives the following bounds at $g=1$.

| Grid | One-step lower | Gram lower, scaled by 4 | Upper bound on $4Q_1$ |
|---|---:|---:|---:|
| 1 | 0.506745725 | 0.585885974 | -0.017898419 |
| 2 | 0.506752552 | 0.585911526 | -0.017878910 |
| 3 | 0.506752412 | 0.585911026 | -0.017879406 |

Here `W` models 0 and 1 are the short and extended forward E11 witnesses, 2 is the periodic E11 witness, 3 and 4 are periodic and forward controls with support at or above 2. All five pass the one-step and Gram checks at every cut. Each slow model fails its shifted test on all three grids at both $g=1$ and $g=2$. Every $g=0$ check passes, as do the shifted gapped controls. `WRAP` is a deliberate error. Applying a forward comparison to even a pure periodic atom at the proposed threshold $x=g=2$ gives a false negative.

For native time steps, replace $h_i$ by $1/R_i$ and 3 by $m=N_i/2$. Products obey $2T_aT_b=T_{a+b}+T_{|a-b|}$. This supplies Gram tests up to degree $\lfloor m/2\rfloor$ and shifted tests up to $\lfloor(m-1)/2\rfloor$ on the data. See [BOUNDS.md](BOUNDS.md) for the stronger constraints.

## What the held-out chains give

[moment.om](moment.om) uses $C(0)=LL^T$ and congruence by $L^{-1}$ on each channel block. No eigenvector is discarded. The smallest eigenvalues of $C(0)$ are around $6.8\times10^{-5}$ in these units, so whitening amplifies some directions. Jacobi residuals and orthogonality errors must be below $10^{-9}$ entrywise. A Cholesky pass on an indefinite test or a failure on a strictly positive test outside the $10^{-7}$ dead band aborts the run.

| Grid | Minimum one-step, $g=1$ | Minimum $H$ | Minimum $L_0$ | Minimum $L_1$ | Minimum native-step $L_1$ |
|---|---:|---:|---:|---:|---:|
| 1 | 0.485152 | -0.035567 | -0.032183 | -0.034535 | -0.047811 |
| 2 | 0.517460 | -0.035979 | -0.025673 | -0.028196 | -0.043492 |
| 3 | 0.503114 | -0.038057 | -0.025704 | -0.027956 | -0.056891 |

The raw midpoint matrices already have minimum eigenvalues near $-0.033998,-0.034777,-0.026692$ after whitening. Setting the matrix tolerance equal to the scalar 0.0175 would rule out **every** positive periodic fit. One direct check uses $B,H_9$ below. Even allowing an upward adjustment $0.0175 B$ leaves $H_9<0$ along the fixed vector on Grid 2. These are diagnostics of the sample and model assumptions. There is no demonstrated violation of reflection positivity by the Wilson theory.

| Grid | Local $Q_1$ | Chain jackknife SE | Grid 1 direction $Q_1$ | Chain jackknife SE |
|---|---:|---:|---:|---:|
| 1 | 0.336640 | 0.192607 | 0.336640 | 0.192607 |
| 2 | 0.174084 | 0.187473 | 0.194465 | 0.187994 |
| 3 | -0.202404 | 0.275048 | -0.131952 | 0.271320 |
| Equal-weight mean | 0.102773 | 0.128190 | 0.133051 | 0.127390 |

For each grid the jackknife standard error is $\sqrt{(9/10)\sum_j(v_{-j}-\bar v_{-})^2}$. Standard errors of the mean combine the independent grids in quadrature. These summaries condition on the frozen training outputs. There is no pairing between grid indices. The local Gram filter is itself negative on the first two grids. Dividing by it would obscure the problem. We use signed forms throughout.

### Cross-resolution diagnostics

For the three matched nonzero lags, a fixed normalized matrix measure would imply at most $|h_i-h_j|/\min(h_i,h_j)$ kernel drift in operator norm. To see this, differentiate $(e^{-k h x}+e^{-(6-k)hx})/(1+e^{-6hx})$ in $\log h$. The kernel decreases. Differentiating the denominator reduces the magnitude, and each differentiated numerator term contributes at most $1/e$. Integrate and use total matrix mass $I$. The remaining difference between observations costs at least half the excess in radius. The ordered eigenvalue difference gives a weaker bound valid even for an unknown rotation.

`CROSS` uses the Cholesky coordinates as given. At the first matched lag on Grids 1 and 3 the observed discrepancy is 0.053443 against a drift allowance of 0.000057. The direct alignment costs at least about 0.02669. The rotation-independent lower bound for Grids 1 and 2 at this lag is about 0.01611. The common fits below allow alignment of the local directions. None of these choices verifies a physical operator map.

[common.txt](logs/common.txt) also compares separately aligned discovery and holdout matrices (`SPLIT`). For `SIGNS`, center ten delete-one matrices at their mean and take the largest norm over lags of the signed sum times $\sqrt{0.9}$. There are 512 sign patterns up to overall sign. The sorted entries at index 486 counting from zero are 0.04369, 0.03909, 0.05399 for the three grids. This sensitivity check does not calibrate a simultaneous confidence region. Model fitting and the next direction were selected after the holdout was seen.

## A conditional exclusion on Grid 2

Use [separator.om](separator.om) with the rounded holdout matrices $C_0,C_1,C_9$, local vector $f$ and fixed direction

$$
 w=(2.448242,-6.731286,12.480220,-11.201832,1.425954,-1.217186,-6.591506,10.189197)^T .
$$

Write $A=f^TC_0 f,\ B=w^TC_0w,\ D=w^TC_0f,\ E=w^TC_1f,\ F=f^TC_1f,\ H_9=w^TC_9w$. Assume a positive matrix measure $d\Sigma$ with total mass $C_0$, whose local law $f^Td\Sigma f/A$ equals the proposed $\rho$. Its predicted lag matrices differ from observations by at most $\pm r C_0$ in Loewner order. Put $k=K_{2,1}$ and $l=K_{2,9}$. For $\lambda=0.7513,\ \tau=1.0682,\ \gamma=1.1121,\ \beta=0.51015$ it is necessary that

$$
 \begin{aligned}
 L_* &=2(E-\lambda F-\beta D)-\gamma H_9
   +A\int\left(2\lambda k-\frac{(k-\beta)^2}{\gamma l}\right)d\rho\\
 &\le r\left(\frac{B-2\lambda D+(\lambda^2+\tau^2)A}{\tau}+\gamma B\right)=R_* .
 \end{aligned}
$$

Indeed integrate the nonnegative form of $w-(k-\beta)f/(\gamma l)$ with weight $\gamma l$ against $d\Sigma$. Add and subtract $\lambda f$ on the lag-one cross term. Bound twice the error in $(w-\lambda f)^T C_1f$ by $r(\|w-\lambda f\|_{C_0}^2/\tau+\tau A)$ using Cauchy-Schwarz and a square. The lag-nine term costs at most $r\gamma B$. The prescribed finite-support or bounded-band $\rho$ makes the displayed integrals finite. This argument needs no model for the other seven directions.

At $r=0.03975$, [separator.txt](logs/separator.txt) gives $L_*\ge0.129255970$ and $R_*\le0.129206250$ for the exact E11 periodic mixture. The strict margin is at least 0.000049720. The control changes the radius to 0.043, losing the certificate.

The nominal holdout margin is 0.000049747 with jackknife SE 0.007028087. Five of ten chain deletions change its sign. Discovery gives -0.026153200 with SE 0.008807233. This is why the finite error assumption matters. The separation cannot be read as a statistically established exclusion of the physical spectrum.

## Output guide

In [moment.txt](logs/moment.txt), real fields are billionths. Grid 0 denotes averaged matched forms with a common whitening from the mean zero-lag matrix and each grid's own threshold. Split 0 is discovery and 1 holdout. `M` kinds 0 to 4 are $C(0)$, one-step, $H$, $L_g$ and the leading block of $L_g$. Kind 5 is the whitened lag specified in the gap column. Kinds 6 and 7 are the full native Gram and shifted matrices. `Q` arm 0 is local and arm 1 transported. `A` combines the holdout estimates. `D` tests a native quadratic with roots for 2.5 and 4.1695 and large sampling variation. `FIT` and `VEC` propose models for [independent checks](NUMERICS.md). In [common.txt](logs/common.txt), `DUAL` row 0 is the full split, rows 1 through 10 delete one chain, and row 11 gives the standard error.
