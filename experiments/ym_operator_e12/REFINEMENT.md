# What would rule out persistent subgap weight?

**Conditional result.** Keep the physical half-period $H$ in a compact interval $[H_0,H_1]\subset(0,\infty)$ and let the time mesh tend to zero. Suppose the normalized correlators are positive periodic image mixtures. If the ordinary and shifted operator tests at gap $g>0$ become positive on **every fixed physical subdivision** in the sense below, then for each $0\le a<g$,

$$\|\Sigma_n([0,a])\|_{\rm op}\longrightarrow0.$$

The normalized positive matrix measures $\Sigma_n$ can vary with the grid, even in dimension. This excludes a fixed visible subgap fraction under the stated hypotheses. It does not require a common spectrum. A component whose weight tends to zero can remain gapless at every finite stage. Proving these operator tests for the physical observables and identifying their continuum limits are separate problems. The measured E12 matrices do not verify the hypotheses.

## 1. A finite inequality

Fix a half-period of $m\ge2$ lattice steps, physical length $H$, and a normalized scalar law $\mu$ on $x\ge0$. Let $\nu$ be any probability supported on $x\ge g$. Suppose for $j=0,\ldots,m-1$ that

$$
 \left|\int\frac{\cosh(jHx/m)}{\cosh(Hx)}\,d(\mu-\nu)(x)\right|\le\varepsilon.
$$

These are precisely the positive lags in reverse order. For any $T>0$ set

$$
 E=2\exp\left(-\frac{m}{2}\operatorname{sech}^2\frac{\pi T}{4H}\right)
       +2\varepsilon\,16^{2m-2}.
$$

Then, with $q_a=\mu([0,a])$,

$$
 \boxed{\displaystyle
 q_a\le
 \frac{\cosh(Ha)}{1+\cosh(T\sqrt{g^2-a^2})}
 \left[\frac{2}{\cosh(Hg)}+(1+\cosh(Tg))E\right].}
 \tag{1}
$$

Both sides of a finite-data ambiguity can exist, as in [TWINS.md](TWINS.md). Inequality (1) bounds how much slow weight can be hidden. It is deliberately conservative and needs no fitted masses or empirical covariance.

### From the recorded times to imaginary arguments

Define $F(z)=\int\cosh(zx)/\cosh(Hx)\,d(\mu-\nu)(x)$. It is holomorphic on $|\operatorname{Re}z|<H$ and bounded by 2 there. Domination on smaller strips follows from exponential decay. The conformal coordinate $w=\tan(\pi z/(4H))$ maps the strip onto the unit disk, as also seen by factoring through an exponential and a half-plane. The measured points and their reflections map to $a_j=\tan(\pi j/(4m))$, $|j|<m$. In this paragraph write $F$ in disk coordinates.

Let $b_j(w)=(w-a_j)/(1-a_jw)$ and $B=\prod_{|j|<m} b_j$. An interpolating function for the at most $\varepsilon$ sample errors is

$$
 P(w)=\sum_{|j|<m} F(a_j)\prod_{k\ne j}\frac{b_k(w)}{b_k(a_j)} .
$$

Since $|b_k(a_j)|\ge 3|j-k|/(8m)$ by the derivative of tangent and the bound $1-a_ka_j\le2$, we have

$$
 \|P\|_\infty\le\varepsilon\left(\frac{8m}{3}\right)^{2m-2}
 \frac{2^{2m-2}}{(2m-2)!}\le\varepsilon\,16^{2m-2}.
$$

The last step uses $n!\ge(n/e)^n$, $e<3$ and $m\ge2$. The quotient $(F-P)/B$ is holomorphic. Applying the maximum modulus principle on circles tending to the unit circle gives a bound $2+\|P\|_\infty$ because $|B|$ tends uniformly to 1 there. This is the finite-zero version of the [disk argument in Schwarz's lemma](https://www.math.wustl.edu/~sk/books/guide.pdf#page=112).

For $z=it$, $w=i\tau$ with $\tau=\tanh(\pi t/(4H))$. We have

$$
 1-|b_j(i\tau)|^2
 =\frac{(1-a_j^2)(1-\tau^2)}{1+a_j^2\tau^2}
 \ge\cos(\pi j/(2m))(1-\tau^2).
$$

The sum of these cosines is at least $m$ by the chord bound $1-|j|/m$. Thus $|B(i\tau)|\le\exp(-m(1-\tau^2)/2)$. Returning to strip coordinates gives $|F(it)|\le E$ on $[-T,T]$.

### A positive frequency filter

Use the nonnegative function

$$
 \Phi_T(x)=\frac{1+\cos(T\sqrt{x^2-g^2})}{1+\cosh(Tg)},
$$

with the cosine read as a hyperbolic cosine below $g$. This is the Fourier transform of a probability on $[-T,T]$. For a direct proof, the cosine term $c(t,x)$ solves $c''+x^2 c=g^2 c$, with initial data $(1,0)$. Integration gives

$$
 c(t,x)=\cos(tx)+g^2\int_0^t\frac{\sin((t-s)x)}{x}\,c(s,x)\,ds .
$$

The free term is the transform of equal masses at $\pm t$. The sine quotient is the transform of half Lebesgue measure on $[-(t-s),t-s]$, including its limiting value at $x=0$. Iteration therefore gives nonnegative measures supported in $[-t,t]$ with masses $g^{2k}t^{2k}/(2k)!$ at iteration $k$, by integrating the preceding mass against $g^2(t-s)$. Their sum converges in total variation and solves the integral equation. Add the point mass at zero and normalize.

Averaging the imaginary-axis bound against that probability gives $\left|\int \Phi_T(x)/\cosh(Hx)\,d(\mu-\nu)\right|\le E$. On $[0,a]$ the integrand is at least $(1+\cosh(T\sqrt{g^2-a^2}))/((1+\cosh(Tg))\cosh(Ha))$. On the support of $\nu$ it is at most $2/((1+\cosh(Tg))\cosh(Hg))$. Nonnegativity everywhere now gives (1).

## 2. Fixed subdivisions suffice, even without a rate

Take grids with half-periods $H_n$ in the stated interval and mesh $\Delta_n\to0$. Whiten by the zero-lag matrix on the tested space. For each **fixed** $m\ge2$, use the lags nearest $(m-j)H_n/m$ for $0\le j\le m$, keeping zero lag exactly $I$. Interpret these as candidate Chebyshev moments $c_j$ for $z=\cosh(H_n x/m)$ with denominator $T_m(z)$. Construct the two matrices

$$
 H_{rs}=(c_{r+s}+c_{|r-s|})/2,\qquad
 L_{rs}=\mathcal L[(z-\cosh(H_ng/m))T_r(z)T_s(z)],\qquad
 \mathcal L(T_j)=c_j .
$$

Use degrees through $\lfloor m/2\rfloor$ and $\lfloor(m-1)/2\rfloor$, respectively. Assume for every fixed $m$ that both block matrices are bounded below by $-\eta_{n,m} I$ with $\eta_{n,m}\to0$. If estimates are used, also assume their normalized moments approach the true ones in operator norm at these finitely many lags. No uniform rate in $m$ is required.

1. Rounding a lag costs $o(1)$ in operator norm for fixed $m$. At each nonzero requested time, $H_n-|s|$ for the midpoint coordinate $s$ stays at least $H_0/(2m)$ for large $n$. The derivative in $s$ is bounded by $2x e^{-(H_n-|s|)x}$ uniformly in $x$. Positivity and total matrix mass $I$ transfer the bound to all directions.
2. Compress to any unit probe direction. The true ideal scalar moment tests have a lower bound $-\alpha_{n,m}I$ with $\alpha_{n,m}\to0$ uniformly over directions. This follows by finite linear combinations for fixed $m$. For regularization choose a fixed probability on $m+1$ distinct masses strictly above $g$, all with positive weights. Both its test matrices have a positive minimum eigenvalue uniformly bounded below by some $b_m>0$ on $[H_0,H_1]$. Positivity follows since no nonzero polynomial of the tested degree vanishes at all nodes, and uniformity follows by compactness.
3. Mix the ideal scalar data with this law at a weight tending to zero but strictly larger than $\alpha_{n,m}/(\alpha_{n,m}+b_m)$. Both tests are now positive definite. The [finite compression argument](BOUNDS.md#the-stronger-counterexamples-7-and-8) supplies a gapped law matching the mixture at all subdivision times. The regularizer also ensures the ordinary polynomial inner product has full rank. The new law differs from the original scalar observations by at most the mixing weight, uniformly in direction. At a fixed grid with exact semidefinite tests we may let the mixing weight tend to zero directly in (1).
4. Apply (1). First take $\limsup_n$ at fixed $m,T$. The noise term vanishes even with its large factor. Then let $m\to\infty$ at fixed $T$, using $H_n\ge H_0$. Finally let $T\to\infty$ and use $a<g$ and $H_n\le H_1$. The bound tends to zero. Taking the supremum over unit directions is legitimate because all the bounds before these limits are uniform in that direction.

This argument does not infer small errors for all high-degree polynomials from a fixed number of noisy times. The order of limits matters. A version with exact native positivity on increasingly fine grids follows directly from (1) with arbitrarily small $\varepsilon$ at each native $m$.

For an increasing physical half-period, a separate simple estimate is available if a gapped comparison is known at each fixed physical lag $t$. For $0<t\le H$, $K_t(x)\ge e^{-tx}/2$ on the slow band and $K_t(x)\le2e^{-tg}$ on the gapped support. Therefore $q_a\le4e^{-t(g-a)}+2\varepsilon e^{ta}$. Take the mesh and comparison errors to zero at fixed $t$, then take $t$ large. This also requires an actual gapped comparison.

## 3. Numerical scale of the sufficient condition

[refinement.om](refinement.om) verifies $1.47\le H_i=N_i/(2R_i)\le1.48$ for all three inputs. For $a=10^{-6},g=1$ and $0\le T\le20$, the factors $\cosh(Ha)$ and $(1+\cosh T)/(1+\cosh(T\sqrt{1-a^2}))$ together are less than $1+10^{-9}$. Indeed $1-\sqrt{1-a^2}\le a^2$ and the log derivative of $1+\cosh$ has magnitude at most one. With $\pi<22/7$ and $H_0=1.47$, an upper bound in (1) is

$$
 (1+10^{-9})\left[
 \operatorname{sech} H_0\,\operatorname{sech}^2(T/2)
 +2\exp\left(-\tfrac m2\operatorname{sech}^2\left(\tfrac{11T}{14H_0}\right)\right)
 +2\varepsilon\,16^{2m-2}\right].
$$

The [output](logs/refinement.txt) uses outward trillionths and tests $T$ at increments of 0.1, keeping the best **sufficient** bound. The exponential uses argument reduction by 128, 14 Taylor terms beyond the constant, a one-tick lower correction and seven outward squares. At argument at least 40, $2^{-40}<10^{-12}$ bounds the tail. For the attenuating exponent use a lower bound on $\operatorname{sech}^2$, and for the baseline use upper bounds. Products are split at $10^6$. The largest tested $m$ is 8,388,608.

| Half-period steps $m$ | Upper $q$ rounded up, exact positive tests |
|---:|---:|
| 12 | 0.330978 |
| 128 | 0.055802 |
| 512 | 0.018203 |
| 1,024 | 0.010327 |
| 2,048 | 0.005766 |
| 65,536 | 0.000304 |

For a stress test take $\varepsilon\le 2^{-8(m-1)-32}$. The inflated upper bound at $m=739,T=5$ is 0.013463665635, below E11's 0.013469019. The preceding integer misses this target on this search. **This gives a sufficient resolution for this bound.** The example allows only $2^{-5936}$ comparison error, making it a poor measurement target. The [direct E11 filter](METHODS.md) is far stronger on that particular spectrum. The point of the bound is the uniform implication for arbitrary laws under refinement. The [longer-period proposal](TWINS.md#a-measurement-that-separates-these-alternatives) changes physical duration instead.

The strip and positive-frequency arguments are analytic notes. Native Omega checks the last numerical inequality on the specified cases. The complex analysis, representation and limiting arguments have not been formalized in the proof kernel.
