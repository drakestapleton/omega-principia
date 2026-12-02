# Wolfram Verification Receipt: Frontier Extensions Beyond Anthropic's `VP ≠ VNP` Paper

- **Tool:** hosted Wolfram MCP (`WolframLanguageEvaluator`)
- **Date:** 2026-12-01
- **Scope:** Independent symbolic and exact rational verification of all three frontier extensions (Advances A, B, and C) beyond Anthropic's 70-page paper (`VP ≠ VNP Over Every Field`, SHA-256 `882f5eefb1e067cc8c99ddfe660c10d1d67f9fcee7b69364bd0bab06c0c1f97c`).

## 1. Advance A — Division-Free Samuelson–Berkowitz Determinant Recurrence
- Verified symbolically over arbitrary commutative rings (zero division, valid in characteristic 2 and over `LaurentSeries F`) for $n = 2, 3, 4$:
  - `berk_n2 -> True`, `berk_n3 -> True`, `berk_n4 -> True`.
  - Characteristic polynomial $\chi_A(t) = \det(tI - A) = \sum_{j=0}^{n} c_j t^{n-j}$ satisfies exact Toeplitz convolution $c_j = \sum_{r=0}^j p_r d_{j-r}$ with $p_0 = 1$, $p_1 = -a_{11}$, $p_r = -R M^{r-2} C$ ($r \ge 2$).

## 2. Advance B — Sharp Flat-Case Rate Constant (`64,000×` Certified / `67,984.6×` & `119,048.6×` Variational Optima)
- Anthropic's `Paper.thm_flat_rate` constant: $c_{\text{orig}} = 1/1600^2 = 1/2{,}560{,}000 \approx 3.90625 \times 10^{-7}$.
- Jointly optimizing hub step size $\gamma = t / \sqrt{k}$ and aspect ratio $\alpha = \ell / \sqrt{k}$ for the facet-center embedding (`endPos`, $H=1$, $S(t) = \frac{4}{9}t - t^2$, $D(t) = 2t$):
  - Exact optimum: $t^* = \frac{4}{45}$, $\alpha^* = \frac{2025}{16} = 126.5625$,
    $$c_{\text{end}}^* = \frac{4 (2/3)^{1/3}}{45 \cdot 5^{2/3}} \approx 0.02655647 \quad (67{,}984.57\times \text{ larger}).$$
  - Certified Lean 4.33.1 + `nanoda` rational parameters ($t = 4/45$, $\alpha = 127$, $\varepsilon = \frac{1}{10000 k}$):
    - Inner rate coefficient: $\frac{64/2025 - 3/20000 - 1/127 - 1/1270000}{8/45 + 1/10000} \approx 0.13256369 > \frac{13}{100}$ (`True`).
    - Projection asymptotic coefficient: $\frac{13}{100 \cdot 127^{1/3}} \approx 0.02586279 > \frac{1}{40} = 0.025$ (`True`).
    - Exact improvement factor: $\frac{1/40}{1/1600^2} = 64{,}000$ (exact integer).
- Difference-vector midpoint embedding (`pvec`, $H = \sqrt{2}$, $S(t) = \frac{2}{3}t - t^2$, $D(t) = 2t$):
  - Exact optimum: $t^* = \frac{2}{15}$, $\alpha^* = \frac{225}{2\sqrt{2}} \approx 79.5495$,
    $$c_{\text{pvec}}^* = \frac{\sqrt{2}}{5 \cdot 15^{2/3}} \approx 0.04650334 \quad (119{,}048.55\times \text{ larger}).$$

## 3. Advance C — Universal $\mathrm{GL}_\mu(\mathbb{F}_2)$ Fourier-Spectrum & Hilbert Contraction Theorem (ALL $\mu \ge 2$)
- Exact $\mathrm{GL}_\mu(\mathbb{F}_2)$ character sum for $\operatorname{rk}(M) = k$:
  $$S_\mu(k) = \sum_{W \in \mathrm{GL}_\mu(\mathbb{F}_2)} (-1)^{\operatorname{Tr}(M^T W)} = (-1)^k 2^{\binom{k}{2}} \prod_{i=k}^{\mu-1} (2^\mu - 2^i).$$
- Exact rank-1 Cayley eigenvalue on $\mathrm{Mat}_\mu(\mathbb{F}_2)$:
  $$\lambda_1(\mu, k) = 1 - \frac{S_{\mathrm{rk}=1}(\mu, k)}{(2^\mu - 1)^2} = \frac{2^{2\mu - k}(2^k - 1)}{(2^\mu - 1)^2}.$$
- Exact spectral ratio $R(\mu, k) = \lambda_\mu(\mu, k) / \lambda_1(\mu, k)$:
  - For $k = 1$: $R(\mu, 1) = 2 - 2^{1-\mu} = \frac{2^\mu - 1}{2^{\mu - 1}}$ (exact closed form for all $\mu \ge 2$).
  - Verified exact values:
    - $\mu = 2$: $\{3/2, 1/2\}$
    - $\mu = 3$: $\{7/4, 35/36, 11/12\}$
    - $\mu = 4$: $\{15/8, 65/56, 395/392, 157/168\}$
    - $\mu = 5$: $\{31/16, 899/720, 12617/11760, 75671/75600, 4883/5040\}$
  - Universal ceiling verified for $\mu = 2..10$, $1 \le k \le \mu$: `all_le_2_minus_2pow -> True`, with $\max_{k \ge 2} R(\mu, k) \le 1.33073 < 3/2 \le 2 - 2^{1-\mu} < 2 \le \mu$.
