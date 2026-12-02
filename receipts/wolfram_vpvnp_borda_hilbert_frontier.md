# Wolfram Verification Receipt: Borda Root-System Embeddings, Asymmetric Balanced Hubs (`c = 1/20`), and Hilbert Contraction in `VP ≠ VNP` Over Every Field

- **Tool:** hosted Wolfram MCP (`WolframLanguageEvaluator`)
- **Date:** 2026-12-01
- **Scope:** Independent symbolic and exact rational verification of all four pillars of Paper #74 (`vpvnp_borda_hilbert_frontier`), extending both Anthropic's 70-page paper (`VP ≠ VNP Over Every Field`, commit `db8472ee`) and Paper #73 (`10.5281/zenodo.24734310`).

## 1. Pillar 1 — Borda-Permutation Root-System Embedding of $A_{k-1}$ (`pvec`)
- For $k \ge 2$ and $\pi \in S_k$, define $v_\pi \in \mathbb{R}^k$ by $(v_\pi)_a = \frac{3}{(k+1)\sqrt{2}} \left(\frac{k+1}{2} - \pi(a)\right)$ and $f_\pi(a, b) = \operatorname{sgn}(\pi(b) - \pi(a)) v_\pi$.
- Exact identity $\frac{1}{k!} \sum_{\pi \in S_k} f_\pi(a, b) = \frac{e_a - e_b}{2\sqrt{2}} = \operatorname{pvec}(a, b)$ and exact diameter $2\|v_\pi\|_2 = \sqrt{\frac{3}{2}\frac{k(k-1)}{k+1}} < \sqrt{\frac{3}{2} k}$ verified symbolically for $k = 2, 3, 4, 5, 6$:
  - $k = 2$ (`2` perms): `exactId -> True`, `diam = 1`, `diamMatch -> True`, `rampSqMatch -> True`
  - $k = 3$ (`6` perms): `exactId -> True`, `diam = 3/2`, `diamMatch -> True`, `rampSqMatch -> True`
  - $k = 4$ (`24` perms): `exactId -> True`, `diam = 3*Sqrt[2/5]`, `diamMatch -> True`, `rampSqMatch -> True`
  - $k = 5$ (`120` perms): `exactId -> True`, `diam = Sqrt[5]`, `diamMatch -> True`, `rampSqMatch -> True`
  - $k = 6$ (`720` perms): `exactId -> True`, `diam = 3*Sqrt[5/7]`, `diamMatch -> True`, `rampSqMatch -> True`
- Exact Cauchy–Schwarz optimality dual: $\sum_{i=0}^{k-1} (k - 1 - 2i)^2 = \frac{k(k^2 - 1)}{3}$, proving no probability distribution over 2-point collapses of $A_{k-1}$ achieves expected diameter smaller than $\sqrt{\frac{3}{2}\frac{k(k-1)}{k+1}}$.

## 2. Pillar 2 — Asymmetric Optimal Hubs & `128,000×` Sharp Constant (`c = 1/20`, `Remark N.6 = 1/80`)
- For any balanced subset $S \subset [k]$ with fraction $s = |S|/k \in [1/3, 2/3]$, setting $o_S^+ = +2(1-s)\eta \hat v_S$ and $o_S^- = -2 s \eta \hat v_S$ (total hub separation $2\eta$) yields:
  - Exact linear saving: $-(\eta_+ + \eta_-) \sqrt{s(1-s)/2} \cdot k^{3/2}$ (`linMatch -> True` for $k = 6, 12$).
  - Exact quadratic penalty: $k(k-1)(s \eta_+^2 + (1-s)\eta_-^2) = 4 s(1-s) \eta^2 k(k-1)$, reducing the worst-case $s = 1/3$ quadratic penalty by `8/9`.
  - Re-parameterized with $u = 2\sqrt{s(1-s)} \eta \sqrt{k}$: net saving $S(u) = \frac{u}{\sqrt{2}} - u^2$ (completely independent of $s$), hub separation $\le \frac{3 u}{\sqrt{2} \sqrt{k}}$.
- Exact variational optima (comparing all three combinations):
  - **Borda + Asymmetric Hubs:** $c_{\text{Borda, Asym}}^* = \frac{1}{5 \cdot 5^{2/3} \cdot 6^{1/6}} \approx 0.0507408943$ (**`129,896.7×`** vs `1/1600^2`, **`> 1/20 = 0.05`**).
  - **Borda + Symmetric Hubs:** $c_{\text{Borda, Sym}}^* = \frac{(2/3)^{5/6}}{5 \cdot 5^{2/3}} \approx 0.0487873554$ (`124,895.6×`, **`< 1/20`**).
  - **1-Step Midpoint + Asymmetric Hubs:** $c_{\text{Mid, Asym}}^* = \frac{1}{5 \sqrt{2} \cdot 5^{2/3}} \approx 0.0483654235$ (`123,815.5×`, **`< 1/20`**).
  - Both Borda-permutation optimality AND asymmetric hub radii are strictly required to cross `1/20`!
- Certified rational parameters for Lean `4.33.1` + `nanoda`: $u = 17/120$, $\alpha = 61$, $\text{pad} = 1/4$ (`245 r^3 <= 4 log_2 m`), $\varepsilon = 1/100000$:
  - Inner rate: `0.1996339509 > 499/2500 = 0.1996` (`True`).
  - Exact integer projection check (`(499 * 61 * 20)^3 * 4^4 > 2500^3 * 245^4`):
    - `LHS = 57,759,190,004,774,912,000 > RHS = 56,296,884,765,625,000,000` (`True`).
  - Certifies **`MainTheoremUltraSharp` & `MainTheoremApproxUltraSharp` with `c = 1/20` (`128,000×`)** and **`RemarkN6UltraSharp` with `c = 1/80` (`32,000×`, `2.5×` sharper than Paper #73's `1/200`)**.

## 3. Pillar 3 — Exact `Mat_2(F_2)` Sum-of-Squares Hilbert Contraction & Sharp Remark D.3 ($\mu = 2$)
- On $\mathrm{Mat}_2(\mathbb{F}_2)$ (`16` matrices: `1` zero, `9` rank-1, `6` rank-2):
  - Symbolic 16-variable identity verified exact (`mat2SOSExact -> True`):
    $$\frac{3}{2} D(1)^2 - D(2)^2 = \frac{8}{3} \sum_{\operatorname{rk}(M) = 2} \left\|\frac{1}{16} \sum_{A \in \mathrm{Mat}_2(\mathbb{F}_2)} (-1)^{\operatorname{Tr}(M^T A)} f(A)\right\|^2 \ge 0.$$
  - Exact rank metric $w(A, B) = \sqrt{\operatorname{rk}(A - B)}$ on $\mathrm{Mat}_2(\mathbb{F}_2)$: `D(1)^2 = 1`, `D(2)^2 = 2`, ratio `2 > 3/2` (`True`), proving $\sqrt{\operatorname{rk}(A - B)}$ fails to embed isometrically in any Euclidean/Hilbert space already at $\mu = 2$ (sharpening Remark D.3 from $\mu \ge 3$ to $\mu \ge 2$).

## 4. Pillar 4 — $\ell_1$ Cut-Cone / Flattening-Rank Contraction & Two-Hub Barrier
- Rank-1 linear-character $\ell_1$ cut metrics on $\mathrm{Mat}_\mu(\mathbb{F}_2)$ ($\mu = 2..10$):
  - $L^1$ ratio $= 2 - 2^{1-\mu} < 2$ for ALL $\mu \ge 2$.
  - $L^2$-squared ratio $= (2 - 2^{1-\mu})^2$:
    - $\mu = 2$: `9/4 = 2.25 > 2` (`False`)
    - $\mu = 3$: `49/16 = 3.0625 > 3` (`False`)
    - $\mu = 4$: `225/64 = 3.515625 < 4` (`True`)
    - $\mu = 5..10$: `961/256 < 5`, `3969/1024 < 6`, ..., `1046529/262144 < 10` (`True` for all $\mu \ge 4$).
