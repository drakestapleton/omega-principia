# Mathematical Specification, Assumptions & Zero-Overclaim Audit

**Packet:** Polymath8b Unconditional 3-Prime Gaps (`M_{16000,0} > 8`, `H_2 <= 182,468`) & 4-Channel `M_{50,1/25} = 4.005404`  
**Author:** M. Drake Stapleton (`drake@aienos.com`, ORCID `0009-0002-6890-7111`)  
**Archived Reference:** Paper #492, Zenodo DOI `10.5281/zenodo.24943288` (`https://zenodo.org/records/24943288`)  
**Date:** 7 December 2026

---

## 1. Exact Mathematical Claims & Standing Literature

I establish two independently verifiable computational lower bounds on the Maynard–Tao / Polymath8b variational sieve functionals, with zero floating-point trust in the certified ratios:

1. **Standard-Simplex 3-Prime Gap Bound ($M_{16000,0} > 8 \implies H_2 \le 182{,}468$):**
   - **Certified lower bound:**
     $$M_{16000, 0} \ge \frac{653{,}912{,}168{,}891{,}834{,}690{,}541{,}838{,}834{,}261{,}744{,}219{,}190{,}526{,}304{,}000}{81{,}708{,}724{,}801{,}167{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000} = 8.002966\ldots > 8$$
     (`48`-digit numerator, `47`-digit denominator, exact margin $N - 8D = 242{,}370{,}482{,}498{,}690{,}541{,}838{,}834{,}261{,}744{,}219{,}190{,}526{,}304{,}000 > 0$; also margin certificate $M_{16200,0} \ge 8.013850\ldots > 8$ and honest sub-8 bracket $M_{15500,0} \ge 7.948321\ldots < 8$).
   - **Explicit admissible 16,000-tuple:** The $16{,}000$ consecutive primes $16{,}001 < 16{,}007 < \dots < 198{,}469$ (all strictly greater than $16{,}000$, hence missing residue $0 \pmod p$ for every prime $p \le 16{,}000$ and covering at most $16{,}000 < p$ residues for every prime $p > 16{,}000$). Its diameter is $198{,}469 - 16{,}001 = 182{,}468$, proving $H(16{,}000) \le 182{,}468$.
   - **Consequences via Polymath8b Theorem 3.2 (Maynard 2015, Prop. 4.2):**
     - **Unconditional (Bombieri–Vinogradov, $\mathrm{EH}[\vartheta]$ for all $\vartheta < 1/2$):** Taking $\vartheta \in (4 / 8.002966, 1/2)$ gives $M_{16000,0} > 4/\vartheta = 2m/\vartheta$ with $m = 2$, yielding $\mathrm{DHL}[16000, 3]$ and **$H_2 \le H(16{,}000) \le 182{,}468$**.
     - **Conditional on Elliott–Halberstam ($\mathrm{EH}[\vartheta]$ for all $\vartheta < 1$):** The exact same certificate $M_{16000,0} > 8$ gives $M_{16000,0} > 8/\vartheta = 2m/\vartheta$ with $m = 4$ (5 primes), yielding $\mathrm{DHL}[16000, 5]$ and **$H_4 \le 182{,}468$**.
   - **Comparison to standing published bounds:**
     - Polymath8b (2014, *Res. Math. Sci.*, arXiv:1407.4897): pure Bombieri–Vinogradov standard-simplex $M_{41588} > 8$ ($H(41{,}588) \le 474{,}266$, Theorem 1.4(ix) for $H_4$ under EH); with Zhang/MPZ smooth-moduli equidistribution ($\varpi > 0$), $k = 35{,}410$ and $H_2 \le H(35{,}410) \le 398{,}130$ (Theorem 1.4(ii)).
     - Julia Stadlmann (2022, *On primes in arithmetic progressions and bounded gaps between many primes*, arXiv:2212.10867): sharpened smooth-moduli equidistribution gave $k = 35{,}265$ and $H_2 \le 396{,}504$.
     - My certificate $M_{16000,0} > 8$ cuts $k$ by **$2.599\times$** vs Polymath8b's pure-BV $41{,}588$ (**$2.213\times$** vs Polymath8b's MPZ $35{,}410$, **$2.204\times$** vs Stadlmann's $35{,}265$), and cuts $H_2$ by **$2.182\times$** vs Polymath8b's $398{,}130$ (**$2.173\times$** vs Stadlmann's $396{,}504$) using pure Bombieri–Vinogradov alone (without Zhang/MPZ/Stadlmann smooth-moduli equidistribution). Combining this exponentially-tilted Chernoff sieve with Stadlmann's $\varpi > 0$ or an optimized shifted-greedy admissible tuple at $k = 16{,}000$ would lower $H_2$ further still.

2. **4-Channel $(1, P_2, P_3, P_4)$ Exact Irwin–Hall Bounds ($M_{50,1/25} = 4.005404$ & $M_{54,0} = 4.010412$):**
   - **Enlarged simplex ($\varepsilon = 1/25$, Polymath8b Theorem 3.12):** On $k = 50$, grid $L = 1250$, enlargement $e = 50$ ($e/L = 1/25$ exactly), the explicit piecewise-constant-on-cubes test function in `witness_4ch_k50_L1250_e50.txt` evaluates in exact integer arithmetic (475-digit numerator and denominator) to
     $$M_{50, 1/25} \ge \frac{N_{50}}{D_{50}} = 4.005404\ldots > 4.0043 > 4,$$
     exceeding Polymath8b's degree-$27$ polynomial certificate $M_{50, 1/25} > 4.0043$ (Theorem 3.13(i)) and certifying $\mathrm{DHL}[50, 2]$ ($H_1 \le H(50) = 246$) via an independent, elementary piecewise-constant witness.
   - **Standard simplex ($\varepsilon = 0$, Polymath8b Theorem 3.2):** On $k = 54$, $L = 1000$, $e = 0$, `witness_4ch_k54_L1000_e0.txt` evaluates in exact integer arithmetic (507-digit numerator, 506-digit denominator) to
     $$M_{54, 0} \ge \frac{N_{54}}{D_{54}} = 4.010412\ldots > 4.010 > 4.00238,$$
     exceeding Polymath8b's Theorem 3.3(vii) ($M_{54} > 4.00238$).
   - **Honest sub-4 frontier ($k = 53, \varepsilon = 0$):** In `experiments/sieve_r7/sieve_r7_results.txt`, the same 4-channel family reaches $M_{53, 0} = 3.994243\ldots < 4$ (improving Polymath8b Table 2's $3.98621$, but honestly remaining strictly below $4$).

---

## 2. Exact Proof Architecture & Every Mathematical Assumption

### A. Proof of $M_{k, 0} \ge N / D$ (`witness_m8_k16000.txt`)

Given integer grid points $0 = u_0 < u_1 < \dots < u_B < Q_T = 10^9$ ($B = 300$, $u_B / Q_T = 0.092$) and positive integer weights $w_0, \dots, w_{B-1} \ge 1$, define the nonnegative step function
$$g(t) := w_b \quad \text{for } t \in \left[\frac{u_b}{Q_T}, \frac{u_{b+1}}{Q_T}\right), \qquad g(t) := 0 \text{ for } t \ge \frac{u_B}{Q_T},$$
and the symmetric bounded measurable test function supported on the standard simplex $\mathcal{R}_k = \{t \in [0,\infty)^k : \sum_{i=1}^k t_i \le 1\}$:
$$F(t_1, \dots, t_k) := \mathbf{1}_{\{\sum_{i=1}^k t_i \le 1\}} \prod_{i=1}^k g(t_i).$$

Every step from $F$ to the rational lower bound $N / D \le M_{k, 0}$ is checked without floating-point arithmetic:
1. **Strict positivity and upper bound on $I(F)$:** Set $S_2 = \int_0^1 g(t)^2\, dt > 0$ and let $X_1, \dots, X_k$ be i.i.d. random variables with density $g(t)^2 / S_2$ on $[0, u_B / Q_T]$. Both verifiers explicitly assert $k \cdot u_1 < Q_T$, which implies $[0, u_1/Q_T]^k \subset \mathcal{R}_k$ and hence $I(F) = S_2^k\,\mathbb{P}(X_1 + \dots + X_k \le 1) > 0$. Trivially $I(F) \le S_2^k$.
2. **Exact probabilistic representation of $J_i(F)$:** By Fubini–Tonelli and symmetry,
   $$J_i(F) = S_2^{k-1}\,\mathbb{E}\!\left[G\!\left((1 - S_{k-1})_+\right)^2\right], \qquad G(x) := \int_0^x g(t)\,dt, \quad S_{k-1} := \sum_{j=1}^{k-1} X_j.$$
3. **Layer-cake / Abel lower bound:** Because $G$ is nondecreasing with $G(0) = 0$ and $G(x) = G(u_B / Q_T)$ for $x \ge u_B / Q_T$, for every $Y \ge 0$,
   $$G(Y)^2 \ge \sum_{b=0}^{B-1} \left(G(u_{b+1}/Q_T)^2 - G(u_b/Q_T)^2\right) \mathbf{1}_{\{Y \ge u_{b+1}/Q_T\}}.$$
   Taking expectation at $Y = (1 - S_{k-1})_+$ gives
   $$\mathbb{E}\!\left[G((1 - S_{k-1})_+)^2\right] \ge \sum_{b=0}^{B-1} \left(G(u_{b+1}/Q_T)^2 - G(u_b/Q_T)^2\right)\!\left(1 - \mathbb{P}(S_{k-1} > 1 - u_{b+1}/Q_T)\right).$$
4. **Exact BigInt Taylor–Lagrange Chernoff upper bound:** For each integer $\lambda \in \{16, \dots, 52\}$ and $y_b = 1 - u_{b+1}/Q_T > 0$:
   - Markov's inequality on $e^{\lambda S_{k-1}} > 0$ gives $\mathbb{P}(S_{k-1} > y_b) \le M_X(\lambda)^{k-1} / e^{\lambda y_b}$, where $M_X(\lambda) = \frac{1}{S_2} \sum_{b=0}^{B-1} w_b^2 \int_{u_b/Q_T}^{u_{b+1}/Q_T} e^{\lambda t}\,dt$.
   - **Convexity (Hermite–Hadamard trapezoid upper bound):** Because $t \mapsto e^{\lambda t}$ is strictly convex, $\int_a^b e^{\lambda t}\,dt \le \frac{e^{\lambda a} + e^{\lambda b}}{2}(b - a)$ holds unconditionally.
   - **Taylor–Lagrange upper bound on $e^x$ ($0 \le x < 33$):** $e^x = \sum_{n=0}^{31} \frac{x^n}{n!} + \sum_{n=32}^\infty \frac{x^n}{n!} \le \sum_{n=0}^{31} \frac{x^n}{n!} + \frac{x^{32}}{32!}\cdot\frac{33}{33 - x}$. Both verifiers assert $\lambda u_b < 33 Q_T$ (in fact $\max \lambda u_b / Q_T \le 52 \times 0.092 = 4.784 \ll 33$) and round **UP** on every integer division.
   - **Power upper bound:** $M_X(\lambda)^{k-1}$ is computed by binary exponentiation rounding **UP** at every step.
   - **Truncated-Taylor lower bound on $e^{\lambda y_b}$:** $\sum_{n=0}^{150} (\lambda y_b)^n / n! \le e^{\lambda y_b}$ with every term nonnegative and every integer division rounded **DOWN**.
   - Choosing the minimizing $\lambda \in \{16, \dots, 52\}$ per bin yields exact integers $N, D > 0$ with $N / D \le \frac{k J_k(F)}{I(F)} \le M_{k,0}$.

*(Note on witness discovery vs. verification: Floating-point `exp`/`log` were used only to pick the 300 integer bin endpoints `u_b` and integer weights `w_b` approximating $e^{-\alpha t}/(1+At)$. Once serialized in `witness_m8_k16000.txt`, verification uses ZERO floating-point arithmetic.)*

### B. Proof of $M_{k, e/L} \ge N / D$ (`witness_4ch_k50_L1250_e50.txt`, `witness_4ch_k54_L1000_e0.txt`)

For integers $k, L > 0$, $e \ge 0$ ($\varepsilon = e/L$), $m_+ = L + e$, $m_- = L - e$, and integer witness arrays $w[0..m_+-1] \ge 1$, $d_0, d_1, d_2, d_3[0..m_+-1] \in \mathbb{Z}$, define on $[0,\infty)^k$:
$$b_i = \lfloor L t_i \rfloor, \quad s = \sum_{i=1}^k b_i, \quad P_r(b) = \sum_{i=1}^k b_i^r \;\;(r = 2, 3, 4),$$
$$F(t_1, \dots, t_k) := \mathbf{1}_{\{\sum_{i=1}^k t_i \le (L+e)/L\}} \left(\prod_{i=1}^k w[b_i]\right) \left(d_0[s] + d_1[s] P_2(b) + d_2[s] P_3(b) + d_3[s] P_4(b)\right).$$
Because $F$ is piecewise constant on each axis-aligned cube $\prod_{i=1}^k [b_i/L, (b_i+1)/L)$ intersected with $(1+\varepsilon)\mathcal{R}_k$:
- Each cube intersection volume is $L^{-k} V_k(m_+ - s)$ where $V_k(m) = \mathbb{P}(U_1 + \dots + U_k \le m)$ is the exact rational Irwin–Hall CDF.
- For $(t_1, \dots, t_{k-1}) \in (1-\varepsilon)\mathcal{R}_{k-1}$, the inner integral $\int_0^\infty F(t_1, \dots, t_k)\, dt_k$ is affine in the fractional part $\theta = U' - \lfloor U' \rfloor \in [0, 1)$, so its squared integral over each unit slice $r \le U' < r+1$ is an exact rational quadratic form in the three Irwin–Hall moments $Q_0(r), Q_1(r), Q_2(r)$ (satisfying $\sum_r Q_0 = 1$, $\sum_r Q_1 = 1/2$, $\sum_r Q_2 = 1/3$, verified explicitly).
- Thus $N / D = k J_{k, e/L}(F) / I(F)$ is an **exact algebraic identity** (not even an approximation!), verified identically by both the standalone pure-OM-2 verifier and the standalone Python 3 `fractions.Fraction`/BigInt checker.

---

## 3. Honest Audit of Dependencies & Boundaries (Zero Overclaiming)

| Component | Exact Status | Explicit Boundary / Scope |
|:---|:---|:---|
| **Bombieri–Vinogradov ($\mathrm{EH}[\vartheta]$ for $\vartheta < 1/2$)** | Classical analytic theorem (cited) | Not reproved here; required to pass from $M_k > 8$ to $H_2 \le H(k)$ and from $M_{50,1/25} > 4$ to $H_1 \le 246$. |
| **Polymath8b Theorems 3.2 & 3.12** | Classical sieve reduction (cited, arXiv:1407.4897) | Not reproved here; links $M_{k,0} > 2m/\vartheta$ and $M_{k,\varepsilon} > 2m/\vartheta$ to $\mathrm{DHL}[k, m+1]$. |
| **$M_{16000,0} \ge 8.002966 > 8$ & $M_{50,1/25} = 4.005404 > 4.0043$** | Verified from plain-text witnesses with **zero float trust** | Verified independently by BOTH `verify_polymath8b_exact.py` (Python 3 stdlib BigInt + `Fraction`) AND `verify_polymath8b_phase7.om` (pure seeded OM-2, `omega-inspector scan --strict CLEAN`, MacBook == Spark bit-exact). |
| **Lean 4 / Mathlib4 companion (`proofs/OmegaPhase7ExactLaw.lean`, `proofs/mathlib_r7/OmegaPhase7MathlibLaw.lean`)** | `sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `42` broken-model negative controls (`neg_ctrl_*`) refuted | Formally proves the algebraic $(m, \vartheta)$ threshold equivalences (`maynard_bv_three_primes_iff_gt_8`), enlarged-simplex disjoint wings, universal all-primes admissibility (`admissible_of_all_primes_gt_card`), and final exact integer inequalities (`8 * D16000 < N16000`, `4005404 * D50 < 1000000 * N50`). **Honest boundary:** the 300-bin MGF/Chernoff sums and 4-channel Irwin–Hall polynomial convolutions are NOT yet re-executed inside the Lean 4 kernel itself; they are independently verified from plain-text witnesses by the two standalone verifiers in this packet. |
| **Admissible diameter $H(16{,}000) \le 182{,}468$** | Exact verified upper bound | `182,468` is the diameter of the explicit all-primes tuple $16{,}001\dots 198{,}469$, proving $H(16{,}000) \le 182{,}468$ (not claiming equality with the minimal possible $H(16{,}000)$). |
| **Twin primes ($H_1 = 2$) & Goldbach** | Open | Not claimed or affected; sieve parity obstruction remains. |

---

## 4. Provenance & AI Tooling Disclosure

I am the sole human author of this packet, the underlying Paper #492 (`10.5281/zenodo.24943288`), and all mathematical claims herein. AI coding and proof-engineering assistants (Antigravity / Gemini) were used to help author the pure-Omega and Python verification code, explore test-function parameters, and draft documentation. Every mathematical witness, exact integer ratio, admissibility check, and negative control was mechanically executed and independently verified outside the language model.
