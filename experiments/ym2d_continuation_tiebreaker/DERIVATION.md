# Continuum Derivation: Breaking the Equal-Area Wilson-Loop Tie in 2D SU(2) Yang–Mills Theory

**Experiment:** `experiments/ym2d_continuation_tiebreaker`  
**Milestone:** M1 — Pure Continuum Derivation, Paper 7 Integration, Provenance Ledger, and 4D Boundary Analysis  
**Setting:** Two-dimensional Euclidean plane $\mathbb{R}^2$, continuum $\mathrm{SU}(2)$ Yang–Mills theory (zero spacetime lattice, zero mesh, zero $a \to 0$ refinement limit).  
**Primary Continuum Reference:** A. Ashtekar, J. Lewandowski, D. Marolf, J. Mourão, and T. Thiemann, *"$\mathrm{SU}(N)$ quantum gauge theories in two dimensions: A complete solution,"* *J. Math. Phys.* **38**, 5453–5482 (1997) [hereafter **ALMMT97**].  
**Companion Continuum Reference (Lasso Bases):** T. Lévy, *"The master field on the plane,"* `arXiv:1112.2452` (finite-rank Yang–Mills holonomy field and lasso bases).  
**Repo Anchor (Paper 7):** `paper/continuation_collider.tex` (Section 1), `src/omsci_continuations.om`, `proofs/ContinuationCollider.lean`.

---

## 1. Exact Mathematical Conventions & Coupling Correspondence

### 1.1 Spacetime, Gauge Group, and Wilson Loop Normalization
We work directly on the two-dimensional Euclidean plane $M = \mathbb{R}^2$ with continuum gauge group $G = \mathrm{SU}(2)$ in the fundamental ($j = 1/2$, dimension $N = 2$) representation.

Because Paper 7 (`paper/continuation_collider.tex`, Section 1 & Pillar III; `proofs/ContinuationCollider.lean`) evaluates discrete $Q_8 \subset \mathrm{SU}(2)$ 3D-cube holonomies and leaves continuum trace normalization open, we adopt the standard normalized $\mathrm{SU}(2)$ fundamental Wilson loop convention matching ALMMT97 Eq. (II.2):
$$W(L) := T_L(A) = \frac{1}{2}\operatorname{Tr}\!\bigl(h_L(A)\bigr), \qquad h_L(A) = \mathcal{P}\exp\!\left(-\oint_L A\right) \in \mathrm{SU}(2).$$
For any $g \in \mathrm{SU}(2)$, its eigenvalues are $e^{\pm i\theta}$ ($\theta \in [0, \pi]$), so $\operatorname{Tr}(g) = \operatorname{Tr}(g^{-1}) = 2\cos\theta \in [-2, 2]$. Consequently:
1. $W(L) \in [-1, 1]$ is real-valued;
2. $W(L)$ is invariant under basepoint conjugation ($h_{u L u^{-1}} = u h_L u^{-1} \implies \operatorname{Tr}(u h_L u^{-1}) = \operatorname{Tr}(h_L)$);
3. $W(L)$ is invariant under orientation reversal ($h_{L^{-1}} = h_L^{-1} \implies \operatorname{Tr}(h_L^{-1}) = \operatorname{Tr}(h_L)$).

### 1.2 Path-Concatenation Convention
For composable piecewise-analytic paths or loops $\alpha, \beta$ with $\mathrm{target}(\alpha) = \mathrm{source}(\beta)$, the composite path $\beta \circ \alpha$ denotes traversing $\alpha$ first and then $\beta$. Holonomy acts functorially as right-to-left matrix multiplication:
$$h_{\beta \circ \alpha}(A) = h_\beta(A)\, h_\alpha(A).$$
This single convention governs both the semicircle decomposition $C_{\mathrm{semi}} = \gamma_2 \circ \gamma_1 \implies h_{C_{\mathrm{semi}}} = h_{\gamma_2} h_{\gamma_1}$ (Control C1) and the nested annulus decomposition $L = B \circ \tilde{P} \implies h_L = h_B h_{\tilde{P}}$ (Section 3.3).

### 1.3 Standard YM vs. ALMMT97 Coupling & Casimir Bridge
To make every decay exponent unambiguous across physics and mathematical-physics conventions, we record the exact correspondence between standard continuum Yang–Mills normalization and ALMMT97:

- **Standard Continuum YM Convention:**  
  Action $S_{\mathrm{YM}} = \frac{1}{4g^2} \int_{\mathbb{R}^2} \mathrm{d}^2x\, F^a_{\mu\nu} F^{a\,\mu\nu}$ with Lie-algebra generators $T^a = \sigma^a/2$ ($\operatorname{Tr}(T^a T^b) = \frac{1}{2}\delta^{ab}$) and quadratic Casimir $c_2(j) = j(j+1)$ ($c_2(1/2) = \frac{3}{4}$, $c_2(1) = 2$). The $\mathrm{SU}(2)$ heat-kernel density at enclosed area $A \ge 0$ with respect to normalized Haar measure $\mathrm{d}\mu_H$ is
  $$K_A(g) = \sum_{j \in \frac{1}{2}\mathbb{Z}_{\ge 0}} (2j+1)\,\chi_j(g)\,e^{-\frac{1}{2} g^2 j(j+1) A}, \qquad \mathrm{d}\mu_A(g) = K_A(g)\,\mathrm{d}\mu_H(g),$$
  where $\chi_j(g) = \operatorname{Tr}_{V_j}(g)$ is the spin-$j$ character ($\dim V_j = 2j+1$; $\chi_0(g) = 1$, $\chi_{1/2}(g) = \operatorname{Tr}(g) = 2\cos\theta$, $\chi_1(g) = (\operatorname{Tr} g)^2 - 1 = 4\cos^2\theta - 1$).

- **ALMMT97 Bare-Coupling Correspondence:**  
  ALMMT97 Eq. (III.5)–(III.7) and Eq. (IV.20) normalize generators via $\operatorname{tr}(t_I t_J) = -2\delta_{IJ}$ ($t_I = i\sigma_I = 2i T_I$), giving eigenvalue $l_j = 4j(j+1)$ and $c(2, j) = \frac{1}{2}l_j = 2j(j+1)$ ($c(2, 1/2) = \frac{3}{2}$, $c(2, 1) = 4$), with $g_0^2 = g^2/4$.

In **both** conventions, the spin-$1/2$ and spin-$1$ decay rates coincide identically:
$$\kappa_{1/2} := \frac{1}{2} g^2 c_2(1/2) = \frac{3}{8} g^2 = \frac{3}{2} g_0^2 = c(2, 1/2)\, g_0^2,$$
$$\kappa_1 := \frac{1}{2} g^2 c_2(1) = g^2 = 4 g_0^2 = c(2, 1)\, g_0^2.$$
Throughout this experiment, we work at positive coupling $g^2 > 0$ (equivalently $g_0^2 > 0$).

### 1.4 Weyl Integration and Peter–Weyl Orthogonality on $\mathrm{SU}(2)$
For any conjugation-invariant integrable function $F : \mathrm{SU}(2) \to \mathbb{C}$ depending only on the conjugacy half-angle $\theta \in [0, \pi]$ ($\operatorname{Tr}(g) = 2\cos\theta$), the normalized Haar integral reduces to the 1D Weyl integral:
$$\int_{\mathrm{SU}(2)} F(g)\,\mathrm{d}\mu_H(g) = \frac{2}{\pi}\int_0^\pi F(\theta)\,\sin^2\theta\,\mathrm{d}\theta.$$
The spin-$j$ characters $\chi_j(\theta) = \frac{\sin((2j+1)\theta)}{\sin\theta}$ form an orthonormal basis of class functions under $\mathrm{d}\mu_H$:
$$\int_{\mathrm{SU}(2)} \chi_j(g)\,\chi_{j'}(g)\,\mathrm{d}\mu_H(g) = \frac{2}{\pi}\int_0^\pi \sin((2j+1)\theta)\sin((2j'+1)\theta)\,\mathrm{d}\theta = \delta_{jj'}.$$
Therefore, for any simple loop $L$ with marginal distribution $\mathrm{d}\mu_{A(L)}(g) = K_{A(L)}(g)\,\mathrm{d}\mu_H(g)$:
$$\mathbb{E}[\chi_j(h_L)] = \int_{\mathrm{SU}(2)} \chi_j(g)\,K_{A(L)}(g)\,\mathrm{d}\mu_H(g) = (2j+1)\,e^{-\frac{1}{2}g^2 j(j+1) A(L)}.$$

---

## 2. R1: Two Tied Baseline Curves of Equal Area $\pi$

Construct two origin-centered, simple, piecewise-analytic, homotopically trivial loops in $\mathbb{R}^2$ (ALMMT97 Def. III.1):
1. **Unit Circle $C$:**
   $$C = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 = 1\}, \qquad \mathrm{int}(C) = \{(x, y) : x^2 + y^2 < 1\}, \qquad A(C) = \pi \cdot 1^2 = \pi.$$
2. **Axis-Aligned Square $S$ of side length $\sqrt{\pi}$:**
   $$S = \partial\!\left([-h_S, h_S]^2\right), \quad h_S = \frac{\sqrt{\pi}}{2}, \qquad \mathrm{int}(S) = (-h_S, h_S)^2, \qquad A(S) = (\sqrt{\pi})^2 = \pi.$$

By the 2D continuum heat-kernel area law (ALMMT97 Eq. IV.18), for any simple homotopically trivial loop $L \subset \mathbb{R}^2$ enclosing area $A(L)$, the holonomy $h_L$ has marginal law $\mathrm{d}\mu_{A(L)}$. Using $W(L) = \frac{1}{2}\chi_{1/2}(h_L)$ and Peter–Weyl orthogonality ($j = 1/2$, $\dim V_{1/2} = 2$):
$$\mathbb{E}[W(L)] = \frac{1}{2}\mathbb{E}[\chi_{1/2}(h_L)] = \frac{1}{2}\cdot 2\,e^{-\frac{1}{2}g^2\left(\frac{1}{2}\cdot\frac{3}{2}\right)A(L)} = e^{-\frac{3}{8}g^2 A(L)}.$$
Because $A(C) = \pi = A(S)$, their normalized fundamental Wilson loop expectations match identically at every coupling $g^2 > 0$:
$$\mathbb{E}[W(C)] = e^{-\frac{3}{8} g^2 \pi} = \mathbb{E}[W(S)] \qquad (\forall\, g^2 > 0).$$
Moreover, because the full single-loop marginal distribution $\mathrm{d}\mu_{A(L)}$ depends on $L$ solely through $A(L)$ (area-preserving diffeomorphism invariance, ALMMT97 Sec. IV.B Remark v), **every** single-loop moment $\mathbb{E}[W(L)^m]$ ($m \ge 1$) of $C$ and $S$ agrees identically. No single-loop measurement of $W$ can distinguish $C$ from $S$.

---

## 3. R2: Exact Continuum Covariance Formulas (Disjoint vs. Strictly Nested)

Let $P = \partial B((c_x, c_y), r)$ be a simple circular probe loop of radius $r > 0$ enclosing the open disk $\mathrm{int}(P) = B((c_x, c_y), r)$ of area $A_P = \pi r^2 > 0$.

### 3.1 Exact Probe Expectation and Strict Positivity of $\mathrm{Var}(W(P))$
From the $\mathrm{SU}(2)$ Clebsch–Gordan decomposition $\frac{1}{2} \otimes \frac{1}{2} \cong 0 \oplus 1$, we have the exact pointwise character identity
$$\chi_{1/2}(g)^2 = (2\cos\theta)^2 = 1 + (4\cos^2\theta - 1) = \chi_0(g) + \chi_1(g) \qquad (\forall\, g \in \mathrm{SU}(2)).$$
Taking the expectation under $\mathrm{d}\mu_{A_P}$ gives:
$$\mathbb{E}[W(P)] = e^{-\frac{3}{8} g^2 A_P},$$
$$\mathbb{E}[W(P)^2] = \frac{1}{4}\mathbb{E}\bigl[\chi_0(h_P) + \chi_1(h_P)\bigr] = \frac{1\cdot e^0 + 3\,e^{-\frac{1}{2}g^2(1\cdot 2)A_P}}{4} = \frac{1 + 3\,e^{-g^2 A_P}}{4}.$$
Hence the exact variance of the probe reading $W(P)$ is:
$$\mathrm{Var}(W(P)) = \mathbb{E}[W(P)^2] - \bigl(\mathbb{E}[W(P)]\bigr)^2 = \frac{1 + 3\,e^{-g^2 A_P}}{4} - e^{-\frac{3}{4} g^2 A_P}.$$

**Positivity Lemma ($\mathrm{Var}(W(P)) > 0$ for all $g^2 > 0, A_P > 0$):**  
Set $x = g^2 A_P > 0$ and define $f(x) := \frac{1 + 3e^{-x}}{4} - e^{-3x/4}$. Then $f(0) = \frac{1+3}{4} - 1 = 0$, and for every $x > 0$:
$$f'(x) = -\frac{3}{4} e^{-x} + \frac{3}{4} e^{-3x/4} = \frac{3}{4}\,e^{-3x/4}\bigl(1 - e^{-x/4}\bigr) > 0.$$
By the Mean Value Theorem, $f(x) > 0$ strictly for all $x > 0$. Equivalently, algebraically setting $u = e^{-x/4} \in (0, 1)$,
$$4 f(x) = 1 + 3 u^4 - 4 u^3 = (1 - u)^2 (1 + 2u + 3u^2) > 0 \qquad (\forall\, u \in (0, 1)).$$
Thus $\mathrm{Var}(W(P)) > 0$ holds unconditionally for every positive coupling $g^2 > 0$ and positive probe area $A_P > 0$.

### 3.2 Case 1: Disjoint Interiors ($\mathrm{int}(L) \cap \mathrm{int}(P) = \emptyset$)
When the open interiors $\mathrm{int}(L)$ and $\mathrm{int}(P)$ are disjoint, $L$ and $P$ are non-overlapping simple loops in the sense of ALMMT97 Def. III.3. By ALMMT97 Eq. (IV.16) and Eq. (IV.19), their holonomies $h_L$ and $h_P$ are independent under $\mu_{\mathrm{YM}}$, so the joint expectation factorizes:
$$\mathbb{E}[W(L)\,W(P)] = \mathbb{E}[W(L)]\,\mathbb{E}[W(P)] \implies \mathrm{Cov}(W(L), W(P)) = 0.$$

### 3.3 Case 2: Strictly Nested ($\overline{\mathrm{int}(P)} \subset \mathrm{int}(L)$, $A_L > A_P > 0$)
Suppose $\overline{\mathrm{int}(P)} \subset \mathrm{int}(L)$, so $\mathrm{int}(L) \setminus \overline{\mathrm{int}(P)}$ is an open planar annulus of positive area $A_{\mathrm{ann}} = A_L - A_P > 0$.

1. **Whiskered Probe and Pinched Face Boundary:**  
   Fix a basepoint $p \in \partial L$ and choose a simple piecewise-analytic whisker path $w$ across the open annulus from $p$ to a point $p_P \in \partial P$. Define the **whiskered (lassoed) probe loop** based at $p$:
   $$\tilde{P} := w^{-1} \circ P \circ w \qquad (\text{traverse } w, \text{ then } P, \text{ then } w^{-1}).$$
   Its holonomy is $h_{\tilde{P}} = h_w^{-1} h_P h_w$, which is conjugate to $h_P$, so $W(\tilde{P}) = \frac{1}{2}\operatorname{Tr}(h_w^{-1} h_P h_w) = \frac{1}{2}\operatorname{Tr}(h_P) = W(P)$ identically.

   Now define the **pinched (lassoed) face boundary** based at $p$:
   $$B := L \circ \tilde{P}^{-1}.$$
   Tracing $B$ traverses $\tilde{P}^{-1} = w^{-1} \circ P^{-1} \circ w$ and then $L$, bounding the cut annulus $\mathrm{int}(L) \setminus (\overline{\mathrm{int}(P)} \cup w)$ of area $A_{\mathrm{ann}} = A_L - A_P > 0$ (since the 1D whisker $w$ has 2D Lebesgue measure zero). By construction, $B$ and $\tilde{P}$ share only the zero-area edge $w$ and boundary $\partial P$, so in ALMMT97's independent loop-graph decomposition (ALMMT97 Lemma III.1–III.2) and Lévy's finite-rank lasso-basis formulation (`arXiv:1112.2452`), $B$ and $\tilde{P}$ are **non-overlapping simple loops** based at $p$ satisfying the exact hoop identity:
   $$L = B \circ \tilde{P} \implies h_L = h_B\, h_{\tilde{P}} \quad \text{identically}.$$

2. **Independence Under $\mu_{\mathrm{YM}}$:**  
   By ALMMT97 Eq. (IV.16), the face holonomies $h_B$ and $h_{\tilde{P}}$ are **independent** random variables in $\mathrm{SU}(2)$ distributed according to $\mathrm{d}\mu_{A_L - A_P}$ and $\mathrm{d}\mu_{A_P}$, respectively.

3. **Schur's Lemma Reduction on $h_B$:**  
   Because $K_A(g)$ is conjugation-invariant ($K_A(u g u^{-1}) = K_A(g)$) and Haar measure is bi-invariant, the $2 \times 2$ matrix expectation
   $$M_{A_{\mathrm{ann}}} := \int_{\mathrm{SU}(2)} h_B\, \mathrm{d}\mu_{A_L - A_P}(h_B)$$
   commutes with every $u \in \mathrm{SU}(2)$:
   $$u\, M_{A_{\mathrm{ann}}}\, u^{-1} = \int_{\mathrm{SU}(2)} (u h_B u^{-1})\, K_{A_L - A_P}(h_B)\,\mathrm{d}\mu_H(h_B) = \int_{\mathrm{SU}(2)} \tilde{h}\, K_{A_L - A_P}(\tilde{h})\,\mathrm{d}\mu_H(\tilde{h}) = M_{A_{\mathrm{ann}}}.$$
   Since the fundamental $j = 1/2$ representation on $\mathbb{C}^2$ is irreducible, **Schur's lemma** (ALMMT97 Appendix A Eq. A1) implies $M_{A_{\mathrm{ann}}} = \lambda I_2$ for a scalar $\lambda \in \mathbb{C}$. Taking traces on both sides gives
   $$2\lambda = \operatorname{Tr}(M_{A_{\mathrm{ann}}}) = \int_{\mathrm{SU}(2)} \operatorname{Tr}(h_B)\,\mathrm{d}\mu_{A_L - A_P}(h_B) = 2\,\mathbb{E}_{A_L - A_P}[W] = 2\,e^{-\frac{3}{8}g^2(A_L - A_P)},$$
   whence
   $$\int_{\mathrm{SU}(2)} h_B\,\mathrm{d}\mu_{A_L - A_P}(h_B) = e^{-\frac{3}{8} g^2 (A_L - A_P)}\, I_2.$$

4. **Conditional Expectation and Exact Closed-Form Covariance:**  
   Conditioning on $h_{\tilde{P}}$ and using independence of $h_B$ and $h_{\tilde{P}}$:
   $$\mathbb{E}_{h_B}\!\bigl[W(L) \mid h_{\tilde{P}}\bigr] = \frac{1}{2}\operatorname{Tr}\!\left(\left(\int_{\mathrm{SU}(2)} h_B\,\mathrm{d}\mu_{A_L - A_P}(h_B)\right) h_{\tilde{P}}\right) = e^{-\frac{3}{8} g^2 (A_L - A_P)}\, \frac{1}{2}\operatorname{Tr}(h_{\tilde{P}}) = e^{-\frac{3}{8} g^2 (A_L - A_P)}\, W(P).$$
   Multiplying by $W(P)$ and taking the expectation over $h_{\tilde{P}}$ yields
   $$\mathbb{E}[W(L)\,W(P)] = e^{-\frac{3}{8} g^2 (A_L - A_P)}\,\mathbb{E}[W(P)^2].$$
   Since $\mathbb{E}[W(L)] = e^{-\frac{3}{8}g^2 A_L} = e^{-\frac{3}{8}g^2(A_L - A_P)}\,\mathbb{E}[W(P)]$, subtracting $\mathbb{E}[W(L)]\,\mathbb{E}[W(P)]$ produces the exact continuum covariance:
   $$\mathrm{Cov}(W(L), W(P)) = e^{-\frac{3}{8} g^2 (A_L - A_P)}\,\Bigl(\mathbb{E}[W(P)^2] - \bigl(\mathbb{E}[W(P)]\bigr)^2\Bigr) = e^{-\frac{3}{8} g^2 (A_L - A_P)}\,\mathrm{Var}(W(P)) > 0.$$
   At any positive coupling $g^2 > 0$, this is the positive heat-kernel factor $e^{-\frac{3}{8}g^2(A_L - A_P)} > 0$ times the strictly positive probe variance $\mathrm{Var}(W(P)) > 0$.

---

## 4. Geometric Tie-Breaking Window, Exact Rational Search & Independent Benchmark

### 4.1 The Symmetric Tie-Breaking Window Between $C$ and $S$
Because $2 < \pi < 4$:
- **Axial caps of $C$ outside $S$:** $h_S = \frac{\sqrt{\pi}}{2} \approx 0.886227 < 1$, so the unit disk extends beyond $S$ along the four coordinate axes in symmetric caps where $x^2 + y^2 < 1$ and $\max(|x|, |y|) > h_S$ (width $1 - h_S \approx 0.113773$).
- **Corner wedges of $S$ outside $C$:** $\sqrt{2}\, h_S = \sqrt{\pi/2} \approx 1.253314 > 1$, so the four corners of $S$ extend beyond $C$ along the diagonals $y = \pm x$ (radial reach $\sqrt{\pi/2} - 1 \approx 0.253314$).

Any circular probe $P$ strictly nested inside one shape and strictly disjoint from the other breaks the $A(C) = A(S) = \pi$ tie: one covariance equals $e^{-\frac{3}{8}g^2(\pi - \pi r^2)}\mathrm{Var}(W(P)) > 0$ while the other equals $0$.

### 4.2 Exact Rational $\pi$ Enclosure & Polynomial Predicates (Zero Square Roots)
To keep geometric placement proofs purely rational (zero floating point in `.om` and Lean 4), we enclose $\pi$ by certified rationals $\pi_{\mathrm{lo}} < \pi < \pi_{\mathrm{hi}}$:
- **Archimedes 96-gon bracket:** $\frac{223}{71} < \pi < \frac{22}{7}$.
- **Tighter decimal rational bracket:** $\pi_{\mathrm{lo}} = \frac{3141592}{10^6} < \pi < \frac{3141593}{10^6} = \pi_{\mathrm{hi}}$, paired with the certified upper square-half-side bound $h_{S,\mathrm{hi}} = \frac{886227}{10^6}$, which satisfies
  $$4 h_{S,\mathrm{hi}}^2 = \frac{3141593182116}{10^{12}} > \frac{3141593}{10^6} = \pi_{\mathrm{hi}} > \pi = 4 h_S^2 \implies h_S < h_{S,\mathrm{hi}}.$$

For a circular probe $P = B((c_x, c_y), r)$ with $c_x, c_y \in \mathbb{Q}$ and $r \in \mathbb{Q}_{>0}$, containment and disjointness are certified by exact polynomial inequalities:
1. **Strictly inside unit circle $C$** ($\overline{B((c_x, c_y), r)} \subset \mathrm{int}(C)$):
   $$r < 1 \quad \land \quad c_x^2 + c_y^2 < (1 - r)^2.$$
2. **Strictly disjoint from unit circle $C$** ($\overline{B((c_x, c_y), r)} \cap \overline{\mathrm{int}(C)} = \emptyset$):
   $$c_x^2 + c_y^2 > (1 + r)^2.$$
3. **Strictly disjoint from square $S = [-h_S, h_S]^2$** ($\overline{B((c_x, c_y), r)} \cap \overline{\mathrm{int}(S)} = \emptyset$):  
   Either **axial separation**:
   $$\bigl(|c_x| > r \;\land\; 4(|c_x| - r)^2 > \pi_{\mathrm{hi}}\bigr) \quad \lor \quad \bigl(|c_y| > r \;\land\; 4(|c_y| - r)^2 > \pi_{\mathrm{hi}}\bigr),$$
   or **guarded corner separation**:
   $$|c_x| > h_{S,\mathrm{hi}} \;\land\; |c_y| > h_{S,\mathrm{hi}} \;\land\; (|c_x| - h_{S,\mathrm{hi}})^2 + (|c_y| - h_{S,\mathrm{hi}})^2 > r^2.$$
   *(Soundness of the quadrant guard: if $|c_x| > h_{S,\mathrm{hi}}$ and $|c_y| > h_{S,\mathrm{hi}}$, then $|c_x| > h_S$ and $|c_y| > h_S$, so the point of $[-h_S, h_S]^2$ closest to $(|c_x|, |c_y|)$ is the corner $(h_S, h_S)$, and $|c_x| - h_S > |c_x| - h_{S,\mathrm{hi}} > 0$, $|c_y| - h_S > |c_y| - h_{S,\mathrm{hi}} > 0$. Without this quadrant guard, distance to the corner alone can exceed $r$ even when the probe overlaps an edge or lies inside $S$.)*
4. **Strictly inside square $S$** ($\overline{B((c_x, c_y), r)} \subset \mathrm{int}(S)$):
   $$4(|c_x| + r)^2 < \pi_{\mathrm{lo}} \quad \land \quad 4(|c_y| + r)^2 < \pi_{\mathrm{lo}}.$$

### 4.3 Unbiased $D=64$ Probe Search Outcome & Independent Benchmark Check
Searching symmetrically over dyadic centers $(c_x, c_y) = (i/64, j/64)$ ($i, j \in [-80, 80]$) and radii $r = k/64$ ($k \in \{4, 3, 2, 1\}$) without referencing the benchmark `(0.94, 0), r = 0.02`:
- **Primary Search Winner (`INSIDE_S_DISJOINT_C`):** At $k = 4$ ($r = 1/16$), `INSIDE_C_DISJOINT_S` has $0$ valid probes (since the axial cap width $1 - h_S \approx 0.11377 < 2 \cdot \frac{1}{16} = 0.125$), while `INSIDE_S_DISJOINT_C` admits $160$ valid probes across the four corners ($1{,}792$ across $k=1\dots 4$). Maximizing $r$, then maximizing the minimum squared boundary clearance margin, then breaking symmetry ($c_x$, $|c_y|$, $c_y$) selects:
  $$P^* = B\!\left(\left(\frac{25}{32}, \frac{25}{32}\right), \frac{1}{16}\right) \qquad (\text{grid } (50/64, 50/64),\, r = 4/64).$$
  Exact rational certificates:
  - Inside $S$: $4\!\left(\frac{25}{32} + \frac{1}{16}\right)^2 = \frac{729}{256} = 2.84765625 < \frac{3141592}{10^6} = \pi_{\mathrm{lo}}$.
  - Disjoint from $C$: $\left(\frac{25}{32}\right)^2 + \left(\frac{25}{32}\right)^2 = \frac{625}{512} > \frac{289}{256} = \frac{578}{512} = \left(1 + \frac{1}{16}\right)^2$.
  - Covariance separation ($\forall\, g^2 > 0$):
    $$\mathrm{Cov}(W(S), W(P^*)) = e^{-\frac{3}{8} g^2 \pi (1 - 1/256)}\,\mathrm{Var}(W(P^*)) > 0, \qquad \mathrm{Cov}(W(C), W(P^*)) = 0.$$

- **Secondary Opposite-Class Candidate (`INSIDE_C_DISJOINT_S`):** At $k = 3$ ($r = 3/64$), the search finds $84$ valid opposite-class probes, led by:
  $$P^*_{\mathrm{alt}} = B\!\left(\left(\frac{15}{16}, 0\right), \frac{3}{64}\right) \qquad (\text{grid } (60/64, 0),\, r = 3/64).$$
  Exact rational certificates:
  - Inside $C$: $\left(\frac{15}{16}\right)^2 + 0^2 = \frac{225}{256} < \frac{3721}{4096} = \left(1 - \frac{3}{64}\right)^2$.
  - Disjoint from $S$: $4\!\left(\frac{15}{16} - \frac{3}{64}\right)^2 = \frac{3249}{1024} = 3.1728515625 > \frac{3141593}{10^6} = \pi_{\mathrm{hi}}$.
  - Covariance separation ($\forall\, g^2 > 0$): $\mathrm{Cov}(W(C), W(P^*_{\mathrm{alt}})) > 0$ while $\mathrm{Cov}(W(S), W(P^*_{\mathrm{alt}})) = 0$.

- **Independent Benchmark Verification (`(0.94, 0), r = 0.02`):**
  In reduced rationals, $P_{\mathrm{bench}} = B\!\left(\left(\frac{47}{50}, 0\right), \frac{1}{50}\right)$ belongs to `INSIDE_C_DISJOINT_S`:
  - Inside $C$: $\left(\frac{47}{50}\right)^2 + 0^2 = \frac{2209}{2500} < \frac{2401}{2500} = \left(1 - \frac{1}{50}\right)^2$.
  - Disjoint from $S$: $4\!\left(\frac{47}{50} - \frac{1}{50}\right)^2 = \frac{2116}{625} = 3.3856 > \frac{22}{7} > \pi_{\mathrm{hi}} > \pi$ (holds even under Archimedes' coarse upper bound $22/7$: $4 \cdot 46^2 \cdot 7 = 59{,}248 > 55{,}000 = 2{,}500 \cdot 22$).
  - Covariance separation ($\forall\, g^2 > 0$):
    $$\mathrm{Cov}(W(C), W(P_{\mathrm{bench}})) = e^{-\frac{3}{8} g^2 \pi (1 - 1/2500)}\,\mathrm{Var}(W(P_{\mathrm{bench}})) > 0, \qquad \mathrm{Cov}(W(S), W(P_{\mathrm{bench}})) = 0.$$

All cross-multiplied integer comparisons in the $D=64$ search stay bounded by $4 \cdot 80^2 \cdot 10^6 \approx 2.56 \times 10^{10} \ll 2^{62}$, avoiding 64-bit signed overflow.

---

## 5. R3: Equivalence and Invariance Controls

Before interpreting any witness as genuine continuation separation, three mathematical controls must hold:

### Control C1: Same Curve, Different Description (Full Turn vs. Two Semicircles)
Encode the unit circle once as a single turn $C_{\mathrm{full}}$ ($\theta \in [0, 2\pi]$) and once as the concatenation of two semicircles
$$C_{\mathrm{semi}} = \gamma_2 \circ \gamma_1,$$
where $\gamma_1$ is the upper semicircle $\{x^2 + y^2 = 1,\, y \ge 0\}$ from $(1, 0)$ to $(-1, 0)$ and $\gamma_2$ is the lower semicircle $\{x^2 + y^2 = 1,\, y \le 0\}$ from $(-1, 0)$ to $(1, 0)$.
1. **Point-Set & Interior Equivalence:** Every point $(x, y) \in \mathbb{R}^2$ lies inside $C_{\mathrm{semi}}$ if and only if $x^2 + y^2 < 1$, which is identical to $\mathrm{int}(C_{\mathrm{full}})$. In particular, **every** admissible circular probe $P = B((c_x, c_y), r)$—including probes crossing the concatenation seam $y = 0$ such as $P_{\mathrm{bench}} = (47/50, 0), r = 1/50$, $P^*_{\mathrm{alt}} = (15/16, 0), r = 3/64$, and $P_{\mathrm{ext}} = (2, 0), r = 1/4$—has the exact same containment and disjointness relation to $C_{\mathrm{semi}}$ as to $C_{\mathrm{full}}$.
2. **Additive Signed Area:** By Green's theorem, $\gamma_1$ closed by the diameter $[-1, 1] \times \{0\}$ sweeps signed area $\pi/2$, and $\gamma_2$ closed by the opposite diameter sweeps signed area $\pi/2$, with diameter integrals cancelling identically: $A(C_{\mathrm{semi}}) = \pi/2 + \pi/2 = \pi = A(C_{\mathrm{full}})$.
3. **$\mathrm{SU}(2)$ Holonomy Concatenation:** Under the right-to-left path-concatenation rule,
   $$h_{C_{\mathrm{semi}}}(A) = h_{\gamma_2 \circ \gamma_1}(A) = h_{\gamma_2}(A)\,h_{\gamma_1}(A) = h_{C_{\mathrm{full}}}(A)$$
   for every smooth connection $A$ (matching Paper 7 `holonomy_compact_group_summary` on group composition). Therefore $W(C_{\mathrm{semi}}) = W(C_{\mathrm{full}})$ pointwise on configuration space, so $\mathbb{E}[W(C_{\mathrm{semi}})] = \mathbb{E}[W(C_{\mathrm{full}})]$ and $\mathrm{Cov}(W(C_{\mathrm{semi}}), W(P)) = \mathrm{Cov}(W(C_{\mathrm{full}}), W(P))$ for every admissible probe $P$.

### Control C2: Uninformative Exterior Probe
Place $P_{\mathrm{ext}} = B((2, 0), 1/4)$.
- Disjoint from $C$: $2^2 + 0^2 = 4 > \frac{25}{16} = \left(1 + \frac{1}{4}\right)^2$.
- Disjoint from $S$: $4\!\left(2 - \frac{1}{4}\right)^2 = \frac{49}{4} = 12.25 > \pi_{\mathrm{hi}} > \pi$.
Because $\mathrm{int}(P_{\mathrm{ext}})$ is disjoint from both $\mathrm{int}(C)$ and $\mathrm{int}(S)$, Case 1 (Section 3.2) yields
$$\mathrm{Cov}(W(C), W(P_{\mathrm{ext}})) = 0 = \mathrm{Cov}(W(S), W(P_{\mathrm{ext}})).$$
Thus $P_{\mathrm{ext}}$ leaves $C$ and $S$ tied.

### Control C3: Euclidean Coordinate Change ($\mathrm{SE}(2)$ Isometry Invariance)
Let $T(x) = R_{(c,s)} x + v$ be any orientation-preserving Euclidean isometry in $\mathrm{SE}(2)$ with rational rotation parameters $(c, s) \in \mathbb{Q}^2$ ($c^2 + s^2 = 1$, $R_{(c,s)} = \begin{pmatrix} c & -s \\ s & c \end{pmatrix} \in \mathrm{SO}(2)$) and translation $v = (v_x, v_y) \in \mathbb{Q}^2$ (for example, $(c, s) = (3/5, 4/5)$ and $v = (7/4, -3/4)$).

Given transformed probe center $(c_x', c_y') = T(c_x, c_y)$, define the inverse-rotated displacement coordinates:
$$\mathrm{d}x = c_x' - v_x, \quad \mathrm{d}y = c_y' - v_y, \quad p_1 = c\,\mathrm{d}x + s\,\mathrm{d}y, \quad p_2 = -s\,\mathrm{d}x + c\,\mathrm{d}y.$$
Because $R_{(c,s)}^T R_{(c,s)} = I_2$:
1. $(p_1, p_2) = (c_x, c_y)$ identically, and $\mathrm{d}x^2 + \mathrm{d}y^2 = p_1^2 + p_2^2 = c_x^2 + c_y^2$, preserving containment and disjointness with respect to $T(C)$ and $T(S)$ (where $T(S)$ is evaluated directly via the rotated-frame inner products $(|p_1|, |p_2|)$ in the exact Section 4.2 inequalities).
2. Because $T$ preserves 2D Lebesgue area ($A(T(L)) = A(L)$) and $\mu_{\mathrm{YM}}$ is invariant under Euclidean $\mathrm{SE}(2)$ isometries (ALMMT97 Sec. VI.B Axiom I),
   $$\mathrm{Cov}(W(T(L)), W(T(P))) = \mathrm{Cov}(W(L), W(P))$$
   for all $L \in \{C, S\}$ and all probes $P$, preserving the separation witness $P^*$ and benchmark $P_{\mathrm{bench}}$.

---

## 6. Paper 7 Continuation-Equivalence Integration (R4)

Inspecting `paper/continuation_collider.tex` (Section 1), `src/omsci_continuations.om`, and `proofs/ContinuationCollider.lean`:

1. **Exact Definition Reused Verbatim:**  
   In `paper/continuation_collider.tex` Section 1, for a space of histories $\mathcal{H}$, allowed continuations $\mathcal{C}$, and observable outcome map $\mathcal{O} : \mathcal{H} \times \mathcal{C} \to Y$:
   $$h_1 \sim_{\mathcal{C}} h_2 \iff \forall\, c \in \mathcal{C},\quad \mathcal{O}(h_1 \circ c) = \mathcal{O}(h_2 \circ c).$$
   Whenever a candidate summary $\Pi$ merges two non-equivalent histories ($\Pi(h_1) = \Pi(h_2)$ with $h_1 \not\sim_{\mathcal{C}} h_2$), a **Minimal Distinguishing Continuation (MDC)** $c^* \in \mathcal{C}$ exhibits $\mathcal{O}(h_1 \circ c^*) \ne \mathcal{O}(h_2 \circ c^*)$.

2. **2D Continuum SU(2) Yang–Mills Instantiation:**
   - **Histories $\mathcal{H}$:** Simple origin-centered piecewise-analytic loops $L \subset \mathbb{R}^2$ (specifically $C, S \in \mathcal{H}$).
   - **Coarse Summary $\Pi$:** Single-loop Wilson expectation $\Pi(L) := \mathbb{E}[W(L)] = e^{-\frac{3}{8}g^2 A(L)}$ (or the full 1-loop marginal law $\mathrm{d}\mu_{A(L)}$), which collapses $C$ and $S$ because $\Pi(C) = e^{-\frac{3}{8}g^2\pi} = \Pi(S)$.
   - **Allowed Continuations $\mathcal{C}$:** Admissible circular probes $P = \partial B((c_x, c_y), r)$ ($r > 0$), paired with $L$ under the joint two-loop covariance observable $\mathcal{O}(L, P) := \mathrm{Cov}_{\mu_{\mathrm{YM}}}(W(L), W(P)) \in \mathbb{R}$ at fixed $g^2 > 0$.
   - **MDC Witness:** Any valid probe $P^*$ in the geometric window ($P^* = ((25/32, 25/32), 1/16)$, $P^*_{\mathrm{alt}} = ((15/16, 0), 3/64)$, or $P_{\mathrm{bench}} = ((47/50, 0), 1/50)$) proves $C \not\sim_{\mathcal{C}} S$ because $\mathcal{O}(C, P^*) \ne \mathcal{O}(S, P^*)$ ($= 0$ vs. $> 0$, or vice versa).
   - **Compact Holonomy Theorem Reused:** Paper 7's `holonomy_compact_group_summary` (`proofs/ContinuationCollider.lean`, Theorem 9) captures the group-theoretic fact that path holonomy in $G = \mathrm{SU}(2)$ compresses arbitrary segments to group elements composing cleanly ($h_{C_{\mathrm{semi}}} = h_{\gamma_2} h_{\gamma_1} = h_{C_{\mathrm{full}}}$ in Control C1).

3. **Explicit Scope Boundary (What Does Not Transfer from Paper 7):**  
   Paper 7's digon quotient $Q_0$, repaired degree rule $R_1$, $\mathbb{F}_2$-parity rule $R_2$, cut-holonomy matrices $H_k$, and finite $Q_8 \subset \mathrm{SU}(2)$ 3D-cube checks (`five_edge_twins_break_digon_quotient`, `h3_full_char0_invertible_vs_f2_rank4`, `q8_cube_ordered_bianchi_universally_one`) are discrete combinatorial and finite-group theorems. Here $\mathcal{H}$ and $\mathcal{C}$ are continuous planar curves on $\mathbb{R}^2$ and $\mathcal{O}$ is a continuum probabilistic covariance functional under $\mu_{\mathrm{YM}}$.

---

## 7. Imported vs. Omega-Established Provenance Ledger (R4)

Every continuum theorem imported from external Yang–Mills literature is marked explicitly separately from what Omega derives, searches, proves in Lean 4, and verifies numerically.

| ID | Statement | Status | Source / Verification Mechanism |
|---|---|---|---|
| **I-1** | Existence of normalized continuum 2D $\mathrm{SU}(2)$ Yang–Mills measure $\mu_{\mathrm{YM}}$ on $\overline{\mathcal{A}/\mathcal{G}}(\mathbb{R}^2)$ | **IMPORTED** | ALMMT97 Sec. II & IV.B |
| **I-2** | Continuum heat-kernel area law $\mathbb{E}[W(L)] = e^{-\frac{3}{8}g^2 A(L)}$ and $\mathbb{E}[\chi_j(h_L)] = (2j+1)e^{-\frac{1}{2}g^2 j(j+1) A(L)}$ for simple loops | **IMPORTED** | ALMMT97 Eq. (IV.17)–(IV.18) |
| **I-3** | Factorization / statistical independence of holonomies of non-overlapping simple loops ($\mathrm{int}(\alpha_1) \cap \mathrm{int}(\alpha_2) = \emptyset$) | **IMPORTED** | ALMMT97 Eq. (IV.16), (IV.19) |
| **I-4** | Euclidean $\mathrm{SE}(2)$ (and area-preserving diffeomorphism) invariance of $\mu_{\mathrm{YM}}$ | **IMPORTED** | ALMMT97 Sec. VI.B Axiom I |
| **I-5** | Certified rational enclosures $\frac{223}{71} < \pi < \frac{22}{7}$ and $\frac{3141592}{10^6} < \pi < \frac{3141593}{10^6}$ ($h_{S,\mathrm{hi}} = \frac{886227}{10^6}$) | **IMPORTED** | Archimedes 96-gon / Machin rational bracket (cross-checked against `math.pi`) |
| **O-1** | Tied baseline: $A(C) = A(S) = \pi \implies \mathbb{E}[W(C)] = \mathbb{E}[W(S)]$ and all 1-loop moments agree for all $g^2 > 0$ | **OMEGA-ESTABLISHED** | This derivation + Lean 4 (`Ym2dContinuationLaw.lean`) |
| **O-2** | Exact covariance reduction from (I-2)–(I-3) + $\chi_{1/2}^2 = \chi_0 + \chi_1$ + Schur's lemma on $h_B$ + $f'(x) > 0$ positivity: $\mathrm{Cov}_{\mathrm{disj}} = 0$ and $\mathrm{Cov}_{\mathrm{nested}} = e^{-\frac{3}{8}g^2(A_L - A_P)}\mathrm{Var}(W(P)) > 0$ | **OMEGA-ESTABLISHED** | This derivation + Lean 4 (`covariance_factorization_identity`, `variance_factor_commring`, `variance_positive_ordered`) + Python Weyl-quadrature check |
| **O-3** | Unbiased $D=64$ dyadic search discovering $P^* = (25/32, 25/32), r=1/16$ (and opposite-class $P^*_{\mathrm{alt}} = (15/16, 0), r=3/64$) with zero reference to `(0.94, 0), 0.02` | **OMEGA-ESTABLISHED** | `src/omega_probe_search.om` (`omega-inspector --strict` CLEAN) + Python zero-leakage audit |
| **O-4** | Exact rational polynomial placement certificates and ordered-ring ($\supseteq \mathbb{R}, \mathbb{Q}$) 2D disk soundness for $P^*$, $P^*_{\mathrm{alt}}$, independent benchmark $P_{\mathrm{bench}} = (47/50, 0), 1/50$, and exterior probe $P_{\mathrm{ext}} = (2, 0), 1/4$ | **OMEGA-ESTABLISHED** | `src/omega_probe_search.om`, `src/omega_benchmark_and_controls.om`, Lean 4 (`ordered_inside_circle_sound`, `ordered_disjoint_circle_sound`, `ordered_inside_square_sound`, `ordered_disjoint_square_axial_sound`), Python `Fraction` |
| **O-5** | R3 Controls C1 (semicircle split for every admissible probe), C2 (exterior probe), C3 (universal $\mathrm{SE}(2)$ invariance) & broken-model negative controls | **OMEGA-ESTABLISHED** | `src/omega_benchmark_and_controls.om` + Lean 4 (`full_turn_eq_semicircle_split`, `control1_universal_every_probe`, `neg_ctrl_*`) + Python |

---

## 8. 4D Boundary Analysis: Where the 2D Proof Breaks and Candidate Replacements (R4)

### 8.1 Exact First Step That Fails in Four Dimensions ($d = 2 \to d = 4$)
In $d = 2$, the Yang–Mills coupling has mass dimension $[g^2] = 4 - d = 2$, so $g^2 A$ is dimensionless, there are $d - 2 = 0$ propagating transverse gluon polarizations, and **ALMMT97 Lemma III.1 / Eq. (IV.16)** decomposes any finite family of simple planar loops into independent non-overlapping 2D interior area variables with an exact, unrenormalized heat-kernel law ($g_0 = \text{const}$).

When moving to $d = 4$:
- The bare coupling is dimensionless ($[g_0^2] = 0$) and runs logarithmically via asymptotic freedom ($\beta_0 = \frac{11 N}{48 \pi^2}$ for $\mathrm{SU}(N)$);
- There are $d - 2 = 2$ propagating transverse gluon polarizations per spacetime point.

**The exact first step in our derivation that fails in 4D is ALMMT97 Lemma III.1 / Eq. (IV.16): decomposing a simple loop into independent, non-overlapping 2D interior area variables.** Specifically, four structural obstructions hit simultaneously at that step:
1. **No Unique Canonical Interior Surface:** A 1D closed loop $L \subset \mathbb{R}^4$ does not bound a unique 2D region; there are infinitely many spanning surfaces $\Sigma \subset \mathbb{R}^4$ with $\partial\Sigma = L$, and the minimal surface $\Sigma_{\min}$ need not satisfy a flat-space area decomposition.
2. **3-Cube Bianchi Coupling:** In $d \ge 3$, 2-plaquettes sit in $\binom{d}{2}$ coordinate planes ($6$ planes in 4D) and obey non-Abelian Bianchi identities on every 3-cube (cf. Paper 7's non-Abelian ordered $Q_8$ 3D-cube Bianchi constraint), coupling adjacent surface elements and destroying face-holonomy independence.
3. **UV Perimeter and Cusp Divergences:** Propagating transverse gluons create UV self-energy fluctuations along the 1D contour $\partial L$, introducing a cutoff-dependent perimeter divergence $\exp(-\mu(a)\ell(L))$ plus multiplicative cusp/corner anomalous dimensions $\Gamma_{\mathrm{cusp}}(\theta, g^2)$ at non-smooth corners (such as the four $90^\circ$ corners of $S$ vs. smooth $C$). Thus bare unrenormalized $\mathbb{E}[W(L)]$ diverges as $a \to 0$ and fails to depend solely on area even before adding a second loop.
4. **Failure of Disjoint-Interior Independence:** Even when two loops $L, P \subset \mathbb{R}^4$ lie in strictly separated 4-balls (so their minimal surfaces are disjoint), $\mathrm{Cov}(W(L), W(P)) \neq 0$ because propagating gluons at short distance (perturbative power-law OPE) and massive $0^{++}$ glueball states at long distance (exponential tail $\sim e^{-m_{0^{++}}\,\mathrm{dist}(L, P)}$) mediate nonzero connected correlations across empty 4D spacetime. Consequently, an exterior probe $P_{\mathrm{ext}}$ (Control C2) no longer yields exact $0$ covariance.

### 8.2 Concrete Candidate Replacements for 4D
To extend the continuation tie-breaker program from $d = 2$ to $d = 4$, both pillars of the 2D mechanism—the **area law** and **disjoint-interior independence**—require principled 4D replacements:

#### Replacing the 2D Area Law
1. **Yang–Mills Gradient-Flow Wilson Loops $W_t(L)$ and Creutz Ratios $\chi(R, T)$:**  
   Evolving the gauge field along gradient flow time $t > 0$ smears UV contour fluctuations over physical radius $\sqrt{8t}$, rendering $W_t(L)$ finite in the continuum limit without changing IR long-range physics. Complementarily, Creutz ratios $\chi(R, T) = -\ln\frac{W(R,T)W(R-1,T-1)}{W(R,T-1)W(R-1,T)}$ cancel perimeter and corner divergences identically to isolate the physical string tension $\sigma$.
2. **Renormalized Asymptotic Minimal-Area Law (IR) vs. Perturbative OPE (UV):**  
   For large smooth IR loops, replace $e^{-\frac{3}{8}g^2 A(L)}$ by $\langle W_{\mathrm{ren}}(L) \rangle \sim \exp\bigl(-\sigma_{\mathrm{SU}(2)} A_{\min}(L) + \text{perimeter/Lüscher}\bigr)$, while at UV scales $r \ll \Lambda_{\mathrm{YM}}^{-1}$ replace it by the renormalization-group-improved perturbative Wilson-loop expansion in the running coupling $\alpha_s(\mu)$.
3. **4D Makeenko–Migdal Loop Equations:**  
   Replace the finite-dimensional heat-kernel ODE on $A(L)$ with the functional Schwinger–Dyson equations under area-derivative variations $\frac{\delta}{\delta\sigma_{\mu\nu}(x)}$, incorporating self-intersection/contact terms that vanish only at $N_c \to \infty$ planar factorization.

#### Replacing Disjoint-Interior Independence
1. **Osterwalder–Schrader Exponential Clustering (Quantitative Mass-Gap Margin):**  
   Replace exact zero exterior covariance ($\mathrm{Cov}_{\mathrm{disj}} = 0$) with the quantitative clustering bound
   $$\bigl|\mathrm{Cov}\bigl(W_t(L), W_t(P)\bigr)\bigr| \le K(L, P)\, e^{-m_{\mathrm{gap}}\,\mathrm{dist}(L, P)},$$
   turning tie-breaking from an exact $= 0$ vs. $> 0$ binary split into a rigorous separation margin $\mathrm{Cov}_{\mathrm{interior}} - \mathrm{Cov}_{\mathrm{exterior}} > \epsilon_{\mathrm{cluster}}$ controlled by $m_{\mathrm{gap}} > 0$.
2. **Local Gauge-Invariant Density Probes (Action / Topological Charge) & Surface Operators:**  
   Instead of correlating $W_t(L)$ only with a second 1D loop $W_t(P)$, correlate $W_t(L)$ with local flowed energy-density probes $E_t(x) = \frac{1}{4}G^a_{\mu\nu, t}(x) G^{a\,\mu\nu}_t(x)$ or topological charge density $q_t(x)$ inside vs. outside the minimal spanning surface $\Sigma_{\min}(L)$ (mapping the flux-tube profile directly), or pair 1D Wilson loops with codimension-2 center-vortex / 2-surface holonomy observables that link $L$ topologically in $\mathbb{R}^4$.
3. **Controlled Separation / Differential Probe Protocols:**  
   Evaluate differences $\Delta(L, P_1, P_2) := \mathrm{Cov}(W_t(L), W_t(P_1)) - \mathrm{Cov}(W_t(L), W_t(P_2))$ across matched-size probes at controlled Euclidean distances $d(L, P_2) \gg m_{\mathrm{gap}}^{-1}$ vs. interior placement, cancelling shared UV renormalization factors while isolating interior flux-tube coupling.

### 8.3 Link to the Repository 4D Mass-Gap Program (`SU3ContinuumOSMassGapBridge.lean`)
In the repository's formal continuum bridge [`proofs/yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean`](../../proofs/yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean), reflection positivity and a reconstructed transfer semigroup identify Euclidean autocorrelations with Laplace transforms of positive spectral measures. A single probe or a static-quark area law cannot exclude spectral weight below $m_{\mathrm{gap}}$ because one probe can miss an entire low-energy sector. Instead, the 4D mass-gap bridge explicitly isolates two quantitative analytic premises:
- **`hScale`**: $\forall \delta \in (0, \Delta),\; \forall^\infty j,\; \delta \le (-\ln q_j) / a_j$, requiring a uniform physical-unit transfer-operator contraction rate $\liminf [-\ln(q_a)/a] > 0$ as the UV spacing $a \to 0$;
- **`hWords`**: convergence of vacuum-orthogonal word correlators across a sufficiently rich observable family $\mathcal{W}$ to a nontrivial reconstructed Osterwalder–Schrader continuum theory with uniform exponential clustering.

The 2D experiment resolves the finite continuation-selection question cleanly on the Euclidean plane; establishing `hScale` and `hWords` in $d = 4$ remains open.

---

## 9. Lean 4 Formal Verification Receipt

- lean_version: 4.32.2 (also verified on 4.36.0 with `-DwarningAsError=true`)
- file: `proofs/Ym2dContinuationLaw.lean`
- theorem_count: 134
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Quot.sound]
- negative_controls: 5 broken-model refutations refuted/rejected in Lean kernel (`neg_ctrl_boundary_crossing_fails`, `neg_ctrl_radius_exceeds_circle`, `neg_ctrl_unguarded_corner_unsound`, `neg_ctrl_zero_coupling_no_separation`, `neg_ctrl_nonabelian_su2_order`)
