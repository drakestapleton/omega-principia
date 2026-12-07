# Literature Comparison & Symmetry Reference: Metric Dimension of Bilinear Forms Graphs $H_2(2,2)$ and $H_2(3,3)$

## Executive Summary (Plain English)

Think of the space of $n \times n$ binary matrices as a city where two matrices are "one block apart" if their bitwise XOR has $\mathbb{F}_2$-rank $1$. The **metric dimension** $\mu(H_2(n,n))$ asks: *what is the smallest number of GPS beacon matrices (landmarks) you must place so that every matrix in the space has a unique vector of rank distances to those beacons?*

This reference establishes four concrete facts for the rest of the study:
1. **$2\times 2$ benchmark is completely solved in the literature:** $H_2(2,2)$ ($16$ vertices) is isomorphic to the complement of the $4\times 4$ rook's graph $\overline{H(2,4)} = \overline{K_4 \square K_4}$, whose exact metric dimension is **$\mu(H_2(2,2)) = 4$** (Cáceres et al. 2007; Bailey & Cameron 2011; Bailey 2015).
2. **$3\times 3$ exact value is open in the published literature, with a huge gap $[7, 32]$:** For $H_2(3,3)$ ($512$ vertices, diameter $3$), the sharpest published general **upper bound** is **$32$** (Guo, Li & Wang 2014, tightening Feng & Wang 2012's **$64$** and Babai 1981's **$87$**), while the sharpest general **lower bound** comes from vertex-transitive Shannon entropy (Vazquez 2026 Theorem 2.1, building on Erdős–Rényi 1963 / Pippenger 1977), which immediately proves **$\mu(H_2(3,3)) \ge 7$** without any computer search (improving Chartrand et al.'s diameter bound of $6$). Any exact solution or tighter interval for $H_2(3,3)$ directly advances the published state of the art.
3. **Geometric distance $\sqrt{2\cdot \mathrm{rank}}$ gives the exact same metric dimension:** Because $r \mapsto \sqrt{2r}$ is strictly increasing on $\{0, 1, \dots, d\}$, every resolving set under $\sqrt{2\cdot \mathrm{rank}_{\mathbb{F}_2}(A \oplus L)}$ is identical to a resolving set under $\mathrm{rank}_{\mathbb{F}_2}(A \oplus L)$.
4. **Full automorphism symmetry collapses the search space by $28.9\text{ million}\times$:** Using $\mathrm{Aut}(H_2(3,3)) = \mathbb{F}_2^{3\times 3} \rtimes ((\mathrm{GL}_3(\mathbb{F}_2)\times \mathrm{GL}_3(\mathbb{F}_2)) \rtimes C_2)$ of exact order **$28{,}901{,}376$**, all $\binom{512}{3} = 22{,}238{,}720$ unordered $3$-landmark prefixes collapse into **just $14$ canonical orbits** (or **$37$ ordered $(0, L_1, L_2)$ orbits** with $L_1 \in \{1, 17, 273\}$), preserving every resolving set up to isomorphism.

---

## 1. Graph Definition, Bit Encoding, and Metric Equivalence

### 1.1 The Bilinear Forms Graph $H_q(n, d)$
Following Brouwer, Cohen, and Neumaier (*Distance-Regular Graphs*, 1989, Section 9.5A), the **bilinear forms graph** $H_q(n, d)$ (for $n \ge d \ge 1$) has vertex set $\mathrm{Mat}_{n\times d}(\mathbb{F}_q)$, with $|V| = q^{nd}$. Two matrices $A, B$ are adjacent iff $\mathrm{rank}_{\mathbb{F}_q}(A - B) = 1$. The graph is distance-regular of diameter $D = \min(n, d)$ with shortest-path distance:
$$d_{H_q(n,d)}(A, B) = \mathrm{rank}_{\mathbb{F}_q}(A - B).$$
Equivalently, $H_q(n, d)$ is the induced subgraph of the Grassmann graph $G_q(n+d, d)$ on $d$-dimensional subspaces of $\mathbb{F}_q^{n+d}$ intersecting a fixed $n$-subspace $N$ trivially (where $A \in \mathrm{Mat}_{n\times d}(\mathbb{F}_q)$ corresponds to the column span of $\binom{I_d}{A}$ and $d(A, B) = d - \dim(U_A \cap U_B) = \mathrm{rank}(A - B)$).

For $q = 2$, subtraction is bitwise XOR ($A - B = A \oplus B$), and we use the study's mandatory **row-major bit encoding**:
- $2\times 2$ ($H_2(2,2)$): ID $x \in \{0, \dots, 15\}$, bit $2r + c$ is entry $(r, c)$.
- $3\times 3$ ($H_2(3,3)$): ID $x \in \{0, \dots, 511\}$, bit $3r + c$ is entry $(r, c)$ (row $0$: bits $0,1,2$; row $1$: bits $3,4,5$; row $2$: bits $6,7,8$).

The exact sphere sizes $k_i = |\{X \in \mathrm{Mat}_{n\times n}(\mathbb{F}_2) : \mathrm{rank}_{\mathbb{F}_2}(X) = i\}| = \begin{bmatrix}n\\i\end{bmatrix}_2 \prod_{j=0}^{i-1}(2^n - 2^j)$ are:
- **$H_2(2,2)$** ($|V| = 16$, $D = 2$): $k_0 = 1,\ k_1 = 9,\ k_2 = 6$.
- **$H_2(3,3)$** ($|V| = 512$, $D = 3$): $k_0 = 1,\ k_1 = 49,\ k_2 = 294,\ k_3 = 168$.

### 1.2 Equivalence of Geometric Distance $\sqrt{2\cdot \mathrm{rank}}$ and Rank Distance
**Proposition 1.1.** *Define $d_{\mathrm{geom}}(A, B) = \sqrt{2 \cdot \mathrm{rank}_{\mathbb{F}_2}(A \oplus B)}$ on $\mathrm{Mat}_{n\times m}(\mathbb{F}_2)$. Then:*
1. $d_{\mathrm{geom}}$ *is a metric on $\mathrm{Mat}_{n\times m}(\mathbb{F}_2)$.*
2. *A subset $S \subseteq \mathrm{Mat}_{n\times m}(\mathbb{F}_2)$ is a resolving set under $d_{\mathrm{geom}}$ if and only if $S$ is a resolving set of the bilinear forms graph $H_2(n, m)$.*

*Proof.*
1. Positivity and symmetry follow from $\mathrm{rank}_{\mathbb{F}_2}(A \oplus B) \ge 0$, vanishing iff $A = B$, and $A \oplus B = B \oplus A$. For the triangle inequality, $\mathrm{rank}(A \oplus C) \le \mathrm{rank}(A \oplus B) + \mathrm{rank}(B \oplus C)$; since $f(t) = \sqrt{2t}$ is increasing and subadditive ($\sqrt{2(a+b)} \le \sqrt{2a} + \sqrt{2b}$ for all $a, b \ge 0$), $d_{\mathrm{geom}}(A, C) \le d_{\mathrm{geom}}(A, B) + d_{\mathrm{geom}}(B, C)$.
2. Because $f(r) = \sqrt{2r}$ is strictly injective on $\{0, 1, \dots, \min(n, m)\}$, for every pair $A, B$ and every landmark $L$,
$$d_{\mathrm{geom}}(A, L) = d_{\mathrm{geom}}(B, L) \iff \mathrm{rank}_{\mathbb{F}_2}(A \oplus L) = \mathrm{rank}_{\mathbb{F}_2}(B \oplus L).$$
Thus the distance signature tuples under $d_{\mathrm{geom}}$ and under $\mathrm{rank}_{\mathbb{F}_2}$ induce the exact same equivalence relation on vertices for every subset $S$. $\square$

*Geometric & literature note on $\sqrt{2\cdot\mathrm{rank}}$ and Tomar:* The factor $\sqrt{2r}$ naturally matches the Euclidean/Frobenius chordal distance $\|P_U - P_V\|_F = \sqrt{2(d - \dim(U \cap V))}$ between orthogonal projections onto subspaces meeting cleanly. Regarding published attribution: Tejasvi Singh Tomar's recent computer-assisted formal-proof paper on binary $3\times 3$ matrices ([arXiv:2610.11823](https://arxiv.org/abs/2610.11823), Oct 2026) resolves the bilinear **tensor rank** of $3\times 3$ matrix multiplication over $\mathbb{F}_2$ (proving it equals $23$), rather than the metric dimension of $H_2(3,3)$. No separate peer-reviewed publication by Tomar establishing metric dimension bounds for $H_2(n,m)$ or naming $\sqrt{2\cdot\mathrm{rank}}$ was found in open arXiv or Crossref records; we record this explicitly to avoid attributing unverified claims.

---

## 2. Published Literature Survey & Bounds Evaluated at $H_2(2,2)$ and $H_2(3,3)$

### 2.1 Master Comparison Table

| Source | Scope / Graph Family | General Formula / Theorem | Value at $H_2(2,2)$ ($|V|=16$) | Value at $H_2(3,3)$ ($|V|=512$) | Status |
|---|---|---|---|---|---|
| **Chartrand et al. (2000)** | Any connected graph, diam $D$ | $D^{\mu(G)} + \mu(G) \ge |V|$ (Thm 1 / eq. (2)) | $\mu \ge 4$ *(tight)* | $\mu \ge 6$ | General lower bound |
| **Vazquez (2026)** (after Erdős–Rényi 1963 / Pippenger 1977) | Any vertex-transitive graph; $H_q(n,d)$ | $\mu(G) \ge \left\lceil \frac{\log_2 |V|}{H(d(s_0, X))} \right\rceil$ (Thm 2.1); asympt. $\left(\frac{d(q-1)}{q^d-1}+o(1)\right)q^n$ (Thm 4.1) | $\lceil 4 / 1.247556 \rceil = \mathbf{4}$ *(tight)* | $\lceil 9 / 1.328645 \rceil = \mathbf{7}$ | **Best published lower bound for $H_2(3,3)$** |
| **Beke (2026)** | Diameter-$2$ graphs; $H_q(n,2)$ | Thm 2.5: $\mu \ge \frac{2(|V|-1)}{k+4}$; Thm 6.3 ($q\le 28$): $\mu(H_q(n,2)) \ge \frac{\sqrt{2q}\,q^{n-1}}{e}$; Thm 6.2 ($n>2$ or $q>2$): $\mu \le \left\lceil \frac{q^{2n}\ln(q^{2n}/\sqrt{2})}{q^{n+1}-q^2+1} \right\rceil$ | Lower: $\ge 3$ (Thm 2.5), $\ge 2$ (Thm 6.3); Upper: N/A ($n=q=2$) | N/A (diameter $3$, not $2$) | Diameter-$2$ only |
| **Cáceres et al. (2007)** + **Bailey & Cameron (2011)** | $H(2,a) = K_a \square K_a$ & SRG complements | $\beta(K_n \square K_m) = \lfloor \frac{2}{3}(n+m-1) \rfloor$ ($m \le n \le 2m-1$); $\mu(\overline{\Gamma}) = \mu(\Gamma)$ for primitive SRG | **$\mu(H_2(2,2)) = 4$** *(exact analytic)* | N/A | Exact for $H_2(2,2)$ |
| **Bailey (2015)** | DRGs $|V|\le 34$, SRGs $|V|\le 45$, rank-3 SRGs $<100$ | Exhaustive GAP/`SetOrbit` computation (Table 1 & Table 7: `Complement of H(2,4)`) | **$\mu(H_2(2,2)) = 4$** *(exact verified)* | Not covered ($|V|=512$) | Exact for $H_2(2,2)$ |
| **Babai (1981)** (cf. Bailey & Cameron 2011 Thm 3.22) | Primitive DRGs (metric dimension) | Thm 2.1: $< 4\sqrt{|V|}\ln |V|$; Thm 2.4: $< 2D \frac{|V|}{|V|-M}\ln |V|$, $M=\max_i k_i$ | Thm 2.1: $<44.36$; Thm 2.4: $\le 25$ ($M=9$) | Thm 2.1: $<564.63$ (vacuous); Thm 2.4: $<87.91 \implies \mathbf{\le 87}$ ($M=294$) | General upper bound |
| **Bailey & Meagher (2011)** | Grassmann graphs $G_q(n,k)$ ($2 \le k \le n/2$) | $\mu(G_q(n,k)) \le \begin{bmatrix}n\\1\end{bmatrix}_q = \frac{q^n-1}{q-1}$ | Ambient $G_2(4,2)$: $\le 15$ | Ambient $G_2(6,3)$: $\le 63$ | Inspired Feng & Wang |
| **Feng & Wang (2012)** | Bilinear forms graphs $H_q(n,d)$ ($n\ge d\ge 2$) | Thm 1.1: $\mu(H_q(n,d)) \le q^{n+d-1}$ if $n \ge d+2$; $\le q^{n+d}$ if $d \le n \le d+1$ | $\le 2^4 = 16$ (trivial) | $\le 2^6 = \mathbf{64}$ | First $H_q(n,d)$ construction |
| **Guo, Wang & Li (2013)** | Symplectic dual polar & **symmetric** bilinear forms graphs (*DM* 313); Johnson/doubled/twisted Grassmann (*JCO* 26) | Upper bounds via subspace partitions for symmetric bilinear forms (distinct from full $H_q(n,d)$) | Distinct graph family | Distinct graph family | Related family |
| **Guo, Li & Wang (2014)** | Four DRG families incl. $H_q(n,d)$ (*Adv. Geom.* 14) | Extends Feng & Wang's bound to $n \in \{d, d+1\}$: $\mu(H_q(n,d)) \le q^{n+d-1}$ for all $n \ge d \ge 2$ (cited in Vazquez 2026 Thm 4.1) | $\le 2^3 = 8$ | $\le 2^5 = \mathbf{32}$ | **Best published upper bound for $H_2(3,3)$** |

### 2.2 Verification of the Exact Published Value $\mu(H_2(2,2)) = 4$
$H_2(2,2)$ is a strongly regular graph $\mathrm{srg}(16, 9, 4, 6)$ (since $k_1 = (2+1)(2^2-1) = 9$, $\lambda = 2^2 + 2^2 - 2 - 2 = 4$, $\mu = 2(2+1) = 6$). There are exactly two non-isomorphic graphs with parameters $\mathrm{srg}(16, 9, 4, 6)$: the complement of the $4\times 4$ Hamming/rook's graph $\overline{H(2,4)} = \overline{K_4 \square K_4}$ and the complement of the Shrikhande graph. Direct check of the complement $\overline{H_2(2,2)}$ (where adjacency is $\mathrm{rank}_{\mathbb{F}_2}(A\oplus B) = 2$) shows that the neighborhood of $0$ ($6$ invertible matrices) induces two disjoint triangles $K_3 \sqcup K_3$ (not a $6$-cycle $C_6$), proving:
$$H_2(2,2) \cong \overline{H(2,4)} = \overline{K_4 \square K_4}.$$
(Also, $H_2(2,2)$ is distance-transitive, whereas the Shrikhande graph is not.)
- By **Cáceres et al. (2007)** (Theorem on $\beta(K_n \square K_m)$), $\mu(H(2,4)) = \lfloor \frac{2}{3}(4 + 4 - 1) \rfloor = \lfloor 14/3 \rfloor = 4$.
- Because $H_2(2,2)$ and $H(2,4)$ are complementary primitive strongly regular graphs (both diameter $2$), taking the complement simply swaps distance $1 \leftrightarrow 2$ for all pairs, so $\mu(\overline{\Gamma}) = \mu(\Gamma)$ (**Bailey & Cameron 2011**, Section 3.5; **Bailey 2015**, Section 2).
- **Bailey (2015)** (`arXiv:1312.4973`, Table 1 & Table 7) independently tabulates `Complement of H(2,4)` ($|V|=16$, valency $9$, diameter $2$) with exact metric dimension **$4$**. (Notably, even the Shrikhande complement also has metric dimension $4$.)

### 2.3 Exact Evaluation of the Information-Theoretic Lower Bound $\mu(H_2(3,3)) \ge 7$
By **Vazquez (2026) Theorem 2.1** ([arXiv:2608.27788](https://arxiv.org/abs/2608.27788)), for any finite connected vertex-transitive graph $G$ with $X \sim \mathrm{Unif}(V(G))$ and any fixed vertex $s_0 \in V(G)$, every resolving set $S$ satisfies:
$$\log_2 |V(G)| = H(X) = H(\Phi_S(X)) \le \sum_{s \in S} H(d(s, X)) = |S| \cdot H(d(s_0, X)),$$
because vertex-transitivity makes the distribution of $d(s, X)$ identical for every $s \in S$.

Evaluating at $G = H_2(3,3)$ ($|V| = 512$, distance distribution $p = (\frac{1}{512}, \frac{49}{512}, \frac{294}{512}, \frac{168}{512})$):
$$H(d(0, X)) = -\frac{1}{512}\log_2\frac{1}{512} - \frac{49}{512}\log_2\frac{49}{512} - \frac{294}{512}\log_2\frac{294}{512} - \frac{168}{512}\log_2\frac{168}{512} \approx 1.32864526\text{ bits}.$$
Therefore:
$$\mu(H_2(3,3)) \ge \left\lceil \frac{9}{1.32864526\dots} \right\rceil = \lceil 6.7738189\dots \rceil = \mathbf{7}.$$

*Sharpened check on $V \setminus S$:* For any candidate resolving set $S$ of size $m$, every vertex $x \in V \setminus S$ has $d(s, x) \in \{1, 2, 3\}$ for all $s \in S$, and among the $512 - m$ non-landmarks, the counts $(c_1, c_2, c_3)$ satisfy $c_1 \le 49$, $c_2 \le 294$, $c_3 \le 168$ with $c_1 + c_2 + c_3 = 512 - m$. Maximizing entropy over such $(c_1, c_2, c_3)$ removes the $m-1$ other landmarks from the largest bin ($294$):
- At $m = 6$ ($506$ non-landmarks): $H_{\max} \le 1.315832\text{ bits}$, giving $6 \cdot H_{\max} = 7.894993 < \log_2(506) = 8.982994$ (impossible by $>1.08$ bits).
- At $m = 7$ ($505$ non-landmarks): $H_{\max} \le 1.316836\text{ bits}$, giving $7 \cdot H_{\max} = 9.217849 > \log_2(505) = 8.980140$.

Hence **single-landmark Shannon entropy unconditionally proves $\mu(H_2(3,3)) \ge 7$**, and **cannot by itself rule out $m = 7$**; determining whether $m = 7$ (or $8, 9, \dots$) is achievable requires exact combinatorial / symmetry-broken search or multi-landmark correlation bounds.

---

## 3. Exact Automorphism Group $\mathrm{Aut}(H_2(3,3))$ and Symmetry-Reduction Proof

### 3.1 Group Structure, Faithfulness, and Exact Order
**Theorem 3.1 (Full Automorphism Group of $H_2(3,3)$).**
*The full automorphism group of the bilinear forms graph $H_2(3,3)$ is the semidirect product*
$$G := \mathrm{Aut}(H_2(3,3)) = \mathbb{F}_2^{3\times 3} \rtimes \left( \left(\mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2)\right) \rtimes C_2 \right),$$
*where each element $(C, P, Q, t) \in \mathbb{F}_2^{3\times 3} \times \mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2) \times \{0, 1\}$ acts on $X \in \mathrm{Mat}_{3\times 3}(\mathbb{F}_2)$ by*
$$\varphi_{C, P, Q, t}(X) = P X^{(t)} Q \oplus C, \qquad X^{(0)} = X,\quad X^{(1)} = X^T.$$
*This action is faithful and has exact order*
$$|G| = 2^9 \cdot |\mathrm{GL}_3(\mathbb{F}_2)|^2 \cdot 2 = 512 \cdot 168^2 \cdot 2 = \mathbf{28{,}901{,}376}.$$

*Proof.*
1. **Every $\varphi_{C, P, Q, t}$ is a graph automorphism (isometry):** For any $A, B \in \mathrm{Mat}_{3\times 3}(\mathbb{F}_2)$,
   $$\varphi_{C, P, Q, t}(A) \oplus \varphi_{C, P, Q, t}(B) = P (A \oplus B)^{(t)} Q.$$
   Because left/right multiplication by invertible matrices $P, Q \in \mathrm{GL}_3(\mathbb{F}_2)$ and matrix transposition all preserve $\mathbb{F}_2$-rank,
   $$\mathrm{rank}_{\mathbb{F}_2}\!\left(\varphi_{C,P,Q,t}(A) \oplus \varphi_{C,P,Q,t}(B)\right) = \mathrm{rank}_{\mathbb{F}_2}(A \oplus B).$$
   Each $\varphi_{C, P, Q, t}$ is invertible with inverse $Y \mapsto (P^{-1}(Y \oplus C)Q^{-1})^{(t)}$, hence a graph automorphism preserving all pairwise distances.
2. **Exact order & faithfulness:** Recall $|\mathrm{GL}_3(\mathbb{F}_2)| = (2^3 - 1)(2^3 - 2)(2^3 - 4) = 7 \cdot 6 \cdot 4 = 168$. Over a general field $\mathbb{F}_q$, scalar pairs $(cI_3, c^{-1}I_3)$ ($c \in \mathbb{F}_q^\times$) lie in the kernel of $(P, Q) \mapsto (X \mapsto PXQ)$; here $q = 2$, so $\mathbb{F}_2^\times = \{1\}$ is trivial! Explicitly, suppose $\varphi_{C, P, Q, t}(X) = X$ for all $X \in \mathrm{Mat}_{3\times 3}(\mathbb{F}_2)$:
   - Evaluating at $X = 0$ gives $C = 0$.
   - Evaluating at $X = I_3$ gives $P I_3 Q = I_3$, hence $Q = P^{-1}$.
   - If $t = 0$, then $P X P^{-1} = X$ for all $X \in \mathrm{Mat}_{3\times 3}(\mathbb{F}_2)$, so $P$ lies in the center $\mathbb{F}_2 \cdot I_3$; since $P$ is invertible, $P = Q = I_3$.
   - If $t = 1$, then $P X^T P^{-1} = X$ for all $X$, so $X \mapsto X^T$ would be an algebra homomorphism (not anti-homomorphism), forcing $(XY)^T = X^T Y^T = (YX)^T$ and thus $XY = YX$ for all $X, Y \in \mathrm{Mat}_{3\times 3}(\mathbb{F}_2)$, impossible since $\mathrm{Mat}_{3\times 3}(\mathbb{F}_2)$ is non-commutative (e.g., $E_{01} E_{10} = E_{00} \ne E_{11} = E_{10} E_{01}$).
   Hence the kernel is trivial and $|G| = 2^9 \cdot 168^2 \cdot 2 = 28{,}901{,}376$.
3. **Completeness (no other automorphisms):** By Hua's Fundamental Theorem of the Geometry of Matrices (Brouwer, Cohen & Neumaier 1989, Theorem 9.5.2; Wan 1996), every bijection on $\mathrm{Mat}_{n\times n}(\mathbb{F}_q)$ ($n \ge 2$) preserving rank-$1$ differences has the form $X \mapsto P X^{\sigma} Q + C$ or $X \mapsto P (X^T)^{\sigma} Q + C$ for $P, Q \in \mathrm{GL}_n(\mathbb{F}_q)$, $C \in \mathrm{Mat}_{n\times n}(\mathbb{F}_q)$, and a field automorphism $\sigma \in \mathrm{Aut}(\mathbb{F}_q)$. Since $\mathbb{F}_2$ is prime, $\mathrm{Aut}(\mathbb{F}_2) = \{\mathrm{id}\}$, so $G = \mathrm{Aut}(H_2(3,3))$. $\square$

### 3.2 Soundness of Symmetry Reduction for Resolving Sets
**Lemma 3.2 (Automorphism Invariance of Resolving Sets).**
*For any $\varphi \in \mathrm{Aut}(H_2(3,3))$ and any subset $S = \{L_0, L_1, \dots, L_{m-1}\} \subseteq V(H_2(3,3))$, $S$ is a resolving set if and only if $\varphi(S) = \{\varphi(L_0), \dots, \varphi(L_{m-1})\}$ is a resolving set.*

*Proof.* Because $\varphi$ is a distance-preserving bijection on $V$, two distinct vertices $A, B \in V$ have identical distance vectors to $S$ if and only if $\varphi(A), \varphi(B)$ (which are distinct) have identical distance vectors to $\varphi(S)$:
$$d(\varphi(A), \varphi(L_i)) = d(A, L_i) \quad \forall i \in \{0, \dots, m-1\}.$$
Hence $\Phi_S$ is injective on $V$ iff $\Phi_{\varphi(S)}$ is injective on $V$. $\square$

**Theorem 3.3 (Canonical Prefix Reduction: $L_0 = 0$, $L_1 \in \{1, 17, 273\}$, and $L_2$ Orbit Representatives).**
*Let $S \subseteq V(H_2(3,3))$ be any resolving set of size $m \ge 3$. Then:*
1. **(Ordered $3$-prefix reduction — $37$ cases):** *There exists $\varphi \in \mathrm{Aut}(H_2(3,3))$ such that $\varphi(S)$ contains $L_0 = 0$, $L_1 \in \{E_{00} \text{ (ID } 1),\, E_{00}+E_{11} \text{ (ID } 17),\, I_3 \text{ (ID } 273)\}$, and $L_2$ equal to one of the **$37$ canonical $\mathrm{Stab}(0, L_1)$-orbit representatives** listed in Section 3.3.*
2. **(Unordered $3$-subset reduction — $14$ cases):** *Moreover, because resolvability depends only on the unordered set $S$, there exists $\varphi \in \mathrm{Aut}(H_2(3,3))$ such that $\varphi(S)$ contains one of the **$14$ canonical unordered $3$-subset representatives** $\{0, L_1, L_2\}$ listed in Section 3.4.*
3. **(Minimum-pairwise-rank pruning — exact restriction on all $L_i$):** *If we choose $\{L_0, L_1\} \subseteq S$ to achieve the minimum pairwise distance $r_{\min}(S) := \min_{A \ne B \in S} \mathrm{rank}_{\mathbb{F}_2}(A \oplus B) \in \{1, 2, 3\}$, then after mapping $(L_0, L_1) \mapsto (0, D_{r_{\min}})$, **every** remaining landmark $L_i \in \varphi(S)$ ($i \ge 2$) satisfies $\mathrm{rank}(L_i \oplus L_j) \ge r_{\min}$ for all $j < i$. In particular:*
   - *When $r_{\min}(S) = 1$: $L_1 = 1$ (ID `1`), $L_2$ ranges over the $6$ unordered rank-$1$-min orbits (or $8$ ordered orbits).*
   - *When $r_{\min}(S) = 2$: $L_1 = 17$ (ID `17`), $L_2$ ranges over the $7$ unordered orbits with all pairwise ranks $\ge 2$, and no pair in $S$ may have rank $1$.*
   - *When $r_{\min}(S) = 3$: $L_1 = 273$ (ID `273`), $L_2 = 94$ (the **unique** unordered $(3,3,3)$ orbit!), and $S$ is a rank-distance-$3$ code in $\mathrm{Mat}_{3\times 3}(\mathbb{F}_2)$. By the rank-metric Singleton bound (Delsarte 1978), any such set has size $|S| \le 2^3 = 8$ (attained by an MRD code such as $\mathbb{F}_8 \hookrightarrow \mathrm{Mat}_{3\times 3}(\mathbb{F}_2)$).*

*Proof.*
- **Step 1 (Fix $L_0 = 0$):** Pick any $A_0 \in S$ and apply the translation $\tau_{A_0}(X) = X \oplus A_0 \in G$. Then $0 \in \tau_{A_0}(S)$.
- **Step 2 (Fix $L_1 \in \{1, 17, 273\}$):** Pick any $A_1 \in \tau_{A_0}(S) \setminus \{0\}$ (for part 3, choose $A_0, A_1$ attaining $r_{\min}(S)$). Let $r = \mathrm{rank}_{\mathbb{F}_2}(A_1) \in \{1, 2, 3\}$. By Gaussian elimination (row and column operations over $\mathbb{F}_2$), there exist $P, Q \in \mathrm{GL}_3(\mathbb{F}_2)$ such that $P A_1 Q = D_r$, where $D_1 = E_{00}$ (ID `1`), $D_2 = E_{00}+E_{11}$ (ID `17`), $D_3 = I_3$ (ID `273`). The automorphism $X \mapsto P X Q$ fixes $0$ and maps $A_1 \mapsto D_r$.
- **Step 3 (Fix $L_2$ in $\mathrm{Stab}_G(0, D_r)$):** Let $H_r := \mathrm{Stab}_G(0, D_r) = \{(0, P, Q, t) \in G : P D_r^{(t)} Q = D_r\}$. Since $D_r^T = D_r$ for all $r \in \{1, 2, 3\}$, $(0, P, Q, t) \in H_r \iff P D_r Q = D_r$ (so $|H_r| = 2 \cdot |\{(P, Q) : P D_r Q = D_r\}|$). By the Orbit–Stabilizer Theorem on $G_0 = \mathrm{Stab}_G(0)$ ($|G_0| = 56{,}448$):
  - $|H_1| = 56{,}448 / 49 = 1{,}152$,
  - $|H_2| = 56{,}448 / 294 = 192$,
  - $|H_3| = 56{,}448 / 168 = 336$.
  For any third landmark $A_2 \in S_1 \setminus \{0, D_r\}$, there exists $h \in H_r$ mapping $A_2$ to the canonical minimum-ID representative of its $H_r$-orbit while fixing both $0$ and $D_r$.
- **Step 4 (Unordered $3$-subsets):** Because $S$ is unordered, any of the $6$ permutations of $\{L_0, L_1, L_2\}$ followed by Steps 1–3 yields an equivalent resolving set. Partitioning all $\binom{512}{3} = 22{,}238{,}720$ unordered $3$-subsets under the full action of $G$ gives the $14$ orbits in Section 3.4, whose sizes sum identically to $22{,}238{,}720$.
- **Step 5 (Singleton bound for $r_{\min} = 3$):** If every pair $A \ne B \in S$ satisfies $\mathrm{rank}(A \oplus B) = 3$, then the first rows of all matrices in $S$ must be pairwise distinct (otherwise $A \oplus B$ has a zero row, so $\mathrm{rank}(A \oplus B) \le 2$). Since there are only $2^3 = 8$ possible binary first rows, $|S| \le 8$. $\square$

---

### 3.3 Exact Table of All $37$ Ordered $(0, L_1, L_2)$ Orbits under $\mathrm{Stab}(0, L_1)$

Row-major encoding: `mat = (row0, row1, row2)` with each row in `0..7` (bit 0 = col 0, bit 1 = col 1, bit 2 = col 2), `ID = row0 + 8*row1 + 64*row2`.

#### Branch A: $L_1 = 1$ ($E_{00}$, rank $1$, $|\mathrm{Stab}(0, 1)| = 1{,}152$, $8$ orbits, sum $= 510$)
| Orbit | Min ID $L_2$ | `mat(L_2)` | Orbit Size | $\mathrm{rank}(L_2)$ | $\mathrm{rank}(L_2 \oplus L_1)$ |
|---:|---:|---|---:|---:|---:|
| 1 | `2` | `(2, 0, 0)` | 12 | 1 | 1 |
| 2 | `10` | `(2, 1, 0)` | 18 | 2 | 2 |
| 3 | `16` | `(0, 2, 0)` | 36 | 1 | 2 |
| 4 | `17` | `(1, 2, 0)` | 36 | 2 | 1 |
| 5 | `20` | `(4, 2, 0)` | 144 | 2 | 2 |
| 6 | `84` | `(4, 2, 1)` | 72 | 3 | 3 |
| 7 | `160` | `(0, 4, 2)` | 96 | 2 | 3 |
| 8 | `161` | `(1, 4, 2)` | 96 | 3 | 2 |

#### Branch B: $L_1 = 17$ ($E_{00}+E_{11}$, rank $2$, $|\mathrm{Stab}(0, 17)| = 192$, $17$ orbits, sum $= 510$)
| Orbit | Min ID $L_2$ | `mat(L_2)` | Orbit Size | $\mathrm{rank}(L_2)$ | $\mathrm{rank}(L_2 \oplus L_1)$ |
|---:|---:|---|---:|---:|---:|
| 1 | `1` | `(1, 0, 0)` | 6 | 1 | 1 |
| 2 | `2` | `(2, 0, 0)` | 3 | 1 | 2 |
| 3 | `4` | `(4, 0, 0)` | 24 | 1 | 2 |
| 4 | `10` | `(2, 1, 0)` | 3 | 2 | 1 |
| 5 | `11` | `(3, 1, 0)` | 2 | 2 | 2 |
| 6 | `12` | `(4, 1, 0)` | 48 | 2 | 2 |
| 7 | `20` | `(4, 2, 0)` | 24 | 2 | 1 |
| 8 | `68` | `(4, 0, 1)` | 48 | 2 | 3 |
| 9 | `84` | `(4, 2, 1)` | 48 | 3 | 2 |
| 10 | `96` | `(0, 4, 1)` | 24 | 2 | 2 |
| 11 | `98` | `(2, 4, 1)` | 24 | 3 | 3 |
| 12 | `256` | `(0, 0, 4)` | 16 | 1 | 3 |
| 13 | `257` | `(1, 0, 4)` | 96 | 2 | 2 |
| 14 | `258` | `(2, 0, 4)` | 48 | 2 | 3 |
| 15 | `266` | `(2, 1, 4)` | 48 | 3 | 2 |
| 16 | `267` | `(3, 1, 4)` | 32 | 3 | 3 |
| 17 | `273` | `(1, 2, 4)` | 16 | 3 | 1 |

#### Branch C: $L_1 = 273$ ($I_3$, rank $3$, $|\mathrm{Stab}(0, 273)| = 336$, $12$ orbits, sum $= 510$)
| Orbit | Min ID $L_2$ | `mat(L_2)` | Orbit Size | $\mathrm{rank}(L_2)$ | $\mathrm{rank}(L_2 \oplus L_1)$ |
|---:|---:|---|---:|---:|---:|
| 1 | `1` | `(1, 0, 0)` | 28 | 1 | 2 |
| 2 | `2` | `(2, 0, 0)` | 21 | 1 | 3 |
| 3 | `10` | `(2, 1, 0)` | 84 | 2 | 2 |
| 4 | `11` | `(3, 1, 0)` | 56 | 2 | 3 |
| 5 | `12` | `(4, 1, 0)` | 42 | 2 | 3 |
| 6 | `13` | `(5, 1, 0)` | 84 | 2 | 2 |
| 7 | `17` | `(1, 2, 0)` | 28 | 2 | 1 |
| 8 | `84` | `(4, 2, 1)` | 21 | 3 | 1 |
| 9 | `85` | `(5, 2, 1)` | 56 | 3 | 2 |
| 10 | `86` | `(6, 2, 1)` | 42 | 3 | 2 |
| 11 | `94` | `(6, 3, 1)` | 24 | 3 | 3 |
| 12 | `95` | `(7, 3, 1)` | 24 | 3 | 3 |

---

### 3.4 Exact Table of All $14$ Unordered $\{L_0, L_1, L_2\}$ Orbits under $\mathrm{Aut}(H_2(3,3))$

Every unordered $3$-element subset of $H_2(3,3)$ lies in exactly one of the $14$ orbits below. Sum of orbit sizes $= 22{,}238{,}720 = \binom{512}{3}$, and every orbit size divides $|G| = 28{,}901{,}376$ with quotient $|\mathrm{Stab}_{\text{set}}|$.

| # | Canonical $\{L_0, L_1, L_2\}$ | Pairwise Ranks (sorted) | Orbit Size | $|\mathrm{Stab}_{\text{set}}|$ | $r_{\min}$ Class |
|---:|---|---|---:|---:|---:|
| 1 | `{0, 1, 2}` | `(1, 1, 1)` | 50,176 | 576 | $r_{\min}=1$ |
| 2 | `{0, 1, 10}` | `(1, 2, 2)` | 225,792 | 128 | $r_{\min}=1$ |
| 3 | `{0, 1, 16}` | `(1, 1, 2)` | 451,584 | 64 | $r_{\min}=1$ |
| 4 | `{0, 1, 20}` | `(1, 2, 2)` | 1,806,336 | 16 | $r_{\min}=1$ |
| 5 | `{0, 1, 84}` | `(1, 3, 3)` | 903,168 | 32 | $r_{\min}=1$ |
| 6 | `{0, 1, 160}` | `(1, 2, 3)` | 2,408,448 | 12 | $r_{\min}=1$ |
| 7 | `{0, 17, 11}` | `(2, 2, 2)` | 50,176 | 576 | $r_{\min}=2$ |
| 8 | `{0, 17, 12}` | `(2, 2, 2)` | 1,204,224 | 24 | $r_{\min}=2$ |
| 9 | `{0, 17, 68}` | `(2, 2, 3)` | 7,225,344 | 4 | $r_{\min}=2$ |
| 10 | `{0, 17, 96}` | `(2, 2, 2)` | 602,112 | 48 | $r_{\min}=2$ |
| 11 | `{0, 17, 98}` | `(2, 3, 3)` | 1,806,336 | 16 | $r_{\min}=2$ |
| 12 | `{0, 17, 257}` | `(2, 2, 2)` | 2,408,448 | 12 | $r_{\min}=2$ |
| 13 | `{0, 17, 267}` | `(2, 3, 3)` | 2,408,448 | 12 | $r_{\min}=2$ |
| 14 | `{0, 273, 94}` | `(3, 3, 3)` | 688,128 | 42 | $r_{\min}=3$ |
| **Total** | **14 orbits** | — | **22,238,720** | — | $\binom{512}{3}$ exact |

---

## 4. Verified References (All External URLs HTTP 200 Checked)

Every external URL below was directly verified to return **HTTP 200** on `2026-12-04`. (Publisher DOI landing pages that block automated requests with bot-challenge HTTP 202/403 are cited via their verified HTTP-200 arXiv or Crossref API records, with DOI strings given in plain text.)

1. **L. Babai (1981)**, *On the order of uniprimitive permutation groups*, Annals of Mathematics **113**(3), 553–568. Verified link: [doi.org/10.2307/2006997](https://doi.org/10.2307/2006997) (HTTP 200).
2. **A. E. Brouwer, A. M. Cohen, and A. Neumaier (1989)**, *Distance-Regular Graphs*, Springer-Verlag, Berlin (Section 9.5A & Theorem 9.5.2 for bilinear forms graphs and $\mathrm{Aut}(H_q(d,e))$). Verified link: [link.springer.com/book/10.1007/978-3-642-74341-2](https://link.springer.com/book/10.1007/978-3-642-74341-2) (HTTP 200).
3. **G. Chartrand, L. Eroh, M. A. Johnson, and O. R. Oellermann (2000)**, *Resolvability in graphs and the metric dimension of a graph*, Discrete Applied Mathematics **105**(1–3), 99–113. Verified link: [doi.org/10.1016/S0166-218X(00)00198-0](https://doi.org/10.1016/S0166-218X(00)00198-0) (HTTP 200).
4. **J. Cáceres, C. Hernando, M. Mora, I. M. Pelayo, M. L. Puertas, C. Seara, and D. R. Wood (2007)**, *On the metric dimension of Cartesian products of graphs*, SIAM Journal on Discrete Mathematics **21**(2), 423–441 (DOI: `10.1137/050641867`). Verified link: [arxiv.org/abs/math/0507527](https://arxiv.org/abs/math/0507527) (HTTP 200).
5. **R. F. Bailey and P. J. Cameron (2011)**, *Base size, metric dimension and other invariants of groups and graphs*, Bulletin of the London Mathematical Society **43**(2), 209–242 (DOI: `10.1112/blms/bdq096`). Verified Crossref metadata record: [api.crossref.org/works/10.1112/blms/bdq096](https://api.crossref.org/works/10.1112/blms/bdq096) (HTTP 200).
6. **R. F. Bailey and K. Meagher (2011)**, *On the metric dimension of Grassmann graphs*, Discrete Mathematics & Theoretical Computer Science **13**(4), 97–104 (DOI: `10.46298/dmtcs.532`). Verified links: [dmtcs.episciences.org/532](https://dmtcs.episciences.org/532) (HTTP 200), [arxiv.org/abs/1010.4495](https://arxiv.org/abs/1010.4495) (HTTP 200).
7. **M. Feng and K. Wang (2012)**, *On the metric dimension of bilinear forms graphs*, Discrete Mathematics **312**(6), 1266–1268. Verified links: [doi.org/10.1016/j.disc.2011.11.020](https://doi.org/10.1016/j.disc.2011.11.020) (HTTP 200), [arxiv.org/abs/1104.4089](https://arxiv.org/abs/1104.4089) (HTTP 200).
8. **J. Guo, K. Wang, and F. Li (2013a)**, *Metric dimension of symplectic dual polar graphs and symmetric bilinear forms graphs*, Discrete Mathematics **313**(2), 186–188. Verified link: [doi.org/10.1016/j.disc.2012.09.023](https://doi.org/10.1016/j.disc.2012.09.023) (HTTP 200).
9. **J. Guo, K. Wang, and F. Li (2013b)**, *Metric dimension of some distance-regular graphs*, Journal of Combinatorial Optimization **26**(1), 190–197. Verified links: [link.springer.com/article/10.1007/s10878-012-9459-x](https://link.springer.com/article/10.1007/s10878-012-9459-x) (HTTP 200), [arxiv.org/abs/1105.1847](https://arxiv.org/abs/1105.1847) (HTTP 200).
10. **J. Guo, F. Li, and K. Wang (2014)**, *Resolving sets for four families of distance-regular graphs*, Advances in Geometry **14**(1), 129–134 (DOI: `10.1515/advgeom-2013-0021`). Verified Crossref metadata record: [api.crossref.org/works/10.1515/advgeom-2013-0021](https://api.crossref.org/works/10.1515/advgeom-2013-0021) (HTTP 200).
11. **R. F. Bailey (2015)**, *The metric dimension of small distance-regular and strongly regular graphs*, Australasian Journal of Combinatorics **62**(1), 18–34. Verified links: [ajc.maths.uq.edu.au/pdf/62/ajc_v62_p018.pdf](https://ajc.maths.uq.edu.au/pdf/62/ajc_v62_p018.pdf) (HTTP 200), [arxiv.org/abs/1312.4973](https://arxiv.org/abs/1312.4973) (HTTP 200).
12. **R. C. Tillquist, R. M. Frongillo, and M. E. Lladser (2023)**, *Getting the lay of the land in discrete space: A survey of metric dimension and its applications*, SIAM Review **65**(4), 919–962 (DOI: `10.1137/21M1409512`). Verified link: [arxiv.org/abs/2104.07201](https://arxiv.org/abs/2104.07201) (HTTP 200).
13. **M. Vazquez (2026)**, *Default-Distance Entropy and Metric Dimension in Finite Geometries*, arXiv preprint (Aug 2026). Verified link: [arxiv.org/abs/2608.27788](https://arxiv.org/abs/2608.27788) (HTTP 200).
14. **T. S. Tomar (2026)**, *The rank of $3\times 3$ matrix multiplication over $\mathbb{F}_2$ is $23$*, arXiv preprint (Oct 2026; bilinear tensor rank over $\mathbb{F}_2$, distinct from graph metric dimension). Verified link: [arxiv.org/abs/2610.11823](https://arxiv.org/abs/2610.11823) (HTTP 200).
15. **Á. Beke (2026)**, *General bounds for metric dimension of diameter-two graphs with applications*, arXiv preprint (Nov 2026). Verified link: [arxiv.org/abs/2611.29819](https://arxiv.org/abs/2611.29819) (HTTP 200).
