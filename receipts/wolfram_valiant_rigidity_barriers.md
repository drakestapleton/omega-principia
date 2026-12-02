# Wolfram Verification Receipt: Valiant Matrix Rigidity, Huang's Integer-Kernel Sensitivity Theorem, Karchmer–Wigderson Depth Duality, and Razborov–Rudich Non-Naturalness

- **Tool:** hosted Wolfram MCP (`https://agenttools.wolfram.com/mcp`, `WolframLanguageEvaluator`, Wolfram `2026.09.15`)
- **Date:** 2026-12-01
- **Scope:** Independent symbolic, algebraic, and exact combinatorial verification of all four pillars of Paper #77 (`valiant_rigidity_barriers`). Every number below was computed directly by Wolfram Language.

## 1. Pillar 1 — Huang's Signed Hypercube $A_n$, $\mathbb{F}_2$-Rank Parity Law, and Zero-Square-Root Integer-Kernel Proof

- **Query (`math-check` 1):** Recursive $A_0 = [[0]]$, $A_{n} = \begin{pmatrix} A_{n-1} & I \\ I & -A_{n-1} \end{pmatrix}$ for $n = 1..5$ ($N = 2, 4, 8, 16, 32$):
  - Exact identity $A_n^2 = n I_{2^n}$: **`True`** for all $n = 1..5$.
  - Exact trace $\operatorname{Tr}(A_n) = 0$ and Frobenius norm squared $\|A_n\|_F^2 = n \cdot 2^n$:
    - $n=1$ ($N=2$): $\|A_1\|_F^2 = 2$, eigenvalues $\{-1 (\times 1), +1 (\times 1)\}$, $\operatorname{rk}_{\mathbb{F}_2}(A_1 \bmod 2) = 2$ (full rank).
    - $n=2$ ($N=4$): $\|A_2\|_F^2 = 8$, eigenvalues $\{-\sqrt{2} (\times 2), +\sqrt{2} (\times 2)\}$, $\operatorname{rk}_{\mathbb{F}_2}(A_2 \bmod 2) = 2$ (half rank).
    - $n=3$ ($N=8$): $\|A_3\|_F^2 = 24$, eigenvalues $\{-\sqrt{3} (\times 4), +\sqrt{3} (\times 4)\}$, $\operatorname{rk}_{\mathbb{F}_2}(A_3 \bmod 2) = 8$ (full rank).
    - $n=4$ ($N=16$): $\|A_4\|_F^2 = 64$, eigenvalues $\{-2 (\times 8), +2 (\times 8)\}$, $\operatorname{rk}_{\mathbb{F}_2}(A_4 \bmod 2) = 8$ (half rank).
    - $n=5$ ($N=32$): $\|A_5\|_F^2 = 160$, eigenvalues $\{-\sqrt{5} (\times 16), +\sqrt{5} (\times 16)\}$, $\operatorname{rk}_{\mathbb{F}_2}(A_5 \bmod 2) = 32$ (full rank).
  - **$\mathbb{F}_2$-Rank Parity Phenomenon:** For odd $n$, $A_n^2 = n I \equiv I \pmod 2$, forcing $A_n \bmod 2$ to be an $\mathbb{F}_2$-involution of full rank $2^n$; for even $n$, $A_n^2 \equiv 0 \pmod 2$ (nilpotent of index 2), forcing exact half rank $2^{n-1}$.
- **Zero-Square-Root Integer-Kernel Sensitivity Verification:**
  - Across **all $\binom{8}{5} = 56$** five-vertex induced subgraphs $H \subset Q_3$, `NullSpace[A_3[[comp, H]]]` yields an integer witness $w \in \mathbb{Z}^8 \setminus \{0\}$ with $\operatorname{supp}(w) \subseteq H$, $\operatorname{supp}(u) \subseteq H$ where $u = A_3 w$, $A_3 u = 3 w$, $M_u \le d M_w$, $3 M_w \le d M_u$, and $\min_H d_{\max}(H) = 2$ (`2^2 = 4 >= 3`, `56/56 True`).
  - Sample 9-vertex induced subgraphs of $Q_4$: `dim(ker) = 2`, `u` supported on $H$, $A_4 u = 4 w$, $d_{\max}(H) \in \{4, 2\}$, $d_{\max}^2 \ge 4$ (`True`).
  - **Negative Control 1:** Even-parity 4-vertex subset $H = \{1, 4, 6, 7\} \subset Q_3$ ($|H| = 2^{3-1} = 4$) has $d_{\max}(H) = 0$ (`0 < sqrt(3)`).
  - **Negative Control 2:** Unsigned $Q_3$ adjacency $|A_3|$ fails $|A_3|^2 = 3 I_8$ (`False`).

## 2. Pillar 2 — Valiant Matrix Rigidity Across Structured Families ($N = 8, 12, 16, 24, 32$)

### 2a. Exact SSS / Zarankiewicz Lower Bounds for MDS / Cauchy Matrices over $\mathbb{F}_q$ or $\mathbb{R}$
- **Query (`math-check` 2):** Verified `cauchyFq[8, 17]` ($C_{ij} = (i - (8+j))^{-1} \bmod 17$) has **100% nonzero $k \times k$ minors** for $k = 1, 2, 3, 4$ (`{True, True, True, True}`).
- Any $N \times N$ totally nonsingular (MDS/Cauchy) matrix $M$ requires $S = M - L$ ($\operatorname{rk}(L) \le r$) to contain no all-zero $(r+1) \times (r+1)$ submatrix, enforcing the convex Zarankiewicz inequality $\sum_{i=1}^N \binom{N - w_i}{r+1} \le r \binom{N}{r+1}$. Exact integer minimization (`sssLowerBound[N, r]`) vs textbook $\lceil (N-r)^2/(r+1) \rceil$:

| $N$ | $r=1$ (SSS / naive) | $r=2$ | $r=3$ | $r=4$ | $r=5$ | $r=6$ | $r=7$ | $r=8$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `8` | `39` / `25` | `21` / `12` | `12` / `7` | `7` / `4` | `4` / `2` | `3` / `1` | `1` / `1` | — |
| `12` | `98` / `61` | `60` / `34` | `37` / `21` | `24` / `13` | `16` / `9` | `11` / `6` | `8` / `4` | `6` / `2` |
| `16` | `186` / `113` | `120` / `66` | `79` / `43` | `55` / `29` | `39` / `21` | `28` / `15` | `20` / `11` | `15` / `8` |
| `24` | `449` / `265` | `311` / `162` | `219` / `111` | `159` / `80` | `119` / `61` | `91` / `47` | `70` / `37` | `56` / `29` |
| `32` | `830` / `481` | `599` / `300` | `436` / `211` | `327` / `157` | `251` / `122` | `197` / `97` | `158` / `79` | `127` / `64` |

### 2b. Paley Mod-8 $\mathbb{F}_2$-Rank Splitting & Real-Eigenvalue Obstruction vs Alman–Williams Collapse
- **Query (`math-check` 3):** Paley binary matrices $Q_p$ ($p \times p$ QR adjacency), $Q_p + I_p$, and bordered $B_{p+1}$ (`(p+1) x (p+1)`):
  - $p \equiv \pm 1 \pmod 8$ ($\left(\frac{2}{p}\right) = +1$, half-rank QR code split):
    - $p=7$: $\operatorname{rk}(Q_7)=4, \operatorname{rk}(Q_7+I)=3, \operatorname{rk}(B_8)=5$
    - $p=17$: $\operatorname{rk}(Q_{17})=8, \operatorname{rk}(Q_{17}+I)=9, \operatorname{rk}(B_{18})=10$
    - $p=23$: $\operatorname{rk}(Q_{23})=12, \operatorname{rk}(Q_{23}+I)=11, \operatorname{rk}(B_{24})=13$
    - $p=31$: $\operatorname{rk}(Q_{31})=16, \operatorname{rk}(Q_{31}+I)=15, \operatorname{rk}(B_{32})=17$
  - $p \equiv \pm 3 \pmod 8$ ($\left(\frac{2}{p}\right) = -1$, **full-rank** bordered $B_{p+1}$):
    - $p=11$: $\operatorname{rk}(Q_{11})=11, \operatorname{rk}(Q_{11}+I)=10, \operatorname{rk}(B_{12})=\mathbf{12}$ (full rank; $\|B_{12}\|_0 = 88$, exact $R_{B_{12}}^{\mathbb{F}_2}(1) = 56$)
    - $p=13$: $\operatorname{rk}(Q_{13})=12, \operatorname{rk}(Q_{13}+I)=13, \operatorname{rk}(B_{14})=\mathbf{14}$ (full rank)
    - $p=19$: $\operatorname{rk}(Q_{19})=19, \operatorname{rk}(Q_{19}+I)=18, \operatorname{rk}(B_{20})=\mathbf{20}$ (full rank)
    - $p=29$: $\operatorname{rk}(Q_{29})=28, \operatorname{rk}(Q_{29}+I)=29, \operatorname{rk}(B_{30})=\mathbf{30}$ (full rank)
- **Real Spectral Diagonal-Shift Collapse vs Skew-Paley Obstruction:**
  - Walsh–Hadamard $H_4 - 2 I_4$: rank `2` (`4` entries changed); $H_8 - 2\sqrt{2} I_8$: rank `4` (`8` entries changed); $H_{16} - 4 I_{16}$: rank `8` (`16` entries changed).
  - Signed Huang $A_4 - 2 I_{16}$: rank `8` (`16` entries changed).
  - **Skew-Paley $P_{12}$ ($p=11$):** Eigenvalues $\{1 - i\sqrt{11} (\times 6), 1 + i\sqrt{11} (\times 6)\}$ — **zero real eigenvalues**; $\operatorname{rk}_{\mathbb{R}}(P_{12} - c I_{12}) = 12$ for every $c \in \mathbb{R}$ (verified `True` across $c \in \{-20..20\}$ and algebraically since $(c-1)^2 + 11 > 0$).

### 2c. Exact $\mathbb{F}_2$ Rigidity Curves ($N = 8$, $N = 12$, $N = 13$, $N = 16$) & Exact $K_{2,2}$-Free Rank-1 Theorem
- **Query (`math-check` 4 — Exact $N = 8$ over all $\binom{8}{1}_2 = 255$ 1-spaces, $\binom{8}{2}_2 = 10{,}795$ 2-spaces, and $\binom{8}{3}_2 = 97{,}155$ canonical RREF 3-spaces):**
  - `IP3_Had8` ($\operatorname{rk}=3$): $R(0)=28, R(1)=21, R(2)=12, R(3)=0, R(6)=0, R(7)=0$ (basis `{85, 51, 15}`).
  - `Paley8_F2` ($\operatorname{rk}=4$): $R(0)=28, R(1)=21, R(2)=16, R(3)=10, R(6)=0, R(7)=0$ — **Steiner off-rowspace gap**: best 3-space spanned by 3 rows gives `12`, while off-rowspace basis `{156, 90, 63}` achieves exact `10` (Wolfram `distToSpan` verified `{10, 3}`).
  - `Fano8_PG22` ($\operatorname{rk}=5$): $R(0)=35, R(1)=26, R(2)=16, R(3)=11, R(6)=0, R(7)=0$ — **winner at $r=1,2,3$**, Steiner off-rowspace gap `13 -> 11` via basis `{152, 81, 55}` (Wolfram verified `{11, 3}`).
  - `Huang3_Q3` ($\operatorname{rk}=8$): $R(0)=24, R(1)=16, R(2)=8, R(3)=6, R(6)=2, R(7)=1$ — Steiner off-rowspace gap `8 -> 6` (and beating bipartite extension `7`) via basis `{150, 72, 41}` (Wolfram verified `{6, 3}`).
  - `Circ8_w5` ($\operatorname{rk}=8$): $R(0)=40, R(1)=24, R(2)=16, R(3)=7, R(6)=2, R(7)=1$ (basis `{156, 86, 47}`, Wolfram verified `{7, 3}`).
- **Query (`math-check` 5 — Exact $N = 16$ & $PG(2,3)$ Rank-1 Rigidity and Lokam Frobenius Tails):**
  - `Mat2_rk1_16` ($\operatorname{rk}_{\mathbb{F}_2}=16$ FULL RANK, eigenvalues $\{-3 (\times 6), +1 (\times 9), +9 (\times 1)\}$ all odd $\implies \det = 6561 \equiv 1 \pmod 2$): $R(0)=144$, **$R(1)=112$**, Lokam real Frobenius tails $\sum_{i>r} \sigma_i^2 = (144, 36, 8, 4)$ at $r = (0, 4, 8, 12)$.
  - `IP4_Had16` ($\operatorname{rk}_{\mathbb{F}_2}=4$): $R(0)=120$, $R(1)=100$ (collapses to $R(4)=0$).
  - `Mat2_rk2_16` ($\operatorname{rk}_{\mathbb{F}_2}=6$): $R(0)=96$, $R(1)=88$ (collapses to $R(6)=0$).
  - `Huang4_Q4` ($\operatorname{rk}_{\mathbb{F}_2}=8$): $R(0)=64$, $R(1)=56$, Lokam tails $(64, 48, 32, 16)$ at $r=(0,4,8,12)$.
  - `PG(2,3)` ($13 \times 13$, $\operatorname{rk}_{\mathbb{F}_2}=12$): $R(0)=52$, **$R(1)=48$** (`92.31%` survival!), Lokam tails $(52, 27, 15, 9)$ at $r=(0,4,8,10)$.
  - `PG(2,3) ⊕ I_3` ($16 \times 16$, $\operatorname{rk}_{\mathbb{F}_2}=15$): $R(0)=55$, $R(1)=51$.
  - `PG(2,5)` ($31 \times 31$, $\operatorname{rk}_{\mathbb{F}_2}=30$): $R(0)=186$, $R(1)=180$ (`96.77%` survival!), Lokam tails $(186, 115, 75, 35)$ at $r=(0,8,16,24)$.
- **Query (`math-check` 6 — Exact Universal $K_{2,2}$-Free Rank-1 Rigidity Theorem via `Reduce`):**
  - `Reduce[a >= 2 && b >= a && s >= 4 && s^2 + 2 b (a - 1) s + a b^2 (a - 2) <= 4 a (a - 1) b, {a, b, s}, Integers]` $\to$ **`False`**!
  - Exact sharp boundary at $s = 3$: `(a == 2 && b >= 5) || (a == 3 && b == 3)` (realized by $J_3 - I_3$ with $d = 2, a = b = 3, e = 6, 2e - ab = 3 > d$, proving $d \ge 3$ is sharp!).
  - Hence for **every** $K_{2,2}$-free $0$-$1$ matrix $M$ with weight $E$ and max row/column weight $d \ge 3$, $R_M^{\mathbb{F}_2}(1) = E - d$ **exactly**; for every projective plane $PG(2, q)$ ($q \ge 2$), $R_{PG(2, q)}^{\mathbb{F}_2}(1) = q(q+1)^2$:
    - $PG(2, 2)$: $18$ (`0.857143`), $PG(2, 3)$: $48$ (`0.923077`), $PG(2, 4)$: $100$ (`0.952381`), $PG(2, 5)$: $180$ (`0.967742`), $PG(2, 7)$: $448$ (`0.982456`).

## 3. Pillar 3 — Karchmer–Wigderson Communication-Depth Duality & Khrapchenko Bounds

- **Query (`math-check` 7):** Exhaustive enumeration of all 3-variable De Morgan formulas over $\{x_1, x_2, x_3, \neg x_1, \neg x_2, \neg x_3\}$:
  - Distinct functions at depth $\le 1$: `32`; at depth $\le 2$: `126`.
  - $\mathrm{MAJ}_3$: in depth $\le 2$ $\to$ **`False`**; depth-3 witness $(x_1 \land x_2) \lor (x_3 \land (x_1 \lor x_2))$ $\to$ **`True`**.
  - $\mathrm{PARITY}_3$: in depth $\le 2$ $\to$ **`False`**; in depth $\le 3$ $\to$ **`False`**; depth-4 witness $\mathrm{XOR}(\mathrm{XOR}(x_1, x_2), x_3)$ $\to$ **`True`** (matching Khrapchenko $L(\mathrm{PARITY}_3) \ge 3^2 = 9 > 2^3$, hence $\mathrm{KW}(\mathrm{PARITY}_3) = 4$).
  - Exact Khrapchenko bound for $\mathrm{PARITY}_n$ ($n=1..8$): $L \ge n^2 \in \{1, 4, 9, 16, 25, 36, 49, 64\}$, giving $\mathrm{depth} \ge \lceil 2 \log_2 n \rceil \in \{0, 2, 4, 4, 5, 6, 6, 6\}$.

## 4. Pillar 4 — Razborov–Rudich Natural-Proofs Exponential Non-Naturalness Density

- **Query (`math-check` 8):** Exact $\mathbb{F}_2$ Gaussian binomials at $N = 8$:
  `{1, 255, 10795, 97155, 200787, 97155, 10795, 255, 1}`.
- Exact $\log_2$ density of $N \times N$ $\mathbb{F}_2$ matrices with rank $\le N/2$:
  - $N=8, r=4$: `-14.46736598` (vs $-N^2/4 = -16$)
  - $N=12, r=6$: `-34.27500584` (vs $-36$)
  - $N=16, r=8$: `-62.22494574` (vs $-64$)
  - $N=24, r=12$: `-142.20913966` (vs $-144$)
  - $N=32, r=16$: `-254.20814922` (vs $-256$)
  - Density is $2^{-\Omega(N^2)}$ vs Razborov–Rudich largeness floor $2^{-O(\log N)}$ (**exponentially non-natural!**).
- Exact $\log_2$ density of $n$-variable Boolean functions ($2^n$-bit truth tables) with $\mathbb{F}_2$-degree $\le n/2$:
  - $n=4$ ($2^4=16$): `-5` (`-0.312500 * 2^n`)
  - $n=6$ ($2^6=64$): `-22` (`-0.343750 * 2^n`)
  - $n=8$ ($2^8=256$): `-93` (`-0.363281 * 2^n`)
  - $n=10$ ($2^{10}=1024$): `-386` (`-0.376953 * 2^n`)
  - $n=12$ ($2^{12}=4096$): `-1586` (`-0.387207 * 2^n`)
- Exact $\log_2$ density gap of $s \times s$ (`s = n`) `VP` determinantal slices ($\le (n+1) n^2$ parameters) inside degree-$n/2$ multilinear polynomials ($\binom{n}{n/2}$ monomials):
  - $n=14$: `2,940 - 3,432 = -492`
  - $n=18$: `6,156 - 48,620 = -42,464`
  - $n=20$: `8,400 - 184,756 = -176,356`
  - $n=24$: `14,400 - 2,704,156 = -2,689,756` (density $\le 2^{-2{,}689{,}756}$ vs Razborov–Rudich floor $2^{-O(24)}$!).
