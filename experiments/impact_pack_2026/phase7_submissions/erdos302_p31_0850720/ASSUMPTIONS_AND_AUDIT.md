# Mathematical Assumptions, Proof Structure, and Verification Audit — Open Erdős Problem #302 (`< 0.850720`)

**Author:** M. Drake Stapleton (`drake@aienos.com`, ORCID `0009-0002-6890-7111`)  
**Reference:** Omega Principia Paper #492 (`https://zenodo.org/records/24943288`, DOI `10.5281/zenodo.24943288`), building on Papers #471 (`10.5281/zenodo.24906382`), #478 (`10.5281/zenodo.24908513`), and #482 (`10.5281/zenodo.24909567`)  
**License:** `Apache-2.0 WITH LLVM-exception`

---

## 1. Exact Mathematical Statement Proved

Let $f_{302}(N)$ denote the maximum cardinality of a subset $A \subseteq \{1, 2, \dots, N\}$ containing no distinct $a, b, c \in A$ satisfying
$$\frac{1}{a} = \frac{1}{b} + \frac{1}{c} \qquad \Longleftrightarrow \qquad a(b + c) = bc \quad (1 \le a < b < c).$$

This standalone packet proves the unconditional asymptotic upper bound
$$\alpha := \limsup_{N \to \infty} \frac{f_{302}(N)}{N} \le \frac{597{,}512{,}912{,}903{,}715{,}422{,}577{,}670{,}181{,}727{,}436{,}800}{702{,}361{,}488{,}515{,}940{,}586{,}102{,}881{,}998{,}133{,}470{,}437} = 0.850719925100\ldots < 0.850720.$$

### Scope Boundary (What This Does and Does Not Claim)
1. **What IS proved:** An explicit, zero-solver-trust, zero-floating-point exact-rational upper bound $\alpha < 0.850720$, improving on:
   - Wouter van Doorn's $9/10 = 0.900000$ by $-0.049280$ ($-49{,}280\,\mathrm{ppm}$),
   - the late-2026 bound $140{,}803{,}024 / 163{,}562{,}355 = 0.8608522664\ldots$ by $-0.010132$ ($> 1.013$ percentage points, $-10{,}132\,\mathrm{ppm}$),
   - my Phase-4 bound (`10.5281/zenodo.24906382`, $0.859995\ldots$),
   - my Phase-5 bound (`10.5281/zenodo.24908513`, $0.855801\ldots$), and
   - my Phase-6 bound (`10.5281/zenodo.24909567`, $0.8519378\ldots$) by $-0.001218$ ($-1{,}218\,\mathrm{ppm}$).
2. **What is NOT proved:**
   - This does **not** prove the conjectured $1/2$ upper bound or close Erdős Problem #302.
   - This does **not** break $0.8500$: negative control `NC6` explicitly certifies $N_{\text{exact}} / D_{\text{exact}} > 85 / 100$.

---

## 2. Complete Proof Architecture (Elementary, Self-Contained)

The bound rests on three elementary theorems plus one finite, fully self-contained plain-text witness (`erdos302_p31_dual_witness.txt`, $7{,}471{,}499$ bytes, SHA-256 `67e33ab7545b25d52acdc0322f90bf2f2ad372628514a8d10ca8a5189ac08476`). No LP solver, heuristic, floating-point rounding, or external package is trusted at verification time.

### 2.1 Hybrid Truncated-Prefix Self-Similar Divisor-Box Bootstrap
Fix the 11-prime set and exponent vector
$$P_{31} = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31), \qquad e = (9, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1).$$
Define
$$M = \prod_{i=1}^{11} p_i^{e_i} = 3{,}529{,}687{,}638{,}875{,}637{,}919{,}680{,}000, \qquad Q = \prod_{i=1}^{11} p_i = 200{,}560{,}490{,}130,$$
$$\varphi(Q) = \prod_{i=1}^{11} (p_i - 1) = 30{,}656{,}102{,}400, \qquad MQ = \prod_{i=1}^{11} p_i^{e_i+1} = 707{,}915{,}882{,}858{,}700{,}383{,}287{,}434{,}372{,}758{,}400{,}000.$$

Partition $\{1, \dots, N\}$ into:
1. **In-box set** $\mathcal{I} = \{m \cdot d : \gcd(m, Q) = 1,\; d \mid M\}$. Every integer in $\mathcal{I}$ has a **unique** factorization $n = m \cdot d$ with $\gcd(m, Q) = 1$ and $d \mid M$ (because $v_{p_i}(n) \le e_i$ for all $p_i \in P_{31}$). The exact natural density of $\mathcal{I}$ is
   $$C = \prod_{i=1}^{11} \left(1 - p_i^{-(e_i+1)}\right) = \frac{702{,}380{,}289{,}218{,}625{,}131{,}793{,}804{,}479{,}692{,}800{,}000}{MQ} \approx 0.9921804359.$$
   Because the unit-fraction equation $1/(ma) = 1/(mb) + 1/(mc)$ is scale-invariant, each scaled fiber $m \cdot (D(M) \cap [1, \lfloor N/m \rfloor])$ is isomorphic to the prefix divisor hypergraph $D(M) \cap [1, \lfloor N/m \rfloor]$.
2. **Tail set** $\mathcal{T} = \{1, \dots, N\} \setminus \mathcal{I} = \bigcup_{i=1}^{11} (p_i^{e_i+1}\mathbb{N} \cap [1, N])$. By scale invariance of $1/a = 1/b + 1/c$, any valid subset $A$ satisfies
   $$|A \cap p_i^{e_i+1}\mathbb{N} \cap [1, N]| \le f_{302}\!\left(\left\lfloor \frac{N}{p_i^{e_i+1}} \right\rfloor\right).$$
   By the union bound over $i = 1, \dots, 11$, the upper density of $A \cap \mathcal{T}$ is at most $S_{\text{tail}} \cdot \alpha$, where
   $$S_{\text{tail}} = \sum_{i=1}^{11} p_i^{-(e_i+1)} = \frac{5{,}554{,}394{,}342{,}759{,}797{,}184{,}552{,}374{,}624{,}929{,}563}{MQ} \approx 0.0078461219 < 1.$$

Now let $0 = \tau_0 < \tau_1 < \dots < \tau_{204} = 7{,}707$ and $1 < K_1 < \dots < K_{204} \le K_{\max} = 3{,}000{,}000$ with $K_j \mid M$, such that for every $j \in \{1, \dots, 204\}$, every hitting set of the unit-fraction triples inside $D(M) \cap [1, K_j]$ has size at least $\tau_j$. Holding the lower bound constant at $\tau_{204}$ for $K > K_{204}$ is sound by monotonicity of hitting numbers under prefix inclusion.

For each $m$ with $\gcd(m, Q) = 1$, $A$ must omit at least $\tau(\lfloor N/m \rfloor)$ elements from $m \cdot (D(M) \cap [1, \lfloor N/m \rfloor])$. Summing over $m$ by Abel summation (summing $\Delta\tau_j = \tau_j - \tau_{j-1}$ over all $m \le N / K_j$ with $\gcd(m, Q) = 1$, which has density $\frac{\varphi(Q)}{Q K_j}$) proves that $A$ omits at least asymptotic density
$$D_{\text{in}} = \frac{\varphi(Q)}{Q} \sum_{j=1}^{204} \frac{\Delta\tau_j}{K_j} = \frac{\varphi(Q)}{MQ} \sum_{j=1}^{204} \Delta\tau_j \cdot \frac{M}{K_j} \approx 0.1481353630$$
from $\mathcal{I}$. Notice that $K_j \mid M$ for every $j$, so $\frac{M}{K_j}$ is an **exact integer**! Passing to $\limsup_{N \to \infty}$ yields
$$\alpha \le (C - D_{\text{in}}) + S_{\text{tail}}\,\alpha \quad \Longrightarrow \quad \alpha \le \frac{C - D_{\text{in}}}{1 - S_{\text{tail}}} = \frac{C_{\text{num}} - \varphi(Q)\sum_j \Delta\tau_j (M / K_j)}{MQ - S_{\text{tail,num}}} = \frac{N_{\text{exact}}}{D_{\text{exact}}}.$$

**Truncated-prefix soundness check:** Every divisor of $M$ in $[1, K_{\max}]$ is enumerated completely ($22{,}043$ divisors in $D(M) \cap [1, 3{,}000{,}000]$), with zero dropped divisors. Divisors of $M$ exceeding $K_{\max}$ can only *increase* the hitting number $\tau(K)$ for $K > K_{\max}$; dropping them from the prefix lower bound only weakens the bound conservatively.

### 2.2 Soundness of All Four Gadget Families (Verified Exhaustively Per Instance)
Every gadget $g$ stored in `erdos302_p31_dual_witness.txt` has all its vertices strictly inside $D(M) \cap [1, 3{,}000{,}000]$ and is independently audited from scratch by both verifiers:

| Family | Type ID | Vertices | Valid Lower Bound $\text{rhs}(g)$ | Count in Witness | Independent Audit Performed on EVERY Instance |
|:---|---:|---:|---:|---:|:---|
| **Unit-Fraction Triple** | `1` | 3 | $\tau \ge 1$ | `53,103` | Distinctness $a < b < c$ and exact $a(b+c) = bc$. |
| **5-Vertex Kite** | `2` | 5 | $\tau \ge 2$ | `55,816` | 5 distinct vertices; for each of the 5 single-vertex removals, verify at least one valid unit-fraction triple survives among the remaining 4 vertices. |
| **8-Vertex Crown** | `3` | 8 | $\tau \ge 3$ | `1,362` | 8 distinct vertices; verify all 6 Crown triples $(0,1,3), (1,2,4), (2,3,4), (2,5,6), (3,5,7), (4,6,7)$; exhaustively verify all $\binom{8}{2} = 28$ vertex pairs fail to hit all 6 triples. |
| **10-Vertex Super-Crown** | `4` | 10 | $\tau \ge 4$ | `2,195` | 10 distinct vertices; verify all 8 triples (6 Crown triples plus $(8,9,u), (8,9,v)$ for admissible `pair_id` $\in \{0..5\}$); exhaustively verify all $\binom{10}{3} = 120$ vertex triples fail to hit all 8 triples. |
| **Total** | — | — | — | **`112,476`** | **`0` errors across all `112,476` gadgets.** |

Because the verifiers check the actual exhaustive non-existence of $(\text{rhs}(g) - 1)$-element hitting sets on every Kite, Crown, and Super-Crown directly (in addition to the algebraic wing-extension lemma proved in Lean 4), **no abstract combinatorial lemma needs to be taken on trust for any gadget instance.**

### 2.3 Soundness of All 204 Prefix Jumps ($\tau(K_j) \ge \tau_j$)
1. **31 Exact Branch-and-Bound Jumps ($K_0 = 6 \le K_j \le K_{30} = 190$, $\tau_{30} = 31$):**
   For each of the 31 jumps, both verifiers independently construct the complete divisor set $D(M) \cap [1, K_j]$ and all unit-fraction triples inside it, then run an exact iterative branch-and-bound hitting-set search (with unit-clause propagation and disjoint-triple lower bound) proving that **no hitting set of size $\le \tau_j - 1$ exists**.
2. **173 Weak LP Duality Packing Jumps ($K_{31} = 198 \le K_j \le K_{203} = 2{,}999{,}808$, $\tau_{203} = 7{,}707$):**
   For each jump $j$, the witness supplies explicit positive integer dual weights $\{y_g \in \mathbb{Z}_{>0}\}$ over gadgets $g$ with $\max(g) \le K_j$ (`363,775` total sparse `gid:y` entries across all 173 jumps). Let $H \subseteq D(M) \cap [1, K_j]$ be *any* hitting set of the unit-fraction triples in $D(M) \cap [1, K_j]$. Since every gadget $g$ has hitting number $\ge \text{rhs}(g)$, it follows that $\sum_{v \in g} \mathbf{1}_{v \in H} \ge \text{rhs}(g)$. Multiplying by $y_g > 0$ and summing over $g$:
   $$\underbrace{\sum_g y_g \,\text{rhs}(g)}_{\text{tw}} \le \sum_g y_g \sum_{v \in g} \mathbf{1}_{v \in H} = \sum_{v \in H} \underbrace{\sum_{g \ni v} y_g}_{\text{load}(v)} \le |H| \cdot \underbrace{\max_v \text{load}(v)}_{\text{ml}}.$$
   Because $|H|$ is an integer, this implies $|H| \ge \lceil \text{tw} / \text{ml} \rceil$. Both verifiers compute `tw` and `ml` directly in exact integers, verify `tw == declared_tw`, `ml == declared_ml`, `ml > 0`, and $\lceil \text{tw} / \text{ml} \rceil \ge \tau_j$.

---

## 3. Exact Verification Scope: What Is in Lean 4 vs Dual Standalone Checkers

To maintain strict transparency and avoid overclaiming formalization scope:

| Layer | Engine | What It Mechanically Checks |
|:---|:---|:---|
| **1. Lean 4.36.0 + Mathlib4 (`v4.36.0`)** (in Paper #492 `proofs/OmegaPhase7ExactLaw.lean` & `proofs/mathlib_r7/OmegaPhase7MathlibLaw.lean`) | `lean` (`sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `42` broken-model negative controls (`neg_ctrl_*`) refuted) | Universal wing-extension hitting-number theorem (`tau_wing_extension_step` & 2-step lift), multi-gadget weak LP duality theorem, bootstrap algebra, exact final BigInt inequalities ($N_{\text{exact}} / D_{\text{exact}} < 0.850720$, $< 140803024/163562355$, $< 9/10$, and negative control $> 0.8500$). |
| **2. Pure Seeded OM-2 Standalone Verifier** (`verify_erdos302_phase7.om`, included here) | `omega-inspector scan --strict CLEAN` (`max_regs=12, spill_regs=0`); compiled natively on MacBook `a64macos` & DGX Spark Grace `aarch64` (bit-exact stdout parity `9a84206c...`) | Reads `erdos302_p31_dual_witness.txt` directly, audits all `112,476` gadgets, proves all `31` exact B&B jumps, proves all `173` weak-LP dual jumps (`363,775` entries), computes exact BigInt `N_exact` & `D_exact`, checks all inequalities + `6/6` negative controls. |
| **3. Independent Python 3 Stdlib Verifier** (`verify_erdos302_exact.py`, included here) | Standard CPython 3 (`fractions.Fraction`, `math`, `hashlib` — zero third-party packages, zero floats) | Independently performs the entire zero-trust end-to-end verification from `erdos302_p31_dual_witness.txt` in ~2 seconds + `6/6` negative controls. |

The `112,476`-gadget and `204`-jump stream is **not** replayed inside Lean's kernel; instead it is checked end-to-end by two completely independent, zero-dependency exact verifiers (pure OM-2 and stdlib Python 3) sharing only the plain-text witness file.

---

## 4. Mandatory Broken-Witness Negative Controls (6/6 Verified)

Both `verify_erdos302_exact.py` and `verify_erdos302_phase7.om` include 6 fail-closed negative controls:
1. **`NC1` (Invalid triple):** `(2, 3, 5)` satisfies $1/2 \neq 1/3 + 1/5$ — rejected.
2. **`NC2` (Collapsed 5-vertex Kite):** Duplicate vertex `(2, 3, 6, 4, 2)` — rejected.
3. **`NC3` (Collapsed 8-vertex Crown):** Mutating vertex 5 to equal vertex 0 on a valid Crown — rejected.
4. **`NC4` (Invalid Super-Crown pair `{A, H}` = `(0, 7)`):** Exhaustive 120-triple check catches the 3-vertex hitting set `{0, 2, 7}` (`{A, C, H}`) hitting all 8 triples — rejected.
5. **`NC5` (Inflated dual $\tau$ & fake exact B&B jump):** Demanding $\tau_{203} + 1$ on the final dual jump fails $\lceil \text{tw}/\text{ml} \rceil \ge \tau$; demanding $\tau(6) \ge 2$ fails exact B&B (since $\{2\}$ hits the unique triple $(2,3,6)$) — both rejected.
6. **`NC6` (Honest threshold boundary):** Testing $\alpha < 0.8500$ returns `False` (`0`), confirming that the bound is strictly above $0.8500$.

---

## 5. Provenance & Tooling Disclosure

I, M. Drake Stapleton, am the sole human author of this packet and its mathematical claims. I used AI coding and proof-engineering assistants (Antigravity / Gemini) to help draft pure-Omega and Python verification code, organize the witness export, and prepare Lean 4 proof scripts. Every mathematical constant, gadget check, branch-and-bound proof, weak LP duality check, and exact rational inequality was mechanically executed and verified independently of any language model.
