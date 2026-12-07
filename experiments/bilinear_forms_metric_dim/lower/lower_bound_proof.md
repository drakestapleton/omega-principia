# Exact Lower-Bound Proof for the Metric Dimension of $H_2(3,3)$

**Result:** **$\mu(H_2(3,3)) \ge 10$** (proved exhaustively in Pure Seeded Omega `OM-2`: no resolving set of size $m \le 9$ exists).  
Combined with the verified upper-bound witness of size $11$ (`upper/best_upper.md`), the metric dimension of the $3 \times 3$ binary bilinear forms graph over $\mathbb{F}_2$ is narrowed from the previously published open interval $[7, 32]$ down to **$\mu(H_2(3,3)) \in \{10, 11\}$**.

| Size $m$ | Status | Proof Method | Orbits Checked | B&B Nodes | Certificate / Verification |
|---:|---|---|---:|---:|---|
| $m \le 6$ | **IMPOSSIBLE** | 1-landmark 3-ary pigeonhole ($294 - 5 = 289 > 3^5 = 243$) | Global | 0 | Elementary 2-line proof |
| $m = 7$ | **IMPOSSIBLE** | Global $\{2,3\}^7$ counting ($512 - 2^7 = 384 > 7 \cdot 50 = 350$) + Depth-4 check | 515 / 515 | 515 | `cert_replay_h233.om` + `exact_lower_h233.om` |
| $m = 8$ | **IMPOSSIBLE** | Canonical Depth-4 B&B + independent stripped-down cross-check | 515 / 515 | 1,940 (23,687 stripped) | `m8_cert.txt` (Mac=Spark bit-exact) + `cert_replay_h233.om` |
| $m = 9$ | **IMPOSSIBLE** | Canonical Depth-4 B&B (16-core DGX Spark Grace CPU + MacBook parity shard) | 515 / 515 | 42,501,567 | `m9_cert.txt` (515/515 `IMPOSSIBLE`, shard 11/16 Mac=Spark bit-exact) |
| $m = 10$ | **OPEN (`rmin=3` IMPOSSIBLE; `rmin in {1,2}` UNRESOLVED)** | $r_{\min}=3$ (`idx 0..5`) refuted in 6 nodes (`avail <= 4 < 6`, matching Delsarte Singleton bound $\le 8$); remaining 509 orbits (`rmin in {1,2}`) `NOT_RUN` | 6 / 515 | 6 (`rmin=3` only) | Sole remaining open integer between $10$ and $11$ |

---

## 1. Problem Setup & Exact Rank Distribution

- **Vertices:** $V = \mathbb{F}_2^{3 \times 3}$ ($|V| = 512$), encoded as integers `0..511` in row-major order (bit `0` = top-left `(0,0)`, row 0 = bits `0..2`, row 1 = bits `3..5`, row 2 = bits `6..8`).
- **Distance:** $d(A, L) = \mathrm{rank}_{\mathbb{F}_2}(A \oplus L) \in \{0, 1, 2, 3\}$.
- **Distance-sphere cardinalities** (verified by `orbits_h233.om` and `cert_replay_h233.om` from raw bit-span rank):
  - $|N_0(L)| = 1$
  - $|N_1(L)| = (2^3-1)(2^3-1) = 49$
  - $|N_2(L)| = 294$
  - $|N_3(L)| = |\mathrm{GL}_3(\mathbb{F}_2)| = 168$
  - Total: $1 + 49 + 294 + 168 = 512$, and $|B_1(L)| = |N_0(L) \cup N_1(L)| = 50$.

---

## 2. Elementary Four-Line Proof of $\mu(H_2(3,3)) \ge 8$ (Zero Search)

This immediately beats the best previously published lower bound ($\ge 7$, Vazquez 2026 Shannon-entropy bound):

**Theorem 1 ($\mu(H_2(3,3)) \ge 8$).** *No resolving set of size $m = 7$ exists in $H_2(3,3)$.*

*Proof.* Let $S = \{L_0, \dots, L_6\} \subseteq V$ be any resolving set of size $7$.
1. Every vertex $X \in V$ receives a distinct signature $(d(X, L_0), \dots, d(X, L_6)) \in \{0, 1, 2, 3\}^7$.
2. Only $2^7 = 128$ tuples lie in $\{2, 3\}^7$ (having zero coordinates in $\{0, 1\}$).
3. Therefore, at least $512 - 128 = 384$ vertices $X \in V$ must have $d(X, L_i) \in \{0, 1\}$ for at least one landmark $L_i \in S$, so $\sum_{i=0}^{6} |B_1(L_i)| \ge \left|\bigcup_{i=0}^{6} B_1(L_i)\right| \ge 384$.
4. However, $|B_1(L_i)| = 1 + 49 = 50$ for every $L_i \in V$, giving $\sum_{i=0}^{6} |B_1(L_i)| = 7 \times 50 = 350 < 384$, a contradiction. $\square$

*(Equivalently, even for $m=6$: $|N_2(L_0) \setminus S| \ge 294 - 5 = 289 > 3^5 = 243$.)*

---

## 3. Exact Automorphism Symmetry Reduction (515 Canonical Depth-4 Orbits)

### 3.1 Automorphism Group & Exhaustive Verification
By Brouwer–Cohen–Neumaier (Thm 9.5.2), the full automorphism group of $H_2(3,3)$ is:
$$G = \mathrm{Aut}(H_2(3,3)) = \mathbb{F}_2^{3\times 3} \rtimes \big((\mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2)) \rtimes C_2\big), \qquad |G| = 512 \times 168 \times 168 \times 2 = 28{,}901{,}376.$$
Every $\phi \in G$ acts as $\phi(X) = P X Q \oplus C$ or $\phi(X) = (P X Q)^T \oplus C$ with $P, Q \in \mathrm{GL}_3(\mathbb{F}_2)$ and $C \in \mathbb{F}_2^{3\times 3}$. Both `orbits_h233.om` and `cert_replay_h233.om` exhaustively verify:
- $|\mathrm{GL}_3(\mathbb{F}_2)| = 168$ and every $P \in \mathrm{GL}_3(\mathbb{F}_2)$ has a unique inverse $P^{-1} \in \mathrm{GL}_3(\mathbb{F}_2)$;
- $\mathrm{rank}(P X) = \mathrm{rank}(X)$ for all $168 \times 512 = 86{,}016$ pairs;
- $\mathrm{rank}(X Q) = \mathrm{rank}(X)$ for all $512 \times 168 = 86{,}016$ pairs;
- $\mathrm{rank}(X^T) = \mathrm{rank}(X)$ for all $512$ matrices.

Because $\phi(A) \oplus \phi(B) = P(A \oplus B)Q$ (or its transpose), $d(\phi(A), \phi(B)) = d(A, B)$ for all $A, B \in V$; hence $S$ is a resolving set iff $\phi(S)$ is a resolving set.

### 3.2 Proof That the 515 Depth-4 Canonical Orbits Preserve Every Resolving Set
Let $S \subseteq V$ be **any** resolving set of size $m \ge 4$.
1. **Minimum pairwise rank distance (`rmin`):** Let $r_{\min} = \min_{u \neq v \in S} d(u, v) \in \{1, 2, 3\}$. Pick an ordered pair $(u, v)$ of distinct vertices in $S$ with $d(u, v) = r_{\min}$.
2. **Canonicalizing $(L_0, L_1) \mapsto (0, C_{r_{\min}})$:** Translate by $u$ ($X \mapsto X \oplus u$) so $u \mapsto 0$ and $v \mapsto v \oplus u$ (rank $r_{\min}$). Because $\mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2)$ acts transitively on matrices of fixed rank $r_{\min}$, choose $P, Q \in \mathrm{GL}_3(\mathbb{F}_2)$ sending $v \oplus u$ to the canonical diagonal representative $C_1 = E_{00} = 1$, $C_2 = E_{00}+E_{11} = 17$, or $C_3 = I_3 = 273$. Let $S_1 = \phi_1(S)$. Then $\{0, C_{r_{\min}}\} \subseteq S_1$, and **every** pair of distinct elements in $S_1$ has rank distance $\ge r_{\min}$.
3. **Setwise stabilizer $\mathrm{Stab}_G(\{0, C_{r_{\min}}\})$ and minimum-orbit choice for $L_2$:** Since $C_{r_{\min}}$ is symmetric ($C_{r_{\min}}^T = C_{r_{\min}}$), the setwise stabilizer $H_2 = \mathrm{Stab}_G(\{0, C_{r_{\min}}\})$ consists of all maps $X \mapsto (P X Q)^{T^t} \oplus s \cdot C_{r_{\min}}$ ($t, s \in \{0, 1\}$) where $(P C_{r_{\min}} Q)^{T^t} = C_{r_{\min}}$. Its exact order is $2 \cdot |\mathrm{Stab}_G(0, C_{r_{\min}})|$:
   - $r_{\min} = 1$ ($C_1 = 1$): $|H_2| = 2 \times 1152 = 2304$, yielding **6** $r_{\min}$-eligible orbits (`rep in {2, 10, 16, 20, 84, 160}`).
   - $r_{\min} = 2$ ($C_2 = 17$): $|H_2| = 2 \times 192 = 384$, yielding **8** $r_{\min}$-eligible orbits (`rep in {11, 12, 68, 96, 98, 257, 258, 267}`).
   - $r_{\min} = 3$ ($C_3 = 273$): $|H_2| = 2 \times 336 = 672$, yielding **1** $r_{\min}$-eligible orbit (`rep = 94`).
   Partition all eligible vertices $x \notin \{0, C_{r_{\min}}\}$ with $d(x, 0) \ge r_{\min}$ and $d(x, C_{r_{\min}}) \ge r_{\min}$ into orbits numbered $0, 1, \dots, K_2 - 1$ with representatives `orb2_rep[oid2]`. Let $i_2^* = \min_{x \in S_1 \setminus \{0, C_{r_{\min}}\}} \mathrm{orb}_2(x)$ and pick $w_2 \in S_1 \setminus \{0, C_{r_{\min}}\}$ attaining $i_2^*$. Apply $\sigma_2 \in H_2$ sending $w_2 \mapsto L_2 = \mathrm{orb2\_rep}[i_2^*]$, yielding $S_2 = \sigma_2(S_1)$. Because $\sigma_2 \in H_2$ preserves every $H_2$-orbit setwise, **every** $x \in S_2 \setminus \{0, C_{r_{\min}}, L_2\}$ still satisfies $\mathrm{orb}_2(x) \ge i_2^*$ (note $\ge$, allowing additional landmarks in orbit $i_2^*$) and $d(x, L_2) \ge r_{\min}$.
4. **Pointwise-on-$L_2$ stabilizer $H_3 = \mathrm{Stab}_{H_2}(L_2)$ and minimum-orbit choice for $L_3$:** Partition all remaining eligible vertices ($x \notin \{0, C_{r_{\min}}, L_2\}$, $\mathrm{orb}_2(x) \ge i_2^*$, $d(x, L_2) \ge r_{\min}$) into $H_3$-orbits numbered $0, 1, \dots, K_3 - 1$ with representatives `orb3_rep[oid3]`. Let $i_3^* = \min_{x \in S_2 \setminus \{0, C_{r_{\min}}, L_2\}} \mathrm{orb}_3(x)$, pick $w_3$ attaining $i_3^*$, and apply $\sigma_3 \in H_3$ sending $w_3 \mapsto L_3 = \mathrm{orb3\_rep}[i_3^*]$, yielding $S_3 = \sigma_3(S_2)$. Every remaining landmark $x \in S_3 \setminus \{0, C_{r_{\min}}, L_2, L_3\}$ satisfies $\mathrm{orb}_2(x) \ge i_2^*$, $\mathrm{orb}_3(x) \ge i_3^*$, and $d(x, L_3) \ge r_{\min}$ — i.e., **every remaining landmark belongs to the exact root candidate pool `lvl_avail[0]`**.

Summing $K_3$ over all $15$ Depth-3 representatives gives **exactly 515 Depth-4 canonical orbits** (`6` for $r_{\min}=3$, `343` for $r_{\min}=2$, `166` for $r_{\min}=1$).

---

## 4. Exact Sound Pruning Rules (Zero False Prunes)

At any search node with $d$ chosen landmarks and $r = m - d$ remaining landmarks $R \subseteq \mathrm{Avail}$ ($|R| = r$), let $C_0, \dots, C_{\mathrm{nsc}-1}$ be the current non-singleton equivalence classes (cells of size $\ge 2$, disjoint, and containing zero previously chosen landmarks because every chosen landmark is already a singleton).

1. **Rule P1 — 3-ary Pigeonhole (`pruned_3ary`):**  
   Let $u_j = |C_j \cap R|$ (so $\sum_j u_j \le r$). Every vertex in $C_j \setminus R$ takes values in $\{1, 2, 3\}^r$, so $|C_j| - u_j \le 3^r \implies u_j \ge \max(0, |C_j| - 3^r)$. Summing over all cells:
   $$\sum_{j} \max(0, |C_j| - 3^r) \le r.$$
   If the sum exceeds $r$, prune. At $r=1$: any cell of size $> 4$ or $\ge 2$ cells of size $4$ prunes immediately; a unique cell of size $4$ forces the final landmark to lie inside that cell.

2. **Rule P2 — Union $B_1$-Hitting with 2-Hit Bonus (`pruned_B1_union`):**  
   Let $\mathrm{cap}_2 = 2^r$, $t_1 = 2^r + r \cdot 2^{r-1}$, and $U = \bigcup_{|C_j| > 2^r} C_j$. For every vertex $X \in C_j$, let $k(X) = |\{L \in R : d(X, L) \in \{0, 1\}\}|$. In each cell $C_j$:
   - at most $2^r$ vertices can have $k(X) = 0$ (they map injectively into $\{2, 3\}^r$);
   - at most $r \cdot 2^{r-1} + u_j$ vertices can have $k(X) = 1$ (either one `1` and $r-1$ entries in $\{2, 3\}$, or $X \in C_j \cap R$ with one `0`);
   - every further vertex has $k(X) \ge 2$.
   Therefore $\sum_{X \in C_j} k(X) \ge (|C_j| - 2^r) + \max(0, |C_j| - t_1) - u_j$. Summing over disjoint $C_j \subseteq U$ and using $\sum u_j \le r$:
   $$\sum_{L \in R} |U \cap B_1(L)| = \sum_{C_j \subseteq U} \sum_{X \in C_j} k(X) \ge \sum_{|C_j| > 2^r} (|C_j| - 2^r) + \max\!\left(0,\ \Big(\sum_{|C_j| > t_1} (|C_j| - t_1)\Big) - r\right) =: E_U.$$

3. **Rule P3 — Single-Cell $B_1$-Hitting (`pruned_B1_cell`):**  
   Applying the exact same counting inequality to the single largest cell $C_{\max}$ (when $|C_{\max}| > 2^r$):
   $$\sum_{L \in R} |C_{\max} \cap B_1(L)| \ge (|C_{\max}| - 2^r) + \max(0, |C_{\max}| - t_1 - r) =: E_C.$$

4. **Rule P4 — Non-Singleton `Not-2` Hitting (`pruned_Not2`) & Forced-Cell Weighting:**  
   In every non-singleton cell $C_j$, at most one vertex can receive signature $(2, \dots, 2)$ on $R$, so $\sum_{L \in R} |V_{\mathrm{ns}} \cap (V \setminus N_2(L))| \ge |V_{\mathrm{ns}}| - \mathrm{nsc}$. Similarly, if $|C_{\max}| > 3^r$, then $\sum_{L \in R} \mathbf{1}_{L \in C_{\max}} \ge |C_{\max}| - 3^r$.

5. **Rule B — Exact Sorted-Descending Tail-Sum Cutoff:**  
   For any sound linear constraint $\sum_{L \in R} w(L) \ge E$ ($w(v) \ge 0$), sort $\mathrm{Avail} = (v_0, \dots, v_{n-1})$ with $w(v_0) \ge \dots \ge w(v_{n-1})$. Partition all $r$-subsets $R \subseteq \mathrm{Avail}$ by their minimum index $i = \min \{k : v_k \in R\}$. For any $R$ with minimum index $i$, $E \le \sum_{L \in R} w(L) \le \sum_{t=0}^{r-1} w(v_{i+t})$. Thus branching on $v_i$ with child pool $\{v_{i+1}, \dots, v_{n-1}\}$ (filtered by $d(\cdot, v_i) \ge r_{\min}$) and stopping as soon as $i + r > n$ or $\sum_{t=0}^{r-1} w(v_{i+t}) < E$ covers every valid $R$ **exactly once** with zero false prunes. At each node, `exact_lower_h233.om` evaluates Rules P1–P4 and branches using whichever sound rule yields the smallest active branch count.

---

## 5. Positive & Negative Controls (Soundness Audits)

1. **Positive Control 1 (`exact_lower_h233 0`, MacBook & Spark):** Builds the verified 11-landmark greedy witness `[0, 84, 1, 98, 58, 297, 366, 449, 358, 328, 9]` (`verify_collisions=0`) and verifies that EVERY pruning check (`prep_level`, `P1..P4`, `solve_r1`) PASSES on EVERY prefix $d = 4, \dots, 10$ and recovers the witness.
2. **Positive Control 2 (`cert_replay_h233`, Trials 1–5, MacBook & Spark):** Takes the verified 11-landmark witness and 4 random automorphism-scrambled images $P X Q^T \oplus C$ (including transpose and non-zero shifts), runs the exact canonicalization pipeline (`rmin` $\to$ `Stab2` $\to$ `Stab3`), and verifies in all 5/5 trials:
   - The canonicalized set lands on exact canonical Depth-4 orbit `(0, 1, 2, 32)` (`rmin = 1`),
   - All 7 remaining landmarks satisfy `orb2_id >= oid2`, `orb3_id >= oid3`, and `d >= rmin` (`all_7_in_avail = 1`),
   - The canonicalized 11-set still has `0` collisions across all 512 vertices.
3. **Broken-Witness Negative Control (`cert_replay_h233`, step [4]):** Evaluates `@upper-bound`'s closest-miss 10-set `[0, 17, 248, 508, 39, 383, 422, 367, 464, 326]` and confirms exact `collisions = 2` (matching `(176, 328)` and `(353, 399)`).
4. **Independent Stripped-Down `m = 8` Cross-Check (`cert_replay_h233`, step [5]):** Re-proves $m = 8$ impossible across all 515 orbits using **only** basic 3-ary pigeonhole + 1-hit $B_1$ union bound (zero 2-hit bonus, zero single-cell `Cmax`, zero `Not-2`, zero forced-cell weighting): `orbits=515 nodes=23687 status=IMPOSSIBLE PASS`.

---

## 6. Files, Strict Inspector Audits, and Bit-Exact Parity Receipts

All `.om` sources in `experiments/bilinear_forms_metric_dim/lower/` are 100% Pure Seeded Omega (`OM-2`, zero C/gcc/Python/Wolfram) and pass `omega-inspector scan <file> --strict --json` with **`rc=0 CLEAN`** on both MacBook and DGX Spark:

| File | `omega-inspector --strict` | MacBook Output SHA-256 | Spark Output SHA-256 | Parity |
|---|---|---|---|---|
| `orbits_h233.om` | `rc=0 CLEAN` (`max_regs=12`, `call_cycles=0`) | `354bc7b3016f8a93d3546d26ba6849960ea4b61a12fd232a755bc08c68f2dac1` | `354bc7b3016f8a93d3546d26ba6849960ea4b61a12fd232a755bc08c68f2dac1` | **BIT-EXACT** |
| `cert_replay_h233.om` | `rc=0 CLEAN` (`max_regs=14`, `call_cycles=0`) | `b2ca233ba3000379b8a927f289154a7f2a7bdf4698b4bca9b02105efae73bfee` | `b2ca233ba3000379b8a927f289154a7f2a7bdf4698b4bca9b02105efae73bfee` | **BIT-EXACT** |
| `exact_lower_h233.om` (`m=8` cert -> `m8_cert.txt`) | `rc=0 CLEAN` (`max_regs=15`, `call_cycles=0`) | `878156b22e926394342c3702ab180f450d0ca1536a49036c6ce50a8ce460b887` | `878156b22e926394342c3702ab180f450d0ca1536a49036c6ce50a8ce460b887` | **BIT-EXACT** |
| `exact_lower_h233.om` (`m=9` shard `11/16`) | `rc=0 CLEAN` | `436716144e1f27c13301d8d317797a9c570acfdbefe0bf05ff48e62bc1501771` | `436716144e1f27c13301d8d317797a9c570acfdbefe0bf05ff48e62bc1501771` | **BIT-EXACT** |
| `m9_cert.txt` (all 16 shards merged, 515 orbits) | 515/515 `IMPOSSIBLE` (`idx 0..514`) | `2d5846ce9cef83d7a13add072ddfe7a71dbd24885d8a7d866804fdbf2f6a8973` | `2d5846ce9cef83d7a13add072ddfe7a71dbd24885d8a7d866804fdbf2f6a8973` | **BIT-EXACT** |

### Exact `m = 9` Aggregate Totals (`m9_cert.txt`)
- **Depth-4 orbits refuted:** `515 / 515` (`idx = 0..514`, every orbit `res=IMPOSSIBLE`)
- **Total search nodes:** `42,501,567`
- **Pruning breakdown:** `pruned_3ary = 98,646,166`, `pruned_B1_union = 18,118,389`, `pruned_B1_cell = 2,454,773`, `pruned_Not2 = 0`
- **Hardest 5 Depth-4 orbits:**
  - `idx=350 L=(0,1,2,4) rmin=1 avail=507 nodes=2,732,778 res=IMPOSSIBLE`
  - `idx=351 L=(0,1,2,8) rmin=1 avail=503 nodes=2,489,503 res=IMPOSSIBLE`
  - `idx=354 L=(0,1,2,16) rmin=1 avail=479 nodes=2,172,682 res=IMPOSSIBLE`
  - `idx=389 L=(0,1,16,20) rmin=1 avail=473 nodes=1,628,161 res=IMPOSSIBLE`
  - `idx=394 L=(0,1,16,33) rmin=1 avail=447 nodes=1,339,469 res=IMPOSSIBLE`

---

## 7. Reproduction Commands

### On DGX Spark (Linux AArch64)
```sh
cd ~/workspace/omega-principia/experiments/bilinear_forms_metric_dim/lower
~/.local/bin/omega-inspector scan orbits_h233.om --strict --json
~/.local/bin/omega-inspector scan cert_replay_h233.om --strict --json
~/.local/bin/omega-inspector scan exact_lower_h233.om --strict --json

~/canon/omega-mv/seed/out/omc < orbits_h233.om > /tmp/orbits_h233 && chmod +x /tmp/orbits_h233 && /tmp/orbits_h233
~/canon/omega-mv/seed/out/omc < cert_replay_h233.om > /tmp/cert_replay_h233 && chmod +x /tmp/cert_replay_h233 && /tmp/cert_replay_h233
~/canon/omega-mv/seed/out/omc < exact_lower_h233.om > /tmp/exact_lower_h233 && chmod +x /tmp/exact_lower_h233

# Positive control (11-set prefix audit):
/tmp/exact_lower_h233 0

# Exact m=8 certificate (0.15s, 1,940 nodes):
/tmp/exact_lower_h233 8 0 1 1 | sha256sum   # 878156b22e926394342c3702ab180f450d0ca1536a49036c6ce50a8ce460b887

# Exact m=9 full 16-core proof (~3.5 min on Spark Grace CPU):
for w in $(seq 0 15); do /tmp/exact_lower_h233 9 $w 16 1 > /tmp/m9_w$(printf "%02d" $w).log 2>&1 & done; wait
```

### On MacBook (Apple Silicon AArch64)
```sh
cd experiments/bilinear_forms_metric_dim/lower
{ printf 'target a64macos\n'; cat exact_lower_h233.om; } | ~/.local/bin/omc > /tmp/exact_lower_h233 && chmod +x /tmp/exact_lower_h233 && codesign -s - -f /tmp/exact_lower_h233
/tmp/exact_lower_h233 0
/tmp/exact_lower_h233 8 0 1 1 | shasum -a 256
/tmp/exact_lower_h233 9 11 16 1 | shasum -a 256
```
