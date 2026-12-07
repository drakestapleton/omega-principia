# Upper-Bound Study for the Metric Dimension of $H_2(2,2)$ and $H_2(3,3)$

**Owner:** `@upper-bound`  
**Implementation:** 100% Pure Seeded Omega (`OM-2`), zero C / `.c` / `.h` / `gcc` / Python / Wolfram.  
**Distance metric:** For binary matrices $A, L \in M_n(\mathbb{F}_2)$, the reading is $d(A, L) = \operatorname{rank}_{\mathbb{F}_2}(A \oplus L) \in \{0, 1, \dots, n\}$ (exact binary arithmetic; strictly monotone with $\sqrt{2\operatorname{rank}_{\mathbb{F}_2}(A \oplus L)}$, so resolving sets are identical).  
**Bit encoding (mandatory):**
- $2\times 2$: integer ID in `0..15`, bit `0` = `(0,0)`, bit `1` = `(0,1)`, bit `2` = `(1,0)`, bit `3` = `(1,1)`.
- $3\times 3$: integer ID in `0..511`, row-major: row 0 = bits `0,1,2` (`1,2,4`), row 1 = bits `3,4,5` (`8,16,32`), row 2 = bits `6,7,8` (`64,128,256`).

---

## Executive Summary

| Graph | Vertices | Exact Unordered Pairs | Published Best Upper Bound | **Achieved Verified Upper Bound** | Verification Status |
|---|---:|---:|---:|---:|---|
| $H_2(2,2)$ | $16$ | $120$ | $4$ (exact) | **$4$ (exact: $0/560$ at $k=3$, $144/1820$ at $k=4$)** | `PASS` (MacBook & Spark bit-identical) |
| $H_2(3,3)$ | $512$ | $130{,}816$ | $32$ (Guo, Li & Wang 2014) | **$k = 11$** ($512/512$ distinct signatures, $0$ collisions) | `PASS` (MacBook & Spark bit-identical) |

- At $k = 11$, exact greedy (`dim3x3_upper.om`) produces a verified resolving set of size **11**, cutting **21 landmarks** (nearly $3\times$) off the best published upper bound of 32.
- Extensive pure-OM-2 refinement on DGX Spark Grace CPU cores (>6 billion candidate evaluations across 6 search strategies: Breakout-Tabu + full ordered 2-swap polish, Fine-Cooled Heat-Bath Gibbs SA, Conflict-Directed WalkSAT, Feasible-Manifold $11\to 10$ Compression, and Width-256 Multi-Objective Beam Search) reduced $k=10$ to **`min_coll = 2` colliding pairs out of 130,816** ($99.9985\%$ resolved; $510/512$ distinct signatures) across 34+ independent runs without discovering any $k=10$ set with $\le 1$ collision (and $k=9$ bottomed out at `min_coll = 31`). These refinement runs are empirical upper-bound searches only (not impossibility proofs; formal lower bounds belong to `@lower-bound`).

---

## Part 1: $2\times 2$ Validation ($H_2(2,2)$, exact $\dim = 4$)

**Source:** [dim2x2_validate.om](dim2x2_validate.om)  
**Static audit:** `omega-inspector scan dim2x2_validate.om --strict --json` -> `rc=0`, `verdict=CLEAN` (`max_regs=12`, `reg_over=0`, zero hazards on both MacBook and Spark).

### Key Verified Results
- **Rank histogram (0, 1, 2):** `1, 9, 6` (sum = $16$).
- **Exhaustive 3-landmark check:** `560/560` unordered triples leave at least one collision (`resolving=0`, `colliding=560`, `min_colliding_pairs=6`).
- **Exhaustive 4-landmark check:** `144/1820` unordered 4-sets resolve all 16 matrices.

### Working 4-Landmark Resolving Set (`[0, 1, 8, 11]`)

| Landmark | ID | $2\times 2$ Matrix | $\operatorname{rank}_{\mathbb{F}_2}$ |
|---|---:|---|---:|
| $L_0$ | `0` | `[0 0 / 0 0]` | 0 |
| $L_1$ | `1` | `[1 0 / 0 0]` | 1 |
| $L_2$ | `8` | `[0 0 / 0 1]` | 1 |
| $L_3$ | `11` | `[1 1 / 0 1]` | 2 |

All 16 ordered signatures `(rank(A XOR L0), rank(A XOR L1), rank(A XOR L2), rank(A XOR L3))`:

| ID | Matrix | Signature | ID | Matrix | Signature |
|---:|---|---|---:|---|---|
| `0` | `[0 0 / 0 0]` | `[0, 1, 1, 2]` | `8` | `[0 0 / 0 1]` | `[1, 2, 0, 1]` |
| `1` | `[1 0 / 0 0]` | `[1, 0, 2, 1]` | `9` | `[1 0 / 0 1]` | `[2, 1, 1, 1]` |
| `2` | `[0 1 / 0 0]` | `[1, 1, 1, 2]` | `10` | `[0 1 / 0 1]` | `[1, 2, 1, 1]` |
| `3` | `[1 1 / 0 0]` | `[1, 1, 2, 1]` | `11` | `[1 1 / 0 1]` | `[2, 1, 1, 0]` |
| `4` | `[0 0 / 1 0]` | `[1, 1, 1, 1]` | `12` | `[0 0 / 1 1]` | `[1, 2, 1, 2]` |
| `5` | `[1 0 / 1 0]` | `[1, 1, 2, 2]` | `13` | `[1 0 / 1 1]` | `[2, 1, 1, 2]` |
| `6` | `[0 1 / 1 0]` | `[2, 2, 2, 2]` | `14` | `[0 1 / 1 1]` | `[2, 1, 2, 1]` |
| `7` | `[1 1 / 1 0]` | `[2, 2, 1, 1]` | `15` | `[1 1 / 1 1]` | `[1, 2, 2, 1]` |

Verified: **16/16 distinct signatures, 0 collisions**.

### Hand-Checkable Decoded 3-Landmark Collision (Closest-Miss Triple `[0, 1, 2]`)
- **Landmarks:**
  - $L_0 = 0 = \begin{bmatrix}0 & 0\\ 0 & 0\end{bmatrix}$, $L_1 = 1 = \begin{bmatrix}1 & 0\\ 0 & 0\end{bmatrix}$, $L_2 = 2 = \begin{bmatrix}0 & 1\\ 0 & 0\end{bmatrix}$.
- **Colliding distinct matrices:**
  - $A = 4 = \begin{bmatrix}0 & 0\\ 1 & 0\end{bmatrix}$, $B = 5 = \begin{bmatrix}1 & 0\\ 1 & 0\end{bmatrix}$.
- **Exact rank readings:**
  - $A \oplus L_0 = 4 = \begin{bmatrix}0 & 0\\ 1 & 0\end{bmatrix}$ ($\text{rank } 1$) vs $B \oplus L_0 = 5 = \begin{bmatrix}1 & 0\\ 1 & 0\end{bmatrix}$ ($\text{rank } 1$)
  - $A \oplus L_1 = 5 = \begin{bmatrix}1 & 0\\ 1 & 0\end{bmatrix}$ ($\text{rank } 1$) vs $B \oplus L_1 = 4 = \begin{bmatrix}0 & 0\\ 1 & 0\end{bmatrix}$ ($\text{rank } 1$)
  - $A \oplus L_2 = 6 = \begin{bmatrix}0 & 1\\ 1 & 0\end{bmatrix}$ ($\text{rank } 2$) vs $B \oplus L_2 = 7 = \begin{bmatrix}1 & 1\\ 1 & 0\end{bmatrix}$ ($\text{rank } 2$)
- **Identical ordered signature:** `[1, 1, 2]`.

---

## Part 2: $3\times 3$ Upper Bound ($H_2(3,3)$, Best Verified $k = 11$)

**Primary Solver:** [dim3x3_upper.om](dim3x3_upper.om)  
**Static audit:** `omega-inspector scan dim3x3_upper.om --strict --json` -> `rc=0`, `verdict=CLEAN` (`max_regs=12`, `reg_over=0`).  
**Rank histogram (0, 1, 2, 3):** `1, 49, 294, 168` (sum = $512$).

### Exact Greedy Pair-Separation Trace
Starting from all $\binom{512}{2} = 130{,}816$ unordered pairs:

| Step | Chosen Landmark ID | Pairs Separated | Remaining Colliding Pairs | Distinct Signatures |
|---:|---:|---:|---:|---:|
| 1 | `0` | 72,541 | 58,275 | 4 |
| 2 | `84` | 32,437 | 25,838 | 10 |
| 3 | `1` | 14,396 | 11,442 | 21 |
| 4 | `98` | 6,464 | 4,978 | 44 |
| 5 | `58` | 2,825 | 2,153 | 108 |
| 6 | `297` | 1,256 | 897 | 214 |
| 7 | `366` | 545 | 352 | 331 |
| 8 | `449` | 228 | 124 | 417 |
| 9 | `358` | 85 | 39 | 476 |
| 10 | `328` | 32 | 7 | 506 |
| 11 | `9` | 7 | **0** | **512** |

### Best Verified $k = 11$ Resolving Set

**Landmark IDs:** `[0, 84, 1, 98, 58, 297, 366, 449, 358, 328, 9]`  
**Verification:** `512/512` strictly distinct ordered 11-tuples, `0/130,816` colliding unordered pairs (independently verified bit-exact on both MacBook and DGX Spark).

```text
L0  (ID=  0, rank=0):    L1  (ID= 84, rank=3):    L2  (ID=  1, rank=1):    L3  (ID= 98, rank=3):
  0 0 0                    0 0 1                    1 0 0                    0 1 0
  0 0 0                    0 1 0                    0 0 0                    0 0 1
  0 0 0                    1 0 0                    0 0 0                    1 0 0

L4  (ID= 58, rank=2):    L5  (ID=297, rank=2):    L6  (ID=366, rank=2):    L7  (ID=449, rank=2):
  0 1 0                    1 0 0                    0 1 1                    1 0 0
  1 1 1                    1 0 1                    1 0 1                    0 0 0
  0 0 0                    0 0 1                    1 0 1                    1 1 1

L8  (ID=358, rank=3):    L9  (ID=328, rank=2):    L10 (ID=  9, rank=1):
  0 1 1                    0 0 0                    1 0 0
  0 0 1                    1 0 0                    1 0 0
  1 0 1                    1 0 1                    0 0 0
```

### Spark Refinement Search Summary (Hunting $k \le 10$)

All refinement solvers are 100% pure seeded `OM-2`, passed `omega-inspector scan --strict --json` (`rc=0 CLEAN`), and ran across DGX Spark's Grace CPU cores (both fixing $L_0=0$, fixing canonical pairs $(0,1)/(0,17)/(0,273)$, and completely unrestricted):

| Pure-OM-2 Solver | Method | Target $k$ | Effort on Spark | Best `colliding_pairs` | Notable Best Candidate IDs |
|---|---|---:|---|---:|---|
| [dim3x3_refine.om](dim3x3_refine.om) | Best-improvement Tabu + ILS (v1) | 10 | 20 cores × 15,000 iters (300k sweeps) | `2` (13/20 cores) | — |
| [dim3x3_refine.om](dim3x3_refine.om) | Breakout-Tabu + 2-Swap Polish (v2) | 10 | 20 cores × 12,000 iters (240k sweeps) | `2` (12/20 cores) | `[0,300,81,424,319,136,495,173,119,274]` |
| [dim3x3_refine.om](dim3x3_refine.om) | Deep Breakout-Tabu + Full Ordered 2-Swap Polish (v3) | 10 | 10 cores × 35,000 iters + 40 full 2-swap polishes (~370M 2-swaps) | `2` (7/10 cores) | `[0,208,41,400,471,413,262,505,25,261]` |
| [dim3x3_sa.om](dim3x3_sa.om) | 512-State Heat-Bath Gibbs SA + Conflict-Directed WalkSAT | 10 / 9 | 24 cores × 160,000 steps (3.84M sweeps) | `2` ($k=10$) / `31` ($k=9$) | `[0,17,248,508,39,383,422,367,464,326]` ($k=10$, pairs `(176,328)` & `(353,399)`) |
| [dim3x3_compress.om](dim3x3_compress.om) | Feasible-Manifold $11\to 10$ Compression ($\min_j \text{coll}(S\setminus\{L_j\})$) | $11\to 10$ | 8 cores × 2,000 feasible sweeps | `5` (down from `7`) | `[0,141,1,98,58,297,46,369,165,17]` |
| [dim3x3_beam.om](dim3x3_beam.om) | Exact Width-256 Beam Search (3 objectives: pairs / max-bucket / excess) | 10 | 3 cores × width 256 | `7` / `13` / `13` | `[0,273,302,32,43,164,440,227,444,386]` |

---

## Exact Reproducible Commands

### Static Audit (MacBook & Spark)
```sh
cd experiments/bilinear_forms_metric_dim/upper
for f in dim2x2_validate.om dim3x3_upper.om dim3x3_refine.om dim3x3_sa.om dim3x3_compress.om dim3x3_beam.om; do
  omega-inspector scan "$f" --strict --json
done
```

### Compile & Run on MacBook (Apple Silicon Mach-O)
```sh
cd experiments/bilinear_forms_metric_dim/upper
{ printf 'target a64macos\n'; cat dim2x2_validate.om; } | ~/.local/bin/omc > /tmp/dim2x2_validate && chmod +x /tmp/dim2x2_validate && codesign -s - -f /tmp/dim2x2_validate && /tmp/dim2x2_validate
{ printf 'target a64macos\n'; cat dim3x3_upper.om; } | ~/.local/bin/omc > /tmp/dim3x3_upper && chmod +x /tmp/dim3x3_upper && codesign -s - -f /tmp/dim3x3_upper && /tmp/dim3x3_upper
```

### Compile & Run on DGX Spark (Linux AArch64 Static ELF)
```sh
cd ~/workspace/omega-principia/experiments/bilinear_forms_metric_dim/upper
~/canon/omega-mv/seed/out/omc < dim2x2_validate.om > /tmp/dim2x2_validate && chmod +x /tmp/dim2x2_validate && /tmp/dim2x2_validate
~/canon/omega-mv/seed/out/omc < dim3x3_upper.om > /tmp/dim3x3_upper && chmod +x /tmp/dim3x3_upper && /tmp/dim3x3_upper
~/canon/omega-mv/seed/out/omc < dim3x3_refine.om > /tmp/dim3x3_refine && chmod +x /tmp/dim3x3_refine && /tmp/dim3x3_refine 0 901 35000 0
```
