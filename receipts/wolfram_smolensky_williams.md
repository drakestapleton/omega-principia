---
title: "Wolfram Symbolic & Exact Algebraic Verification Receipt — Universal Razborov-Smolensky Polynomial Method, Composite-Modulus Z/6Z BBR Barrier (ACC^0), and Williams Circuit-SAT Bridge"
date: "2026-12-01"
author: "M. Drake Stapleton"
orcid: "0009-0002-6890-7111"
wolfram_tool: "hosted Wolfram MCP (WolframLanguageEvaluator)"
status: "PASS"
---

# Wolfram Symbolic & Exact Algebraic Audit Receipt (`smolensky_williams_ac0p`)

Every dimension count, exact polynomial approximation discrepancy, composite-modulus $\mathbb{Z}/6\mathbb{Z}$ Barrington–Beigel–Rudich (BBR) witness, prime-modulus exact $\mathrm{OR}_n$ degree, and Williams fast-Möbius batching ratio below was computed via the hosted Wolfram MCP tool (`WolframLanguageEvaluator`, raw transcripts saved in `experiments/smolensky_williams_ac0p/wolfram_raw.txt`).

---

## Check 1 (`math-check`) — Universal-$n$ Smolensky Dimension Bounds (Sharp $\lfloor(n+d)/2\rfloor$ vs Classic $\lfloor n/2\rfloor + d$) & Exact Finite Discrepancy Tables

### Smolensky Dimension-Counting Error Lower Bounds for $\mathrm{PARITY}_n$ over $\mathbb{F}_3$ ($y_i = 1 - 2x_i \in \mathbb{F}_3^\times$, $y_i^2 = 1$)

| $(n, d)$ | $2^n$ | Sharp Max Agree $\sum_{j=0}^{\lfloor(n+d)/2\rfloor}\binom{n}{j}$ | Sharp Min Error LB | Classic Max Agree $\sum_{j=0}^{\lfloor n/2\rfloor+d}\binom{n}{j}$ | Classic Min Error LB |
|---|---:|---:|---:|---:|---:|
| `(3, 1)` | `8` | `7` | `1` | `7` | `1` |
| `(4, 1)` | `16` | `11` | **`5`** | `15` | `1` |
| `(4, 2)` | `16` | `15` | **`1`** | `16` | `0` |
| `(5, 1)` | `32` | `26` | **`6`** | `26` | `6` |
| `(5, 2)` | `32` | `26` | **`6`** | `31` | `1` |
| `(6, 1)` | `64` | `42` | **`22`** | `57` | `7` |
| `(6, 2)` | `64` | `57` | **`7`** | `63` | `1` |
| `(8, 1)` | `256` | `163` | **`93`** | `219` | `37` |
| `(8, 2)` | `256` | `219` | **`37`** | `247` | `9` |
| `(10, 1)` | `1,024` | `638` | **`386`** | `848` | `176` |
| `(10, 2)` | `1,024` | `848` | **`176`** | `968` | `56` |
| `(12, 1)` | `4,096` | `2,510` | **`1,586`** | `3,302` | `794` |
| `(12, 2)` | `4,096` | `3,302` | **`794`** | `3,797` | `299` |

### Exact Exhaustive Minimum Hamming Error Tables ($\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_5$)

- **`PARITY_n` over $\mathbb{F}_3$ ($d=1$):** `n=3`: `2/8 = 1/4`; `n=4`: `6/16 = 3/8`; `n=5`: `12/32 = 3/8`.
- **`PARITY_n` over $\mathbb{F}_5$ ($d=1$):** `n=3`: `2/8 = 1/4`; `n=4`: `6/16 = 3/8`.
- **`MOD3_n` over $\mathbb{F}_2$:** `(n=3, d=1)`: `2/8 = 1/4`; `(n=4, d=1)`: `5/16`; `(n=5, d=1)`: `7/32`; `(n=4, d=2)`: `1/16`.
- **`MAJ_n` over $\mathbb{F}_2$ and $\mathbb{F}_3$:** `(n=3, d=1)`: `2/8 = 1/4` (both $\mathbb{F}_2, \mathbb{F}_3$); `(n=5, d=1)`: `10/32 = 5/16` (both $\mathbb{F}_2, \mathbb{F}_3$); `(n=5, d=2, F_2)`: `2/32 = 1/16`.
- **`⊕-HC_3` ($n=6$, $64$ inputs, $d=1$):** over $\mathbb{F}_3$: **`14/64 = 7/32`**; over $\mathbb{F}_2$: **`14/64 = 7/32`** (matching $|\mathrm{supp}_{\mathbb{F}_2}(\oplus\text{-}\mathrm{HC}_3)| = 14$).

---

## Check 2 & Check 3 (`math-check`) — Prime vs Composite Modulus Separation ($\mathbb{F}_p$ vs BBR $\mathbb{Z}/6\mathbb{Z}$) & Williams Fast-Möbius Batching

### Prime-Modulus Exact $\mathrm{OR}_n$ Degree vs Composite $\mathbb{Z}/6\mathbb{Z}$ BBR Sublinear Weak Representation

- **Prime modulus $\mathbb{F}_p$:** $\mathrm{OR}_n(x) = 1 - \prod_{i=1}^n (1 - x_i)$ has exact multilinear degree $n$ with top monomial coefficient $(-1)^{n-1} \not\equiv 0 \pmod p$ (`nnz_terms = 2^n - 1` verified for $n=1..6$), and any weak $\mathbb{F}_p$-representation has degree $\ge \lceil n/(p-1) \rceil$ (exact $n$ over $\mathbb{F}_2$, $\ge \lceil n/2 \rceil$ over $\mathbb{F}_3$).
- **Composite modulus $\mathbb{Z}/6\mathbb{Z}$ (CRT idempotents $e_2 = 3 \equiv (1, 0)$, $e_3 = 4 \equiv (0, 1)$, zero-divisor $2 \cdot 3 \equiv 0 \pmod 6$):**
  With $Q_2(S) = 1 - \prod_{j=0}^{a-1}(1 - \binom{S}{2^j}) \pmod 2$ (deg $2^a - 1$), $Q_3(S) = 1 - \prod_{j=0}^{b-1}(1 - \binom{S}{3^j}^2) \pmod 3$ (deg $3^b - 1$), and $P_{a,b}(x) \equiv 3 Q_2(S) + 4 Q_3(S) \pmod 6$ (deg $\max(2^a - 1, 3^b - 1)$), $P_{a,b}(x) \equiv 0 \pmod 6 \iff S(x) = 0$ across all $n = 2^a 3^b - 1$ variables:

| $(a, b)$ | $n = 2^a 3^b - 1$ | BBR Degree mod $6$ | $\mathbb{F}_2$ Weak Deg | $\mathbb{F}_3$ Weak LB | Ratio $n / \deg_{\mathbb{Z}/6\mathbb{Z}}$ | Zeros in $\{0, \dots, n\}$ |
|---|---:|---:|---:|---:|---:|---|
| `(1, 1)` | `5` (covers `OR_4`) | **`2`** (`e_1 + 2 e_2`) | `5` | `3` | `2.50×` | `{0}` (`{0,1,4,3,4,1}`) |
| `(2, 1)` | `11` (covers `OR_9`) | **`3`** (`e_1 + 5 e_2 + 3 e_3`) | `11` | `6` | `3.67×` | `{0}` (`{0,1,1,3,4,1,3,1,4,3,1,1}`) |
| `(2, 2)` | `35` | **`8`** | `35` | `18` | `4.38×` | `{0}` |
| `(3, 2)` | `71` | **`8`** (`< √71`) | `71` | `36` | `8.88×` | `{0}` |
| `(4, 2)` | `143` | **`15`** | `143` | `72` | `9.53×` | `{0}` |
| `(4, 3)` | `431` | **`26`** | `431` | `216` | `16.58×` | `{0}` |
| `(5, 3)` | `863` | **`31`** | `863` | `432` | `27.84×` | `{0}` |

### Williams Fast-Möbius Multi-Point Batching Savings ($2^n \cdot \sum_{j=0}^d \binom{n}{j}$ vs $n \cdot 2^n$)

| $n$ | $d = 2$ Monomials / Saving | $d = 3$ Monomials / Saving | $d = 4$ Monomials / Saving |
|---:|---|---|---|
| `10` | `56` / **`5.60×`** | `176` / **`17.60×`** | `386` / **`38.60×`** |
| `16` | `137` / **`8.56×`** | `697` / **`43.56×`** | `2,517` / **`157.31×`** |
| `20` | `211` / **`10.55×`** | `1,351` / **`67.55×`** | `6,196` / **`309.80×`** |
