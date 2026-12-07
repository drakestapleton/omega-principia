# Copy-Paste Forum Post — `https://erdosproblems.com/302`

> **Status:** LOCAL DRAFT ONLY — prepared for manual posting by M. Drake Stapleton in the discussion thread at `https://erdosproblems.com/302`. Per `teorth/erdosproblems` `CONTRIBUTING.md`, do **not** open a PR on `teorth/erdosproblems` (that repository tracks problem metadata and formalized full solutions, not partial upper-bound updates).

---

**Subject / Opening Line:** Exact-rational asymptotic upper bound `< 0.850720` for Erdős Problem #302 (with standalone 2-second Python 3 witness verifier)

---

I have proved a sharpened exact-rational asymptotic upper bound for Erdős Problem #302 (still open; this does **not** prove the $1/2$ conjecture):

$$\limsup_{N \to \infty} \frac{f_{302}(N)}{N} \le \frac{597{,}512{,}912{,}903{,}715{,}422{,}577{,}670{,}181{,}727{,}436{,}800}{702{,}361{,}488{,}515{,}940{,}586{,}102{,}881{,}998{,}133{,}470{,}437} = 0.8507199251\ldots < 0.850720.$$

This improves upon van Doorn's $9/10$ by $-0.049280$ and upon the $140{,}803{,}024 / 163{,}562{,}355 \approx 0.860852$ bound by $-0.010132$ ($> 1.013$ percentage points), tightening my earlier Zenodo bounds (`10.5281/zenodo.24906382` $< 0.859996$, `10.5281/zenodo.24908513` $< 0.855802$, `10.5281/zenodo.24909567` $< 0.851938$).

### Proof Summary

1. **Truncated-Prefix Self-Similar Divisor-Box Bootstrap ($P_{31}$):** Fix $P_{31} = \{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31\}$ with exponents $(9, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1)$, so $M = \prod p_i^{e_i}$, $Q = \prod p_i$, $C = \prod (1 - p_i^{-(e_i+1)}) \approx 0.992180$, and $S_{\text{tail}} = \sum p_i^{-(e_i+1)} \approx 0.007846$. Partitioning $\{1, \dots, N\}$ into the scaled fibers $m \cdot D(M)$ ($\gcd(m, Q) = 1$) and the tail union $\bigcup_i p_i^{e_i+1}\mathbb{N}$ gives the exact recursion
   $$\alpha \le \frac{C - D_{\text{in}}}{1 - S_{\text{tail}}}, \qquad D_{\text{in}} = \frac{\varphi(Q)}{Q} \sum_{j=1}^{204} \frac{\tau_j - \tau_{j-1}}{K_j},$$
   where each $K_j \mid M$ with $K_j \le K_{\max} = 3{,}000{,}000$ ($22{,}043$ divisors) and $\tau_j$ is a certified lower bound on the minimum hitting number of unit-fraction triples in $D(M) \cap [1, K_j]$. Holding $\tau(K)$ constant for $K > K_{\max}$ is conservative and requires no enumeration of divisors above $3{,}000{,}000$.
2. **Higher-Hitting-Number Gadgets ($\tau \ge 2, 3, 4$):** In addition to unit-fraction triples ($\tau \ge 1$) and 5-vertex kites ($\tau \ge 2$), the dual packing uses:
   - **8-vertex Crowns ($\tau \ge 3$):** 8 distinct integers forming the 6 triples $(A,B,D), (B,C,E), (C,D,E), (C,F,G), (D,F,H), (E,G,H)$ — no 2 vertices hit all 6 triples.
   - **10-vertex Super-Crowns ($\tau \ge 4$):** extending any of the 6 admissible Crown pairs $\{u,v\} \in \{\{A,B\},\{A,D\},\{A,G\},\{F,G\},\{F,H\},\{G,H\}\}$ by $I = 2uv/(u+v), J = 2uv/(v-u)$ yields 8 triples with no 3-vertex hitting set (for example, `(15, 60, 20, 12, 30, 4, 5, 6, 24, 40)` with $\max = 60$).

### Zero-Trust, 2-Second Independent Verification

The full paper and archived artifacts are on Zenodo at `https://zenodo.org/records/24943288` (DOI `10.5281/zenodo.24943288`). The standalone verification packet (`erdos302_p31_0850720.tar.gz`) includes the complete plain-text dual packing certificate (`erdos302_p31_dual_witness.txt`, 7.1 MB ASCII / ~3.0 MB gzipped) and a zero-dependency Python 3 (`fractions.Fraction` / `int`) checker `verify_erdos302_exact.py` that verifies in ~2 seconds with zero floating-point arithmetic and zero solver trust:
- all `112,476` used gadgets (`53,103` triples, `55,816` kites, `1,362` Crowns over all 28 vertex pairs, `2,195` Super-Crowns over all 120 vertex triples — `0` errors),
- all `31` exact-phase jumps ($K \le 190$) via independent exact branch-and-bound,
- all `173` weak LP duality jumps ($198 \le K \le 2{,}999{,}808$, `363,775` sparse integer entries up to $\tau \ge 7{,}707$),
- the exact rational bootstrap inequality $< 0.850720$ (and honestly $> 0.8500$), plus `6/6` broken-witness negative controls.

*Tooling disclosure:* I am the sole human author of this result; I used AI coding and proof-engineering assistants (Antigravity / Gemini) to help draft the verifier code and witness packaging. Every claim and inequality is independently verified from scratch by the standalone exact scripts.
