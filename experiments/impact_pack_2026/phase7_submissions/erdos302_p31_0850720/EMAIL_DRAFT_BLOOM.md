# Email Draft — Thomas Bloom (`erdosproblems.com/302`)

> **Status:** LOCAL DRAFT ONLY — prepared for manual review and sending by M. Drake Stapleton. Zero external emails or forum posts have been sent automatically. Per `teorth/erdosproblems` `CONTRIBUTING.md`, I have **not** opened a pull request on `teorth/erdosproblems` (since this is an upper-bound improvement on an open problem rather than a formalized proof of the conjecture).

---

- **To:** `erdosproblemsonline@gmail.com` (Thomas Bloom)
- **Subject:** `Erdős Problem #302: Independently verifiable exact-rational upper bound < 0.850720 (2s Python3 checker + full witness)`
- **Attachment:** `erdos302_p31_0850720.tar.gz` (~3.0 MB; full plain-text dual witness + 2-second zero-dependency Python 3 verifier + pure-Omega verifier)

---

Dear Dr. Bloom,

Following `CONTRIBUTING.md` on `teorth/erdosproblems` for research updates on open problems, I am writing to share an independently verifiable quantitative upper-bound improvement on **Erdős Problem #302** (`https://erdosproblems.com/302`), together with a self-contained witness and a zero-dependency Python 3 verifier that checks the entire proof from scratch in about two seconds.

### Result (Open Problem — Quantitative Upper Bound Only)

Let $f_{302}(N)$ be the maximum size of a subset $A \subseteq \{1, \dots, N\}$ containing no distinct $a, b, c \in A$ with $1/a = 1/b + 1/c$. I prove the exact-rational asymptotic upper bound:

$$\limsup_{N \to \infty} \frac{f_{302}(N)}{N} \le \frac{597{,}512{,}912{,}903{,}715{,}422{,}577{,}670{,}181{,}727{,}436{,}800}{702{,}361{,}488{,}515{,}940{,}586{,}102{,}881{,}998{,}133{,}470{,}437} = 0.8507199251\ldots < 0.850720.$$

This improves upon:
- Wouter van Doorn's $9/10 = 0.900000$ by $-0.049280$,
- the late-2026 fractional-packing bound $140{,}803{,}024 / 163{,}562{,}355 \approx 0.860852$ by $-0.010132$ ($> 1.013$ percentage points), and
- my earlier Zenodo milestones (`10.5281/zenodo.24906382`: $< 0.859996$; `10.5281/zenodo.24908513`: $< 0.855802$; `10.5281/zenodo.24909567`: $< 0.851938$).

To be completely clear on scope: this does **not** prove the conjectured $1/2$ upper bound or settle Problem #302, and the bound sits strictly above $0.8500$ (which the verifier checks explicitly as a negative control).

### Method in Brief

1. **Truncated-Prefix Self-Similar Divisor-Box Bootstrap on $P_{31}$:** Using the 11 primes $P_{31} = \{2, 3, \dots, 31\}$ with exponents $(9, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1)$ and prefix cutoff $K_{\max} = 3{,}000{,}000$ ($22{,}043$ divisors, tail sum $S_{\text{tail}} \approx 0.007846$), every valid hitting-number lower bound $\tau(K_j)$ on $D(M) \cap [1, K_j]$ feeds directly into the exact rational recursion $\alpha \le (C - D_{\text{in}}) / (1 - S_{\text{tail}})$.
2. **Higher-Hitting-Number Gadgets ($\tau \ge 2, 3, 4$):** Beyond 3-uniform triples ($\tau \ge 1$) and 5-vertex kites ($\tau \ge 2$), the dual packing uses 8-vertex Crowns ($\tau \ge 3$) and 10-vertex Super-Crowns ($\tau \ge 4$, formed by extending an admissible pair $\{u,v\}$ of a Crown via $I = 2uv/(u+v), J = 2uv/(v-u)$).

### Independent 2-Second Verification (Zero Solver Trust, Zero Floats)

The attached archive `erdos302_p31_0850720.tar.gz` contains the complete plain-text witness (`erdos302_p31_dual_witness.txt`, 7.1 MB plain ASCII, ~3.0 MB compressed) and a standard-library-only Python 3 script `verify_erdos302_exact.py`:

```bash
tar -xzf erdos302_p31_0850720.tar.gz
cd erdos302_p31_0850720
python3 verify_erdos302_exact.py
```

With zero third-party packages and zero floating-point arithmetic (`fractions.Fraction` / `int` only), it independently verifies in ~2 seconds:
- all `112,476` deduplicated gadgets (`53,103` triples, `55,816` kites, `1,362` 8-vertex Crowns checked over all 28 pairs, and `2,195` 10-vertex Super-Crowns checked over all 120 triples; `0` errors),
- all `31` exact-phase prefix jumps ($K \le 190$) via independent exact branch-and-bound,
- all `173` weak LP duality jumps ($198 \le K \le 2{,}999{,}808$, `363,775` sparse integer dual entries up to $\tau \ge 7{,}707$),
- the exact `fractions.Fraction` bootstrap ratio $597512912903715422577670181727436800 / 702361488515940586102881998133470437 < 0.850720$, and
- `6/6` broken-witness negative controls.

A second, completely independent pure-Omega verifier (`verify_erdos302_phase7.om`) is also included, and the full companion write-up and Lean 4 / Mathlib4 algebraic theorems (`sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `42` broken-model negative controls refuted) are archived on Zenodo at `https://zenodo.org/records/24943288` (DOI `10.5281/zenodo.24943288`).

I also plan to post a concise summary in the discussion thread at `https://erdosproblems.com/302`. Please let me know if any additional format or detail would be helpful for the problem page.

**Tooling disclosure:** I am the sole human author of this work and its mathematical claims. I used AI coding and proof-engineering assistants (Antigravity / Gemini) while developing the verification code and witness export; every mathematical constant, gadget audit, and rational inequality is mechanically checked independently by the attached scripts.

With kind regards,

M. Drake Stapleton  
`drake@aienos.com`  
ORCID: `0009-0002-6890-7111`  
Zenodo Archive: `https://zenodo.org/records/24943288` (DOI `10.5281/zenodo.24943288`)
