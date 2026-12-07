# Ready-to-Send Email Draft — Terence Tao & James Maynard (Polymath8b `H_2 <= 182,468` & `M_{50,1/25} = 4.005404`)

> **STATUS: LOCAL DRAFT ONLY — DO NOT AUTO-SEND.** Review and send manually from `drake@aienos.com`.

- **To:** Terence Tao (`tao@math.ucla.edu`), James Maynard (`james.maynard@maths.ox.ac.uk`)
- **Subject:** Exact-BigInt sieve certificates: unconditional `M_{16000,0} > 8` (`H_2 <= 182,468`) and 4-channel `M_{50,1/25} = 4.005404`
- **Attachment:** `polymath8b_h2_182468_m50_4ch.tar.gz`

---

Dear Prof. Tao and Prof. Maynard,

I am writing to share a small, self-contained, independently verifiable certificate package improving the quantitative lower bounds on two Polymath8b variational constants from *Variants of the Selberg sieve, and bounded intervals containing many primes* (arXiv:1407.4897):

1. **Unconditional 3-prime gaps: $M_{16000,0} \ge 8.002966\ldots > 8$ and $H_2 \le H(16{,}000) \le 182{,}468$** (also $H_4 \le 182{,}468$ under Elliott–Halberstam):
   - In Polymath8b Section 6, the analytic Chebyshev/Cauchy–Schwarz lower bound (Theorem 6.7) gave $M_{41588} > 8$ on the standard simplex (and $k = 35{,}410$, $H_2 \le 398{,}130$ using Zhang/MPZ equidistribution; later refined to $k = 35{,}265$, $H_2 \le 396{,}504$ by Julia Stadlmann, arXiv:2212.10867).
   - Using the same product-truncated ansatz $F(t_1, \dots, t_k) = \mathbf{1}_{\{\sum t_i \le 1\}} \prod_{i=1}^k g(t_i)$ from Section 6—with an exponentially-tilted 300-bin piecewise-constant $g(t) \approx e^{-24.5 t}/(1 + 122000 t)$ on $[0, 0.092]$, layer-cake Abel summation on $G((1 - S_{k-1})_+)^2$, Hermite–Hadamard convexity on $\int e^{\lambda t}\,dt$, and exact BigInt Taylor–Lagrange Chernoff bounds—I certify with zero floating-point trust:
     $$M_{16000,0} \ge \frac{653{,}912{,}168{,}891{,}834{,}690{,}541{,}838{,}834{,}261{,}744{,}219{,}190{,}526{,}304{,}000}{81{,}708{,}724{,}801{,}167{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000{,}000} = 8.002966\ldots > 8.$$
   - Combined with the $16{,}000$ consecutive primes $16{,}001 \dots 198{,}469$ (all $> 16{,}000$, hence immediately admissible with diameter $182{,}468$) and pure Bombieri–Vinogradov ($\vartheta < 1/2$, Theorem 3.2 of arXiv:1407.4897), this yields **$H_2 \le 182{,}468$** (a $2.18\times$ reduction vs. $398{,}130$ and $2.17\times$ vs. Stadlmann's $396{,}504$, without invoking smooth-moduli equidistribution beyond Bombieri–Vinogradov; combining the two or using an optimized shifted-greedy tuple at $k=16{,}000$ would lower $H_2$ further).

2. **4-channel $(1, P_2, P_3, P_4)$ exact Irwin–Hall bounds: $M_{50, 1/25} = 4.005404\ldots > 4.0043$ and $M_{54, 0} = 4.010412\ldots > 4.010$:**
   - Using an explicit piecewise-constant-on-cubes 4-channel witness supported on $(1 + \varepsilon)\mathcal{R}_k$ (Polymath8b Theorem 3.12 at $k = 50, L = 1250, \varepsilon = 50/1250 = 1/25$), exact rational Irwin–Hall integration yields $M_{50, 1/25} = 4.005404\ldots$ (475-digit exact rational, beating Theorem 3.13(i)'s $4.0043$), and on the standard simplex at $k = 54, L = 1000, \varepsilon = 0$ yields $M_{54, 0} = 4.010412\ldots$ (beating Theorem 3.3(vii)'s $4.00238$). (For completeness, at $k = 53, \varepsilon = 0$ the same family reaches $3.994243 < 4$.)

### Independent Verification (~30 seconds, zero dependencies)

The attached archive `polymath8b_h2_182468_m50_4ch.tar.gz` (also archived permanently at Zenodo DOI `10.5281/zenodo.24943288`, `https://zenodo.org/records/24943288`) contains all plain-text integer witnesses, a full assumptions/scope audit (`ASSUMPTIONS_AND_AUDIT.md`), a pure seeded Omega (`OM-2`) verifier (`verify_polymath8b_phase7.om`), and a standalone zero-dependency Python 3 exact-rational (`fractions.Fraction` + BigInt) checker:

```sh
tar -xzf polymath8b_h2_182468_m50_4ch.tar.gz
cd polymath8b_h2_182468_m50_4ch
python3 verify_polymath8b_exact.py
```

The Python script uses only the Python 3 standard library, performs zero floating-point arithmetic on any certified bound, verifies every witness SHA-256, checks the exact rational ratios, verifies all $16{,}000$ primes and admissibility mod all $1{,}862$ primes $\le 16{,}000$, and runs 6 tamper/ablation negative controls (confirming that removing the exponential tilt drops $M_{16000,0}$ to $0 < 8$, zeroing $P_4$ drops $M_{50,1/25}$ to $3.895683 < 4$, and shifting a tuple entry breaks admissibility).

**Provenance and scope note:** I am the sole human author. I used AI coding and proof-engineering assistants (Antigravity / Gemini) to help draft verification code and explore witness parameters; every numerical certificate, exact BigInt/Fraction check, and negative control was mechanically verified independently of the language model. Classical Bombieri–Vinogradov and Polymath8b Theorems 3.2 and 3.12 are cited as external analytic inputs, and `ASSUMPTIONS_AND_AUDIT.md` explicitly records the boundary between the companion Lean 4 / Mathlib4 theorems (`sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `42` broken-model negative controls refuted) and the standalone exact verifiers.

I would be very grateful for any comments or corrections if you notice any oversight in the step-function Chernoff certificate or the piecewise-constant 4-channel evaluation.

With best regards,  
M. Drake Stapleton  
`drake@aienos.com`  
ORCID: `0009-0002-6890-7111`
