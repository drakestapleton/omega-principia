# 2D Continuum SU(2) Yang–Mills Continuation Tie-Breaker (`experiments/ym2d_continuation_tiebreaker`)

> **What this unlocks:** A single Wilson-loop expectation cannot tell a unit circle apart from an equal-area square in two-dimensional continuum $\mathrm{SU}(2)$ Yang–Mills theory—even though they sit differently in the plane. This experiment implements **Omega Principia**'s *Minimal Distinguishing Continuation* rule directly on exact curves in $\mathbb{R}^2$ (zero lattice, zero mesh, zero $a \to 0$ limit): an unbiased pure seeded `OM-2` search discovers a tiny circular probe that sits strictly inside one shape and strictly outside the other, turning an exact tie ($e^{-\frac{3}{8}g^2\pi} = e^{-\frac{3}{8}g^2\pi}$) into an exact $0$ vs. $e^{-\frac{3}{8}g^2(A_L - A_P)}\mathrm{Var}(W(P)) > 0$ covariance separation at every positive coupling $g^2 > 0$.

**Everyday analogy & concrete example:** Imagine two sealed envelopes—one round, one square—with the exact same surface area $\pi$, so weighing either envelope alone returns the exact same number (`W(C)` and `W(S)` both average to $e^{-\frac{3}{8}g^2\pi}$). Instead of guessing from the scale reading, I slide a small circular sensor probe `(25/32, 25/32), r = 1/16` into one corner where the square pokes past the circle: inside the square the sensor correlates positively with the loop ($\mathrm{Cov} > 0$), while outside the circle the two regions are independent ($\mathrm{Cov} = 0$).

---

## 1. Discovered Witness vs. Independent Benchmark

Under $W(L) = \frac{1}{2}\operatorname{Tr}(h_L(A)) \in [-1, 1]$ and standard YM coupling $g^2 = 4 g_0^2 > 0$ ($\kappa_{1/2} = \frac{3}{8}g^2 = \frac{3}{2}g_0^2$, $\kappa_1 = g^2 = 4g_0^2$), the unit circle $C$ ($r = 1$) and square $S$ ($h_S = \frac{\sqrt{\pi}}{2} \approx 0.886227$) both enclose area $\pi$. Because $2 < \pi < 4$, corners of $S$ poke past $C$ while axial caps of $C$ poke past $S$.

| Role | Probe $(c_x, c_y),\, r$ | Placement Class | $\mathrm{Cov}(W(C), W(P))$ | $\mathrm{Cov}(W(S), W(P))$ | Source / Leakage Rule |
|---|---|---|---|---|---|
| **Primary Search Witness (`WITNESS`)** | `(25/32, 25/32), r = 1/16` | `INSIDE_S_DISJOINT_C` | `= 0` | $e^{-\frac{3}{8}g^2\pi(1 - 1/256)}\mathrm{Var}(W(P)) > 0$ | Discovered blindly on $D=64$ dyadic grid (`src/omega_probe_search.om`) |
| **Opposite-Class Search Witness (`ALT_WITNESS`)** | `(15/16, 0), r = 3/64` | `INSIDE_C_DISJOINT_S` | $e^{-\frac{3}{8}g^2\pi(1 - 9/4096)}\mathrm{Var}(W(P)) > 0$ | `= 0` | Discovered blindly at $k=3$ on $D=64$ grid (`src/omega_probe_search.om`) |
| **Independent Benchmark** | `(47/50, 0), r = 1/50` (`(0.94, 0), r = 0.02`) | `INSIDE_C_DISJOINT_S` | $e^{-\frac{3}{8}g^2\pi(1 - 1/2500)}\mathrm{Var}(W(P)) > 0$ | `= 0` | Excluded from search; verified separately (`src/omega_benchmark_and_controls.om`) |

---

## 2. Equivalence & Invariance Controls (R3)

| Control | Test Case | Expected Outcome | Verification Surface |
|---|---|---|---|
| **C1: Full turn vs. two semicircles** | $C_{\mathrm{full}}$ vs. $C_{\mathrm{semi}} = \gamma_2 \circ \gamma_1$ ($y \ge 0$ then $y \le 0$), including seam-crossing probes on $y=0$ | Identical interior $x^2+y^2<1$, area $\pi/2+\pi/2=\pi$, and holonomy $h_{\gamma_2}h_{\gamma_1} = h_{C_{\mathrm{full}}}$; identical $\mathbb{E}$ and $\mathrm{Cov}$ for every rational probe | `DERIVATION.md` §5, `src/omega_benchmark_and_controls.om`, `proofs/Ym2dContinuationLaw.lean` |
| **C2: Exterior uninformative probe** | $P_{\mathrm{ext}} = B((2, 0), 1/4)$ | Disjoint from both $C$ and $S$; $\mathrm{Cov}(W(C), W(P_{\mathrm{ext}})) = 0 = \mathrm{Cov}(W(S), W(P_{\mathrm{ext}}))$ (cases stay tied) | `DERIVATION.md` §5, `src/omega_benchmark_and_controls.om`, `proofs/Ym2dContinuationLaw.lean` |
| **C3: Coordinate change $\mathrm{SE}(2)$** | $T(x) = R_{(3/5, 4/5)}x + (7/4, -3/4)$ (general $c^2+s^2=1, v \in \mathbb{Q}^2$ in Lean 4) | Rotated-frame inner products $(p_1, p_2)$ and squared norms preserve exact containment, disjointness, and covariance separation | `DERIVATION.md` §5, `src/omega_benchmark_and_controls.om`, `proofs/Ym2dContinuationLaw.lean` |
| **Negative controls** | Boundary-crossing `(0.90, 0), 0.05`; oversized `(0.94, 0), 0.10`; unguarded corner `(0.92, 0.20), 0.02`; $g^2 = 0$ | Explicitly rejected by runtime gates and Lean 4 `neg_ctrl_*` theorems | `src/omega_benchmark_and_controls.om`, `proofs/Ym2dContinuationLaw.lean` |

---

## 3. Imported Continuum Theorems vs. Omega-Established Results (R4)

Full derivations, Paper 7 continuation-equivalence integration (`paper/continuation_collider.tex` §1, `proofs/ContinuationCollider.lean`), and the **4D Boundary Analysis** (explaining why ALMMT97 Lemma III.1 / Eq. (IV.16) fails at $d=4$ and proposing gradient-flow / Creutz-ratio / exponential-clustering replacements) are documented in [`DERIVATION.md`](DERIVATION.md).

| ID | Claim Summary | Provenance | Mechanism |
|---|---|---|---|
| **I-1..I-4** | Existence of 2D continuum $\mathrm{SU}(2)$ measure $\mu_{\mathrm{YM}}$, heat-kernel area law, non-overlapping loop independence, and $\mathrm{SE}(2)$ invariance | **IMPORTED** | ALMMT97 (*J. Math. Phys.* **38**, 5453, 1997) |
| **I-5** | Certified rational brackets $\frac{223}{71} < \pi < \frac{22}{7}$ and $\frac{3141592}{10^6} < \pi < \frac{3141593}{10^6}$ ($h_{S,\mathrm{hi}} = \frac{886227}{10^6}$) | **IMPORTED** | Archimedes / Machin enclosure (cross-checked in Python) |
| **O-1** | Equal-area baseline tie: $A(C)=A(S)=\pi \implies \mathbb{E}[W(C)] = \mathbb{E}[W(S)]$ | **OMEGA-ESTABLISHED** | `DERIVATION.md` §2 + Lean 4 |
| **O-2** | Covariance reduction ($\chi_{1/2}^2=\chi_0+\chi_1$, Schur's lemma on $h_B$, $f'(x)>0$ & $(1-u)^2(1+2u+3u^2)$ variance positivity): $\mathrm{Cov}_{\mathrm{disj}}=0$ vs. $\mathrm{Cov}_{\mathrm{nested}}=e^{-\frac{3}{8}g^2(A_L-A_P)}\mathrm{Var}(W(P))>0$ | **OMEGA-ESTABLISHED** | `DERIVATION.md` §3 + Lean 4 (`variance_factor_commring`, `variance_positive_ordered`) + Python Weyl quadrature |
| **O-3** | Zero-leakage dyadic probe search discovering `(25/32, 25/32), 1/16` & `(15/16, 0), 3/64` | **OMEGA-ESTABLISHED** | `src/omega_probe_search.om` + Python leakage check |
| **O-4..O-5** | Exact rational & ordered-ring ($\supseteq \mathbb{R}, \mathbb{Q}$) placement certificates, benchmark verification `(47/50, 0), 1/50`, R3 Controls C1–C3 (including universal `full_turn_eq_semicircle_split`), and 5 broken-model negative controls | **OMEGA-ESTABLISHED** | `src/omega_benchmark_and_controls.om` + Lean 4 (`0 sorry`, `0 native_decide`) + Python |

---

## 4. Directory File Map & Single Reproduction Gate

| File | Milestone | Role |
|---|---|---|
| [`DERIVATION.md`](DERIVATION.md) | M1 | Complete continuum derivation (R1–R4), Paper 7 link, Provenance Ledger, and 4D boundary analysis |
| [`README.md`](README.md) | M1 | Plain-English summary, witness/control/provenance tables, file map, and reproduction gate |
| [`src/omega_probe_search.om`](src/omega_probe_search.om) | M2 | Pure seeded `OM-2` dyadic probe search (zero benchmark leakage, `omega-inspector --strict` CLEAN) |
| [`src/omega_benchmark_and_controls.om`](src/omega_benchmark_and_controls.om) | M2 | Pure seeded `OM-2` verifier for `(0.94, 0), 0.02`, R3 controls C1–C3, and runtime negative controls |
| [`proofs/Ym2dContinuationLaw.lean`](proofs/Ym2dContinuationLaw.lean) | M3 | Standalone zero-Mathlib Lean 4 proofs (`0 sorry`, `0 native_decide`, standard core axioms only) |
| [`verify_continuum_exact.py`](verify_continuum_exact.py) | M4 | Zero-leakage source audit, exact `Fraction` oracle, Weyl-quadrature cross-check, and `witness.json` validator |
| [`witness.json`](witness.json) | M4 | Canonical committed witness record (validated, never overwritten, by `verify_all.sh`) |
| [`verify_all.sh`](verify_all.sh) | M4 | Single end-to-end reproduction script |

**Single end-to-end reproduction gate** (run from repository root `/Users/drakestapleton/workspace/omega-principia`):

```sh
sh experiments/ym2d_continuation_tiebreaker/verify_all.sh
```

### Lean 4 Formal Verification Receipt

- lean_version: 4.32.2 (also verified on 4.36.0 with `-DwarningAsError=true`)
- theorem_count: 134
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Quot.sound]
- negative_controls: 5 broken-model refutations refuted/rejected (`neg_ctrl_boundary_crossing_fails`, `neg_ctrl_radius_exceeds_circle`, `neg_ctrl_unguarded_corner_unsound`, `neg_ctrl_zero_coupling_no_separation`, `neg_ctrl_nonabelian_su2_order`)

> **Author & Provenance Note:** M. Drake Stapleton is the sole human author. [`DERIVATION.md`](DERIVATION.md) documents the continuum derivation, exact rational inequalities, Paper 7 integration, explicit Imported vs. Omega-Established provenance ledger, and 4D boundary analysis; end-to-end execution of the pure-`OM-2` binaries (`omega-inspector --strict`), the 134-theorem Lean 4 axiom gate (sorry_count: 0, native_decide_count: 0, axioms: [propext, Quot.sound], 5 broken-model negative controls refuted), and the Python exact-arithmetic/Weyl-quadrature oracle is reproduced by `sh experiments/ym2d_continuation_tiebreaker/verify_all.sh`.
