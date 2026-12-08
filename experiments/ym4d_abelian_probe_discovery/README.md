# 4D Massive Abelian ($F_{12}$) Continuum Probe Discovery & Blind Held-Out GEVP

## What This Unlocks

Think of trying to detect a distant radio station while standing next to a loud amplifier whose high-frequency hiss fades away after a few feet. If a fixed filter cancels the fundamental tone and listens only to overtones, the signal drops off twice as fast and disappears early—even though both filters have identical average volume at the source.

This experiment gives pure seeded Omega (`OM-2`) a lattice-free four-dimensional quantum field ($m=1$ massive Proca magnetic component $F_{12}$) with zero shape or formula labels exposed to its discovery engine, and proves three things:
1. **Exact continuum port:** Pure `OM-2` reproduces the 1D continuum momentum integral across all 14 probes with zero spacetime lattice, jumping cleanly from the overtone-only start probe `X^4 - 6X^2 + 3` (`5.457 / 4.952 / 4.550 → 4`) to `X^2 - 1` (`2.728 / 2.476 / 2.275 → 2`).
2. **True blind held-out discovery:** Given only noisy correlator measurements on short distances `t ∈ {1, 2, 3}`, Omega selects and freezes a probe (both from a discrete 14-probe menu and via a continuous `3×3` GEVP over a non-orthogonal basis containing **no pure `X^2 - 1` vector**) and predicts held-out long-distance decay at `t ∈ {4..9}`.
3. **Formal guardrails:** Standalone `Init`-only Lean 4 proofs (`0 sorry`, `0 native_decide`, standard core axioms only) prove the variational spectral floor, the exact algebraic recovery of `H2` from the non-orthogonal basis, and 5 broken-model negative controls.

## Single Reproduction Command

```sh
sh experiments/ym4d_abelian_probe_discovery/verify_all.sh
```

This single script audits both `.om` sources with `omega-inspector scan --strict`, compiles and runs both pure-`OM-2` binaries, verifies all 60 Lean 4 theorems + `#print axioms` coverage, checks static information barriers so blind selectors cannot read ground truth, and cross-checks all outputs against an independent Python Simpson quadrature oracle and `witness.json`.

## Headline Results

### Exact 14-Probe Continuum Benchmark (`omega_proca4d_exact_search.om`)

| Probe | Formula / Definition | $m_{\mathrm{eff}}(4)$ | $m_{\mathrm{eff}}(8)$ | $m_{\mathrm{eff}}(16)$ | Asymptotic | Role |
|---|---|---:|---:|---:|---:|---|
| `P0_H4_start` | $H_4(X) = X^4 - 6X^2 + 3$ | `5.456691` (`5.457`) | `4.952399` (`4.952`) | `4.549696` (`4.550`) | `4` | Starting blindfolded probe |
| `P1_H2_target` | $H_2(X) = X^2 - 1$ | `2.728345` (`2.728`) | `2.476199` (`2.476`) | `2.274848` (`2.275`) | `2` | **Selected** (`ratio_t4 = 0.500000`) |
| `P2_H6` | $H_6(X)$ | `8.185036` | `7.428598` | `6.824544` | `6` | Faster 6-particle sector |
| `P3_X4` .. `P8_X4_m5p99X2` | $X^4 - cX^2$ centered family ($H_2 + H_4$ mix) | `2.728347` .. `3.133363` | `2.476199` .. `2.476214` | `2.274848` | `2` | Slow transition from cancellation at $c \to 6$ |
| `P9_H2_p_0p5H6` | $H_2 + 0.5 H_6$ | `2.728345` | `2.476199` | `2.274848` | `2` | Dominant $H_2$ mixture |
| `P10_exp_m0p5X2` .. `P13_cos_2X` | Centered $e^{-aX^2}$ and $\cos(\omega X)$ probes | `2.728346` .. `2.728351` | `2.476199` | `2.274848` | `2` | Non-polynomial continuum probes |

### Blind Held-Out Discovery (`omega_blind_heldout_discovery.om`)

- **Mode 1 — Discrete 14-probe blind search** (trained on noisy $t \in \{1,2,3\}$, frozen, scored on held-out $t \in \{4,5,8,9\}$, `200` trials per noise tier):
  - `srel = 1e-4`: `200/200` rate-2 hits (`200` exact `H2`), held-out `mean_meff4 = 2.728362`, `mean_meff8 = 2.476193` (`PASS`)
  - `srel = 1e-3`: `200/200` rate-2 hits (`183` exact `H2`), held-out `mean_meff4 = 2.728256`, `mean_meff8 = 2.476198` (`PASS`)
  - `srel = 1e-2`: `200/200` rate-2 hits (`66` exact `H2`), held-out `mean_meff4 = 2.729290`, `mean_meff8 = 2.475315` (`PASS`)
- **Mode 2 — Blind `3×3` GEVP without pure `H2` in basis** (`{H4, X^4 - 4X^2 + 1, H6/6 + H4 + 0.5 H2}`, trained only on noisy $C(1), C(2)$, frozen eigenvector scored on held-out $t \in \{4..9\}$):
  - `srel = 1e-4`: `200/200` valid GEVP solves, `H2` alignment `0.999815`, held-out `mean_meff4 = 2.728345`, `mean_meff6 = 2.578044`, `mean_meff8 = 2.476208` (`PASS`)
  - `srel = 1e-3`: `200/200` valid, alignment `0.981659`, held-out `mean_meff4 = 2.728268`, `mean_meff6 = 2.578190`, `mean_meff8 = 2.476293` (`PASS`)
  - `srel = 1e-2`: `143/200` PD-valid solves, alignment `0.731455`, held-out `mean_meff4 = 2.754272`, `mean_meff6 = 2.583450`, `mean_meff8 = 2.467952` (`PASS`)
- **Adversarial Controls A–D:**
  - `CTRL_A_PURE_NOISE`: `200/200` rejected, `0` false positives (`PASS`)
  - `CTRL_B_H2_FREE`: `200/200` lock onto `H4` (`mean_meff4 = 5.456752`) (`PASS`)
  - `CTRL_C_ADDITIVE_NOISE` (`sigma_abs = 5e-8`): `92/200` naive failures defeated, `200/200` SNR-gated rate-2 recovery (`PASS`)
  - `CTRL_D_BROKEN_NONPOSITIVE`: both broken Hankel and non-PD GEVP inputs rejected (`1/1`, `1/1`, `PASS`)

## Provenance Ledger & 4D SU(3) Boundary

- **Imported (`I-1..I-4`):** Continuum Proca $F_{12}$ propagator, Gaussian Mehler Hermite identity, reflection positivity of the free massive vector theory, and free Fock factorization.
- **Omega-Established (`O-1..O-5`):** Pure `OM-2` quadrature parity (`< 1e-8`), Mode 1 blind held-out recovery (`200/200`), Mode 2 blind `3×3` GEVP synthesis of missing `H2`, zero-leakage static code barrier + Controls A–D, and 60-theorem `Init`-only Lean 4 proofs.
- **Boundary to Interacting 4D SU(3):** Free Proca factorization does not hold in non-Abelian SU(3), while the blind GEVP and reflection-positivity variational machinery transfer directly to arbitrary positive-definite observable bases. Bridging to an interacting continuum SU(3) mass gap still requires the non-perturbative [`SU3ContinuumOSMassGapBridge.lean`](../../proofs/yang_su3_mathlib/SU3ContinuumOSMassGapBridge.lean) uniform-scale (`hScale`) and observable-richness (`hWords`) estimates.

## Lean 4 Formal Verification Receipt

- lean_version: 4.32.2 (also verified on 4.36.0 with `-DwarningAsError=true`)
- file: `proofs/Ym4dAbelianProbeLaw.lean`
- theorem_count: 60
- sorry_count: 0
- native_decide_count: 0
- axioms: [propext, Classical.choice, Quot.sound]
- negative_controls: 5 broken-model refutations refuted/rejected (`neg_ctrl_nonpositive_weight_beats_spectral_floor`, `neg_ctrl_h2_free_subspace_cannot_beat_4`, `neg_ctrl_uncentered_constant_spoils_decay`, `neg_ctrl_odd_parity_breaks_even_floor`, `neg_ctrl_zero_corr_collapse`)

> **Author & Provenance Note:** M. Drake Stapleton is the sole human author. [`DERIVATION.md`](DERIVATION.md) contains the complete continuum derivation, Mehler and GEVP math, Paper 7 integration, Imported vs. Omega-Established ledger, and SU(3) gap analysis; [`witness.json`](witness.json) stores the exact machine-readable output checked by `verify_continuum_4d.py`.
