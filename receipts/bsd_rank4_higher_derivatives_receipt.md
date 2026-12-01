---
audit_metadata:
  date: "2026-12-01"
  repo: "omega-principia"
  component: "OMSC01 Rank-4 BSD Higher-Derivative Collider (Zero-Wolfram Pure OM-2)"
  lean:
    toolchain: "leanprover/lean4:v4.36.0"
    file: "proofs/BsdRank4HigherDerivatives.lean"
    theorems_verified: 24
    sorry_count: 0
    native_decide_count: 0
    axioms: [propext, Classical.choice, Quot.sound]
    broken_model_controls:
      - name: "neg_ctrl_offcurve_point"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_omit_c2_nonsquare_sha"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_impossible_r4_s4_2"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_capsule_1bit_tamper"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_wrong_conductor_omits_2"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
      - name: "neg_ctrl_odd_rank_even_selmer"
        refuted: true
        status: "REFUTED_AS_EXPECTED"
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  broken_model_controls:
    - name: "neg_ctrl_offcurve_point"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_omit_c2_nonsquare_sha"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_impossible_r4_s4_2"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_capsule_1bit_tamper"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_wrong_conductor_omits_2"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
    - name: "neg_ctrl_odd_rank_even_selmer"
      refuted: true
      status: "REFUTED_AS_EXPECTED"
---

# Verification Receipt — Paper #56: The Pure-Omega Rank-4 BSD Higher-Derivative Collider

- **Author:** M. Drake Stapleton (ORCID `0009-0002-6890-7111`, sole human author; AI tooling disclosed)
- **Live Zenodo DOI:** `10.5281/zenodo.24712665` (https://zenodo.org/records/24712665 — HTTP `200`, Zenodo-only)
- **Date:** 2026-12-01
- **Stack Purity:** `100%` pure seeded `OM-2` (zero Wolfram, zero C, zero `gcc`, zero `libc`, zero `libm`, zero Python, zero CUDA, zero `nvidia.ko`)

## 1. Live Built-in Oracles (`146/146` PASS, `0` Mismatches)

| Oracle | Checks | Mismatches | Bound / Scope |
|---|---|---|---|
| `G_r(x)` ($r=1..4$) power series vs. 96-pt GL quadrature | `16` | `0` | `x in {1.5, 2.0, 2.5, 3.0}`, `max_err < 1e-12` (exact $\pi^4/160$ for $G_4$) |
| ODE 3rd-order Taylor table vs. direct GL quadrature | `16` | `0` | `8` points in `[2.13, 21.10]`, `max_err = 4e-12` |
| Cornacchia $p=a^2+b^2$ vs. direct $\mathbb{F}_p$ $a_p(E_1)$ | `94` | `0` | All primes $3 \le p < 500$ |
| `234446a1` Weierstrass invariants & 4 gens + 6 sums | `13` | `0` | $c_4^3-c_6^2=1728\Delta$, $117{,}223$ prime, $a_2=-1$, $\gcd(\#E(\mathbb{F}_3),\#E(\mathbb{F}_5))=1$, 10 pts |
| Dokchitser $t$-invariance ($t=1.0$ vs. $t=1.25$) | `5` | `0` | Cremona `11a1`, `37a1`, `389a1`, `5077a1`, `234446a1` |
| Congruent-number witnesses (`D=29,274` $t=1.15$, `D=1,513`) | `2` | `0` | `D=29,274` rank 4 (`338.949397`), `D=1,513` rank 2 (`35.092947`) |

## 2. Complete Cremona Rank `0..4` Strong-BSD Ladder (`5/5` Exact `1.000000`)

| Curve | Rank $r$ | Conductor $N$ | $w$ | $\prod c_p$ | $|E_{\mathrm{tors}}|$ | $\Omega(E)$ | $\operatorname{Reg}(E)$ | $L^{(r)}(E,1)/r!$ | $|\mathrm{Sha}|_{\mathrm{an}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `11a1` | `0` | `11` | `+1` | `5` | `5` | `1.269209` | `1.000000` | `0.253842` | `1.000000` |
| `37a1` | `1` | `37` | `-1` | `1` | `1` | `5.986917` | `0.051111` | `0.306000` | `1.000000` |
| `389a1` | `2` | `389` | `+1` | `1` | `1` | `4.980425` | `0.152460` | `0.759317` | `1.000000` |
| `5077a1` | `3` | `5,077` | `-1` | `1` | `1` | `4.151688` | `0.417144` | `1.731850` | `1.000000` |
| `234446a1` | `4` | `234,446` | `+1` | `2` | `1` | `2.972672` | `1.504345` | `8.943847` | `1.000000` |

- On `234446a1` ($n \le 3{,}200$): `L(E,1) = 0.000000`, `L''(E,1)/2! = -0.000000`, `L^(4)(E,1)/4! = 8.943847` (`t = 1.00` and `t = 1.25`).
- Exact $I_2$ non-identity component doubling reduction at $p=2$ ($\gcd(u(4,1), v(4,1)) = \gcd(644, 100) = 4$) recovers exact canonical heights on all 4 generators and all 6 pairwise sums.

## 3. Exhaustive Congruent-Number $E_D$ Rank-2 vs. Rank-4 Separation

- **Portable Engine (`D <= 30,000`, `src/omsci_bsd_rank4_higher_derivatives.om`):**
  - `18,242` square-free $D$, `1,219` with $w=+1, T(D)=0$, `42` with $s_2 \ge 4$.
  - Separated into **`41` exact rank-2** (all 41 proving $4 \mid |\mathrm{Sha}(E_D)|$, including `D = 1,513 = 17 * 89` with `L''/2! = 35.092947`) and **`1` unique rank-4 congruent number**: `D = 29,274 = 2 * 3 * 7 * 17 * 41` (`L0 = 0.000000`, `L''/2! = 0.000000`, `L^(4)/4! = 338.949397` at both `t = 1.00` and `t = 1.15`). `selmer_err = 0`.
- **20-Core Grace ARMv9 Deep Sweep (`D <= 50,000`, `src/omsci_bsd_rank4_higher_derivatives_20core.om`, `251 ms`):**
  - `30,401` square-free $D$, `1,958` with $w=+1, T(D)=0$, `90` with $s_2 \ge 4$ (`N_LIM = 550,000`).
  - Separated into **`87` exact rank-2** (all 87 proving $4 \mid |\mathrm{Sha}(E_D)|$, with fail-closed positivity `L''/2! > 0.005`) and **`3` exact rank-4 congruent numbers** (all 3 certified Dokchitser $t$-invariant at `t = 1.00` vs. `t = 1.15` to 6 decimal places):
    - `D = 29,274 = 2 * 3 * 7 * 17 * 41`: `L0 = 0.000000`, `L''/2! = 0.000000`, `L^(4)/4! = 338.949397`, `L4_t115 = 338.949397`
    - `D = 46,274 = 2 * 17 * 1361`: `L0 = 0.000000`, `L''/2! = 0.000000`, `L^(4)/4! = 361.957123`, `L4_t115 = 361.957123`
    - `D = 46,754 = 2 * 97 * 241`: `L0 = 0.000000`, `L''/2! = 0.000000`, `L^(4)/4! = 351.211142`, `L4_t115 = 351.211142`
  - `selmer_err = 0` (`r_an <= s_2` and `r_an == s_2 (mod 2)` across 90/90 curves).

## 4. Formal Lean 4.36.0 Verification (`proofs/BsdRank4HigherDerivatives.lean`)

- **Result:** `24/24` theorems PASS (`0` errors, `0` warnings, `0 sorry`, `0 native_decide`).
- **Axioms:** `#print axioms` on all `24/24` theorems: `[propext, Classical.choice, Quot.sound]` (zero custom axioms, `0 sorry`, `0 native_decide`).
- **Broken-Model Negative Controls (`6/6`):**
  - `neg_ctrl_offcurve_point` (`(4, 4)` rejected on `234446a1`)
  - `neg_ctrl_omit_c2_nonsquare_sha` (`¬ isPerfectSquare 2`)
  - `neg_ctrl_impossible_r4_s4_2` (`¬ selmerRankValid 4 2 s2`)
  - `neg_ctrl_capsule_1bit_tamper` (`¬ capsuleFrameValid (digest ^^^ 1) digest`)
  - `neg_ctrl_wrong_conductor_omits_2` (`¬ multiplicativeP2ConductorValid 1 (-1) 0 (-79) 289 117223`)
  - `neg_ctrl_odd_rank_even_selmer` (`¬ selmerRankValid 3 4 4`)

## 5. 3-Node Bit-Identical 672-Byte `OMSC01` Capsule & Runtime Negative Controls

- **Capsule:** `paper/bsd_rank4_higher_derivatives.omp` (`672` bytes)
- **`omh08_x0`:** `0x9d876f1159f0c364`
- **`root_digest`:** `0x736e7a69b4a6471c`
- **SHA-256 (3-Node Bit-Identical):**
  - Apple Silicon macOS (`Darwin/arm64`): `a148415d5163eead3c547387524ae49ccbe4d74a00ea89ff02fd7d2434dd32a2`
  - DGX Spark (`Linux/aarch64`): `a148415d5163eead3c547387524ae49ccbe4d74a00ea89ff02fd7d2434dd32a2`
  - Raspberry Pi 5 `hub` (`Linux/aarch64`): `a148415d5163eead3c547387524ae49ccbe4d74a00ea89ff02fd7d2434dd32a2`
- **Runtime Negative Controls (`6/6` PASS):**
  1. 1-bit capsule tamper -> `rc=61`
  2. Off-curve point `(4, 4)` -> rejected (`0`)
  3. Omitting `c_2 = 2` -> non-square `sha_err = 2.000000` rejected
  4. Wrong conductor `N = 117,223` -> breaks Dokchitser $t$-invariance (`diff = 0.012540`)
  5. Impossible `r_an = 4, s_2 = 2` -> rejected (`0`)
  6. Lean `sorry = 1` injected into Stage 8 -> `rc=64`
- **Typesetting:** `tectonic` builds `paper/bsd_rank4_higher_derivatives.pdf` with `0` overfull hboxes.
- **GPU Scope:** Pure CPU (`OM-2` Apple Silicon + 20-core Grace ARMv9 + Pi 5); GPU kernels `NOT_RUN` (not used in this paper).
