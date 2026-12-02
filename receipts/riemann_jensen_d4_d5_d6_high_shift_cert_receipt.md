# Verification Receipt — `riemann_jensen_d4_d5_d6_high_shift_cert`

- **Title:** Outward-Rounded Formal Certification of High-Degree ($d=4,5,6$) and High-Shift ($n \le 512$) Riemann Jensen Polynomial Hyperbolicity in Pure OM-2 and Lean 4
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`)
- **Date:** 2026-12-01
- **Compute Mode:** `CPU_ONLY_PURE_OM2` (honest CPU-only pure seeded `OM-2` + standalone Lean 4.36.0; zero Wolfram; zero decoupled GPU GEMM claims)
- **Strict Scope Statement:** Certifies finite-degree ($d=2,3,4,5,6$), finite-shift ($n \le 512$) outward-rounded interval hyperbolicity across `1,797` GORZ-rescaled Riemann Jensen polynomials, exact asymptotic Hermite Sylvester minors ($H_4, H_5, H_6$), and 64-order Li positivity ($\lambda_1 \dots \lambda_{64}$). Does **not** solve the Riemann Hypothesis (which remains open).

## Lean 4.36.0 Formal Proof Audit (`proofs/RiemannJensenHighDegreeLaw.lean`)
- **Compiler:** Lean 4.36.0 on DGX Spark (`~/.elan/bin/lean`, standalone zero-Mathlib)
- **Theorems:** `32` (`24` positive + `8` `neg_ctrl_*` broken-model controls)
- `sorry_count: 0`
- `native_decide_count: 0`
- `axioms: [propext, Classical.choice, Quot.sound]`
- **Broken-Model Negative Controls (`8/8 PASS`):**
  1. `neg_ctrl_complex_quartic_s2_negative` — $(x^2+1)^2$ violates $s_2 \ge 0$ ($s_2 = -4 < 0$)
  2. `neg_ctrl_complex_quartic_distinct_roots` — $(x^2+1)(x^2+4)$ violates $s_2 \ge 0$ ($s_2 = -10 < 0$)
  3. `neg_ctrl_complex_quintic_fails_spd` — $x(x^2+1)^2$ violates $5 \times 5$ Hermite SPD ($s_2 = -4 < 0$)
  4. `neg_ctrl_complex_sextic_fails_spd` — $(x^2+1)^3$ violates $6 \times 6$ Hermite SPD ($s_2 = -6 < 0$)
  5. `neg_ctrl_turan_ratio_gt_one_fails` — $R = 1.01 > 1$ violates Turán inequality
  6. `neg_ctrl_offline_pair_li_n2` — off-critical-line zero pair $\{1/4, 3/4\}$ yields $9\lambda_2 = -64 < 0$
  7. `neg_ctrl_offline_pair_li_n8` — off-critical-line zero pair $\{1/4, 3/4\}$ yields $6561\lambda_8 = -25558656 < 0$
  8. `neg_ctrl_inverted_interval_breaks_positivity` — inverted interval $[5, 3]$ cannot certify positivity
- **Evidence Log:** `experiments/riemann_jensen_d4_d5_d6_high_shift_cert/spark_lean436_axioms.txt`

## Pure-`OM-2` 1,797-Polynomial Outward-Rounded Interval Cholesky Sweep
- **Source:** `src/omsci_riemann_jensen_d456_sweep.om`
- **`omega-inspector scan --strict`:** `CLEAN` (`functions=28`, `max_regs=12`, `reg_over=0`)
- **Result (`experiments/riemann_jensen_d4_d5_d6_high_shift_cert/spark_1797_interval_sweep.txt`):**
  - `d=2` (`n=0..512`): `513/513` certified, `min_cholesky_pivot_lo_1e8 = 200000000`
  - `d=3` (`n=0..512`): `513/513` certified, `min_cholesky_pivot_lo_1e8 = 300000000`
  - `d=4` (`n=0..512`): `513/513` certified, `min_cholesky_pivot_lo_1e8 = 400000000`
  - `d=5` (`n=0..128`): `129/129` certified, `min_cholesky_pivot_lo_1e8 = 500000000`
  - `d=6` (`n=0..128`): `129/129` certified, `min_cholesky_pivot_lo_1e8 = 600000000`
  - **`total_polynomials_certified = 1797`** (`PASS`, zero floats, zero C, zero libc)

## 3-Node Bit-Exact `OMSC01` Capsule Parity
- **Verifier:** `src/omsci_riemann_jensen_d456.om` (`omega-inspector scan --strict`: `CLEAN`, `reg_over=0`)
- **Capsule:** `paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp` (`672` bytes)
- **`omega-inspector verify-capsule`:** `rc=0`, `verdict: PASS`
- **`omh08_x0`:** `0x648530e8981533ad`
- **`root_digest`:** `0x3aae5bf1395ef3d0`
- **Runtime Controls:** 1-bit tamper `rc=61 PASS`, Lean `sorry` injected `rc=64 PASS`, complex sextic Cholesky rejection `PASS`
- **3-Node SHA-256 (`experiments/riemann_jensen_d4_d5_d6_high_shift_cert/three_node_om2_parity.txt`):**
  - MacBook (`Darwin/arm64`): `3f384d074fe87d7ba009732926bb634e60deab3aaf0de4a8242810ea2a7b2941`
  - DGX Spark (`Linux/aarch64`): `3f384d074fe87d7ba009732926bb634e60deab3aaf0de4a8242810ea2a7b2941`
  - Raspberry Pi 5 `hub` (`Linux/aarch64`): `3f384d074fe87d7ba009732926bb634e60deab3aaf0de4a8242810ea2a7b2941`

## Fail-Closed Publisher & Typesetting Audit
- **Publisher:** `src/omsci_riemann_jensen_d456_publish.om` (`omega-inspector scan --strict`: `CLEAN`, `reg_over=0`)
- **1-Bit Tamper Rejection:** `rc=61 PASS`
- **Voice Check:** Sole-author first-person singular (`I`/`my`/`me`), `0` plural pronouns (`we`/`our`/`us`/`ourselves`)
- **Tectonic PDF:** `paper/riemann_jensen_d4_d5_d6_high_shift_cert.pdf` (`102,041` bytes), **`OVERFULL_HBOX: 0`**
- **Metadata:** `paper/riemann_jensen_d4_d5_d6_high_shift_cert.zenodo.json` (valid JSON), `paper/riemann_jensen_d4_d5_d6_high_shift_cert.cff`
