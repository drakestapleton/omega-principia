# 4D $SU(3)$ `P05` Probe — Self-Contained Reproducibility Package (Test 1)

## What This Bundle Tests (Plain-English Overview)

In 4D $SU(3)$ pure-gauge lattice Yang–Mills theory, measuring the lightest scalar ($0^{++}$) excitation requires suppressing short-distance lattice noise while keeping the correlation signal alive across Euclidean time $\tau$. This self-contained bundle packages the **complete 3-stage `P05` ("P-zero-five") empirical lineage** so any independent machine can verify every claim from scratch with one command:

1. **Stage 1 — Blinded 8-Probe Discovery & Untouched Holdout ($\beta = 5.85, L = 12$):**  
   Tests 8 anonymous spatially smeared Wilson-loop probes (`P00`–`P07`) on a $\beta=0$ Haar negative control (`160` discovery configs) and an interacting $\beta=5.85, L=12$ discovery split (`640` configs), freezes the blinded winner **`P05` (`R=3`, `nApe=10`)**, evaluates it head-to-head against baseline **`P03` (`R=1`, `nApe=6`)** on `640` untouched holdout configs, and then unblinds the probe key.
2. **Stage 2 — Long-Warmup Frozen `P03` vs. `P05` ($\beta = 5.85, L = 12$, `3,200` configs):**  
   Evaluates frozen `P05` against `P03` across `16` independent chains (`M = 200` configs/chain, `nTherm = 150`, `nSep = 3`, `nOr = 2`, 8 HOT / 8 COLD seeds `20267000..20267015`), testing early-time excited-state suppression vs. shared plateau behavior beyond $0.369\ \mathrm{fm}$.
3. **Stage 3 — Physically Matched Finer-Lattice Scaling Check ($\beta = 6.00, L = 16$, `1,920` configs):**  
   Scales the probe radii and APE smearing in physical units ($r_0/a = 5.368$, $a = 0.09314\ \mathrm{fm}$, $L \cdot a = 1.490\ \mathrm{fm}$) across `16` independent chains (`M = 120` configs/chain, seeds `20268000..20268015`), comparing two baselines **`B1` (`P03_R1`, $R=1, \mathrm{nApe}=10$)** and **`B2` (`P03_R2`, $R=2, \mathrm{nApe}=10$)** against **`P5` (`P05_R4`, $R=4, \mathrm{nApe}=17$)**.

**Scope Note:** Reproducing Stages 1–3 confirms that `P05` exhibits a smaller early-time effective decay rate and longer resolution horizon than the baseline probes on these finite lattices while leaving the continuum Yang–Mills mass-gap question explicitly **open**.

---

## Single Rebuild & Verification Command

Copy this directory (`su3_4d_p05_repro_pkg/`) anywhere (including a clean isolated `mktemp -d` environment with zero repository context) and run:

```sh
sh verify_repro.sh
```

What `sh verify_repro.sh` does (strictly bundle-relative, zero pre-built binaries):
1. **Integrity check:** Verifies bundle-root `SHA256SUMS.txt` across every source, input chain log, expected output, and manifest in the package.
2. **Compiler resolution & pin check:** Resolves `omc` via `${OMC:-}` -> `$HOME/.local/bin/omc` -> `$HOME/canon/omega-mv/seed/out/omc` -> `command -v omc` (or downloads the pinned `dbc6fed8c` release tarball from `https://interplane.io/omega/downloads` and checks both tarball + binary against `TOOLCHAIN_PIN.sha256`). Requires the resolved `omc` SHA-256 to match the verified allowlist.
3. **Fresh source build:** Compiles all 7 pure seeded `OM-2` sources from `src/` into `build/`.
4. **Engine self-tests:** Runs `self-test` on all 3 compiled engines (link unitarity, spatial APE gauge invariance, exact $\le 10^{-14}$ temporal locality, and Haar $\beta=0$ plaquette control).
5. **Full Stage 1–3 replay & byte-exact diff:** Replays all 3 stages from `inputs/` into `build/out/` and asserts `diff -u` = `0` bytes against every reference output in `expected/` (never modifying `expected/`).

*(To isolate generated binaries/outputs in a separate directory, pass `--workdir /path/to/workdir`; otherwise `build/` is used inside the copied bundle.)*

---

## Pinned Code Versions & Compiler Allowlist

All sources in `src/` and logs in `inputs/`/`expected/` are copied verbatim from `omega-principia` `main` (HEAD `5d89b98e9fd4a2069c945e5f45be7f25cd124256`):

- **Stage 1 commit:** `ce1634a55248f27b9304ef8e7b10c45d64dfb2e4` (`src/su3_multiprobe_{time_sep,select,eval}.om`)
- **Stage 2 commit:** `dc09e2c37b49aa465bc408a96d6436c8994fd3dc` (`src/su3_frozen_p03_p05{,_analyze}.om`)
- **Stage 3 commit:** `5914b2336911c8b85c4bdaf9138c96b2b51785c3` (`src/su3_b600_L16_{matched,analyze}.om`)

Verified `omc` SHA-256 allowlist (enforced by `verify_repro.sh` and recorded in `TOOLCHAIN_PIN.sha256` / `PINNED_VERSIONS.txt`):
- `dbc6fed8c` Linux AArch64: `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173`
- `dbc6fed8c` macOS ARM64: `abff506006ed4b6f92312f9bcfbac644f2ba6ef9da1053ec012693a7f440377c`
- `dbc6fed8c` Linux x86_64: `3b145ba1d8a82453fec5b542d2ae6ed8faf744eeb1d82cf19b41186249f73fcc`
- `eaa0563de` local verified macOS ARM64 (`omega-mv-macos`): `31e72871859828e19493d7395b9c70ff52e6f318bf1a8739863536d1897e2a72`

---

## Expected Reference Values

### Stage 1 (`expected/haar_b0_L8/discovery_select.txt`, `expected/su3_b585_L12/{discovery_select,holdout_eval_P03_vs_P05}.txt`)
- **Haar $\beta=0, L=8$ negative control (`160` discovery configs):** `P3_spatial=-0.000257 +/- 0.000123`, `SELECTED_PROBE=NONE`, `SELECTOR_VERDICT=NO_PROBE_RESOLVED`.
- **$\beta=5.85, L=12$ blinded discovery (`640` configs):** `P3_spatial=0.575110 +/- 0.000077`, `SELECTED_PROBE=P05`, `discovery_a_m_cosh_0_2=0.929920 +/- 0.031440`, `SELECTOR_VERDICT=CANDIDATE_FROZEN` (freeze SHA-256 `b8b1d8c8dc82c557bed7f849094f70a0f10d69e32c8f969f5612d2e849669a4f`).
- **$\beta=5.85, L=12$ untouched holdout (`640` configs, `P03` vs `P05`):**
  - `RESOLVED_TAU_MAX baseline=4 candidate=3 shared=3`
  - `fit_[0..3]`: `delta_m(B-C)=0.164717 +/- 0.024853`, `z_paired=6.6276`, `CI95=[0.105949, 0.223486]`
  - `fit_[1..3]`: `delta_m(B-C)=0.031672 +/- 0.050113`, `z_paired=0.6320`, `CI95=[-0.086827, 0.150172]`
  - `SIGNAL_VERDICT=SIGNAL_STRENGTH_IMPROVED`, `DECAY_VERDICT=EXCITED_SUPPRESSED_SLOWER_FULL_WINDOW_SAME_PLATEAU`

### Stage 2 (`expected/b585_L12/summary_16x200.txt`, `3,200` configs)
- `P3_spatial=0.575182 +/- 0.000037`, `HOT_VS_COLD z=0.156819`, `RESOLVED_TAU_MAX P03=4 P05=4 shared=4`
- `step_0->1`: `delta_m=0.168117 +/- 0.004997` (`z=33.6448`)
- `step_1->2`: `delta_m=0.063871 +/- 0.022587` (`z=2.8278`)
- `fit_[1..3]`: `delta_m=0.054381 +/- 0.027550` (`z=1.9739`, `CI95=[-0.004341, 0.113104]`)
- `fit_[2..4]`: `delta_m=0.014229 +/- 0.043958` (`z=0.3237`)
- `DECISIVE_VERDICT=EARLY_ADVANTAGE_SHARED_PLATEAU_BEYOND_0369FM`

### Stage 3 (`expected/b600_L16/summary_b600_16x120.txt`, `1,920` configs — Primary Finer-Lattice Target)
- **Ensemble & audit:** `P3_spatial=0.593671 +/- 0.000018`, `HOT_VS_COLD z=0.806948`, `THERM_AUDIT pass_z3=16/16 max_therm_z=1.0372 mean_lag1_rho1=0.0926 max_unit_err=0.000000`
- **Resolution horizon (`SNR >= 2.0`):** `RESOLVED_TAU_MAX B1=4 B2=4 P5=5` (at $\tau=5 \approx 0.466\ \mathrm{fm}$, `SNR_B1=1.5729`, `SNR_B2=1.7763`, `SNR_P5=2.0344`; at $\tau \ge 6$, all `< 0.8`)
- **Early window `fit_[1..3]` (`0.093–0.279 fm`):**
  - `B1 vs P5`: `a*m_B1=0.8302 +/- 0.0420`, `a*m_P5=0.7261 +/- 0.0312`, `delta_am=+0.1040 +/- 0.0232`, `z_pair=4.4796`, `CI95=[0.0545, 0.1535]`, `r0*d_m=0.5584`, `r0_CI=[0.2927, 0.8241]`
  - `B2 vs P5`: `a*m_B2=0.8199 +/- 0.0403`, `a*m_P5=0.7261 +/- 0.0312`, `delta_am=+0.0937 +/- 0.0230`, `z_pair=4.0806`, `CI95=[0.0448, 0.1427]`, `r0*d_m=0.5031`, `r0_CI=[0.2403, 0.7659]`
- **Early sensitivity window `fit_[1..4]` (`0.093–0.373 fm`):**
  - `B1 vs P5`: `delta_am=+0.1026 +/- 0.0270`, `z_pair=3.7933`, `r0_CI=[0.2412, 0.8598]`
  - `B2 vs P5`: `delta_am=+0.0860 +/- 0.0254`, `z_pair=3.3841`, `r0_CI=[0.1709, 0.7526]`
- **Longer-distance window `fit_[3..5]` (`0.279–0.466 fm`):**
  - `B1 vs P5`: `delta_am=+0.0318 +/- 0.1699`, `z_pair=0.1874`, `r0_CI=[-1.7732, 2.1151]`
  - `B2 vs P5`: `delta_am=-0.0235 +/- 0.1026`, `z_pair=-0.2290`, `r0_CI=[-1.3003, 1.0480]`
- **Null control & verdict:** `INDEP_NULL_SUMMARY B1_max_z=1.4663 B2_max_z=1.4431 P5_max_z=0.7590`; `SCALING_VERDICT=EARLY_ADVANTAGE_SURVIVES_FINER_LATTICE_COMPATIBLE_LATER_RATES`

See `TOLERANCES.md` for byte-exact vs. cross-implementation numerical tolerances and engine self-test thresholds.
