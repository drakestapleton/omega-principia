# Audit Remediation & Scope Disposition for GitHub PRs #1 and #2

- **Date:** `2026-12-09`
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`)
- **Repository:** `drakestapleton/omega-principia`
- **Baseline Audited:** Papers `#392, #404, #414, #415, #417` (PR `#1`, branch `claude/peaceful-planck-977oah`) and commit `491df164` (PR `#2`, branch `claude/awesome-rubin-bsyoth`)
- **Current `main` Reference:** `f481af0e` (Paper `#577`, Owl Library `571/571`, `12/12` CI Literal Audit Gate)

This document records my point-by-point technical disposition and verified remediation status for every finding raised in GitHub PR `#1` and PR `#2`. I appreciate both adversarial audits; they identified real engineering and provenance gaps at `491df164` that I have since fixed in CI and code, while also confirming where scope boundaries must remain explicit.

---

## 1. Disposition of PR #1 (`Independent adversarial audit of the Yang–Mills mass-gap programme`)

PR `#1` explicitly notes in its description: *"Draft: for review, not for merge without it."* Its substantive findings and my disposition:

| Finding in PR `#1` | Disposition | Verified Evidence on `main` |
|---|---|---|
| **No Clay continuum mass gap is established** | **Agreed & preserved** | Explicit scope notices remain in `README.md`, `docs/ERRATA_GLUEBALL_PROVENANCE_2026-12-08.md`, and all Yang–Mills manuscripts (`#525–#577`). Nothing in this repository claims a solved Clay Millennium continuum mass gap. |
| **Paper `#392` (`β ≤ 0.451`) is a genuine unconditional full-Hilbert-space spectral gap theorem uniform in volume** | **Confirmed & extended** | Extended the unconditional full-Hilbert-space operator-norm IR mass gap in Lean 4 + Mathlib from `β ≤ 0.451` to **`β ≤ 1.1215`** (`1.0905` op-norm / `0.6695` Balaban), compressing the UV/IR canyon to `[1.1215, 15]` (`< 13.38×`) in Paper `#573` Wave 9 (`9eab4db2`, Zenodo `10.5281/zenodo.25010186`). |
| **One-step single-plaquette contraction (`#404`) carries no full-space gap guarantee; `#404` `FeasibleSysB` conditionality & `#414` unlinked recursion** | **Agreed** | One-step plaquette ratios do not establish a full-Hilbert-space spectral gap (as PR `#1`'s `Z_3` and free-photon examples illustrate). Subsequent work moved to full operator-norm Schur/Knabe bounds (`#525`, `#566`, `#573`), blind 3-grid 4D `SU(3)` GEVP continuum tests (`#574`, `ac902a8c`), preregistered `N = 26,000` Path 1 (`#575`, `f08a9b6d`), degree-40 Chebyshev majorant & chessboard obstruction (`#576`, `0e74ef8d`), and 1/16-density Stride-2 OS block-chessboard (`#577`, `f481af0e`). |

---

## 2. Disposition of PR #2 (`Audit: SU(3) Yang–Mills programme at 491df164`)

| # | Finding at `491df164` | Status on `main` | Concrete Remediation & Honest Scope Boundary |
|---|---|---|---|
| **1** | **No Clay result** | **Agreed** | Scope remains explicitly finite-model / lattice / conditional-continuum; zero Clay proof is claimed. |
| **2** | **Real engines work (`su3_glueball_corr.om` matches Wilson plaquettes to `< 0.2%` at `L=8`, `β=5.7, 6.0, 6.2`)** | **Confirmed & hardened** | Hardened in `2963a5fa` with automated negative controls (`haar_beta0`, `tiny_noise`, `unthermalized`), raw logs, and `docs/ERRATA_GLUEBALL_PROVENANCE_2026-12-08.md`. |
| **3** | **Literal-only capsules (`36/83` at `491df164`) & mutation pass on `omsci_su3_glueball_mass_canyon.om`** | **Fixed for all active YM capsules (`12/12` CI gate); legacy scope classified** | Built pure-`OM-2` fail-closed `src/omsci_literal_audit_gate.om` and enforced it in `.github/workflows/omp-witness-x86.yml`. All **`12/12`** active Yang–Mills capsules (`ee58a211`, `d371b684`, `9eab4db2`, `ac902a8c`, `f08a9b6d`, `0e74ef8d`, `f481af0e`) parse raw logs + verify SHA-256 digests with mutation negative controls, and CI explicitly asserts that the legacy stub `src/omsci_su3_glueball_mass_canyon.om` fails with **`rc = 5`**. **Historical Scope Boundary:** Pre-Wave-1 literal-only capsules from prior to `ee58a211` remain in git history strictly as **historical archival records superseded by the `12/12` live-parsed CI-gated capsules** and must not be cited as raw-log-verified capsules. |
| **4** | **No recorded runs behind capsules (no logs, seeds, hashes)** | **Fixed across all post-audit runs** | Every post-audit experiment ships verbatim raw logs, seeds, and `SHA256SUMS.txt` (`experiments/audit_glueball_errata/raw_logs/`, `experiments/su3_4d_phys_matched_gevp/raw_logs/`, Grid 3 `L=24 β=6.2662`, Path 1 `N=26,000`, Deg-40 majorant, Stride-2 OS). |
| **5** | **Pinned `x86_64` `omc` (`bb1f6ccb`) failed `59/60` YM engines (`error 12`)** | **Fixed (`59/59` CI-verified)** | Synced canonical 3-platform `omc` (`dbc6fed8c`) in `bc57175b` + `7465905f` (`TOOLCHAIN_PIN.sha256` & `docs/TOOLCHAIN_SYNC_RUNBOOK.md`). `.github/workflows/omp-witness-x86.yml` now compiles and hash-verifies all **`59/59`** `x86_64` YM engines on every push to `main`. |
| **6** | **Lean "mass gap" scope & missing local module imports (`55` files at `491df164`)** | **Measured & documented honestly** | Audited at `f481af0e`: `proofs/*.lean` contains **`721` files** (`707` zero-Mathlib standalone, `14` Mathlib/Std-importing, **`0` missing local module imports**). Across all `1,283` `.lean` files in the full repository (including `experiments/**`), `1,242` are zero-Mathlib standalone, `41` import Mathlib/Std, and **`19` files under `experiments/`** still reference external Lake/chunk helper modules from the Spark Lean 4.36.0 + Mathlib4 workspace (down from `55` at `491df164`). All active Wave 1–9 and `#573–#577` proofs verify on Spark Lean 4.36.0 with `0 sorry`, `0 native_decide`, `#print axioms`: `axioms: [propext, Classical.choice, Quot.sound]` (with zero-Mathlib theorems strictly `[]` or `[propext, Quot.sound]`), and broken-model negative controls. |

---

## 3. Verified CI-Gated Live-Parsed Yang–Mills Capsules (`12/12`)

Enforced on every push to `main` in `.github/workflows/omp-witness-x86.yml` via `src/omsci_literal_audit_gate.om`:

1. `src/omsci_su3_temporal_plaq_cube_knabe_opnorm.om`
2. `src/omsci_su3_balaban_sub18_fp_closure.om`
3. `src/omsci_su3_continuum_os_mass_gap_bridge.om`
4. `src/omsci_su3_centered_schur_ir_opnorm.om`
5. `src/omsci_su3_sub18_clique24_cb4_uv.om`
6. `src/omsci_su3_sub17_quartic_chain_fiber_uv.om`
7. `src/omsci_su3_gb10_dual_cliff_1pflop_gpu.om`
8. `src/omsci_su3_wave9_canyon_closure.om`
9. `src/omsci_su3_3grid_phys_matched_gevp_continuum.om`
10. `src/omsci_su3_path1_b600_L16_26k_prereg.om`
11. `src/omsci_su3_beta6_chebyshev_chessboard_obstruction.om`
12. `src/omsci_su3_os2_stride2_beta6_breakthrough.om`

Negative control enforced in the same CI job: `src/omsci_su3_glueball_mass_canyon.om` is rejected with exit code `5`.
