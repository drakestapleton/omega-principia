# Omega Inspector & Publication Receipt: `ym_su3_e17_diff_ape_score_canyon` (E17)

- **Date (UTC):** `2026-12-21T03:18:59Z`
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`)
- **Zenodo Live Record:** `https://zenodo.org/records/25470127` (`HTTP/2 200`)
- **DOI:** `10.5281/zenodo.25470127` (concept: `10.5281/zenodo.25470126`)
- **Epistemic Scope:** `clay_solved=0`, `as_to_0_open=1`, finite `L=4, T=12`, single-time lag `j=1` (`sep=2`).
- **GPU Scope:** `MICROKERNEL_SASS_PASS` (NVIDIA GB10 SM121, `op=21` `TI_OP_SU3_SD5_SCORE`, `384` tiles, `7,680` f32 outputs / `30,720 B` out, `61,440 B` in, `max_reg=43`, `insts=345`, `5,520 B` SASS, `median_64_grids_ns=459989`, `tiles_per_sec=53427364`, `max_abs_error_nano=0`, `stall_mutant=REJECTED`, `output_sha256 == reference_sha256 = 4f2c9c6c26759403d987c854783943df183b06b032209dbd777f1396092fab68`, `XID_BASE=290`, `XID_AFTER=290`, `XID_DELTA=0`).
- **Spark GPU Window:** `20261221T030900Z-498096` (closed cleanly), receipt `/home/drakestapleton/yardsticks/receipts/2026-12-20-ym-e17-su3-sd5.json`.

## Static Scans (`omega-inspector scan --strict --json`)
| File | Verdict | rc |
|---|---|---|
| `experiments/ym_e17_diff_ape_score/ym_su3_e17_sampler.om` | `CLEAN` | `0` |
| `experiments/ym_e17_diff_ape_score/ym_su3_e17_aggregate.om` | `CLEAN` | `0` |
| `experiments/ym_e17_diff_ape_score/ym_su3_e17_diff_ape_score_cert.om` | `CLEAN` | `0` |
| `src/omsci_ym_su3_e17_diff_ape_score_canyon.om` | `CLEAN` | `0` |
| `src/omsci_ym_su3_e17_diff_ape_score_canyon_publish.om` | `CLEAN` | `0` |

## Cross-Platform Verification & Proofs
- **20-Core Grace Sweep (`100` chains, `76,800` slice rows, `0` bad rows, `0` unitarity errors, `max_check=4722e-12`, `0/180` ridge):**
  - Sampler modes: `N=0, X=72, P=73, S=74, Z=0` (`48`-pass Cabibbo-Marinari polar projection, 14-iter 3x3 CG).
  - Zero-leakage discovery (`id=1..10`) vs untouched holdout (`id=11..20`): **9/9** target-coupling pairs (`{A0, APE1, APE2} x {5.50, 5.85, 6.00}`, lag `j=1`) strictly monotonic `Basis A < Basis B < Basis C` on both `rho_corr` and `rho_quad`.
  - Honest nulls: `beta=1.50, 3.00` decay into noise at lag 1; origin-only `A1` noisy at 64 configs; `beta=6.00 A0` has jackknife `SE=4.148 > rho_corr=3.159` (`G_{1,h}=2.47e-6`).
  - Empirical Ward sign `H_minus = B0 - S0p - S0m` (`E[H_m] = -2.76e-4` at `6.00`, `E[H_m Y_+] = -2.34e-6` at `5.85`); bare Ward residual `< 0` at all 5 betas (`-0.0695` to `-0.2092`); `C_emp < beta^2/3` at all 5 betas.
- **Zero-Float Certifier Parity (MacBook ARM64 == Spark AArch64):**
  - Source SHA-256: `81286e63d1a4a3652fcb19ccec75a8e1ecf681c896b1fe4dce50f6d47882ebfb`
  - Stdout SHA-256: `a151628469cc16dca8291110a4358aeca9eafaa4083acd768036e3983744927e` (`10/10` runtime negative controls).
- **Evidentia v2 (`OMEV02`, zero axioms, zero Lean):**
  - `proofs/YmSu3E17DiffApeScoreCanyon.evp` (`11,080 B`, `a5e8a478a4b1374454877ac21b2b1b180f147bcccaa69a063c0c7f34a8e87793`)
  - `proofs/YmSu3E17DiffApeScoreCanyon.omev2` (`110,836 B`, `da6253b87dd686779cf1601b998dcb0de74b9e55ca980c26ed131be754be8216`, `decls=109`, `profile=1`, `axiom_mask=0`, `slab_merkle_root=232c41656ebae3ccdfe4f308c67bef8212b1a8ad40c382b5e0a166b648d3b103`)
  - Negative controls: `neg1_reversed_ape.evp` (`rc=76`), `neg2_clay_solved.evp` (`rc=76`), `neg3_circular.evp` (`rc=74`), 1-byte slab tamper (`rc=74`).
- **OM-4 / OM-3 / Binder:**
  - `proofs/YmSu3E17DiffApeScoreCanyon.om4cap` (`2,091 B`, `a3874fb049eafce28b0c4be26e6573381f415d1bcb9e60285d5641c37b627b7e`, neg controls `rc=74, 73, 76`).
  - `proofs/YmSu3E17DiffApeScoreCanyon.om4c` (`128 B`, `5636ec92948452643def3c67fe9b043f0e2e2bcacde682990294eeb74197ed70`, `fnv64=0x4641fdcd5f3a1ce8`).
  - OM-3: `OM3C_SELFTEST_PASS checks=6/6`.
  - Binder: `E17_OM4_BIND_PASS` (`rc=0`, tamper `rc=61`, extra byte `rc=60`).
- **3-Platform Bit-Exact `OMSC01` Capsule (`672 B`):**
  - `paper/ym_su3_e17_diff_ape_score_canyon.omp`: `3922b8084dd439a2b628f800d1abcd1b1024705dc7fc1d4f2087154e03172eae` across MacBook ARM64, Spark AArch64, and Spark x86_64 (`qemu-x86_64`).
  - `omh08_x0=0xecb563639c6230f2`, `root_digest=0x1cbe4af3059445e7`, `verify-capsule rc=0`, 1-bit tamper `rc=61`.

## Rule 24 Mutation Self-Check
| Mutant | Change | Expected rc | Observed rc | Status |
|---|---|---|---|---|
| `M1_mono` | Break `5500 A0` `qc` (`2358818 -> 2100000`) | `71` | `71` | `CAUGHT` |
| `M2_gb10_xid` | Set `xidDelta = 1` in `checkGb10` | `73` | `73` | `CAUGHT` |
| `M3_sigma_den` | Corrupt `69984 -> 69985` in `sigmaBeta1e12` | `72` | `72` | `CAUGHT` |
| `M4_noise_overclaim` | Lower `se60` (`4147940 -> 1000`) | `74` | `74` | `CAUGHT` |
| `M5_nc_wres` | Flip `wr` positive (`-69529394423 -> 1`) | `75` | `75` | `CAUGHT` |
| `M6_gb10_sass` | Lower `sassBytes` (`5520 -> 512`) | `73` | `73` | `CAUGHT` |

## Publication & Lint Gates
- `omsci_paper_lint`: `PAPER_LINT: PASS` (`.tex` and `.zenodo.json`).
- `tectonic`: `2 pages`, `OVERFULL_HBOX=0`, visually inspected both pages.
- `receipt-lint-cli.js`: `0` errors on `.tex`, `.zenodo.json`, and this receipt.
- `publish_bundle.sh --verify-proof`: `OMEV02_KERNEL_V2_PASS`.
- Live Zenodo download audit: verified via `curl`, `SHA256SUMS.txt` OK, `BIT_EXACT`, `evidentia_kernel_v2`, and `omega-inspector verify-capsule`.
