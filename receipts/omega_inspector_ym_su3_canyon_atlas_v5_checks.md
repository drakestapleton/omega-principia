# Omega Inspector & Publication Receipt: `ym_su3_canyon_atlas_v5` (Canyon Atlas v5)

- **Date (UTC):** `2026-12-21T03:25:23Z`
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`)
- **Zenodo Live Record:** `https://zenodo.org/records/25470229` (`HTTP/2 200`)
- **DOI:** `10.5281/zenodo.25470229` (concept: `10.5281/zenodo.25470228`)
- **Milestones Synthesized:** `16` completed (`E1..E12`, `E14..E17`; `E13` unassigned).
- **Epistemic Scope:** `clay_solved=0`, `as_to_0_open=1`, `6` strictly separated scopes, `E11/E12` spectral-twin boundary preserved.
- **GPU Scope (E17 reference):** `MICROKERNEL_SASS_PASS` (NVIDIA GB10 SM121, `op=21` `TI_OP_SU3_SD5_SCORE`, `5,520 B` SASS, `384` tiles, `7,680` f32 outputs, `max_abs_error_nano=0`, `XID_DELTA=0`).

## Static Scans (`omega-inspector scan --strict --json`)
| File | Verdict | rc |
|---|---|---|
| `experiments/ym_canyon_atlas_v5/ym_su3_canyon_atlas_v5_cert.om` | `CLEAN` | `0` |
| `src/omsci_ym_su3_canyon_atlas_v5.om` | `CLEAN` | `0` |
| `src/omsci_ym_su3_canyon_atlas_v5_publish.om` | `CLEAN` | `0` |

## Cross-Platform Verification & Proofs
- **Zero-Float Certifier Parity (MacBook ARM64 == Spark AArch64):**
  - Source SHA-256: `ce26e465e9422e08522603c006f2a7774c25cba732165a022232a60eb846dcf2`
  - Stdout SHA-256: `80ad3c153d85543664218a80d3c92e2e06aac70ed0b2cd52e4fb1572ffd36137` (`10/10` runtime negative controls).
- **Overnight Proof Total (`E14..E17`):** `88 + 83 + 93 + 109 = 373` new zero-axiom Evidentia v2 declarations (`+ 418` replayed handoff declarations).
- **Canyon Widths (exact basis-point half-up):**
  - Pre-campaign `[1.45, 28.00]`: `26.55`
  - v4 global (LW) `[1.46, 21.00]`: `19.54` (`-26.40%`)
  - v4 bordered (LW) `[1.46, 19.00]`: `17.54` (`-33.94%`)
  - v5 global (Iwasaki) `[1.46, 16.00]`: `14.54` (`-45.24%` vs `26.55`, `-25.59%` vs v4 global `19.54`, saving `5.00` units)
  - v4 2-step RG (bordered) `[1.46, 14.00]`: `12.54` (`-52.77%`)
- **Evidentia v2 (`OMEV02`, zero axioms, zero Lean):**
  - `proofs/YmSu3CanyonAtlasV5.evp` (`8,714 B`, `f4cd1643d8f0f006ea1e36dc7cdf642d43224f904e13ec84a3a6acf6be14e70f`)
  - `proofs/YmSu3CanyonAtlasV5.omev2` (`97,212 B`, `6148ca353816441c531c1afe7c390a505032305b4ab79d6e701a17b89a906407`, `decls=81`, `profile=1`, `axiom_mask=0`, `slab_merkle_root=20e0e7e94ffba094a48216ea6db11ef9a1f65004318dcef8eeabb990f290b3e7`)
  - Negative controls: `neg1_v5_wider.evp` (`rc=76`), `neg2_clay_solved.evp` (`rc=76`), `neg3_circular.evp` (`rc=74`), 1-byte slab tamper (`rc=74`).
- **OM-4 / OM-3 / Binder:**
  - `proofs/YmSu3CanyonAtlasV5.om4cap` (`1,989 B`, `1d77f358fdf7ce403679e254d265afe5e36034371c83b05803cf19492b325957`, neg controls `rc=74, 73, 76`).
  - `proofs/YmSu3CanyonAtlasV5.om4c` (`128 B`, `44b7477ee6b8176d8b0e12b1471c8041e363d177120cda462b8bb0e957a786b0`, `fnv64=0xcb0fdd908cb138ed`).
  - OM-3: `OM3C_SELFTEST_PASS checks=6/6`.
  - Binder: `ATLAS_V5_OM4_BIND_PASS` (`rc=0`, tamper `rc=61`, extra byte `rc=60`).
- **3-Platform Bit-Exact `OMSC01` Capsule (`672 B`):**
  - `paper/ym_su3_canyon_atlas_v5.omp`: `e46d4edc244722ea79129126b199b94ab7540cc9a8385efaab79f1f69a8dc575` across MacBook ARM64, Spark AArch64, and Spark x86_64 (`qemu-x86_64`).
  - `omh08_x0=0x6063093b8b2339bf`, `root_digest=0x8bdcc61d269f05c7`, `verify-capsule rc=0`, 1-bit tamper `rc=61`.

## Rule 24 Mutation Self-Check
| Mutant | Change | Expected rc | Observed rc | Status |
|---|---|---|---|---|
| `M1_decls` | `d17 = 109 -> 108` | `71` | `71` | `CAUGHT` |
| `M2_v5_width` | `1454 -> 1455` | `73` | `73` | `CAUGHT` |
| `M3_ks_lam` | `e16_lam = 984768627 -> 1000000000` | `74` | `74` | `CAUGHT` |
| `M4_ir_b147` | `r18_147 = 10096 -> 9999` | `75` | `75` | `CAUGHT` |
| `M5_gb10_xid` | `xid_d = 0 -> 1` | `76` | `76` | `CAUGHT` |
| `M6_nc_mask` | `good = 619 -> 618` | `77` | `77` | `CAUGHT` |

## Publication & Lint Gates
- `omsci_paper_lint`: `PAPER_LINT: PASS` (`.tex` and `.zenodo.json`).
- `tectonic`: `2 pages`, `OVERFULL_HBOX=0`, visually inspected both pages.
- `receipt-lint-cli.js`: `0` errors on `.tex`, `.zenodo.json`, and this receipt.
- Live Zenodo HTTP 200 verified across `25449290`, `25449215`, `25469059`, `25469208`, `25469542`, `25470127`, and `25470229`.
