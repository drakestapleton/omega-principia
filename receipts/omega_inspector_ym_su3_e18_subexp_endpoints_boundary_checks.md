# Omega Inspector & Publication Receipt: `ym_su3_e18_subexp_endpoints_boundary` (E18)

- **Date (UTC):** `2026-12-21T13:32:42Z`
- **Author:** M. Drake Stapleton (`ORCID: 0009-0002-6890-7111`)
- **Zenodo Live Record:** `https://zenodo.org/records/25490691` (`HTTP/2 200`)
- **DOI:** `10.5281/zenodo.25490691` (concept: `10.5281/zenodo.25490690`)
- **Epistemic Scope:** `CPU_ONLY`, `e14_open=1`, `clay_solved=0`, `as_to_0_open=1`.

## Static Scans (`omega-inspector scan --strict --json`)
| File | Verdict | rc |
|---|---|---|
| `experiments/ym_e18_subexp_endpoints/ym_su3_e18_subexp_endpoints_cert.om` | `CLEAN` | `0` |
| `src/omsci_ym_su3_e18_subexp_endpoints_boundary.om` | `CLEAN` | `0` |
| `src/omsci_ym_su3_e18_subexp_endpoints_boundary_publish.om` | `CLEAN` | `0` |

## Independent Handoff Replay
- `YM-Collider-E14-endpoints-20261220/SHA256SUMS`: `147/147 OK`.
- Apple Silicon ARM64 recompile & run (`decay`, `harmonic`, `ray`, `joint`): `4/4 BIT_EXACT`, `38` required negative rejections.
- Spark `evidentia_kernel_v2 --verify-v2 --no-axioms` (`axiom_mask=0`): `Endpoint` (`24`), `Gain` (`32`), `Joint` (`36`), `E14-scope` (`202`), `E14-final` (`210`).

## Cross-Platform Verification & Proofs
- **Zero-Float Certifier Parity (MacBook ARM64 == Spark AArch64):**
  - Source SHA-256: `922a0213638d8334718ce0312a6dec06099dc1ec07fa92e21d68dcefa10ba5a1`
  - Stdout SHA-256: `5df8252630ee8a2db7411c044d1679a446ce848cbaf9bf36ba25b33f71e6b348` (`10/10` runtime negative controls).
- **Evidentia v2 (`OMEV02`, zero axioms, zero Lean):**
  - `proofs/YmSu3E18SubexpEndpointsBoundary.evp` (`9,375 B`, `f8fc6d1c251608b479cf60aa8f00a2fa1c345de8119a94e1d37d14592a7c9e99`)
  - `proofs/YmSu3E18SubexpEndpointsBoundary.omev2` (`99,108 B`, `c14cca0b9b4a00997af6248c18c8bdf96bcdb562c54e2c0a3866c03009c439c5`, `decls=85`, `profile=1`, `axiom_mask=0`, `slab_merkle_root=74287418cab467ee73ccbd04ba683c05e58f4709e678fe58811e4fc0d5dd5abe`)
  - Negative controls: `neg1_old_passes.evp` (`rc=76`), `neg2_floor_ge20.evp` (`rc=76`), `neg3_circular.evp` (`rc=74`), 1-byte slab tamper (`rc=74`).
- **OM-4 / OM-3 / Binder:**
  - `proofs/YmSu3E18SubexpEndpointsBoundary.om4cap` (`2,030 B`, `b01a8c8a269292cbabf269585dd6fc8c38a5318549733c91ccc185edf643ba79`, neg controls `rc=74, 73, 76`).
  - `proofs/YmSu3E18SubexpEndpointsBoundary.om4c` (`128 B`, `4c19cdbec5943918ea840ad539ec7d6e15084f3327ca563da16f4c9f75b0074c`, `fnv64=0xf6854b7648924450`).
  - OM-3: `OM3C_SELFTEST_PASS checks=6/6`.
  - Binder: `E18_OM4_BIND_PASS` (`rc=0`, tamper `rc=61`, extra byte `rc=60`).
- **3-Platform Bit-Exact `OMSC01` Capsule (`672 B`):**
  - `paper/ym_su3_e18_subexp_endpoints_boundary.omp`: `f61df097c622e07b61ffb06ca86d68724227900571ad8d43d3de6233a1a2bed8` across MacBook ARM64, Spark AArch64, and Spark x86_64 (`qemu-x86_64`).
  - `omh08_x0=0xac2b254d7def66d9`, `root_digest=0x614967ba9d1f1be5`, `verify-capsule rc=0`, 1-bit tamper `rc=61`.

## Rule 24 Mutation Self-Check
| Mutant | Change | Expected rc | Observed rc | Status |
|---|---|---|---|---|
| `M1_sep_ratio` | `i_num = 128 -> 114` | `71` | `71` | `CAUGHT` |
| `M2_decay_old` | `528195061 -> 499000000` | `72` | `72` | `CAUGHT` |
| `M3_harmonic` | `dir_hi = 387540288 -> 400000000` | `73` | `73` | `CAUGHT` |
| `M4_floor_cap` | `fl_hi = 198038 -> 200001` | `74` | `74` | `CAUGHT` |
| `M5_recon_sign` | `gz = -1417813068454 -> 1` | `75` | `75` | `CAUGHT` |
| `M6_e17_bridge` | `n_e17 = 5 -> 4` | `76` | `76` | `CAUGHT` |

## Publication & Lint Gates
- `omsci_paper_lint`: `PAPER_LINT: PASS` (`.tex` and `.zenodo.json`).
- `tectonic`: `2 pages`, `OVERFULL_HBOX=0`, visually inspected both pages.
- `receipt-lint-cli.js`: `0` errors on `.tex`, `.zenodo.json`, and this receipt.
- Live Zenodo download audit verified `SHA256SUMS.txt` OK, `BIT_EXACT`, `evidentia_kernel_v2`, and `omega-inspector verify-capsule`.
