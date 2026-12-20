# Verification Receipt: `ym_su3_e11_e12_spectral_twins` (M1)

- **Date (UTC):** 2026-12-20
- **Branch / Worktree:** `paper/ym-su3-e11-e12-spectral-twins` (off `spark/main` `968d11af`, isolated worktree `/Users/drakestapleton/workspace/omega-principia-m1-e11-e12`)
- **Paper Title:** *Cross-Resolution Spectral Identifiability and Exact Operator-Positivity Twins in 4D SU(3) Lattice Yang-Mills*
- **Source Commits:** `omega-principia` `676ab57c` (Collider E11), `3273fb5f` (Collider E12)
- **Publish Mode:** `PUBLISHED` (`10.5281/zenodo.25449215`, concept `10.5281/zenodo.25449213`, URL `https://zenodo.org/records/25449215`, `HTTP 200`)

## 1. Static Inspector (`omega-inspector scan --strict --json`)

| Source File | Verdict | `rc` | Functions | Edges | `max_regs` | `call_cycles` | `spill_regs` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/omsci_ym_su3_e11_e12_spectral_twins.om` | `CLEAN` | `0` | `27` | `59` | `13` | `0` | `0` |
| `src/omsci_ym_su3_e11_e12_spectral_twins_bind.om` | `CLEAN` | `0` | `17` | `23` | `12` | `0` | `0` |
| `src/omsci_ym_su3_e11_e12_spectral_twins_publish.om` | `CLEAN` | `0` | `22` | `43` | `11` | `0` | `0` |

## 2. Evidentia v2 Native Proof (`OMEV02`, Zero Axioms, Mac == Spark Bit-Exact)

- Source: `proofs/YmSu3E11E12SpectralTwins.evp` (`11,139 B`, SHA-256 `217ca7403b77f8726ef4455192d3ee1259a90bc6265513c60cd5d592581fecee`)
- Proof slab: `proofs/YmSu3E11E12SpectralTwins.omev2` (`103,336 B`, SHA-256 `d443c9fcc0d46e0c452c031d309e5334c79b31e4da9d73b8fced17f53942a460`, byte-identical across MacBook and Spark)
- Goals table: `proofs/YmSu3E11E12SpectralTwins.goals.txt` (`3,593 B`, SHA-256 `c6acc04ad19dbf9cc9939557f1b0e64603e4f61ba0ddbcce5e82b971b4840f6b`, byte-identical across MacBook and Spark)
- Replay: `OMEV02_KERNEL_V2_PASS profile=1 decls=67 slab_merkle_root=1b3ed44dbc2220f511a325f11612d265dd5ae85ad8b40e593de460c1285adb21 payload_sha256=cb109804aedb371e0afc1cc755d349a7462b8c97bafd769033153a6da6497d87 axiom_mask=0 declared_axioms=NONE`
- Negative controls (identical MacBook and Spark): `NegClaimGapExcluded` (`store_rc=0, kernel_rc=76`), `NegIgnoreNegEig` (`store_rc=0, kernel_rc=76`), `NegCircular` (`store_rc=74`), 1-byte `.omev2` tamper (`rc=74`)

## 3. OM-4, OM-3, Binder & 3-Platform `OMSC01` Capsule

- `proofs/YmSu3E11E12SpectralTwins.om4cap` (`1,776 B`, `d7bde9891030d12f19e2b5dc7dba3bb3570ed0ef1fbab6220a3b5a2f425579d5`): `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2`
- `proofs/YmSu3E11E12SpectralTwins.om4c` (`128 B`, `44f2c7fadf20ee3b92cba598a9a5dc32d8b6e56c8b7ac2a520bd41b147b0d1b6`, `fnv64=0x5f427536a95b5260`, `OM4C01_VERIFY_OK`)
- OM-3: `OM3C_SELFTEST_PASS checks=6/6 unit_cert=OK elim_parity=256/256 om3c01=OK tamper_rc=61 obs_rc=76 dom_rc=75`
- Binder: `E11E12_OM4_BIND_PASS decls=67 axioms=0 om4c=128B obs=255 tiers=2/2` (MacBook and Spark; `MUTANT_B` tamper `rc=61`)
- `OMSC01` 672-byte capsule (`paper/ym_su3_e11_e12_spectral_twins.omp`): `77877a78d5d953d729e01f2e124ed02bb3167e4f2bf637eac600059a015b21ef` (`omh08_x0=0x0dac318c0e54e6f2`, `root_digest=0xf38da248508041c5`), bit-exact across `a64macos`, Spark `a64linux`, and Spark `qemu-x86_64` (`7/7 gates, 6/6 negative controls`)

## 4. Stage S9 PDF, Lint & Rule 24 Mutants

- `omsci_paper_lint` (stdin mode `0`): `PAPER_LINT: PASS`
- `tectonic`: `OVERFULL_HBOX=0` (`76.75 KiB`); Spark `discovery-fulfill --check-layout`: `PRINCIPIA_LAYOUT_PASS`; all 3 rendered pages visually inspected
- Live Zenodo release (`publish_bundle.sh --zenodo-only`): `ZENODO PUBLISHED: 10.5281/zenodo.25449215` (`concept=25449213`, `https://zenodo.org/records/25449215`, `HTTP 200`)
- Post-release download verification: `13` files downloaded from `https://zenodo.org/api/records/25449215` (`HTTP 200`); `pdf`/`tex`/`omp`/`evp`/`omev2` `BIT_EXACT`; `SHA256SUMS.txt` `12/12 OK`; downloaded `.omev2` replayed `OMEV02_KERNEL_V2_PASS profile=1 decls=67 slab_merkle_root=1b3ed44dbc2220f511a325f11612d265dd5ae85ad8b40e593de460c1285adb21 payload_sha256=cb109804aedb371e0afc1cc755d349a7462b8c97bafd769033153a6da6497d87 axiom_mask=0 declared_axioms=NONE`; downloaded `.omp` verified `{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0x0dac318c0e54e6f2","root_digest":"0xf38da248508041c5"}`
- Rule 24 mutants (4/4 caught): `MUTANT_A` (1-bit `.omp` byte 100 -> S9 `rc=62`, `0` B), `MUTANT_B` (1-byte binder tamper -> `rc=61`), `MUTANT_C` (em-dash -> `paper_lint` `rc=78`), `MUTANT_D` (`NegClaimGapExcluded.evp` -> `evidentia_kernel_v2` `rc=76`)

## 5. Honest Scope Boundaries

- `CPU_ONLY`: This study reuses 60 archived chains and 10,000 configurations. No hardware GPU execution, renormalization map, Wilson measure realization, or Yang-Mills mass gap proof is claimed (`physical_gap_proved=0`, `clay_solved=0`).
