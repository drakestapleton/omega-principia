# Verification Receipt: `ym_su3_e14_wilson_score_obstructions` (E14)

- **Date (UTC):** 2026-12-21
- **Branch:** `paper/ym-e14-wilson-score` (off `main` `d00c3502`)
- **Paper Title:** *Wilson Score Variance Floors, Block-Spin Obstructions, and Critical-Period Operator Tests in 4D SU(3) Lattice Yang-Mills*
- **Publish Mode:** `PUBLISHED` (`10.5281/zenodo.25469059`, concept `10.5281/zenodo.25469058`, URL `https://zenodo.org/records/25469059`, `HTTP/2 200`)

## 1. Static Inspector (`omega-inspector scan --strict --json`)

| Source File | Verdict | `rc` | Functions | Edges | `max_regs` | `call_cycles` | `spill_regs` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `experiments/ym_e14_wilson_score/ym_su3_e14_wilson_score_cert.om` | `CLEAN` | `0` | `6` | `5` | `64` | `0` | `2` |
| `src/omsci_ym_su3_e14_wilson_score_obstructions.om` | `CLEAN` | `0` | `27` | `59` | `13` | `0` | `0` |
| `src/omsci_ym_su3_e14_wilson_score_obstructions_bind.om` | `CLEAN` | `0` | `17` | `23` | `12` | `0` | `0` |
| `src/omsci_ym_su3_e14_wilson_score_obstructions_publish.om` | `CLEAN` | `0` | `22` | `43` | `11` | `0` | `0` |

## 2. Replayed E14 Handoff `OMEV02` Proofs (418 Declarations, Mac == Spark Bit-Exact)

All four E14 handoff `SHA256SUMS` manifests passed with `0` failures. All five key `.omev2` slabs replayed with `OMEV02_KERNEL_V2_PASS profile=1 axiom_mask=0 declared_axioms=NONE` on both Apple Silicon (`a64macos`) and DGX Spark (`a64linux`):

| File | Bytes | Decls | SHA-256 | Merkle Root |
| :--- | ---: | ---: | :--- | :--- |
| `E14-final.omev2` | `923,652` | `210` | `d38afe00ff7754345064b4ebaf6601124608e74883af570cb3d72ace66ee2874` | `871935008cb8a18dc0458817a02407eb002e216fbe0e0d924d8ac2ceed4fb850` |
| `Collider.omev2` | `420,980` | `116` | `7e599f4a0692e0e29e2c9ce51ffb3f07b7fa516a2c8ba446253a14bd769a76c5` | `9a291d447dcff3fabfbf0300d68248ef5def6692ef89df2e7073bb7aada5e692` |
| `Endpoint.omev2` | `69,168` | `24` | `653b9d3779e626ed4d20208bd2163bf70e2d748bfcb9428ca47d602c36a040a9` | `88e96b451b159961e5efce6ba06c510fcb69ed1c53c42a5c1530fac30984f46d` |
| `Gain.omev2` | `125,960` | `32` | `7f6a248a512b78663fe51ddd1c7025114c5c5d37c88630719eb806e20a7e2e23` | `3a2585bd8e7041df4654f5e32f744545068d65b70d1e687924f62d4777a4150a` |
| `Joint.omev2` | `144,920` | `36` | `c4c19cc35b21595959faa4e831bfc88ccd99950a728ac27cccca0734f76256a3` | `c12cdaec97573983474f962607a2ac37b6c0a54ccf5803bc03d6e01fc39c2bdd` |

## 3. Unified Certifier & Evidentia v2 Native Proof (`OMEV02`, Zero Axioms, Mac == Spark Bit-Exact)

- Certifier output (`experiments/ym_e14_wilson_score/raw_logs/{mac_arm64,spark_aarch64}.txt`): `ALL_SU3_E14_WILSON_SCORE_GATES_PASS=1` (`6/6` pillars, `10/10` negative controls, SHA-256 `0c15196848aa44e3667398fee8f4eff3aaf360aae1593cd9c21bd46aba864d43`, bit-exact Mac == Spark)
- Source: `proofs/YmSu3E14WilsonScoreObstructions.evp` (`11,570 B`, SHA-256 `0e0d9b800849c0d5b040fd39dfece8f1e8fbd3d323929496e9c25cf4dd8bcbfb`)
- Proof slab: `proofs/YmSu3E14WilsonScoreObstructions.omev2` (`96,296 B`, SHA-256 `c935f2ef1f1de985a450f1326796936ea517190b018acb9af8adbd65de0244c8`, byte-identical across MacBook and Spark)
- Goals table: `proofs/YmSu3E14WilsonScoreObstructions.goals.txt` (`5,834 B`, SHA-256 `e48664ad8bd55c3b64b214ed6aae71064952345f529b6bd0f1807807097672dd`, byte-identical across MacBook and Spark)
- Replay: `OMEV02_KERNEL_V2_PASS profile=1 decls=88 slab_merkle_root=04789195f7618ec5f3fbd2d78bee216c0baf5e1fbca217f37bcc0083daaaf712 payload_sha256=fcc80b8cfccfcb6f804bfe49e1c2aa93d8fa3f0061f7cbeac2e1f6f461ee51e6 axiom_mask=0 declared_axioms=NONE`
- Negative controls (identical MacBook and Spark): `NegClaimE14Closed` (`store_rc=0, kernel_rc=76`), `NegDropPeriodicCorrection` (`store_rc=0, kernel_rc=76`), `NegCircular` (`store_rc=74`), 1-byte `.omev2` tamper (`kernel_rc=74`)

## 4. OM-4, OM-3, Binder & 3-Platform `OMSC01` Capsule

- `proofs/YmSu3E14WilsonScoreObstructions.om4cap` (`1,999 B`, `f306480cc1d652c66023114f38ff889396f9366562cb6601b1c6d03d0f66a546`): `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2` (neg controls: `neg73 rc=73`, `neg74 rc=74`, `neg76 rc=76`)
- `proofs/YmSu3E14WilsonScoreObstructions.om4c` (`128 B`, `dd98cf6404aa560ce87b0a84d2fcbddde559b3d92f9581fd9ab60ac1bff14673`, `fnv64=0x48acd5f31565ffbe`, `OM4C01_VERIFY_OK`)
- OM-3: `OM3C_SELFTEST_PASS checks=6/6 unit_cert=OK elim_parity=256/256 om3c01=OK tamper_rc=61 obs_rc=76 dom_rc=75`
- Binder: `E14_OM4_BIND_PASS decls=88 axioms=0 om4c=128B obs=255 tiers=2/2` (MacBook and Spark; `bind_tamper_rc=61`, `bind_extra_rc=60`)
- `OMSC01` 672-byte capsule (`paper/ym_su3_e14_wilson_score_obstructions.omp`): `ba9ee444c8f75a1a629bb5110f0850478403df2868b6b89e0f56703f52cfb695` (`omh08_x0=0xb56c86fdd08a8bd1`, `root_digest=0xd0070d8249c24bdc`), bit-exact across `a64macos`, Spark `a64linux`, and Spark `qemu-x86_64` (`7/7 gates, 6/6 negative controls`, 1-bit tamper `rc=62`)

## 5. Stage S9 PDF, Lint, Rule 24 Mutants & Live Zenodo Verification

- `omsci_paper_lint`: `PAPER_LINT: PASS` on both `paper/ym_su3_e14_wilson_score_obstructions.tex` (`rc=0`) and `paper/ym_su3_e14_wilson_score_obstructions.zenodo.json` (`rc=0`)
- `tectonic`: `rc=0`, `OVERFULL_HBOX=0` (`91 KiB`); Spark `discovery-fulfill --check-layout`: `PRINCIPIA_LAYOUT_PASS`; all 3 rendered PNG pages visually inspected
- Rule 24 mutants (`5/5` caught): `MUTANT_A` (1-bit `.omp` byte 100 -> S9 `rc=62`, `0 B`), `MUTANT_B` (1-byte binder tamper -> `rc=61`), `MUTANT_C` (em-dash -> `paper_lint rc=78`), `MUTANT_D` (`NegClaimE14Closed.evp` -> `evidentia_kernel_v2 rc=76`), `MUTANT_E` (flipped odd-torus `M=3` parity check -> certifier `rc=1`)
- Live Zenodo release (`publish_bundle.sh --zenodo-only`): `ZENODO PUBLISHED: 10.5281/zenodo.25469059` (`concept=25469058`, `https://zenodo.org/records/25469059`, `HTTP/2 200`)
- Post-release download verification: `13` files downloaded from `https://zenodo.org/api/records/25469059`; `12/12` `SHA256SUMS.txt` `OK`; `pdf`/`tex`/`omp`/`evp`/`omev2` `BIT_EXACT`; downloaded `.omev2` replayed `OMEV02_KERNEL_V2_PASS profile=1 decls=88 slab_merkle_root=04789195f7618ec5f3fbd2d78bee216c0baf5e1fbca217f37bcc0083daaaf712 payload_sha256=fcc80b8cfccfcb6f804bfe49e1c2aa93d8fa3f0061f7cbeac2e1f6f461ee51e6 axiom_mask=0 declared_axioms=NONE`; downloaded `.omp` verified `PASS` (`omh08_x0=0xb56c86fdd08a8bd1`, `root_digest=0xd0070d8249c24bdc`)

## 6. Honest Scope Boundaries

- `CPU_ONLY`: Reuses 32 signed pilot chains (16,896 slices at `beta=5.85`) plus analytic derivations. No hardware GPU execution, no differentiated APE field measurements, no physical continuum renormalization map, and no Yang-Mills mass gap proof (`e14_closed=0`, `e15_run=0`, `physical_gap_proved=0`, `clay_solved=0`).
