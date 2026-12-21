# Verification Receipt: `ym_su3_e15_score_poincare_gap` (E15)

- **Date (UTC):** 2026-12-21
- **Branch:** `codex/submit-ym-e15-score-poincare` (off `main` `41662e17`)
- **Paper Title:** *Weighted Score-Covariance Poincare Bridge and Unconditional All-Word Mass-Gap Bounds in 4D SU(3) Lattice Yang-Mills*
- **Publish Mode:** `PUBLISHED` (`10.5281/zenodo.25469208`, concept `10.5281/zenodo.25469207`, URL `https://zenodo.org/records/25469208`, `HTTP/2 200`)

## 1. Static Inspector (`omega-inspector scan --strict --json`)

| Source File | Verdict | `rc` | Functions | Edges | `max_regs` | `call_cycles` | `spill_regs` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `experiments/ym_e15_score_poincare_gap/ym_su3_e15_score_poincare_gap_cert.om` | `CLEAN` | `0` | `14` | `14` | `54` | `0` | `2` |
| `src/omsci_ym_su3_e15_score_poincare_gap.om` | `CLEAN` | `0` | `27` | `59` | `13` | `0` | `0` |
| `src/omsci_ym_su3_e15_score_poincare_gap_bind.om` | `CLEAN` | `0` | `17` | `23` | `12` | `0` | `0` |
| `src/omsci_ym_su3_e15_score_poincare_gap_publish.om` | `CLEAN` | `0` | `22` | `43` | `11` | `0` | `0` |

## 2. Certifier & Evidentia v2 Native Proof (`OMEV02`, Zero Axioms, Mac == Spark Bit-Exact)

- Certifier output (`experiments/ym_e15_score_poincare_gap/raw_logs/{mac_arm64,spark_aarch64}.txt`): `ALL_SU3_E15_SCORE_POINCARE_GAP_GATES_PASS=1` (`3/3` pillars, `8/8` negative controls, SHA-256 `31b285a83313bc519033d1ed38d7a10c82370ae6fc43304d8b6d2c04183b7b7c`, bit-exact Mac == Spark)
- Source: `proofs/YmSu3E15ScorePoincareGap.evp` (`10,710 B`, SHA-256 `88533a15d6125132650046e4b20c6f3cddc7459cdcef5df4204f9233b26a4e89`)
- Proof slab: `proofs/YmSu3E15ScorePoincareGap.omev2` (`93,048 B`, SHA-256 `9aed63059883245a8830198987a449b3af977dd887f9bc92d9a8e613e9c76a33`, byte-identical across MacBook and Spark)
- Goals table: `proofs/YmSu3E15ScorePoincareGap.goals.txt` (`5,299 B`, SHA-256 `557c05a971d8ce3ea0ba04bd731a1f60cf6ad01fc25052965e26a6baf1b3d368`, byte-identical across MacBook and Spark)
- Replay: `OMEV02_KERNEL_V2_PASS profile=1 decls=83 slab_merkle_root=4c85b1566e399199ecce8208a1ed24b72417ffe055c561130336eb540a0b5188 payload_sha256=479f73e62a0cac57c7929f04955b31c77b287fe845a6dae4cc5b0570c80c809f axiom_mask=0 declared_axioms=NONE`
- Negative controls (identical MacBook and Spark): `NegClaimBeta21Closes` (`store_rc=0, kernel_rc=76`), `NegClaimClaySolved` (`store_rc=0, kernel_rc=76`), `NegCircular` (`store_rc=74`), 1-byte `.omev2` tamper (`kernel_rc=74`)

## 3. OM-4, OM-3, Binder & 3-Platform `OMSC01` Capsule

- `proofs/YmSu3E15ScorePoincareGap.om4cap` (`2,064 B`, `3c8a18403a849f1aa7d97ca7f3a0244edc90cf8badbc2967f11997577e3e0754`): `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2` (neg controls: `neg73 rc=73`, `neg74 rc=74`, `neg76 rc=76`)
- `proofs/YmSu3E15ScorePoincareGap.om4c` (`128 B`, `135594e4b70269a02b326c896d5ed34686fb1f153cf4a5aaca314b6293fc3957`, `fnv64=0x876ac90f33a76909`, `OM4C01_VERIFY_OK`)
- OM-3: `OM3C_SELFTEST_PASS checks=6/6 unit_cert=OK elim_parity=256/256 om3c01=OK tamper_rc=61 obs_rc=76 dom_rc=75`
- Binder: `E15_OM4_BIND_PASS decls=83 axioms=0 om4c=128B obs=255 tiers=2/2` (MacBook and Spark; `bind_tamper_rc=61`, `bind_extra_rc=60`)
- `OMSC01` 672-byte capsule (`paper/ym_su3_e15_score_poincare_gap.omp`): `1363918243f42b122a3e301c69e255c72d900f4296848f32cab61d25b907cdc1` (`omh08_x0=0x834f392b1439b7fd`, `root_digest=0x4b19753f58bf2042`), bit-exact across `a64macos`, Spark `a64linux`, and Spark `qemu-x86_64` (`7/7 gates, 6/6 negative controls`, 1-bit tamper `rc=62`)

## 4. Stage S9 PDF, Lint, Rule 24 Mutants & Live Zenodo Verification

- `omsci_paper_lint`: `PAPER_LINT: PASS` on both `paper/ym_su3_e15_score_poincare_gap.tex` (`rc=0`) and `paper/ym_su3_e15_score_poincare_gap.zenodo.json` (`rc=0`)
- `tectonic`: `rc=0`, `OVERFULL_HBOX=0` (`93,442 B`); Spark `discovery-fulfill --check-layout`: `PRINCIPIA_LAYOUT_PASS`; all 3 rendered PNG pages visually inspected
- Rule 24 mutants (`5/5` caught): `MUTANT_A` (1-bit `.omp` byte 100 -> S9 `rc=62`, `0 B`), `MUTANT_B` (1-byte binder tamper -> `rc=61`), `MUTANT_C` (em-dash -> `paper_lint rc=78`), `MUTANT_D` (`NegClaimBeta21Closes.evp` -> `evidentia_kernel_v2 rc=76`), `MUTANT_E` (wrong `SU(2)` Killing trace `4` -> certifier `rc=1`)
- Live Zenodo release (`publish_bundle.sh --zenodo-only`): `ZENODO PUBLISHED: 10.5281/zenodo.25469208` (`concept=25469207`, `https://zenodo.org/records/25469208`, `HTTP/2 200`)
- Post-release download verification: `13` files downloaded from `https://zenodo.org/api/records/25469208`; `12/12` `SHA256SUMS.txt` `OK`; `pdf`/`tex`/`omp`/`evp`/`omev2` `BIT_EXACT`; downloaded `.omev2` replayed `OMEV02_KERNEL_V2_PASS profile=1 decls=83 axiom_mask=0`; downloaded `.omp` verified `PASS`

## 5. Honest Scope Boundaries

- `CPU_ONLY`: Unconditional all-word transfer-matrix mass-gap bounds hold strictly on the 4D `SU(3)` Wilson lattice for `beta < 6/29` (verified entries `beta <= 0.20`). Crossover `[0.21, 1.46]`, physical `beta = 6.00`, and continuum `a -> 0` remain open (`crossover_open=1`, `beta6_open=1`, `clay_solved=0`).
