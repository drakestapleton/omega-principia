# Verification Receipt: `lossless_ast_motif_dag_rlvr_gb10` (Track 2)

- **Date (UTC):** 2026-12-20
- **Branch / Worktree:** `paper/lossless-ast-motif-dag-rlvr-gb10` (rebased onto `spark/main` `2b2a8a96`, isolated worktree `/Users/drakestapleton/workspace/omega-principia-track2`)
- **Paper Title:** *Lossless Canonical-AST and Motif-DAG Code Representations Under Controlled 2x2 Pretraining, O(1) Grammar Masking, and Live GB10 RLVR*
- **Source Commits:** `omega-mv` `49539a5e7`, `4c2401362`; `omega-helix` `1e1f300`
- **Publish Mode:** `PUBLISHED` (`10.5281/zenodo.25438515`, concept `10.5281/zenodo.25438514`, URL `https://zenodo.org/records/25438515`, `HTTP 200`)

## 1. Static Inspector (`omega-inspector scan --strict --json`)

| Source File | Verdict | `rc` | Functions | Edges | `max_regs` | `call_cycles` | `spill_regs` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/omsci_lossless_ast_motif_dag_rlvr_gb10.om` | `CLEAN` | `0` | `27` | `59` | `13` | `0` | `0` |
| `src/omsci_lossless_ast_motif_dag_rlvr_gb10_bind.om` | `CLEAN` | `0` | `17` | `23` | `12` | `0` | `0` |
| `src/omsci_lossless_ast_motif_dag_rlvr_gb10_publish.om` | `CLEAN` | `0` | `22` | `43` | `11` | `0` | `0` |

## 2. Evidentia v2 Native Proof (`OMEV02`, Zero Axioms, Mac == Spark Bit-Exact)

- Source: `proofs/LosslessAstMotifDagRlvrGb10.evp` (`10,009 B`, SHA-256 `9909fe179e2c8bd579b67abb359478c431ba47037eb9ee19152484051b922d9f`)
- Proof slab: `proofs/LosslessAstMotifDagRlvrGb10.omev2` (`106,208 B`, SHA-256 `4cf47b416d805705501e661224e3dd4a6600b8068dd57f37ad63e88fd1fef3a4`, byte-identical across MacBook and Spark)
- Goals table: `proofs/LosslessAstMotifDagRlvrGb10.goals.txt` (`4,090 B`, SHA-256 `7e20ea50995ad6cbcede3ed8e059e08c5dfe9b6fe6caa18e6794ef4487ea5e10`, byte-identical across MacBook and Spark)
- Replay: `OMEV02_KERNEL_V2_PASS profile=1 decls=79 slab_merkle_root=8052890ba481138d7e4870acc9eaf2a49ee2b1d98530d2e6f2f8409cc4e269cb payload_sha256=dc6255698b077c502df325befa9c114ac36cbf74337deb908e71c973ababbdfc axiom_mask=0 declared_axioms=NONE`
- Negative controls (identical MacBook and Spark): `NegSkipFsm` `rc=76`, `NegSkipMid` `rc=76`, `NegCircular` `rc=74` (source reject), 1-byte `.omev2` tamper `rc=74`

## 3. OM-4, OM-3, Binder & 3-Platform `OMSC01` Capsule

- `proofs/LosslessAstMotifDagRlvrGb10.om4cap` (`2,023 B`, `c9edd9412ab6438e9c58e9e9217bde9e3d62f42c863741af7f28bffe8e3ad5ac`): `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2`
- `proofs/LosslessAstMotifDagRlvrGb10.om4c` (`128 B`, `2c2bbf67319b5460e07f09cd0b164d58e7d8c2be17233913db3782ae59f96d02`, Mac == Spark bit-exact, `fnv64=0x7b0d760e6897f135`)
- OM-3: `OM3C_SELFTEST_PASS checks=6/6 unit_cert=OK elim_parity=256/256 om3c01=OK tamper_rc=61 obs_rc=76 dom_rc=75`
- Binder: `LAMDR_OM4_BIND_PASS decls=79 axioms=0 om4c=128B obs=255 tiers=2/2` (MacBook and Spark; `MUTANT_B` tamper `rc=61`)
- `OMSC01` 672-byte capsule (`paper/lossless_ast_motif_dag_rlvr_gb10.omp`): `7b69e12c61bf3328f34b549febab7bbbdb14847c680ff24e88308b4ce330adb9` (`omh08_x0=0xf24e1062b2039631`, `root_digest=0xf0aeea91d063a461`), bit-exact across `a64macos`, Spark `a64linux`, and Spark `qemu-x86_64` (`7/7 gates, 6/6 negative controls`)

## 4. Stage S9 PDF, Dry-Run & Rule 24 Mutants

- `PAPER_LINT: PASS` (zero stack litany, zero AI dashes, zero `Lean`, zero plural pronouns, JSON valid, all text literals `< 2,000` B)
- `tectonic`: `OVERFULL_HBOX: 0`; Spark `PRINCIPIA_LAYOUT_PASS`; all 3 rendered pages visually inspected (Page 2 Section 7 formatted with `\raggedright`)
- `publish_bundle.sh --verify-proof`: `OMEV02_KERNEL_V2_PASS` (`rc=0`)
- `publish_bundle.sh --dry-run --zenodo-only`: `PUBLISH_BUNDLE_DRY_RUN: PASS stem=lossless_ast_motif_dag_rlvr_gb10 files=12 om_files=3 sums_verified=1 newversion_parent=none sandbox=0 draft=0`
- Live Zenodo release (`publish_bundle.sh --zenodo-only`): `ZENODO PUBLISHED: 10.5281/zenodo.25438515` (`concept=25438514`, `https://zenodo.org/records/25438515`, `HTTP 200`)
- Post-release download verification: `13` files downloaded from `https://zenodo.org/api/records/25438515` (`HTTP 200`); `pdf`/`tex`/`omp`/`evp`/`omev2` `BIT_EXACT`; `SHA256SUMS.txt` `12/12 OK`; downloaded `.omev2` replayed `OMEV02_KERNEL_V2_PASS profile=1 decls=79 slab_merkle_root=8052890ba481138d7e4870acc9eaf2a49ee2b1d98530d2e6f2f8409cc4e269cb payload_sha256=dc6255698b077c502df325befa9c114ac36cbf74337deb908e71c973ababbdfc axiom_mask=0 declared_axioms=NONE`; downloaded `.omp` verified `{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xf24e1062b2039631","root_digest":"0xf0aeea91d063a461"}`
- Rule 24 mutants (4/4 caught): `MUTANT_A` (1-bit `.omp` -> S9 `rc=61`, `0` B), `MUTANT_B` (tampered `proofPin` -> binder `rc=61`, `0` B), `MUTANT_C` (em-dash -> `rc=78`), `MUTANT_D` (false `skipFsmOk` -> `rc=76`)

## 5. Honest Scope Boundaries

- Physical NVIDIA GB10 (`gpu_verdict=PASS`): `FULL_WORKLOAD_GPU_PASS` (`workload_kind=training`, `payload_bytes=344064000`, `gemm_shape=4096x384x1536`, `layers=8`, `model=14.36M-14.65M-looped-core-ollmck03`, `XID_DELTA=0`).
- Prior art (`O(1)` CFG masking such as XGrammar and Gram2Token) is cited explicitly in the manuscript; novelty is framed around the controlled 2x2 lossless canonical-AST/motif-DAG bijection and closed-loop GB10 RLVR separation.
- Raspberry Pi 5 capsule replay was not executed in this run.
