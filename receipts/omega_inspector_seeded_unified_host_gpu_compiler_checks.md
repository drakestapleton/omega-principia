# Verification Receipt: `seeded_unified_host_gpu_compiler` (Track 1)

- **Date (UTC):** 2026-12-20
- **Branch / Worktree:** `paper/seeded-unified-host-gpu-compiler` (from `spark/main` `676ab57c`, isolated worktree `/Users/drakestapleton/workspace/omega-principia-track1`)
- **Paper Title:** *Single-File Host-and-GPU Compilation from a 408-Byte Seed with Independent Emitted-Word Machine-Code Replay*
- **Source Commits (`omega-mv`):** `9978548a9`, `305c74f94`, `6196d2123`, `4d378f011`, `3cb91f927`
- **Publish Mode:** `PUBLISHED` (live Zenodo DOI minted and post-release downloaded bytes independently verified)
- **Version DOI:** `10.5281/zenodo.25438066` (Concept DOI `10.5281/zenodo.25438065`)
- **Record URL:** https://zenodo.org/records/25438066 (HTTP 200, 13/13 files downloaded, `SHA256SUMS.txt` 12/12 `OK`, `PDF`/`TEX`/`OMP`/`OMEV2`/`EVP`/`OM4C`/`OM4CAP` `BIT_EXACT`, downloaded `.omev2` `OMEV02_KERNEL_V2_PASS profile=1 decls=97 axiom_mask=0`, downloaded `.omp` `verify-capsule PASS`)

## 1. Static Inspector (`omega-inspector scan --strict --json`)

| Source File | Verdict | `rc` | Functions | Edges | `max_regs` | `call_cycles` | `spill_regs` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/omsci_seeded_unified_host_gpu_compiler.om` | `CLEAN` | `0` | `27` | `59` | `13` | `0` | `0` |
| `src/omsci_seeded_unified_host_gpu_compiler_bind.om` | `CLEAN` | `0` | `17` | `23` | `12` | `0` | `0` |
| `src/omsci_seeded_unified_host_gpu_compiler_publish.om` | `CLEAN` | `0` | `22` | `43` | `11` | `0` | `0` |

## 2. Evidentia v2 Native Proof (`OMEV02`, Zero Axioms, Mac == Spark Bit-Exact)

- Source: `proofs/SeededUnifiedHostGpuCompiler.evp` (`13,806 B`, SHA-256 `c89ec52a3a011fbf08cade320b9c048556ebf3e391cffaa237fc21c0c3bdb254`)
- Proof slab: `proofs/SeededUnifiedHostGpuCompiler.omev2` (`125,560 B`, SHA-256 `fe7beaabff45c88876306225445ccc52bc30a21cea1577505190799bc8a82042`, byte-identical across MacBook and Spark rebuilds)
- Goals table: `proofs/SeededUnifiedHostGpuCompiler.goals.txt` (`6,587 B`, SHA-256 `e5959641eda1125527f902834384320ab196e2993b469383a95472a399376dd3`, byte-identical across MacBook and Spark)
- MacBook replay: `OMEV02_KERNEL_V2_PASS profile=1 decls=97 slab_merkle_root=06488700c54549f7fe82aed285b2adb042f39456f08a79683c6cea38649917be payload_sha256=4d015b1f044e9ae3efb13faf1f3ed99a9d33549857da1db457e737cab73566ae kernel_sha256=UNAVAILABLE io_mode=pread axiom_mask=0 declared_axioms=NONE`
- Spark replay: `OMEV02_KERNEL_V2_PASS profile=1 decls=97 slab_merkle_root=06488700c54549f7fe82aed285b2adb042f39456f08a79683c6cea38649917be payload_sha256=4d015b1f044e9ae3efb13faf1f3ed99a9d33549857da1db457e737cab73566ae kernel_sha256=a660e71cdff2f96a90afdcac826ab643e9eb45d270e970b9facb5808020f60dc io_mode=mapnew axiom_mask=0 declared_axioms=NONE`
- Negative controls (identical MacBook and Spark):
  - `proofs/seeded_unified_neg/NegStallZero.evp`: `author_rc=0`, `OMEV02_KERNEL_V2_REJECT rc=76`
  - `proofs/seeded_unified_neg/NegBadBarrier.evp`: `author_rc=0`, `OMEV02_KERNEL_V2_REJECT rc=76`
  - `proofs/seeded_unified_neg/NegCircular.evp`: `OMEV02_SOURCE_REJECT line=331 rc=74`
  - 1-byte flip on `.omev2` offset 40: `OMEV02_KERNEL_V2_REJECT rc=74`

## 3. OM-4 Capability Contract, OM-3 Check, and Binder

- `proofs/SeededUnifiedHostGpuCompiler.om4cap` (`1,970 B`, SHA-256 `1e9ee3f9e5a4dc824f520ba2d6a44d7639e7555bf2583dc23e8eb41ee78d1c8e`): `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2` (`rc=0`, 4/4 controls: `--neg-emp-promote` `rc=73`, `--neg-domain-extend` `rc=74`, `--neg-indiv-regress` `rc=73`, `--neg-self-cert` `rc=76`)
- `proofs/SeededUnifiedHostGpuCompiler.om4c` (`128 B`, SHA-256 `cc1c7de76e72014411830ae8e11e1a9da703a27306017cd1c9637a625b12d0d0`, Mac == Spark bit-exact, `fnv64=0x9adee6bfaf9c6c8d`): `OM4C01_VERIFY_OK bytes=128 obs=255 evidence=2 claim=2`
- OM-3 (`om3c --selftest` on MacBook and Spark): `OM3C_SELFTEST_PASS checks=6/6 unit_cert=OK elim_parity=256/256 om3c01=OK tamper_rc=61 obs_rc=76 dom_rc=75`
- Binder (`src/omsci_seeded_unified_host_gpu_compiler_bind.om`): `SUHGC_OM4_BIND_PASS decls=97 axioms=0 om4c=128B obs=255 tiers=2/2` (`rc=0` on MacBook and Spark; 1-bit `.omev2` tamper `rc=61`)

## 4. `OMSC01` 672-Byte Capsule (3-Platform Bit-Exact)

- Capsule: `paper/seeded_unified_host_gpu_compiler.omp` (`672 B`, SHA-256 `d90c3b1975a2aa5e5855b40631f783ea1d4a94f7a9aa9e61e3aa51e8d428e1ed`)
- `omh08_x0`: `0x3c9ca7ed7e96332c`, `root_digest`: `0xad81e37536aeca2d`
- Parity:
  - Apple Silicon `a64macos` (`HOST_VERIFIED`): `d90c3b1975a2aa5e5855b40631f783ea1d4a94f7a9aa9e61e3aa51e8d428e1ed` (`7/7 gates, 6/6 negative controls`)
  - DGX Spark `a64linux` (`HOST_VERIFIED`): `d90c3b1975a2aa5e5855b40631f783ea1d4a94f7a9aa9e61e3aa51e8d428e1ed` (`7/7 gates, 6/6 negative controls`)
  - DGX Spark `qemu-x86_64` `x86linux` (`EXERCISED_EMULATED`): `d90c3b1975a2aa5e5855b40631f783ea1d4a94f7a9aa9e61e3aa51e8d428e1ed` (`7/7 gates, 6/6 negative controls`)
  - Raspberry Pi 5: `NOT_RUN`
- `omega-inspector verify-capsule`: `rc=0` `PASS`; 1-bit flip at offset 64: `rc=61` `FAIL`

## 5. Stage S9 Translator, Antigravity PDF, Layout & Dry-Run

- `LITERAL_CHECK: OK (all < 2000 bytes)`, `JSON_VALID: OK`, `HYGIENE tex: lean=[] pronouns=[]`, `HYGIENE zen: lean=[] pronouns=[]`
- `omsci_paper_lint`: `PAPER_LINT: PASS` (no `--allow-stack-litany` flag needed)
- S9 tamper control (1-bit `.omp` flip): `rc=61`, `0` bytes output
- `tectonic`: `rc=0`, `OVERFULL_HBOX: 0`, 3 pages rendered and visually inspected (`page-1.png` through `page-3.png`, including `\raggedright` polish on Page 3 `Source receipts:` bullet)
- Spark `discovery-fulfill --check-layout`: `PRINCIPIA_LAYOUT_PASS` (`rc=0`)
- `publish_bundle.sh --verify-proof proofs/SeededUnifiedHostGpuCompiler.evp`: `OMEV02_KERNEL_V2_PASS` (`rc=0`)
- `publish_bundle.sh --dry-run --zenodo-only --attach proofs/SeededUnifiedHostGpuCompiler.om4cap --attach proofs/SeededUnifiedHostGpuCompiler.om4c --attach proofs/SeededUnifiedHostGpuCompiler.goals.txt seeded_unified_host_gpu_compiler proofs/SeededUnifiedHostGpuCompiler.evp`:
  `PUBLISH_BUNDLE_DRY_RUN: PASS stem=seeded_unified_host_gpu_compiler files=12 om_files=3 sums_verified=1 newversion_parent=none sandbox=0 draft=0`

## 6. Rule 24 Mutation Self-Checks (4/4 Caught)

| Mutant | Fault Injected | Exit Code | Output |
| :--- | :--- | ---: | :--- |
| `MUTANT_A` | 1-bit flip in `.omp` fed to S9 publisher | `61` | `0` bytes |
| `MUTANT_B` | Altered `proofPin` hex nibble in `_bind.om` | `61` | `0` bytes |
| `MUTANT_C` | UTF-8 em-dash inserted into `.tex` prose | `78` | `PAPER_LINT: FAIL rc=78 ai_dashes= em_dash_utf8` |
| `MUTANT_D` | False `stall = 0 >= 4` theorem in `.evp` | `76` | `OMEV02_KERNEL_V2_REJECT rc=76` |

## 7. Honest Hardware Boundaries

- Physical NVIDIA GB10: `FULL_WORKLOAD_GPU_PASS` (M6 4,096-tile `mxfp4_moe_gemm`, `workload_kind=gemm`, `payload_bytes=409600` [`W=98,304 B + X=294,912 B + Y=16,384 B`], `XID_DELTA=0`) and `MICROKERNEL_SASS_PASS` (M3 3-kernel SM121 replay, `XID_DELTA=0`, `DELTA_0x51=0`).
- Physical Hopper H200, Intel Arc/Xe, and AMD MI300X M6 execution: `NOT_RUN`.
- Raspberry Pi 5 capsule replay: `NOT_RUN`.
- Scope of `OMEV02` proof: covers the stated arithmetic, policy, barrier, and exit-lattice properties over abstract `Nat` models; does not formalize the full operational semantics of the entire compiler binary or GPU microarchitecture.
