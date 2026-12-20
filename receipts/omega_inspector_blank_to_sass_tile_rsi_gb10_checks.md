# Verification Receipt: `blank_to_sass_tile_rsi_gb10` (M3)

- **Date (UTC):** 2026-12-20
- **Branch / Worktree:** `paper/m3-blank-to-sass-tile-rsi` (off `spark/main` `94132440`, isolated worktree `/Users/drakestapleton/workspace/omega-principia-m3-tile-rsi`)
- **Paper Title:** *Direct Blank-to-SASS GPU Kernel Discovery and Hardware-in-the-Loop Tile RSI on NVIDIA GB10*
- **Workspace Base:** `omega-mv` `4d378f011` (sanitized subset under `experiments/blank_to_sass_tile_rsi_gb10/`, `144 KB`, `PRIVACY_GATE_PASS` 0 leaks)
- **Publish Mode:** `PUBLISHED` (`10.5281/zenodo.25449413`, concept `10.5281/zenodo.25449412`, URL `https://zenodo.org/records/25449413`, `HTTP 200`)

## 1. Static Inspector (`omega-inspector scan --strict --json`)

| Source File | Verdict | `rc` | Functions | Edges | `max_regs` | `call_cycles` | `spill_regs` |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `src/omsci_blank_to_sass_tile_rsi_gb10.om` | `CLEAN` | `0` | `27` | `59` | `13` | `0` | `0` |
| `src/omsci_blank_to_sass_tile_rsi_gb10_bind.om` | `CLEAN` | `0` | `17` | `23` | `12` | `0` | `0` |
| `src/omsci_blank_to_sass_tile_rsi_gb10_publish.om` | `CLEAN` | `0` | `22` | `43` | `11` | `0` | `0` |

## 2. Evidentia v2 Native Proof (`OMEV02`, Zero Axioms, Mac == Spark Bit-Exact)

- Source: `proofs/BlankToSassTileRsiGb10.evp` (`10,646 B`, SHA-256 `19f0c4ede4c0f8caa9ea81ae919bd9f2b9d5b5fa077c711e00b97a9058fd7c5c`)
- Proof slab: `proofs/BlankToSassTileRsiGb10.omev2` (`104,516 B`, SHA-256 `d5118b80393e8afddcdd0a635e56c6f2979e6565ee02ca7a0e4e61cafdb70bb4`, byte-identical across MacBook and Spark)
- Goals table: `proofs/BlankToSassTileRsiGb10.goals.txt` (`4,312 B`, SHA-256 `93436d48d977684b44769b9b283c0781858b8912389cc656a1915a3fc8c51728`, byte-identical across MacBook and Spark)
- Replay: `OMEV02_KERNEL_V2_PASS profile=1 decls=79 slab_merkle_root=243f3138a8ceac30bf88e04c16fe5057ca49f6fc22b24153b655c206f9c18560 payload_sha256=ef004911ce718661528f3b167d0be31da5ef316d26eb5f322eb92170c36d397f axiom_mask=0 declared_axioms=NONE`
- Negative controls (identical MacBook and Spark): `NegClaimVendorBeat` (`store_rc=0, kernel_rc=76`), `NegAcceptOverfitChallenger` (`store_rc=0, kernel_rc=76`), `NegCircular` (`store_rc=74`), 1-byte `.omev2` tamper (`rc=74`)

## 3. OM-4, OM-3, Binder & 3-Platform `OMSC01` Capsule

- `proofs/BlankToSassTileRsiGb10.om4cap` (`2,082 B`, `2b8fc05dca671b6d3bd85b911b9fbde581e4b732727fed20921db3483301096a`): `OM4_CAP_VALID objs=10/10 fields=14/14 obs=255 evidence_tier=2 claim_tier=2`
- `proofs/BlankToSassTileRsiGb10.om4c` (`128 B`, `3a8bd30b23d5b57eb8e738585037ec433bf20f4fb447292bb96ba70f892ef2ae`, `fnv64=0x826cec315279821e`, `OM4C01_VERIFY_OK`)
- OM-3: `OM3C_SELFTEST_PASS checks=6/6 unit_cert=OK elim_parity=256/256 om3c01=OK tamper_rc=61 obs_rc=76 dom_rc=75`
- Binder: `TRSI_OM4_BIND_PASS decls=79 axioms=0 om4c=128B obs=255 tiers=2/2` (MacBook and Spark; `MUTANT_B` tamper `rc=61`)
- `OMSC01` 672-byte capsule (`paper/blank_to_sass_tile_rsi_gb10.omp`): `909cfbddbf2506d2fc6f59d268b88db6e4b75c5657a96724fde88794c735ff2d` (`omh08_x0=0xb96d68f99e62d3ef`, `root_digest=0x96e1eae27c0e4e93`), bit-exact across `a64macos`, Spark `a64linux`, and Spark `qemu-x86_64` (`7/7 gates, 6/6 negative controls`)

## 4. Stage S9 PDF, Lint & Rule 24 Mutants

- `omsci_paper_lint` (stdin mode `0`): `PAPER_LINT: PASS`
- `tectonic`: `OVERFULL_HBOX=0` (`66.81 KiB`); Spark `discovery-fulfill --check-layout`: `PRINCIPIA_LAYOUT_PASS`; all 3 rendered pages visually inspected
- Live Zenodo release (`publish_bundle.sh --zenodo-only`): `ZENODO PUBLISHED: 10.5281/zenodo.25449413` (`concept=25449412`, `https://zenodo.org/records/25449413`, `HTTP 200`)
- Post-release download verification: `13` files downloaded from `https://zenodo.org/api/records/25449413` (`HTTP 200`); `pdf`/`tex`/`omp`/`evp`/`omev2` `BIT_EXACT`; `SHA256SUMS.txt` `12/12 OK`; downloaded `.omev2` replayed `OMEV02_KERNEL_V2_PASS profile=1 decls=79 slab_merkle_root=243f3138a8ceac30bf88e04c16fe5057ca49f6fc22b24153b655c206f9c18560 payload_sha256=ef004911ce718661528f3b167d0be31da5ef316d26eb5f322eb92170c36d397f axiom_mask=0 declared_axioms=NONE`; downloaded `.omp` verified `{"tool":"omega-inspector","command":"verify-capsule","rc":0,"verdict":"PASS","omh08_x0":"0xb96d68f99e62d3ef","root_digest":"0x96e1eae27c0e4e93"}`
- Rule 24 mutants (4/4 caught): `MUTANT_A` (1-bit `.omp` byte 100 -> S9 `rc=62`, `0` B), `MUTANT_B` (1-byte binder tamper -> `rc=61`), `MUTANT_C` (em-dash -> `paper_lint` `rc=78`), `MUTANT_D` (`NegClaimVendorBeat.evp` -> `evidentia_kernel_v2` `rc=76`)

## 5. Honest GPU Scope & Limitations

- Physical NVIDIA GB10 (`gpu_verdict=PASS`, driver `580.173.02`, 12 quiet exclusive RSI windows, `g12/xid.log` = 0 B, `g11/xid.log` = 0 B, resident `qwen3.6-35b-a3b-fp8` healthy):
  - `g12/synth`: `FULL_WORKLOAD_GPU_PASS` (`workload_kind=gemm`, `gemm_shape=256x4096x384`, `payload_bytes=3008`, `XID_DELTA=0`, byte-exact vs cuBLASLt 130101 SHA-256 `c79c21dd6f7ffa8781239fa39f1e8003ed4ae24808a42a4c0ddc2c7a9aaae17f`, `414 ppb` rel L2).
  - `g11/bfparent`: `FULL_WORKLOAD_GPU_PASS` (`workload_kind=attention`, `sequence=256`, `heads=12`, `head_dim=32`, `payload_bytes=6288`, `XID_DELTA=0`).
- Prior art explicitly cited: Halide, TVM/Ansor/MetaSchedule, Triton, AlphaTensor, AlphaDev, KernelBench, AI CUDA Engineer.
- Limits disclosed: cuBLASLt (`2.353x`) and FlashAttention 2.8.3 (`1.720x`) remain faster; blank attention failed (`0/160` + `0/48`) and Repair used 13 human probes; attention omits row-max subtraction; earlier exploratory `t1` register-allocator Xid 13 fault (`L1362`, 145 Xid log lines) occurred prior to the register fix and all 12 clean `XID_DELTA=0` RSI windows.
