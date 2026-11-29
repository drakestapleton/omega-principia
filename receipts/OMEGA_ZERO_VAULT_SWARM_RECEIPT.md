# OMSC01 Auditable Verification Receipt — Full-Vault 28,000-Orbit Eigen-Swarm, Equal-Budget MoE Comparison, 2 MiB HugeTLB L2 Residency & Driverless GB10 Full-APU Co-Execution (`2026-11-29`)

- **Repository:** `zenodo` (`omsci` / `OMSC01` empirical follow-up retiring all four previously deferred milestones from Paper 3 `oz_eigen_swarm`, DOI `10.5281/zenodo.24658930`)
- **Author & Voice:** M. Drake Stapleton (solo human author, first-person singular `I`/`my`/`me`, transparent non-author `ai_disclosure`).
- **Purity Compliance:** `100%` pure seeded `OM-2` (`src/omsci_vault_sieve.om`, `src/omsci_kmedoids_20core.om`, `src/omsci_moe_vs_swarm.om`, `src/omsci_l2_apu_residency.om`, `src/omsci_oz_vault_witness.om`, `src/omsci_oz_vault_publish.om`), zero `gcc`, zero `.c`/`.h`, zero `libc` (`readelf -d`: `There is no dynamic section in this file`), zero CUDA, zero `nvidia.ko` (`nvidia_mods=0`), zero Python on the runtime path.
- **3-Node Cross-Platform Bit-Exact Capsule Parity (`Darwin/arm64 == DGX Spark Linux/aarch64 == Raspberry Pi 5 Linux/aarch64`):**
  - Capsule: `paper/oz_eigen_swarm_vault.omp` (`672` bytes, `omh08_x0=0xa86e0df99e029849`, `root_digest=0x716057a63146f597`)
  - Apple Silicon MacBook (`Darwin/arm64`, `~/.local/bin/omc` `target a64macos` + ad-hoc `codesign`): `SHA-256: 95214b3e73e7f156cb4bcbbb5fc460cbae597aa0410e8d03011666fe6ffa2952`
  - NVIDIA DGX Spark (`Linux/aarch64`, `~/canon/omega-mv/seed/out/omc`, zero-libc static ELF): `SHA-256: 95214b3e73e7f156cb4bcbbb5fc460cbae597aa0410e8d03011666fe6ffa2952`
  - Raspberry Pi 5 (`Linux 7.0.0-1023-raspi aarch64`, static ELF `printf CAP6 | omsci_oz_vault_witness`): `SHA-256: 95214b3e73e7f156cb4bcbbb5fc460cbae597aa0410e8d03011666fe6ffa2952`

## Empirical Verification Summary (DGX Spark GB10 + 20-Core Grace)

1. **Full-Vault 28,000-Orbit Sieve (`src/omsci_vault_sieve.om`, `PASS`):**
   - Vault corpus: `/dev/shm/eng_omega_ag.slab` (`83.3 MB`) + `/dev/shm/eng_omega_wt.slab` (`18.2 MB`), `537 ms`.
   - `raw_fns=158,071` → `set1_byte=37,755` → `set2_ast=32,944` → `set3_orbits=32,768` → `selected=28,000` (`train=25,200`, `test=2,800`, `0%` sibling leakage; `alg_orbits=38`, `merged_twins=125,303`).
   - Negative control (naive shard split): `shard_leaked=14,841 / 15,242` (`97.37%` empirical sibling leakage).
2. **20-Core Grace Parallel `FasterPAM` $k$-Medoids (`src/omsci_kmedoids_20core.om`, `PASS`):**
   - All 20 Grace ARMv9 cores (`10x X925` CPUs `5..9,15..19` + `10x A725` CPUs `0..4,10..14`), `med9_ms=2,854`.
   - `td_k1=8,424,172` → `td_k16=6,249,332` → `td_k64=5,092,876` → `td_k256_init=5,678,764` → `td_k256_final=3,910,196` (`-53.58%` vs `k=1`, `-31.14%` via `258` exact swaps).
   - Negative control (`OMH08` 512-bit Hamming clustering): `td_l1=9,385,760` (`2.40x` worse than `FasterPAM`, worse than `k=1`).
3. **Equal-Budget (`937,984`-byte) 256-Strand `OLLMSP02` W4 Swarm vs. Jointly Trained MoE (`src/omsci_moe_vs_swarm.om`, `PASS`):**
   - Held-out `2,800` unseen canonical orbits (`64,385` tokens, `2,800/2,800` exact lossless 8-bit `rANS` round-trip on both M2A and M3A, `carry_drift=0`, `4/4` negative controls including `rc=61` tamper & `rc=68` stale `version_tag`).
   - `bits_swarm256_1b=152,034` (`2.361` b/tok, `-13.28%` vs `k=1` `175,308`, `2,084/2,800 = 74.43%` fit in 24B, `58` L2 lines/prog) vs. `bits_jmoe_seq=200,561` (`3.115` b/tok) vs. `bits_jmoe_tok=268,078` (`4.164` b/tok, `3.32` experts/prog) vs. `bits_swarm256_0b=286,297` (`4.447` b/tok).
4. **2 MiB HugeTLB L2 Color-Locking, Live `armv8_pmuv3_1` Hardware PMU & Driverless GB10 Full-APU (`src/omsci_l2_apu_residency.om`, `run_spark_full_apu.sh`):**
   - Cortex-X925 CPU 9 private `2 MiB` 8-way L2 (`4,096` sets, `64 B` line, `shared_cpu_list=9`).
   - **Honest Hardware Boundary (UEFI ACPI `MPAM` Absent):** NVIDIA Grace UEFI omits `/sys/firmware/acpi/tables/MPAM` (`/sys/fs/resctrl` unmounted despite `CONFIG_ARM64_MPAM=y`), so architectural ARM MPAM way-mask lockdown is unavailable on current firmware; physical L2 page-color pinning is achieved instead via a single `2 MiB` HugeTLB frame (`PA[20:0]` contiguous, `<= 4/8` ways per L2 set).
   - `L2_WARM_2M_HUGETLB` vs `L1_WARM_4K_UNCOLORED` (`50,000` routed decodes): `l2d_refill` `119,233 -> 67,345` (`-43.52%`), `l2d_wb` `83,479 -> 46,059` (`-44.83%`), `l2_tlb` `7,414 -> 5,481` (`-26.07%`), `l3d_refill` `19,899 -> 8,130` (`-59.14%`), `dram_miss` `19,919 -> 8,152` (`-59.07%`), `med9=596 ns/op` vs `L3_WARM_TOKEN_MOE` `2,493 ns/op` (`4.18x` slower) and `L5_NEG_4MIB_EVICT` `24,378,568` refills (`362x` higher).
   - **Driverless Blackwell GB10 Full-APU Co-Execution (`MICROKERNEL_SASS_PASS`, `XID_DELTA=0`):** Live VFIO doorbell reflex over `/tmp/omega_vfio_reflex.shm` (`payload_bytes=512`, `nvidia_mods=0`, `dmesg_lines=1545->1545`, `XID0=0`, `XID1=0`, `XID_DELTA=0`): `ticks=256 l2_huge_locked=1 min_ns=8576 p50_ns=10512 p95_ns=10863 p99_ns=12544 fault_st=0x0000000000000000 neg_ctrls=3/3`.

## Formal & Mathematical Verification

- **Wolfram Ground-Truth Receipt (`math-check`):** `receipts/wolfram_vault_swarm_checks.md` (zero warnings, verbatim queries + outputs, including exact `51.40%` = `0.51395849` uncolored 4-KiB overflow probability).
- **Lean 4.36.0 Kernel Proof Suite (`proofs/EigenSwarmVaultProofs.lean`):** `9/9` theorems PASS on DGX Spark `~/.elan/bin/lean` (`0` warnings, `0 sorry`, `0 native_decide`, `3/9` axiom-free `[]`, `6/9` strictly within `[propext, Classical.choice, Quot.sound]`, `3/3` broken-model negative controls refuted).
- **Immutable Prior Manifests:** `SHA256SUMS.txt` (`37/37 OK`) and `paper/oz_SHA256SUMS.txt` (`100% OK`) remain untouched; new artifacts are sealed in `paper/oz_vault_SHA256SUMS.txt`.
- **Zenodo Live Permanent DOI (`publish_oz_vault.sh`, `13/13` artifacts published & HTTP 200 verified):**
  - `oz_eigen_swarm_vault`: DOI `10.5281/zenodo.24660705` — `https://zenodo.org/records/24660705` (`paper/oz_eigen_swarm_vault.publication.json`, status `published`)
- **alphaXiv Live Publication (`publish_oz_vault.sh`, pure-`OM-2` `omsci_alphaxiv` gated with `ai_disclosure` & HTTP 200 verified):**
  - `oz_eigen_swarm_vault`: `https://www.alphaxiv.org/abs/2611.eigen-swarm-full-vault-l2-residency` (`pdfId: 4b1a63bd-6b69-4202-9685-95cf8d308ad0`, `paper/oz_eigen_swarm_vault.alphaxiv.json`)
- **Parent Paper 3 Reference:** `https://zenodo.org/records/24658930`, `https://www.alphaxiv.org/abs/2611.eigen-swarm-proposed-l2-specialist-swarm`

```yaml
audit_metadata:
  verdict: PASS
  workload_scope: MICROKERNEL_SASS_PASS
  payload_bytes: 512
  xid_delta: 0
  lean_files_passed: 1
  lean_files_total: 1
  theorems_passed: 9
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: refuted (shard-split 97.37% leakage + OMH08 Hamming 2.40x worse + 4x rANS/MoE controls + 9-way conflict & 4 MiB eviction + 3x VFIO controls + 1-bit tamper rc=61 + cross-paper rc=61 + LIVE0/PUBX0 rc=67 + 3 axiom-free Lean 4 broken-model controls)
  broken_model_controls:
    - { name: "neg_ctrl_shard_split_allows_sibling_leakage", refuted: true }
    - { name: "neg_ctrl_9_ways_exceed_x925_l2_associativity", refuted: true }
    - { name: "neg_ctrl_uncolored_4k_allows_set_overflow", refuted: true }
```
