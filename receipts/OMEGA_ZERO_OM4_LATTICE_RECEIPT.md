# OMSC01 Auditable Verification Receipt — `OM4`: Exact 4-Bit Signed Integer Sub-Lattice for Zero-ULP Goldilocks Arithmetic on Blackwell GB10 `OMMA.SF.SP.168128` (`2026-11-29`)

- **Repository:** `zenodo` (`omsci` / `OMSC01` Paper `OZ08` — `OM4` specification, 10-theorem Lean 4.36.0 proof suite, 3-node `om4_pack.om`, and live DGX Spark HugeTLB L2 + driverless GB10 co-execution)
- **Author & Voice:** M. Drake Stapleton (solo human author, first-person singular `I`/`my`/`me`, transparent non-author `ai_disclosure`).
- **Purity Compliance:** `100%` pure seeded `OM-2` (`src/om4_pack.om`, `src/om4_gb10_live.om`, `src/omsci_oz_om4_witness.om`, `src/omsci_oz_om4_publish.om`), zero `gcc`, zero `.c`/`.h`, zero `libc` (`readelf -d`: `There is no dynamic section in this file`), zero CUDA, zero `nvidia.ko` (`nvidia_mods=0`), zero Python on the runtime path.
- **3-Node Cross-Platform Bit-Exact Capsule Parity (`Darwin/arm64 == DGX Spark Linux/aarch64 == Raspberry Pi 5 Linux/aarch64`):**
  - Capsule: `paper/oz_om4_lattice.omp` (`672` bytes, `omh08_x0=0x8f3f37929823270b`, `root_digest=0x5fcbea50f34ed936`)
  - Apple Silicon MacBook (`Darwin/arm64`): `SHA-256: cb8d175571f7380f88012022bbc013f60f47bde417211daf61da8c46ff875a5d`
  - NVIDIA DGX Spark (`Linux/aarch64`): `SHA-256: cb8d175571f7380f88012022bbc013f60f47bde417211daf61da8c46ff875a5d`
  - Raspberry Pi 5 (`Linux 7.0.0-1023-raspi aarch64`): `SHA-256: cb8d175571f7380f88012022bbc013f60f47bde417211daf61da8c46ff875a5d`

## Verification Summary

1. **Formal Lean 4.36.0 Kernel Proofs (`proofs/Om4LatticeProofs.lean` + `proofs/Om4PackProofs.lean`, `PASS`):**
   - `Om4LatticeProofs.lean` (`6/6` theorems): `5/6` axiom-free `[]`, `1/6` `[propext]` (`0` warnings, `0 sorry`, `0 native_decide`). Proves unique canonical zero (`0x8` rejected), gap-free `OM4-B8` (`[-4..+4]`) round-trip & `2^64 < 8^22`, all 6 `FP32` `2^24` (`0 ULP`) tile horizons (`910`, `1,820`, `1`, `8,192`, `16,384`, `64`), `UE8M0` shift fusion, and `2` broken-model negative controls (`911`/`65`/`2` overflow and `0x8`/`±5` rejection).
   - `Om4PackProofs.lean` (`4/4` theorems): `1/4` axiom-free `[]`, `3/4` `[propext, Classical.choice, Quot.sound]` (`0` warnings, `0 sorry`, `0 native_decide`). Proves `4*(8^22-1)/7 > 2^64-1` carry-free 22nd digit, exact 6 canonical SM121 2:4 selectors `{0x4,0x8,0x9,0xC,0xD,0xE}` + lossless dual-slice quad decomposition, `UE8M0` `[128,134] ⊂ [1,254]` validity, and invalid 2:4 selector refusal.
2. **Portable Pure-`OM-2` `src/om4_pack.om` (`16 KB` Zero-Libc ELF, 3-Node Bit-Identical, `PASS`):**
   - Verified identically on Apple Silicon MacBook, DGX Spark, and Raspberry Pi 5: `vecs=256`, `k=128`, **`elems_rt=65,536 / 65,536`** (plus `4/4` edge `u64`s `0`, `1`, `GF_P-1`, `0xffffffffffffffff`), **`dots_exact=256 / 256`**, **`ulp_err=0`** across `123,904` live `f32` tile checks, **`neg_ctrls=6/6`** (`0x8 -> rc=81`, `FP32` overflow `-> rc=82`, bad digit `-> rc=83`, invalid 2:4 selector `-> rc=84`, `UE8M0` `0x00/0xFF -> rc=85`, dense `nnz=3` strict quad `-> rc=86`), **`crystal_digest=0x625068d07cc69c0f`**.
3. **Live DGX Spark Cortex-X925 `2 MiB` HugeTLB L2 + Driverless Blackwell GB10 Co-Execution (`src/om4_gb10_live.om`, `run_spark_om4_gb10.sh`, `MICROKERNEL_SASS_PASS`, `XID_DELTA=0`):**
   - Stages `256` packed `K=128` `OMX1` crystals (`585,728 B` = `27.93%` of private `2 MiB` L2) in CPU 9's `2 MiB` HugeTLB frame, verifies `256/256` exact `0 ULP` Goldilocks dot products (`crystal_digest=0x625068d07cc69c0f`), and co-executes `256` live driverless Blackwell GB10 `BAR0+0xbb0090` VFIO SASS doorbell ticks (`PID 65204` untouched, `nvidia_mods=0`, `dmesg_lines=1551->1551`, `XID0=0`, `XID1=0`, `XID_DELTA=0`, `payload_bytes=512`): `gpu_hw_min_ns=3456`, `gpu_hw_p50_ns=5584`, `gpu_hw_p99_ns=145105`, `fault_st=0x0000000000000000`, `neg_ctrls=3/3`.
4. **Wolfram `math-check` Receipt:** `receipts/wolfram_om4_lattice_checks.md` (`20/20` exact integer & horizon checks, zero warnings).
5. **Immutable Prior Manifests:** `SHA256SUMS.txt`, `paper/oz_SHA256SUMS.txt`, `paper/oz_vault_SHA256SUMS.txt`, and `paper/oz_gene_SHA256SUMS.txt` remain `100% OK` and untouched; new artifacts are sealed in `paper/oz_om4_SHA256SUMS.txt`.
- **Zenodo Live Permanent DOI (`publish_oz_om4.sh`, `13/13` artifacts published & HTTP 200 verified):**
  - `oz_om4_lattice`: DOI `10.5281/zenodo.24662414` — `https://zenodo.org/records/24662414` (`paper/oz_om4_lattice.publication.json`, status `published`)
- **alphaXiv Live Publication (`publish_oz_om4.sh`, pure-`OM-2` `omsci_alphaxiv` gated with `ai_disclosure` & HTTP 200 verified):**
  - `oz_om4_lattice`: `https://www.alphaxiv.org/abs/2611.om4-exact-4-bit-signed-integer-sub-lattice-gb10` (`pdfId: 756af421-5d2e-4f0b-a9eb-9e655cf0c962`, `paper/oz_om4_lattice.alphaxiv.json`)
- **Prior Paper 7 Reference:** `https://zenodo.org/records/24662151`, `https://www.alphaxiv.org/abs/2611.sub-microsecond-24-byte-executable-gene-teleportation`

```yaml
audit_metadata:
  verdict: PASS
  workload_scope: MICROKERNEL_SASS_PASS
  payload_bytes: 512
  xid_delta: 0
  lean_files_passed: 2
  lean_files_total: 2
  theorems_passed: 10
  sorry_count: 0
  native_decide_count: 0
  axioms: [propext, Classical.choice, Quot.sound]
  negative_control: refuted (0x8 neg-zero rc=81 + FP32 911/65/2 overflow rc=82 + out-of-lattice digit rc=83 + invalid 2:4 selector rc=84 + UE8M0 0x00/0xFF rc=85 + strict nnz=3 quad rc=86 + 3x VFIO controls + capsule tamper rc=61 + LIVE0/PUBX0 rc=67 + 3 axiom-free Lean 4 broken-model controls)
  broken_model_controls:
    - { name: "neg_ctrl_fp32_overflow_past_2p24", refuted: true }
    - { name: "neg_ctrl_neg_zero_and_gap_rejected", refuted: true }
    - { name: "neg_ctrl_2to4_invalid_selector_rejected", refuted: true }
```
