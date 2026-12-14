# Reproducibility & Scope Guide — Zenodo Record omega_conductor_zero_baseline_rank1

**Title:** Verified Discovery Report: omega conductor zero baseline rank1  
**Author:** M. Drake Stapleton (ORCID: `0009-0002-6890-7111`)  
**Source Repository:** https://github.com/drakestapleton/omega-principia (canonical mirror: https://interplane.io/drakestapleton/omega-principia, branch `main`; parent commit `268b0251eb5d` at archive build time)  
**Self-Contained Archive:** Every file required to verify this record (manuscript `.pdf`/`.tex`, 672-byte `.omp` capsule, Lean 4.36.0 `.lean` proofs, pure-`OM-2` `.om` sources, and `SHA256SUMS.txt`) is attached directly in this Zenodo deposit; do not assume parent commit `268b0251eb5d` (which predates the post-publication landing commit) already contains this paper's files—clone latest `main` for repository-wide gates.  
**Dual License:** Manuscript text and figures are licensed under `CC-BY-4.0` (Zenodo metadata); attached `.om` and `.lean` source code files carry `SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`.

---

## 1. Epistemic Scope Separation (What Is Proved vs. Replayed vs. Hardware-Measured)

This archive separates three distinct evidence tiers—do not conflate them:

1. **Formal Lean 4.36.0 Proofs (Kernel-Verified):** Only the exact theorem statements inside the attached `.lean` file(s) (`OmegaConductorZeroBaselineRank1Law.lean`) are mechanically proved by the Lean 4.36.0 kernel (`0 sorry`, `0 native_decide`, axioms subset of `{propext, Classical.choice, Quot.sound}`). Consult each theorem's exact type signature for whether it proves a finite exhaustive check, an algebraic identity, or a conditional structural lemma.
2. **CPU-Reproducible Pure Seeded Omega (`OM-2`) Units & `.omp` Capsules:** All attached `.om` collider/witness/publisher units (`omsci_omega_conductor_zero_baseline_rank1.om omsci_omega_conductor_zero_baseline_rank1_publish.om`) compile deterministically with the pinned Omega compiler (`omc`) and reproduce the attached 672-byte `OMSC01` capsule(s) (`omega_conductor_zero_baseline_rank1.omp`) bit-for-bit on standard Apple Silicon (`Darwin/arm64`) or Linux (`aarch64` / `x86_64`) CPUs.
3. **Hardware-Specific Measurements (Not Re-Executed by CPU Replay):** Any NVIDIA Blackwell GB10 (`SM121` / `vfio-pci` ARM SMMUv3) GPU throughput, `*_sm121_*.om` kernel runs, `*_20core.om` Grace ARMv9 timings, or live service measurements reported in the manuscript are archived hardware measurements requiring physical DGX Spark GB10 hardware (`Linux/aarch64`, `IOMMU group 20`, `nvidia_mods=0`). CPU-only verification confirms source compilation and capsule integrity, not historical GPU launch telemetry.

---

## 2. Verify Archive Integrity (`SHA256SUMS.txt`)

Every non-manifest file in this Zenodo deposit (including `.pdf`, `.tex`, `.omp`, `.lean`, `REPRODUCE.md`, and all attached `.om` sources) is covered by `SHA256SUMS.txt`:

```sh
shasum -a 256 -c SHA256SUMS.txt
# On Linux: sha256sum -c SHA256SUMS.txt
```

---

## 3. Pinned Toolchains

### Seeded Omega Compiler (`omc`) — Synchronized Canonical `omega-mv` `dbc6fed8c`
- **macOS Apple Silicon (`Darwin/arm64`):** `omega-compiler-dbc6fed8c-macos-arm64.tar.gz`  
  Pinned binary SHA-256: `abff506006ed4b6f92312f9bcfbac644f2ba6ef9da1053ec012693a7f440377c`
- **Linux AArch64 (DGX Spark / Raspberry Pi 5):** `omega-compiler-dbc6fed8c-linux-aarch64.tar.gz`  
  Pinned binary SHA-256: `6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173`
- **Linux x86_64 (native & WSL 2):** `omega-compiler-dbc6fed8c-linux-x86_64.tar.gz`  
  Pinned binary SHA-256: `3b145ba1d8a82453fec5b542d2ae6ed8faf744eeb1d82cf19b41186249f73fcc`
- Verified downloads & `.sha256` manifests: https://interplane.io/omega/#downloads (in-repo pins in `TOOLCHAIN_PIN.sha256`; run `sh verify_node.sh` from the repository).

### Lean 4 Kernel
- **Official Lean 4.36.0** (`leanprover/lean4` commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, zero Mathlib required for standalone `proofs/*.lean` files).

---

## 4. Exact Self-Contained Verification Commands (Run Directly in Download Directory)

### A. Check Lean 4.36.0 Proofs (`0 sorry`, `0 native_decide`, standard axioms)
```sh
lean --version   # Expect Lean (version 4.36.0, ...)
lean OmegaConductorZeroBaselineRank1Law.lean
```
Because `lean` still exits `0` when a proof uses `sorry` (emitting `sorryAx` only in the `#print axioms` report), capture stdout/stderr and fail closed on forbidden axioms:
```sh
lean <file>.lean > /tmp/lean_check.out 2>&1
! grep -Eq 'sorryAx|native_decide|ofReduceBool|trustCompiler' /tmp/lean_check.out
```
All declarations must depend only on a subset of `{propext, Classical.choice, Quot.sound}`.

### B. Compile Pure Seeded `OM-2` Sources (`omc`)
On **macOS Apple Silicon (`Darwin/arm64`)**:
```sh
# Portable host units (collider / witness / publisher):
{ printf 'target a64macos\n'; cat <unit>.om; } | omc > /tmp/<unit>
chmod +x /tmp/<unit> && codesign -s - -f /tmp/<unit>
```
On **Linux AArch64** (required for `*_20core.om`, `vfio_compute_v3.om`, and `*_sm121_*.om` Spark units; also cross-compilable on macOS by omitting `target a64macos`):
```sh
omc < <unit>.om > /tmp/<unit>
chmod +x /tmp/<unit>
```
On **Linux x86_64 / WSL 2**:
```sh
{ printf 'target x86linux\n'; cat <unit>.om; } | omc > /tmp/<unit>
chmod +x /tmp/<unit>
```
*(Units referencing `note @prelude omsci` prepend `omsci_prelude.om` after the `om2` header; `omega-inspector` builds via `omega-inspector/build.sh`; `omsci_su2_gb10_sass.om` is an SM121 GPU SASS kernel.)*

### C. Verify the 672-Byte `OMSC01` Capsule (`.omp`) & Tamper Control
Using `omsci_core` (compiled from `src/omsci_core.om` in `omega-principia` or attached here):
```sh
# Intact capsule (must exit 0):
{ printf 'VERI'; cat omega_conductor_zero_baseline_rank1.omp; } | /tmp/omsci_core

# 1-bit tamper negative control at byte 192 (must fail closed with rc=61):
cp omega_conductor_zero_baseline_rank1.omp /tmp/tampered.omp
printf '\000' | dd of=/tmp/tampered.omp bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
{ printf 'VERI'; cat /tmp/tampered.omp; } | /tmp/omsci_core ; echo "tamper_rc=$?"

# Wrong-length trailing-byte negative control (673 bytes, must fail closed with rc=61):
cp omega_conductor_zero_baseline_rank1.omp /tmp/trailing.omp && printf 'X' >> /tmp/trailing.omp
{ printf 'VERI'; cat /tmp/trailing.omp; } | /tmp/omsci_core ; echo "trailing_rc=$?"
```

### D. Full Repository Gate (Latest `main`)
```sh
git clone https://github.com/drakestapleton/omega-principia.git
cd omega-principia
sh verify_node.sh
sh gate_all.sh --check-sums
```
