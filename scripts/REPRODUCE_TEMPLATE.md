# Reproducibility & Scope Guide — Zenodo Record {{RECORD_ID}}

**Title:** {{TITLE}}  
**Author:** M. Drake Stapleton (ORCID: `0009-0002-6890-7111`)  
**Source Repository:** https://github.com/drakestapleton/omega-principia (canonical mirror: https://interplane.io/drakestapleton/omega-principia, branch `main`; parent commit `{{SOURCE_REV}}` at archive build time)  
The deposit contains the manuscript, capsule, Evidentia source and certificate, Omega sources and checksums. The parent revision may predate the paper.
**Dual License:** Manuscript text and figures are licensed under `CC-BY-4.0` (Zenodo metadata); attached `.om` and `.evp` source code files carry `SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`.

---

## 1. Epistemic Scope Separation (What Is Proved vs. Replayed vs. Hardware-Measured)

This archive separates three distinct evidence tiers—do not conflate them:

1. **Evidentia OMEV02.** The kernel checks the declarations encoded by `{{EVP_FILE}}` in `{{CERT_FILE}}`. Review the theorem statements, dependencies and correspondence to executable code separately.
2. **CPU-Reproducible Pure Seeded Omega (`OM-2`) Units & `.omp` Capsules:** All attached `.om` collider/witness/publisher units (`{{OM_FILES}}`) compile deterministically with the pinned Omega compiler (`omc`) and reproduce the attached 672-byte `OMSC01` capsule(s) (`{{OMP_FILES}}`) bit-for-bit on standard Apple Silicon (`Darwin/arm64`) or Linux (`aarch64` / `x86_64`) CPUs.
3. **Hardware-Specific Measurements (Not Re-Executed by CPU Replay):** Any NVIDIA Blackwell GB10 (`SM121` / `vfio-pci` ARM SMMUv3) GPU throughput, `*_sm121_*.om` kernel runs, `*_20core.om` Grace ARMv9 timings, or live service measurements reported in the manuscript are archived hardware measurements requiring physical DGX Spark GB10 hardware (`Linux/aarch64`, `IOMMU group 20`, `nvidia_mods=0`). CPU-only verification confirms source compilation and capsule integrity, not historical GPU launch telemetry.

---

## 2. Verify Archive Integrity (`SHA256SUMS.txt`)

Every non-manifest file in this Zenodo deposit (including `.pdf`, `.tex`, `.omp`, `.evp`, `.omev2`, `REPRODUCE.md`, and all attached `.om` sources) is covered by `SHA256SUMS.txt`:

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

### Evidentia OMEV02
Use `evidentia_store` and the independent `evidentia_kernel_v2` from `omega-evidentia`.

---

## 4. Exact Self-Contained Verification Commands (Run Directly in Download Directory)

### A. Rebuild the certificate and replay the archived bytes
```sh
set -e
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
evidentia_store author "{{EVP_FILE}}" "$tmp/rebuilt.omev2"
cmp "$tmp/rebuilt.omev2" "{{CERT_FILE}}"
evidentia_kernel_v2 --verify-v2 "{{CERT_FILE}}" --no-axioms
```
Expect `OMEV02_KERNEL_V2_PASS` and `declared_axioms=NONE`. Compare the reported root with the reviewed proof root.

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
{ printf 'VERI'; cat {{PRIMARY_OMP}}; } | /tmp/omsci_core

# 1-bit tamper negative control at byte 192 (must fail closed with rc=61):
cp {{PRIMARY_OMP}} /tmp/tampered.omp
printf '\000' | dd of=/tmp/tampered.omp bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
{ printf 'VERI'; cat /tmp/tampered.omp; } | /tmp/omsci_core ; echo "tamper_rc=$?"

# Wrong-length trailing-byte negative control (673 bytes, must fail closed with rc=61):
cp {{PRIMARY_OMP}} /tmp/trailing.omp && printf 'X' >> /tmp/trailing.omp
{ printf 'VERI'; cat /tmp/trailing.omp; } | /tmp/omsci_core ; echo "trailing_rc=$?"
```

### D. Full Repository Gate (Latest `main`)
```sh
git clone https://github.com/drakestapleton/omega-principia.git
cd omega-principia
sh verify_node.sh
sh gate_all.sh --check-sums
```
