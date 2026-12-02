# Reproducibility & Verification Guide — Paper #70 `v1.0.1` (`qec_stabilizer_world_records`)

**Title:** Three Pure Binary Quantum Stabilizer Codes with Exact Lean-Certified Distances ([[101, 68, 7]], [[104, 71, 7]], [[244, 218, 5]]): Pure-Omega Expurgation and Zero-Gap Lean 4.36.0 Formalization  
**Version:** `1.0.1` (Concept DOI `10.5281/zenodo.24732847`)  
**Author:** M. Drake Stapleton (ORCID: `0009-0002-6890-7111`)  
**Source Repository:** https://github.com/drakestapleton/omega-principia (canonical mirror: https://interplane.io/drakestapleton/omega-principia, branch `main`)  
**Self-Contained Archive:** Every file required to verify all theorems, exact distances `d = 7, 7, 5`, 672-byte capsule, all 3 discovery logs, and all 72 sorted-syndrome chunk files is attached directly in this Zenodo deposit; all commands below execute locally in the unpacked Zenodo download directory with zero external fetches.  
**Dual License:** Manuscript text and figures are licensed under `CC-BY-4.0` (Zenodo metadata); attached `.om` and `.lean` source code files carry `SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception`.

---

## 1. Epistemic Scope Separation

1. **Standalone Lean 4.36.0 Kernel Proofs (Zero Mathlib):** All **`81` unique `.lean` files** (`9` core files attached directly + `72` chunk files inside the three deterministic `.tar.gz` archives) total **`5,010` public `theorem` declarations** (`194` core + `4,816` chunk) + **`8` `private theorem` declarations** (in `QECExactDist.lean`) = **`5,018` total `theorem` declarations** (`0` `lemma`, `9/9` broken-model negative controls `neg_ctrl_*`, `0 sorry`, `0 admit`, `0 native_decide`, `#print axioms` strictly subset of `[propext, Classical.choice, Quot.sound]`). `QECExactDist.lean` upgrades all three codes from lower bounds ($d \ge 7, \ge 7, \ge 5$) to **exact pure minimum distances $d = 7, 7, 5$** (`PureDistanceExact7`, `PureDistanceExact5`).
2. **Checked-Sources Priority Scope (2026-12-01):** Novelty is audited against Grassl's `codetables.de`, Marin Girard (`arXiv:2611.08744`), Chris Dzoba (`arXiv:2610.24025`), Quantavane (`quantavane.com/results/records.json`, where `[[253,227,5]]` and `[[140,117,5]]` were explicitly excluded), and the recent 200-entry feed `palomar-registry.org/recent.json` (not an exhaustive registry). `[[101, 68, 7]]` and `[[104, 71, 7]]` remain strictly clear of all Grassl, Girard, Dzoba, and Quantavane closures (including 1-qubit gauge-fix + linear solve) and realize open cells in Girard's `predicted_gains.csv`. `[[244, 218, 5]]` raises Grassl's published table (`4 -> 5`) and exceeds Girard's `raised_entries.csv`, while deterministic 1-qubit $Z_0$-gauge-fix + $\mathbb{F}_2$ linear solve on Girard's Nov. 2026 `[[245, 220, 5]]` matrix (`n245_k220_d05.txt`) yields `[[244, 219, 5]]`. Prior Lean-verified nonadditive QEC work also exists (`PRX Intelligence`, Nov. 23, 2026).
3. **CPU-Reproducible Pure Seeded Omega (`OM-2`) Units & `.omp` Capsule:** All **`6` attached `.om` sources** (`omsci_qec_stabilizer_world_records.om` `32,808 B` source / `31,640 B` Linux AArch64 ELF, `omsci_qec_expurgate.om` `24,026 B`, `omsci_qec_expurgate_hc.om` `24,998 B`, `omsci_qec_expurgate_d5_256.om` `22,363 B`, `omsci_qec_stabilizer_world_records_publish.om`, and `omsci_core.om` `14,746 B`) compile deterministically with pinned seeded `omc` (zero C, zero `gcc`, zero CUDA). No GPU computation is claimed.

---

## 2. Verify Archive Integrity (`SHA256SUMS.txt`)

```sh
shasum -a 256 -c SHA256SUMS.txt
# On Linux: sha256sum -c SHA256SUMS.txt
```

---

## 3. Verify All 81 Standalone Lean 4.36.0 Files (From Scratch, Flat Directory)

Requires official **Lean 4.36.0** (`leanprover/lean4` commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, zero Mathlib):

```sh
lean --version
tar -xzf qec_lean_chunks_101_68_7.tar.gz
tar -xzf qec_lean_chunks_104_71_7.tar.gz
tar -xzf qec_lean_chunks_244_218_5.tar.gz

# Build soundness kernels, per-code definitions/chunks/certificates, and exact-distance module:
lean -o QECSoundness.olean QECSoundness.lean
lean -o QECSoundnessD5.olean QECSoundnessD5.lean
for c in 101_68_7 104_71_7 244_218_5; do
  LEAN_PATH=. lean -o "QEC${c}_Def.olean" "QEC${c}_Def.lean"
  for f in QEC${c}_Chunk*.lean; do
    LEAN_PATH=. lean -o "${f%.lean}.olean" "$f"
  done
  LEAN_PATH=. lean -o "QEC${c}_Cert.olean" "QEC${c}_Cert.lean"
done
LEAN_PATH=. lean QECExactDist.lean
```

Audit exact public vs. private theorem counts and zero-sorry / zero-`native_decide` hygiene across all 81 `.lean` files:

```sh
grep -hE '^theorem '         QEC*.lean | wc -l   # Expect: 5010 (194 core + 4816 chunk)
grep -hE '^private theorem ' QEC*.lean | wc -l   # Expect:    8 (total = 5018)
grep -hE '\b(sorry|admit|native_decide)\b' QEC*.lean || echo "CLEAN: 0 hits"
```

---

## 4. Verify All 6 Pure Seeded `OM-2` Sources, 3/3 Byte-Exact Discovery Logs & `.omp` Capsule

Using pinned seeded `omc` (`https://interplane.io/omega/downloads/`):

On **macOS Apple Silicon (`Darwin/arm64`)**:
```sh
for unit in omsci_qec_stabilizer_world_records omsci_qec_expurgate omsci_qec_expurgate_hc omsci_qec_expurgate_d5_256 omsci_qec_stabilizer_world_records_publish omsci_core; do
  { printf 'target a64macos\n'; cat "${unit}.om"; } | omc > "/tmp/${unit}"
  chmod +x "/tmp/${unit}" && codesign -s - -f "/tmp/${unit}"
done
```
*(On **Linux AArch64**, omit `target a64macos` and `codesign`: `omc < "${unit}.om" > "/tmp/${unit}" && chmod +x "/tmp/${unit}"`. On **Linux x86_64 / WSL 2**, use `target x86linux` and omit `codesign`.)*

### A. Reproduce All 3 Discovery Stabilizer Logs Byte-for-Byte
```sh
/tmp/omsci_qec_expurgate        101 74 6   42 400 > /tmp/repro_101.log
cmp stabilizers_101_68_7.log /tmp/repro_101.log && echo "DISCOVERY_101_BYTE_EXACT: PASS"

/tmp/omsci_qec_expurgate_hc     104 78 7 8001 400 > /tmp/repro_104.log
cmp stabilizers_104_71_7.log /tmp/repro_104.log && echo "DISCOVERY_104_BYTE_EXACT: PASS"

/tmp/omsci_qec_expurgate_d5_256 244 222 4 4005 400 > /tmp/repro_244.log
cmp stabilizers_244_218_5.log /tmp/repro_244.log && echo "DISCOVERY_244_BYTE_EXACT: PASS"
```

### B. Run Exhaustive 9,778,173-Syndrome Verifier, Capsule Parity & 1-Bit Tamper Controls
```sh
# 1. Live exhaustive verification (9,778,173 syndromes, 5/5 runtime controls, 6/6 capsule guards):
/tmp/omsci_qec_stabilizer_world_records < /dev/null

# 2. Reproduce qec_stabilizer_world_records.omp (672 B) bit-for-bit:
printf 'CAPS' | /tmp/omsci_qec_stabilizer_world_records > /tmp/rebuilt_qec.omp
cmp qec_stabilizer_world_records.omp /tmp/rebuilt_qec.omp && echo "CAPSULE_BIT_EXACT: PASS"

# 3. Verify intact capsule via omsci_core (must exit 0):
{ printf 'VERI'; cat qec_stabilizer_world_records.omp; } | /tmp/omsci_core

# 4. 1-bit tamper negative control at byte 192 (must fail closed with rc=61):
cp qec_stabilizer_world_records.omp /tmp/tampered_qec.omp
printf '\000' | dd of=/tmp/tampered_qec.omp bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
{ printf 'VERI'; cat /tmp/tampered_qec.omp; } | /tmp/omsci_core ; echo "core_tamper_rc=$?"
{ printf 'TEX1'; cat /tmp/tampered_qec.omp; } | /tmp/omsci_qec_stabilizer_world_records_publish > /tmp/tampered_qec.tex ; echo "pub_tamper_rc=$?"

# 5. Reproduce LaTeX manuscript bit-for-bit from the verified capsule:
{ printf 'TEX1'; cat qec_stabilizer_world_records.omp; } | /tmp/omsci_qec_stabilizer_world_records_publish > /tmp/rebuilt_qec.tex
cmp qec_stabilizer_world_records.tex /tmp/rebuilt_qec.tex && echo "TEX_BIT_EXACT: PASS"
```
