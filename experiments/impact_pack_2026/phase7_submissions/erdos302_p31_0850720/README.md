# Open Erdős Problem #302 (`< 0.850720`) — Standalone Zero-Trust Verification Packet

**Author:** M. Drake Stapleton (`drake@aienos.com`, ORCID `0009-0002-6890-7111`)  
**Paper Reference:** Omega Principia Paper #492 (`https://zenodo.org/records/24943288`, DOI `10.5281/zenodo.24943288`)  
**License:** `Apache-2.0 WITH LLVM-exception`

---

## What This Packet Proves

Let $f_{302}(N)$ denote the maximum cardinality of a subset $A \subseteq \{1, 2, \dots, N\}$ with no distinct $a, b, c \in A$ satisfying $1/a = 1/b + 1/c$. This packet contains a complete, zero-solver-trust, zero-floating-point proof certificate establishing:

$$\limsup_{N \to \infty} \frac{f_{302}(N)}{N} \le \frac{597{,}512{,}912{,}903{,}715{,}422{,}577{,}670{,}181{,}727{,}436{,}800}{702{,}361{,}488{,}515{,}940{,}586{,}102{,}881{,}998{,}133{,}470{,}437} = 0.8507199251\ldots < 0.850720.$$

- Beats van Doorn's $9/10 = 0.900000$ by **$-0.049280$** ($-49{,}280\,\mathrm{ppm}$).
- Beats $140{,}803{,}024 / 163{,}562{,}355 = 0.8608522664\ldots$ by **$-0.010132$** ($> 1.013$ percentage points, $-10{,}132\,\mathrm{ppm}$).
- Beats Paper #482 (`10.5281/zenodo.24909567`, $0.8519378\ldots$) by **$-0.001218$** ($-1{,}218\,\mathrm{ppm}$).
- **Honest scope boundary:** Erdős Problem #302 and the $1/2$ conjecture remain open, and this bound is strictly above $0.8500$ (verified by negative control `NC6`).

---

## Quick Verification (2 Seconds, Zero Dependencies)

### 1. Independent Python 3 Exact-Rational Verifier (Standard Library Only)
```bash
python3 verify_erdos302_exact.py
```
Expected final line: `ALL_ERDOS302_CHECKS_PASSED=1` (takes ~2 seconds on standard laptop hardware; uses only `fractions.Fraction`, `int`, `math`, `hashlib` — zero floating-point arithmetic on any certified inequality and zero third-party packages).

### 2. Standalone Pure Seeded OM-2 Verifier (`omega-inspector scan --strict CLEAN`)
On Apple Silicon macOS (`~/.local/bin/omc`):
```bash
{ echo "target a64macos"; cat verify_erdos302_phase7.om; } | ~/.local/bin/omc > /tmp/verify_erdos302_phase7
chmod +x /tmp/verify_erdos302_phase7 && codesign -s - -f /tmp/verify_erdos302_phase7
/tmp/verify_erdos302_phase7
```
On Linux AArch64 (e.g., DGX Spark Grace CPU):
```bash
~/canon/omega-mv/seed/out/omc < verify_erdos302_phase7.om > /tmp/verify_erdos302_phase7
chmod +x /tmp/verify_erdos302_phase7
/tmp/verify_erdos302_phase7
```
Expected final line: `ALL_PURE_OM2_ERDOS302_CHECKS_PASSED=1`, bit-identical stdout SHA-256 `9a84206c381d58fccf4c5e95deefeb3e99a63d91f8b1d5aed37462b8d4218761` across Apple Silicon macOS and DGX Spark Grace AArch64.

---

## Packet Contents

| File | Role |
|:---|:---|
| `erdos302_p31_dual_witness.txt` | Complete plain-text witness (`7,471,499` bytes): all `112,476` used gadgets (`53,103` triples, `55,816` kites, `1,362` Crowns, `2,195` Super-Crowns), `31` exact B&B jumps ($K \le 190$), and `173` dual LP packing vectors (`363,775` sparse `gid:y` entries up to $K = 2{,}999{,}808, \tau = 7{,}707$). |
| `verify_erdos302_exact.py` | Zero-dependency Python 3 (`fractions.Fraction`) zero-trust verifier + `6/6` negative controls. |
| `verify_erdos302_phase7.om` | Standalone pure seeded OM-2 zero-float verifier (`omega-inspector scan --strict CLEAN`, `max_regs=12`, `spill_regs=0`) + `6/6` negative controls. |
| `ASSUMPTIONS_AND_AUDIT.md` | Complete proof derivation, truncated-prefix soundness, companion Lean 4 / Mathlib4 (`sorry_count: 0`, `native_decide_count: 0`, `axioms: [propext, Classical.choice, Quot.sound]`, `42` broken-model negative controls refuted) vs dual-checker scope table, and negative-control documentation. |
| `EMAIL_DRAFT_BLOOM.md` | Solo-author email draft for Thomas Bloom (`erdosproblemsonline@gmail.com`). |
| `FORUM_POST_ERDOS302.md` | Copy-paste-ready discussion post for `https://erdosproblems.com/302` (respecting `teorth/erdosproblems` `CONTRIBUTING.md`). |
| `SHA256SUMS.txt` | SHA-256 manifest for every file in this packet. |
