# Reclaimed `CA(2864; 3, 15, 12)` — Follow-Up Submission Packet for `chrispbsmolen/ca-tools`

**Author:** M. Drake Stapleton (`drake@aienos.com`, ORCID `0009-0002-6890-7111`)  
**Prior PR Status:** `chrispbsmolen/ca-tools#199` **MERGED** (`2026-12-07T00:45:36Z`, `5/5` CI checks `SUCCESS`, `14/14` claims passed, `-148` rows saved).  
**Paper References:** Paper #482 (`https://zenodo.org/records/24909567`, DOI `10.5281/zenodo.24909567`), Paper #492 (`https://zenodo.org/records/24943288`, DOI `10.5281/zenodo.24943288`)  
**License:** `Apache-2.0 WITH LLVM-exception`

---

## Why This Follow-Up Packet Matters

Live `table/ca_table.csv` on `chrispbsmolen/ca-tools` (`main`, checked `2026-12-07`) still holds **`N = 2912`** for `(t=3, v=12, k=15)` (`pr-91`, Justus Jeserigk, `2026-11-27`). Upstream PR `#191` proposed `N = 2897`.

This packet delivers **`CA(2864; 3, 15, 12)`**:
- **`-48` rows** below live `table/ca_table.csv` (`2912 -> 2864`), and
- **`-33` rows** below PR `#191` (`2897 -> 2864`),
- exhaustively verified across all $\binom{15}{3} = 455$ column triples and all $455 \times 12^3 = 786{,}240$ ordered triples (`missing = 0`).

---

## Quick Independent Verification

### 1. Zero-Dependency Python 3 Exhaustive Verifier (< 1 Second)
```bash
python3 verify_ca2864.py
```
Expected final line: `ALL_CA2864_CHECKS_PASSED=1` (`missing = 0`, `NC1 drop_row_0 = 171`, `NC2 flip_cell_0_0 > 0`, `NC3 out_of_range_symbol_12 = 1`).

### 2. Standalone Pure Seeded OM-2 Exhaustive Verifier (`omega-inspector scan --strict CLEAN`)
On Apple Silicon macOS (`~/.local/bin/omc`):
```bash
{ echo "target a64macos"; cat verify_ca2864.om; } | ~/.local/bin/omc > /tmp/verify_ca2864
chmod +x /tmp/verify_ca2864 && codesign -s - -f /tmp/verify_ca2864
/tmp/verify_ca2864
```
On Linux AArch64 (e.g., DGX Spark Grace CPU):
```bash
~/canon/omega-mv/seed/out/omc < verify_ca2864.om > /tmp/verify_ca2864
chmod +x /tmp/verify_ca2864
/tmp/verify_ca2864
```
Expected final line: `ALL_PURE_OM2_CA2864_CHECKS_PASSED=1`, bit-identical stdout SHA-256 `bd06847267935d0543bd00eb19c16a923415838a3d0cc5a5fc4dc707a32512d0` across Apple Silicon macOS and DGX Spark Grace AArch64 (`omega-inspector scan --strict CLEAN`, `max_regs=11`, `reg_warn=0`, `spill_regs=0`).

---

## Packet Contents

| File | Role |
|:---|:---|
| `CA_2864_3_15_12.txt` | Plain whitespace-separated ASCII covering array (`2864` rows x `15` columns, symbols `0..11`, SHA-256 `11c8b415c42cfadfad5f86ba29b81a9e18bef1efa17d89931c3d61664358aebc`). |
| `claims.csv` | `chrispbsmolen/ca-tools` submission manifest matching merged PR `#199`'s exact schema with full starting-array lineage credit to Justus Jeserigk (`pr-91`). |
| `verify_ca2864.py` | Zero-dependency Python 3 exhaustive verifier (`786,240` tuples) + `3/3` negative controls. |
| `verify_ca2864.om` | Standalone pure seeded OM-2 exhaustive verifier (`omega-inspector scan --strict CLEAN`) + `3/3` negative controls. |
| `PR_DRAFT_CA2864.md` | Copy-paste GitHub PR description + local `tools/check_submission.py` pre-flight commands. |
| `SHA256SUMS.txt` | SHA-256 manifest for every file in this packet. |
