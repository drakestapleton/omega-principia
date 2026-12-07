# Ready-to-Open Follow-Up GitHub PR Draft — `chrispbsmolen/ca-tools`

> **STATUS: LOCAL DRAFT ONLY — DO NOT AUTO-OPEN EXTERNAL PR.**  
> PR `#199` (`submissions/stapleton-omega-2026-12/`, 14 arrays, `-148` rows) was **MERGED** into `chrispbsmolen/ca-tools` on `2026-12-07T00:45:36Z` (`5/5` CI checks `SUCCESS`, `Result: PASS. 14 of 14 claims passed.`).  
> This packet stages the newly reclaimed **`CA(2864; 3, 15, 12)`** (`-48` rows below live `table/ca_table.csv` `N = 2912`, and `-33` rows below PR `#191`'s `N = 2897`) as a clean follow-up submission once Drake is ready to open PR #2 manually.

---

- **Target Repo:** `https://github.com/chrispbsmolen/ca-tools` (`main`)
- **Suggested Submission Dir:** `submissions/stapleton-omega-2026-12-ca2864/`
- **Suggested PR Title:** `Add CA(2864; 3, 15, 12) (-48 rows vs live table 2912, -33 vs PR #191)`

---

## Copy-Paste PR Description

**Name:** M. Drake Stapleton  
**Email:** `drake@aienos.com`  
**Affiliation:** Independent / AIEN (Omega Principia)  
**ORCID:** `0009-0002-6890-7111`

### Summary

Following the merge of PR `#199` (where I honestly withheld `CA(2898; 3, 15, 12)` after PR `#191` posted `2897`), this follow-up submits a substantially smaller strength-3 covering array for `(t=3, v=12, k=15)`:

- **`CA(2864; 3, 15, 12)`** (`CA_2864_3_15_12.txt`, SHA-256 `11c8b415c42cfadfad5f86ba29b81a9e18bef1efa17d89931c3d61664358aebc`)
  - **`-48` rows** below the current live `table/ca_table.csv` best (`N = 2912`, Justus Jeserigk, `pr-91`), and
  - **`-33` rows** below PR `#191`'s `N = 2897`.

### Construction & Lineage Credit

- **Starting Array Attribution:** Built by deterministic pure-Omega (`OM-2`) tabu search row-reduction post-optimization starting from **Justus Jeserigk's `CA_2912_3_15_12.txt`** (`pr-91`, Coset-lift refinement of CKRS Lemma 3.3 over Bush `OA(13^3; 3, 14, 13)` in `GF(13)`), via my intermediate `CA_2898_3_15_12.txt` (Zenodo `10.5281/zenodo.24771241`).
- **`builds_on` tags inherited:** `postop-nck2013;tabu-n2004;oa-bush1952;fuse-ckrs2010;polychrome-bai2026`.
- **Published DOIs:** Paper #482 (`https://zenodo.org/records/24909567`, DOI `10.5281/zenodo.24909567`) and Paper #492 (`https://zenodo.org/records/24943288`, DOI `10.5281/zenodo.24943288`).

### Verification

1. **Upstream `ca_verify`:** Previously verified (`0.00 s`): `VERIFIED: CA(N=2864; t=3, k=15, v=12) - all 455 column sets fully cover all 1728 tuples`.
2. **Independent Python 3 exhaustive verifier (`verify_ca2864.py`):** `455/455` column triples, `786,240/786,240` ordered triples covered, `missing = 0`, 1-row drop tamper (`171` missing) + 1-cell flip tamper + out-of-range symbol tamper all caught.
3. **Independent pure seeded OM-2 verifier (`verify_ca2864.om`):** `omega-inspector scan --strict CLEAN`, bit-exact parity across Apple Silicon macOS and DGX Spark Grace AArch64 (`missing = 0`, `3/3` tampers caught).

### Pre-Flight Commands (Run on Fork Before Opening PR)

```bash
# On a clean fork of chrispbsmolen/ca-tools synced to upstream/main:
git checkout -b stapleton-omega-2026-12-ca2864
mkdir -p submissions/stapleton-omega-2026-12-ca2864
cp CA_2864_3_15_12.txt claims.csv submissions/stapleton-omega-2026-12-ca2864/
python3 tools/check_submission.py submissions/stapleton-omega-2026-12-ca2864/claims.csv
```

## Agent Attribution & Provenance

I (`M. Drake Stapleton`, ORCID `0009-0002-6890-7111`) am the sole human author of this submission. I used AI coding assistants (Antigravity / Gemini) to help draft the pure-Omega tabu row-reduction program, independent verification scripts, and submission packaging. Every tuple of the submitted covering array is verified exhaustively (`786,240 / 786,240` covered, `0` missing) by deterministic code independent of any language model.
