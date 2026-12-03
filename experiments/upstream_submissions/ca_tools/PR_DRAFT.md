# Pull Request Draft for `chrispbsmolen/ca-tools`

- **Target Repository:** `https://github.com/chrispbsmolen/ca-tools`
- **Branch:** `stapleton-omega-2026-12`
- **Title:** `Add 31 verified covering array improvements (t = 2..6, v = 2..16, -297 rows total)`
- **Submission Folder:** `submissions/stapleton-omega-2026-12/`

## One-Command Local Submission Steps (For Drake)

```bash
gh repo fork chrispbsmolen/ca-tools --clone -- /tmp/ca-tools-pr
cd /tmp/ca-tools-pr
git checkout -b stapleton-omega-2026-12
cp -r /Users/drakestapleton/workspace/omega-principia/experiments/upstream_submissions/ca_tools/submissions/stapleton-omega-2026-12 submissions/
git add submissions/stapleton-omega-2026-12
git commit -m "Add 31 verified covering array improvements (stapleton-omega-2026-12)"
git push -u origin stapleton-omega-2026-12
gh pr create --repo chrispbsmolen/ca-tools \
  --title "Add 31 verified covering array improvements (t = 2..6, v = 2..16, -297 rows total)" \
  --body-file /Users/drakestapleton/workspace/omega-principia/experiments/upstream_submissions/ca_tools/PR_BODY.md
```

## Copy-Paste PR Body

```markdown
## Summary

This submission adds **31 explicit covering arrays** under `submissions/stapleton-omega-2026-12/`, each strictly improving the current best known upper bound in `table/ca_table.csv` (saving **297 rows** in total across strengths $t \in \{2, 3, 4, 5, 6\}$ and alphabets $v \in \{2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16\}$).

Highlights include:
- `CA(1672; 3, 13, 10)` (`-55` rows vs `1727`)
- `CA(3769; 6, 18, 3)` (`-50` rows vs `3819`)
- `CA(5236; 3, 19, 14)` (`-19` rows vs `5255`)
- `CA(944; 3, 18, 8)` (`-15` rows vs `959`)
- `CA(2898; 3, 15, 12)` (`-14` rows vs `2912`)
- `CA(902; 5, 16, 3)` (`-14` rows vs `916`)
- `CA(2545; 3, 25, 10)` (`-12` rows vs `2557`) and the complete decimal staircase `k = 25..28` (`-40` rows total)
- `CA(6374; 3, 19, 16)` (`-2` rows vs `6376`)

## Verification

I verified all 31 arrays locally against `main` using `tools/check_submission.py` (`./ca_verify`, zero missing $t$-tuples) and `tools/method_review.py`:
- Every claim passes (`PASS verified exceeds_table`).
- `builds_on` uses only valid IDs from `table/references.csv` (`postop-nck2013`, `tabu-n2004`, `sa-ccl2008`) and names the exact prior `table/arrays/` starting array in `construction`.
- `source_detail` links each array to its archived Zenodo DOI (OMSC01 Papers #173–#270).
- `HOW.md` documents the pure seeded OM-2 tabu-search / simulated-annealing post-optimization recipe and discloses AI tooling (`AI tools used: yes`).

Author: Stapleton, M. Drake (ORCID `0009-0002-6890-7111`, `drake@aienos.com`).
```
