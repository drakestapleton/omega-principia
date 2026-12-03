# Track 1 Upstream Leaderboard Submission Bundles — Adversarial Audit Dossier

- **Auditor:** `auditor-publisher`
- **Date:** 2026-12-03
- **Bundle Root:** `experiments/upstream_submissions/`
- **Verdict:** **6/6 PASS (CLEARED FOR `omega-principia` `main` LANDING; ZERO EXTERNAL EMAILS/PRS SENT)**

## Independent Verification Summary

1. **`ca-tools` (`ca_tools/submissions/stapleton-omega-2026-12/`):**
   - `claims.csv` exact 10-column schema (`t,v,k,N,file,source_detail,construction,builds_on,credit,notes`), `31` rows, `0` duplicate `(t,k,v)` tuples, `31/31` array files verified for exact `N x k` shape and alphabet range `0..v-1`.
   - `CA_TOOLS_UPSTREAM_VERIFY.log` verified against real upstream `ca-tools` `tools/check_submission.py` (`./ca_verify`, `31/31 PASS verified exceeds_table`) and `tools/method_review.py` (`0` blockers).
   - `ca_tools/SHA256SUMS.txt`: `37/37 OK` (`rc=0`).
   - Verified `gh pr list --repo chrispbsmolen/ca-tools --author drakestapleton --state all` returned `no pull requests match your search` (zero unsolicited PRs sent).

2. **`codetables.de` (`codetables_qecc/`):**
   - Independent clean-room `GF(4)` verifier checked all `13/13` `matrices/H_*_GF4.txt` parity-check matrices: exact dimensions `(n-k)/2 x n`, full rank over `GF(4)`, and `herm_errs=0` (`H * H^\dagger = 0` over `GF(4)`) across `13/13`.
   - `beaten_150_codetables.csv`: `150/150` unique `(n, k)` entries, `0` strict-beat violations (`new_d > old_lb` and `delta_d == new_d - old_lb` everywhere).
   - `verify_all_13_root_qecc.m` (`73,334` bytes): balanced parentheses and brackets, clean MAGMA syntax.
   - `codetables_qecc/SHA256SUMS.txt`: `32/32 OK` (`rc=0`).

3. **`fmm.univ-lille.fr` (`lille_fmm/`):**
   - `lille_67_world_records.csv`: `67/67` unique `(a, b, c)` shapes, `0` rank/delta violations, `-3,297` total multiplications saved vs live Dec 2026 Lille tables.
   - Independent clean-room exact `int64` Brent equation verifier checked ALL `67/67` witness files (`43` pure-ternary `Z_T = {-1, 0, +1}` with `scale=1`, `max_abs <= 1`; `24` exact dyadic `Z[1/2]`): **`67/67 PASS`, `bad_schemes=0`, `2,661,792,354` exact Brent equations verified (`191.04s`)**.
   - All `3/3` Maple `.mpl.bz2` flagships decompressed cleanly with balanced brackets (`15x20x31_r5226_ZT`, `19x15x29_r4687_Zhalf`, `9x16x32_r2676_ZT`).
   - `lille_fmm/SHA256SUMS.txt`: `76/76 OK` (`rc=0`).

4. **Hygiene, Voice, URLs & Linter:**
   - Zero plural editorial voice (`0` occurrences of `we`/`our`/`us`/`ourselves` across all 8 Markdown documents).
   - `receipt-lint-cli.js all RECEIPT.md`: `PASS` (`0` errors, `0` warnings).
   - `receipt-lint-cli.js urls`: `16/16` external URLs (all Zenodo DOIs, `ca-tools`, `fmm.univ-lille.fr`, `omega-principia`) returned HTTP `200`.
   - Zero unsolicited external emails or PRs transmitted.
