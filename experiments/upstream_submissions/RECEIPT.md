# Track 1 Upstream Leaderboard Submission Receipt

- **Author:** Stapleton, M. Drake (ORCID `0009-0002-6890-7111`, `drake@aienos.com`)
- **Date:** 2026-12-03
- **Source Commit Baseline:** `omega-principia` commit `66ca89b` (clean clone from Spark `git/omega-principia.git`; dirty local root untouched)
- **External Network Actions:** None taken (`0` external emails sent, `0` third-party GitHub PRs opened; all three bundles are packaged for one-command/one-click human submission)
- **Bundle Root:** `/Users/drakestapleton/workspace/omega-principia/experiments/upstream_submissions/`

## 1. Summary of Packaged & Verified Leaderboard Bundles

| Leaderboard | Maintainer / Target | Verified Records | Total Improvement | Verification Oracle | Tarball SHA-256 |
|---|---|---:|---|---|---|
| **`ca-tools`** | `chrispbsmolen/ca-tools` (`https://github.com/chrispbsmolen/ca-tools`) | **31 / 31** deduplicated arrays (`t = 2..6`, `v = 2..16`) | **`-297` rows** vs live `table/ca_table.csv` | Upstream `tools/check_submission.py` (`./ca_verify`, `31/31 PASS verified exceeds_table`) + `tools/method_review.py` (`0` blockers) | `75f9313fa25aa84f5ee16788b2e1c46cfb6d01408e3eb62f1cd7a33cf516457b` |
| **`codetables.de`** | Markus Grassl (`codes@codetables.de`) | **13 / 13** root `GF(4)` codes (`150` deduplicated beaten `(n, k)` entries, `d = 5..10`) | **`+1` distance** on all `150` entries (including `20` `d = 10` beats from `[[189, 131, 10]]_2`) | Clean-room exact `GF(4)` rank, Hermitian self-orthogonality (`0` errors), `m`-cyclic invariance & non-degeneracy (`13/13 PASS`) + MAGMA `.m` script | `85fbb60b03eff3611fd13eb3fc0f930d4329c81f350203fe0ca91b1d7a9a41b5` |
| **`fmm.univ-lille.fr`** | Alexandre Sedoglavic (`Alexandre.Sedoglavic@univ-lille.fr`) | **67 / 67** deduplicated strict bilinear rank formats (`43` pure-ternary `Z_T` + `24` exact dyadic `Z[1/2]`) | **`-3,297` multiplications** vs live Dec 2026 Lille (`fmm_sota.json`), led by `<15, 19, 29 : 4687>` (`-148`) | Clean-room exact `int64` Brent-equation verifier (`67/67 PASS`, `bad = 0` on every tensor entry) + Lille/Maple `TriadSet` `.mpl.bz2` flagships & exporter | `397feca8abf066f12e4e06cfdf5859cc67b6fd9f21e8f3b2d80cf645bdccc9b3` |

## 2. Deliverable 1: `ca-tools` (`chrispbsmolen/ca-tools`)

- **Directory:** `ca_tools/submissions/stapleton-omega-2026-12/`
- **Contents:**
  - `claims.csv` (`31` rows, exact 10-column schema `t,v,k,N,file,source_detail,construction,builds_on,credit,notes`, valid `table/references.csv` IDs `postop-nck2013`, `tabu-n2004`, `sa-ccl2008`, live Zenodo DOIs from Papers #173–#270)
  - `HOW.md` (explicit `Construction:`, `Built from:`, `Program:`, and `AI tools used: yes`)
  - `31` canonical plain-text array files `CA_<N>_<t>_<k>_<v>.txt` (0-based integer symbols, single-space separated, zero headers)
  - `ca_tools/CA_TOOLS_UPSTREAM_VERIFY.log` (full upstream `tools/check_submission.py` + `tools/method_review.py` transcript: `Result: PASS. 31 of 31 claims passed.` in `38.7 s`, `No claim says new. Nothing to review.`)
  - `ca_tools/PR_DRAFT.md`, `ca_tools/PR_BODY.md`, `ca_tools/stapleton-omega-2026-12.tar.gz`, `ca_tools/SHA256SUMS.txt` (`37` files)
- **Verification Scope & Cleanup:** I ran `ca-tools`'s own `ca_verify` (`ddf07b6`), `tools/check_submission.py`, and `tools/method_review.py` inside `/tmp/ca-tools-verify` and deleted `/tmp/ca-tools-verify` and `/tmp/ca-tools-check-out` after archiving the log.

## 3. Deliverable 2: `codetables.de` (Markus Grassl)

- **Directory:** `codetables_qecc/`
- **Contents:**
  - `matrices/H_*_GF4.txt` (`13` clean ASCII `GF(4)` parity-check matrices) and `matrices/S_*_Pauli.txt` (`13` equivalent binary Pauli stabilizer generator files)
  - `verify_all_13_root_qecc.m` (self-contained MAGMA script checking `GF(4)` rank, `H * H^dagger == 0`, `m`-cyclic block-shift invariance, and `HermitianDual(C)` setup)
  - `CODETABLES_CLEANROOM_VERIFY.log` (`13/13 PASS`, `herm_errs=0`, exact rank & `m`-cyclic invariance; full distances `d = 5..10` certified via exact MITM + archived Lean 4 proofs under Zenodo DOIs `https://doi.org/10.5281/zenodo.24773141`, `https://doi.org/10.5281/zenodo.24768942`, and Papers #154–#188):
    - `sorry_count: 0`
    - `native_decide_count: 0`
    - `axioms: [propext, Classical.choice, Quot.sound]` (`#print axioms`)
    - `broken_model_controls: PASS` (`neg_ctrl_flip_h00_breaks_hermitian`, `neg_ctrl_dup_row_breaks_rank_witness`, `neg_ctrl_wrong_shift_breaks_equivariance` all refuted in archived Lean 4 proofs)
  - `beaten_150_codetables.csv` and `BEATEN_150_TABLE.md` (`150` unique `(n, k)` improvements: `d=5`: 5, `d=6`: 14, `d=7`: 11, `d=8`: 9, `d=9`: 91, `d=10`: 20)
  - `EMAIL_DRAFT.md`, `stapleton-codetables-qecc-2026-12.tar.gz`, `SHA256SUMS.txt` (`32` files)

## 4. Deliverable 3: `fmm.univ-lille.fr` (Alexandre Sedoglavic)

- **Directory:** `lille_fmm/`
- **Contents:**
  - `schemes_ZT/` (`43` pure-ternary universal-ring `Z_T = {-1, 0, +1}`, `scale = 1` flat sparse witnesses)
  - `schemes_Zhalf/` (`24` exact dyadic `Z[1/2]`, `scale = 64` flat sparse witnesses, led by `<15, 19, 29 : 4687>` `-148`)
  - `export_to_lille_mpl.py` (standalone zero-dependency converter to Lille/Maple `TriadSet` `.mpl` format) and `maple_flagships/` (`19x15x29_r4687_Zhalf.mpl.bz2`, `15x20x31_r5226_ZT.mpl.bz2`, `9x16x32_r2676_ZT.mpl.bz2`)
  - `LILLE_CLEANROOM_VERIFY.log` (`67/67 PASS` in `198.96 s`, `bad = 0` on every tensor entry across all 67 formats, `-3,297` total multiplications saved)
  - `lille_67_world_records.csv`, `LILLE_67_SUMMARY.md`, `EMAIL_DRAFT.md`, `stapleton-lille-fmm-2026-12.tar.gz`, `SHA256SUMS.txt` (`76` files)

## 5. Key Artifact SHA-256 Checksums

| File | SHA-256 |
|---|---|
| `ca_tools/stapleton-omega-2026-12.tar.gz` | `75f9313fa25aa84f5ee16788b2e1c46cfb6d01408e3eb62f1cd7a33cf516457b` |
| `ca_tools/CA_TOOLS_UPSTREAM_VERIFY.log` | `98b1cd6fdef7e6cb9649f052f15ed2483d86cefcdb5fd5f1a77c9cbd01f35163` |
| `ca_tools/submissions/stapleton-omega-2026-12/claims.csv` | `4887a9fe5208e9847072e06ea624177a6d8c29cb2157cdc48b2b1ccb11bcb80f` |
| `codetables_qecc/stapleton-codetables-qecc-2026-12.tar.gz` | `85fbb60b03eff3611fd13eb3fc0f930d4329c81f350203fe0ca91b1d7a9a41b5` |
| `codetables_qecc/CODETABLES_CLEANROOM_VERIFY.log` | `b4bde00cb2d65a653012bdd14d14ad13256f2618707efa80f2b7b995fe8f4954` |
| `codetables_qecc/verify_all_13_root_qecc.m` | `41623fcf5ab9a71d059b1bd2657cb47bfd42edbe59189803c585c67750aa1f93` |
| `lille_fmm/stapleton-lille-fmm-2026-12.tar.gz` | `397feca8abf066f12e4e06cfdf5859cc67b6fd9f21e8f3b2d80cf645bdccc9b3` |
| `lille_fmm/LILLE_CLEANROOM_VERIFY.log` | `d351b4fbec9ad1ee8d420535c23cfbe5a11087be413d5a41aa729523c5fd671b` |
| `lille_fmm/lille_67_world_records.csv` | `eac2d3c56973f4815a657abe55f5da922684dfc6f43b1423d31f4146818c66d0` |

## 6. AI Tooling Provenance Note

I am the sole human author of these mathematical results and submission packages. AI coding and verification assistants were used strictly as non-author engineering tools to automate format conversion, clean-room verification scripts, and packaging, and every mathematical claim is independently verified by the deterministic oracles recorded above.
