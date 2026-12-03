# Track 1 Upstream Leaderboard Submission Receipt (Phase 2 Sync)

- **Author:** Stapleton, M. Drake (ORCID `0009-0002-6890-7111`, `drake@aienos.com`)
- **Date:** 2026-12-03
- **Source Commit Baseline:** `omega-principia` commit `628d898` (Phase 2 Sync adding OMSC01 Papers #274 & #275; dirty local root untouched)
- **External Network Actions:** None taken (`0` external emails sent, `0` third-party GitHub PRs opened; all three bundles are packaged for one-command/one-click human submission)
- **Bundle Root:** `/Users/drakestapleton/workspace/omega-principia/experiments/upstream_submissions/`

## 1. Summary of Packaged & Verified Leaderboard Bundles

| Leaderboard | Maintainer / Target | Verified Records | Total Improvement | Verification Oracle | Tarball SHA-256 |
|---|---|---:|---|---|---|
| **`ca-tools`** | `chrispbsmolen/ca-tools` (`https://github.com/chrispbsmolen/ca-tools`) | **31 / 31** deduplicated arrays (`t = 2..6`, `v = 2..16`) | **`-297` rows** vs live `table/ca_table.csv` | Upstream `tools/check_submission.py` (`./ca_verify`, `31/31 PASS verified exceeds_table`) + `tools/method_review.py` (`0` blockers) | `75f9313fa25aa84f5ee16788b2e1c46cfb6d01408e3eb62f1cd7a33cf516457b` |
| **`codetables.de`** | Markus Grassl (`codes@codetables.de`) | **14 / 14** root `GF(4)` codes (`162` deduplicated beaten `(n, k)` entries, `d = 5..10`) | **`+1` distance** on all `162` entries (including `32` `d = 10` beats from `[[252, 192, 10]]_2` & `[[189, 131, 10]]_2`) | Clean-room exact `GF(4)` rank, Hermitian self-orthogonality (`0` errors), `m`-cyclic invariance & non-degeneracy (`14/14 PASS`) + MAGMA `.m` script | `0fcbd56660ab6d2b17504c0c890e2b862e1f6908454023199543e871138b1287` |
| **`fmm.univ-lille.fr`** | Alexandre Sedoglavic (`Alexandre.Sedoglavic@univ-lille.fr`) | **71 / 71** deduplicated strict bilinear rank formats (`47` pure-ternary `Z_T` + `24` exact dyadic `Z[1/2]`) | **`-3,336` multiplications** vs live Dec 2026 Lille (`fmm_sota.json`), led by `<15, 19, 29 : 4687>` (`-148`) | Clean-room exact `int64` Brent-equation verifier (`71/71 PASS`, `bad = 0` across `2,796,606,234` equations) + Lille/Maple `TriadSet` `.mpl.bz2` flagships & exporter | `d10f6e7821dd1634d0c6e1c155d2de56b0dfa00aeb96b417ab98f02df249328a` |

## 2. Deliverable 1: `ca-tools` (`chrispbsmolen/ca-tools`)

- **Directory:** `ca_tools/submissions/stapleton-omega-2026-12/` (unchanged from verified Phase 1/Track 1 bundle)
- **Contents:**
  - `claims.csv` (`31` rows, exact 10-column schema `t,v,k,N,file,source_detail,construction,builds_on,credit,notes`, valid `table/references.csv` IDs `postop-nck2013`, `tabu-n2004`, `sa-ccl2008`, live Zenodo DOIs from Papers #173–#270)
  - `HOW.md` (explicit `Construction:`, `Built from:`, `Program:`, and `AI tools used: yes`)
  - `31` canonical plain-text array files `CA_<N>_<t>_<k>_<v>.txt` (0-based integer symbols, single-space separated, zero headers)
  - `ca_tools/CA_TOOLS_UPSTREAM_VERIFY.log` (full upstream `tools/check_submission.py` + `tools/method_review.py` transcript: `Result: PASS. 31 of 31 claims passed.` in `38.7 s`, `No claim says new. Nothing to review.`)
  - `ca_tools/PR_DRAFT.md`, `ca_tools/PR_BODY.md`, `ca_tools/stapleton-omega-2026-12.tar.gz`, `ca_tools/SHA256SUMS.txt` (`37` files)

## 3. Deliverable 2: `codetables.de` (Markus Grassl)

- **Directory:** `codetables_qecc/`
- **Contents:**
  - `matrices/H_*_GF4.txt` (`14` clean ASCII `GF(4)` parity-check matrices) and `matrices/S_*_Pauli.txt` (`14` equivalent binary Pauli stabilizer generator files), including newly added `[[252, 192, 10]]_2` (`#275`, `https://doi.org/10.5281/zenodo.24787920`)
  - `verify_all_14_root_qecc.m` (self-contained MAGMA script checking `GF(4)` rank, `H * H^dagger == 0`, `m`-cyclic block-shift invariance, and `HermitianDual(C)` setup)
  - `CODETABLES_CLEANROOM_VERIFY.log` (`14/14 PASS`, `herm_errs=0`, exact rank & `m`-cyclic invariance; full distances `d = 5..10` certified via exact MITM + archived Lean 4 proofs under Zenodo DOIs `https://doi.org/10.5281/zenodo.24787920`, `https://doi.org/10.5281/zenodo.24773141`, `https://doi.org/10.5281/zenodo.24768942`, and Papers #154–#188):
    - `sorry_count: 0`
    - `native_decide_count: 0`
    - `axioms: [propext, Classical.choice, Quot.sound]` (`#print axioms`)
    - `broken_model_controls: PASS` (`neg_ctrl_flip_h00_breaks_hermitian`, `neg_ctrl_dup_row_breaks_rank_witness`, `neg_ctrl_wrong_shift_breaks_equivariance` all refuted in archived Lean 4 proofs)
  - `beaten_162_codetables.csv` and `BEATEN_162_TABLE.md` (`162` unique `(n, k)` improvements: `d=5`: 5, `d=6`: 14, `d=7`: 11, `d=8`: 9, `d=9`: 91, `d=10`: 32)
  - `EMAIL_DRAFT.md`, `stapleton-codetables-qecc-2026-12.tar.gz`, `SHA256SUMS.txt` (`34` files)

## 4. Deliverable 3: `fmm.univ-lille.fr` (Alexandre Sedoglavic)

- **Directory:** `lille_fmm/`
- **Contents:**
  - `schemes_ZT/` (`47` pure-ternary universal-ring `Z_T = {-1, 0, +1}`, `scale = 1` flat sparse witnesses, including newly added Paper #274 `https://doi.org/10.5281/zenodo.24785485` formats `<7,24,32:3307>`, `<11,18,25:2970>`, `<11,18,26:3081>`, `<15,19,26:4383>`)
  - `schemes_Zhalf/` (`24` exact dyadic `Z[1/2]`, `scale = 64` flat sparse witnesses, led by `<15, 19, 29 : 4687>` `-148`)
  - `export_to_lille_mpl.py` (standalone zero-dependency converter to Lille/Maple `TriadSet` `.mpl` format) and `maple_flagships/` (`19x15x29_r4687_Zhalf.mpl.bz2`, `15x20x31_r5226_ZT.mpl.bz2`, `9x16x32_r2676_ZT.mpl.bz2`)
  - `LILLE_CLEANROOM_VERIFY.log` (`71/71 PASS` in `194.28 s`, `bad = 0` across `2,796,606,234` tensor entries, `-3,336` total multiplications saved)
  - `lille_71_world_records.csv`, `LILLE_71_SUMMARY.md`, `EMAIL_DRAFT.md`, `stapleton-lille-fmm-2026-12.tar.gz`, `SHA256SUMS.txt` (`80` files)

## 5. Key Artifact SHA-256 Checksums

| File | SHA-256 |
|---|---|
| `ca_tools/stapleton-omega-2026-12.tar.gz` | `75f9313fa25aa84f5ee16788b2e1c46cfb6d01408e3eb62f1cd7a33cf516457b` |
| `ca_tools/CA_TOOLS_UPSTREAM_VERIFY.log` | `98b1cd6fdef7e6cb9649f052f15ed2483d86cefcdb5fd5f1a77c9cbd01f35163` |
| `codetables_qecc/stapleton-codetables-qecc-2026-12.tar.gz` | `0fcbd56660ab6d2b17504c0c890e2b862e1f6908454023199543e871138b1287` |
| `codetables_qecc/CODETABLES_CLEANROOM_VERIFY.log` | `d64e6f5d5ea559ce15dcae2f5fb4949e00f10da4110d556b88026843df3749b6` |
| `codetables_qecc/verify_all_14_root_qecc.m` | `3e93088b1c5ae558e94ab167e339951397b936c613662dd207c6cb6f94e1af67` |
| `lille_fmm/stapleton-lille-fmm-2026-12.tar.gz` | `d10f6e7821dd1634d0c6e1c155d2de56b0dfa00aeb96b417ab98f02df249328a` |
| `lille_fmm/LILLE_CLEANROOM_VERIFY.log` | `c449d218771e2faf6b96ddbbf7e3ccb339ad0187c6778c97da514bd206565263` |
| `lille_fmm/lille_71_world_records.csv` | `82cc400301fd03429eacb27b5f47953a63142f18225f1fd2679720ce11fa3ab3` |

## 6. AI Tooling Provenance Note

I am the sole human author of these mathematical results and submission packages. AI coding and verification assistants were used strictly as non-author engineering tools to automate format conversion, clean-room verification scripts, and packaging, and every mathematical claim is independently verified by the deterministic oracles recorded above.
