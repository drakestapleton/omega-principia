# Reproduce Wilson series 6 of 7

## What 68 SU(3) chains determine about a common matrix of Wilson correlators

Open [00-ym_three_archives.pdf](00-ym_three_archives.pdf) to read the paper. In version 1.0.1 I restored the two-column Omega Principia format. The proof sources, numerical results and capsule are unchanged from [version 1.0.0](https://doi.org/10.5281/zenodo.25128033).

I reanalyze 68 archived SU(3) chains with 53,920 saved configurations on the 16^4 lattice at beta = 6, keeping three runs separate. I bracket the radius of a simultaneous matrix discrepancy test between 3.69814 (excluded) and 3.69913 (feasible for a positive moment model). Two positive models agree on all four observed matrices, even on the first nine ordinary moments, yet have different long-time decay. I include a conditional P5 comparison and its additional assumptions. The bracket has no confidence-level interpretation.

The mathematical record is `YangThreeArchives.lean` together with its imports in `ym-proofs.tar.gz`. The main transcript is `YangThreeArchives.txt`. The capsule packages a list of 21 checked declarations and the replay evidence. I include both shared archives in every record so this paper can be checked on its own.

### Where to start in the proof

| Claim | Declaration |
| --- | --- |
| Lower bound for a common Wilson prediction | `YangMills.Joint.archive` |
| Discrepancy bracket | `YangMills.Joint.bracket` |
| Identical ordinary moments through order eight | `YangMills.Joint.nine` |
| Separation at order nine | `YangMills.Joint.separate` |
| Unbounded tail mass with fixed differences | `YangMills.Joint.arbitrarily_large` |
| Restoration of the last three decimal places | `YangMills.Channel.restore` |
| Conditional Matched result | `YangMills.DoubleGram.matched_case` |
| Conditional Path 1 result | `YangMills.DoubleGram.path_case` |
| Conditional Test 2 result | `YangMills.DoubleGram.test_case` |

The transcript lists the full hypotheses, including the quantities held fixed and the order of quantifiers. The paper file imports the definitions and arguments, then prints the types and axioms. Search the extracted `yang/proofs/` files for the definitions.

## 1. Verify the deposit

Extract `02-Yang-06-Replication.zip` into an empty directory. The first two entries are the PDF and [its LaTeX source](01-ym_three_archives.tex). Alternatively, download the complete set of individual files from Zenodo, including the ZIP. Use the checksum list supplied with the set you chose. The list inside the ZIP covers its contents. The list on Zenodo also covers the ZIP itself. Run these commands there, using one Bash session. The commands need `shasum`, `cmp`, `tar`, a C locale, Git and the Lean toolchain manager elan. A first build needs network access for the compiler, Lean packages and any cache downloads. I used ARM64 Linux for the full Lean build. A fresh build of the complete project is substantial. The quick checks in sections 2 and 4 can be run separately.

```bash
set -euo pipefail
export LC_ALL=C
shasum -a 256 -c SHA256SUMS.txt
tar -xzf ym-proofs.tar.gz
tar -xzf ym-data.tar.gz
paper=ym_three_archives
unit=YangThreeArchives
mkdir -p replay
sed -n '/^CHECKSUMS$/,/^END\/YANG01$/p' "$paper.packet" | sed '1d;$d' > replay/inputs.sha256
test "$(wc -l < replay/inputs.sha256)" -eq 5
shasum -a 256 -c replay/inputs.sha256
```

I froze the Yang project at `c7eab4db76072e9ff559ef87966e21295ac7ce5f`. The archive includes all 1,242 proof modules, the pinned manifest and 13 Omega programs used for the replay. The raw archive comes from Omega Principia at `8f653bb92593767fdbf7fb66ec0a5d64e605069d`. The three groups contain 16, 26 and 26 chains.

## 2. Replay the calculations

Use a matching ARM64 compiler. The following are two verified release options. The commands check the SHA-256 before extracting or running a binary. If you already have a verified compiler, you can instead set `OMC_BIN` to its absolute path.

```bash
case "$(uname -s)/$(uname -m)" in
  Linux/aarch64)
    pkg=omega-compiler-dbc6fed8c-linux-aarch64.tar.gz
    arc=2bbd8cc9afd74af907960f180706a850fd687e8cb9eca481e4a0a8b34e63e2e4
    bin=6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173 ;;
  Darwin/arm64)
    pkg=omega-compiler-dbc6fed8c-macos-arm64.tar.gz
    arc=b41f9e415336db6f4bf7fd3cc0ddb1d2e33a33ac86f932730d68c236b6ef70e6
    bin=abff506006ed4b6f92312f9bcfbac644f2ba6ef9da1053ec012693a7f440377c ;;
  *) echo 'These instructions use ARM64 Linux or Apple Silicon.' >&2; exit 2 ;;
esac
curl -fsSL "https://interplane.io/omega/downloads/$pkg" -o replay/compiler.tar.gz
echo "$arc  replay/compiler.tar.gz" | shasum -a 256 -c -
tar -xzf replay/compiler.tar.gz -C replay omc
echo "$bin  replay/omc" | shasum -a 256 -c -
export OMC_BIN="$PWD/replay/omc"
```

Run the source tree audit before populating `.lake`. It checks the supplied standalones, the Lean reconstruction of the tables, deliberately modified models, the archived interval results and the Omega calculations against raw chain files. It uses the archived sweep results. Regenerating that search is separate.

```bash
(cd yang && PRINCIPIA_ROOT=../principia sh verify.sh) > replay/verify.txt
cmp verify.txt replay/verify.txt
grep -Fx 'YANG_VERIFY_ALL=PASS' replay/verify.txt
```

The Omega programs closest to this paper are `yang/src/su3_window_archive.om`, `yang/src/su3_channel_collider.om`, `yang/src/su3_thermal_collider.om`, `yang/src/su3_folded_collider.om`. The raw measurements enter through the archive readers. The matrix discrepancy is deterministic for these inputs. Its units do not assign a probability to the common model.

## 3. Check the Lean proofs

The supplied `lean-toolchain` selects Lean 4.32.0. Use the existing `lake-manifest.json` without updating it. Mathlib is pinned at `81a5d257c8e410db227a6665ed08f64fea08e997`, and `ym_core` at `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The optional cache download can be omitted for a source build. The command below limits Lean parallelism.

```bash
export LEAN_NUM_THREADS=3
cp "$unit.lean" yang/
(
  cd yang
  lake exe cache get
  lake build
  lake env lean -DwarningAsError=true "$unit.lean" > "../replay/$unit.txt"
)
cmp "$unit.txt" "replay/$unit.txt"
grep "^'" "replay/$unit.txt" > replay/axioms.txt
test "$(wc -l < replay/axioms.txt)" -eq 21
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true YangSeriesControls.lean > replay/controls.txt
cmp controls.txt replay/controls.txt
```

The declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The counterexamples and two checks of the admission rule in `YangSeriesControls.lean` also work with Lean 4.32.0. In this paper the following negative controls passed.

- `YangSeries.neg_ctrl_61` rules out inferring matrix positivity from two diagonal entries.
- `YangSeries.neg_ctrl_62` rules out adding independent errors for a paired contrast.
- `YangSeries.neg_ctrl_63` rules out identifying a folded ratio with the decay factor.

## 4. Rebuild the capsule and the manuscript

The first two programs run a small SU(2) lattice diagnostic and separate SU(3) finite checks. I include them for comparison. The header in `colliders.txt` records the machine that made the original log. Compare the payload after that header.

```bash
for src in omsci_open_collider omsci_yang_mills_su3 omsci_yang_series "omsci_${paper}_publish"; do
  if [ "$(uname -s)" = Darwin ]; then
    { printf 'target a64macos\n'; cat "$src.om"; } | "$OMC_BIN" > "replay/$src"
    chmod +x "replay/$src"
    codesign -s - -f "replay/$src"
  else
    "$OMC_BIN" < "$src.om" > "replay/$src"
    chmod +x "replay/$src"
  fi
done
{
  head -1 colliders.txt
  printf 'SHARD 1 0 1\n' | replay/omsci_open_collider
  replay/omsci_yang_mills_su3 < /dev/null
} > replay/colliders.txt
cmp colliders.txt replay/colliders.txt
reader=replay/omsci_yang_series
emit="replay/omsci_${paper}_publish"
echo "23bab9b12f5e288fdd33271a88ffd6c044ccd8ae72da2a2fbbb009191a3eeb87  $paper.packet" | shasum -a 256 -c -
{ printf SHOW; cat "$paper.packet"; } | "$reader" > replay/show.txt
cmp "$paper.witness.txt" replay/show.txt
{ printf CAPS; cat "$paper.packet"; } | "$reader" > replay/regenerated.omp
cmp "$paper.omp" replay/regenerated.omp
{ printf VERI; cat replay/regenerated.omp; } | "$reader"
for spec in TEX1:tex ZEN1:zenodo.json CFF1:cff; do
  ext=${spec#*:}
  { printf '%s' "${spec%:*}"; cat replay/regenerated.omp; } | "$emit" > "replay/$paper.$ext"
  original="$paper.$ext"
  if [ "$ext" = tex ]; then original="01-$paper.tex"; fi
  cmp "$original" "replay/$paper.$ext"
done
```

To replay the negative test, flip the low bit of the leading letter O. The publisher must return 61 with an empty output.

```bash
rc=0
{ printf 'TEX1N'; tail -c +2 "$paper.omp"; } | "$emit" > replay/rejected.tex || rc=$?
test "$rc" -eq 61
test ! -s replay/rejected.tex
```

I used Tectonic 0.17.0 to build the PDF twice in separate clean directories. To repeat the build and compare it with the first file in the deposit, run the following commands with the same TeX bundle.

```bash
SOURCE_DATE_EPOCH=1797076800 tectonic --outdir replay "replay/$paper.tex"
cmp "00-$paper.pdf" "replay/$paper.pdf"
```

The checks above compare the generated TeX exactly. Font, TeX package and PDF metadata versions can change the resulting PDF bytes. The JSON comparison concerns the input to the upload client. The client adds repository links and Zenodo assigns the identifiers.

## 5. Reconstruct the packet from the individual results

After sections 1 through 4, reproduce the ordering of the SHA-256 lines and compare every byte.

```bash
{
  printf 'YANG01/6\n'
  cat replay/axioms.txt
  printf 'CONTROLS\n'
  cat replay/controls.txt
  printf 'COLLIDERS\n'
  cat replay/colliders.txt replay/verify.txt
  printf 'CHECKSUMS\n'
  shasum -a 256 ym-proofs.tar.gz ym-data.tar.gz YangSeriesControls.lean "$unit.lean" "$unit.txt"
  printf 'END/YANG01\n'
} > replay/regenerated.packet
cmp "$paper.packet" replay/regenerated.packet
```

The expected OMSC01 header values are `0x7c27894a3a084388` for the accumulator and `0x06e36522ffa328c4` for the root. The full scan and rejection evidence is in `omega_inspector_ym_three_archives_checks.md`. The SHA-256 manifest covers every supplied file other than itself.

### Provenance

These are the contributing Yang commits in chronological order.

- `81a32a3d156eee6852754d390681cea071724db8` Detect persistent subgap bands from sparse time differences and test mixed Wilson probes.
- `1d922e83cf266ab9908f1571c3039ad7290b145f` Bracket common Wilson probe errors and exhibit matrix spectra with equal moments.
- `c4e6a2e7f0767051960dcb1d646ccc663e4f361d` Separate both Wilson vacuum terms and test paired Principia contrasts.
- `c7eab4db76072e9ff559ef87966e21295ac7ce5f` Use a doubly projected Gram kernel to tighten SU(3) thermal contrasts.

The manuscript and figures carry CC BY 4.0. Software and proof files retain their stated licenses. The two archives include their license and notice files.
