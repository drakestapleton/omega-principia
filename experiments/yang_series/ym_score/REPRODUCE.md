# Reproduce the conditional score bound

## Conditional score bounds for the periodic SU(3) Wilson transfer operator

Open [00-ym_score.pdf](00-ym_score.pdf) to read the paper. In version 1.0.1 I restored the two-column Omega Principia format. The proof sources, numerical results and capsule are unchanged from [version 1.0.0](https://doi.org/10.5281/zenodo.25129310).

At fixed lattice spacing I prove a uniform norm bound on the vacuum complement for every periodic spatial side of length at least 3 and every positive coupling below 9923453/8625000. The sharp endpoint in this statement is the endpoint of a sufficient estimate. The four-dimensional continuum mass gap remains open.

The advance over [the preceding transfer result](https://doi.org/10.5281/zenodo.25127814) is a conditional mean square calculation. Read `proofs/SU3ScorePhysical.lean` inside the extracted project for the exact norm, mass and covariance statements. Theorems `reference`, `window`, `Trial.project` and `move` justify the change of measure. The theorem `data` transports the two local inequalities. The last step uses the preexisting periodic transfer argument. The SU(3) score collider supplies a convenient finite table. The analytic theorem covers the whole interval between and beyond its rows.

## 1. Verify the deposit

Extract `02-Yang-07-Replication.zip` into an empty directory. The first two entries are the PDF and [its LaTeX source](01-ym_score.tex). Alternatively, download the complete set of individual files from Zenodo, including the ZIP. Use the checksum list supplied with the set you chose. The list inside the ZIP covers its contents. The list on Zenodo also covers the ZIP itself. Run these commands there, using one Bash session. The commands need `shasum`, `cmp`, `tar`, a C locale, Git and the Lean toolchain manager elan. A first build needs network access for the compiler, Lean packages and any cache downloads. I used ARM64 Linux for the full Lean build. A fresh build of the complete project is substantial. The quick checks in sections 2 and 4 can be run separately.

```bash
set -euo pipefail
export LC_ALL=C
shasum -a 256 -c SHA256SUMS.txt
tar -xzf ym-proofs.tar.gz
tar -xzf ym-data.tar.gz
paper=ym_score
unit=YangScore
mkdir -p replay
sed -n '/^CHECKSUMS$/,/^END\/YANG01$/p' "$paper.packet" | sed '1d;$d' > replay/inputs.sha256
test "$(wc -l < replay/inputs.sha256)" -eq 11
shasum -a 256 -c replay/inputs.sha256
```

I froze the Yang project at `c17027d9b81765e67e59e514b3e719c5ae423250`. The archive includes all 1,271 proof modules, the pinned manifest and 15 Omega programs used for the replay. The raw archive comes from Omega Principia at `8f653bb92593767fdbf7fb66ec0a5d64e605069d`. The three groups contain 16, 26 and 26 chains.

## 2. Replay the calculations

Use a matching ARM64 compiler. The following are two verified release options. The commands check the SHA-256 before extracting or running a binary. If you already have a verified compiler, you can instead set `OMC_BIN` to its absolute path.

```bash
case "$(uname -s)/$(uname -m)" in
  Linux/aarch64)
    url=https://interplane.io/omega/downloads/omega-compiler-dbc6fed8c-linux-aarch64.tar.gz
    arc=2bbd8cc9afd74af907960f180706a850fd687e8cb9eca481e4a0a8b34e63e2e4
    bin=6ac2b1e7bd9b37f8800a0199960f9cb8170707d9fc58f51f3f00125a2d070173 ;;
  Darwin/arm64)
    url=https://interplane.io/omega/downloads/omega-compiler-dbc6fed8c-macos-arm64.tar.gz
    arc=b41f9e415336db6f4bf7fd3cc0ddb1d2e33a33ac86f932730d68c236b6ef70e6
    bin=abff506006ed4b6f92312f9bcfbac644f2ba6ef9da1053ec012693a7f440377c ;;
  *) echo 'These instructions use ARM64 Linux or Apple Silicon.' >&2; exit 2 ;;
esac
curl -fsSL "$url" -o replay/compiler.tar.gz
echo "$arc  replay/compiler.tar.gz" | shasum -a 256 -c -
tar -xzf replay/compiler.tar.gz -C replay omc
echo "$bin  replay/omc" | shasum -a 256 -c -
export OMC_BIN="$PWD/replay/omc"
```

Run the source tree audit before populating `.lake`. It checks the supplied standalones, the Lean reconstruction of the tables, deliberately modified models, the archived interval results and the Omega calculations against raw chain files. It uses the archived sweep results. Regenerating that search is separate.

```bash
(cd yang && PRINCIPIA_ROOT=../principia sh verify.sh) > replay/verify.txt
cmp score-verify.txt replay/verify.txt
grep -Fx 'YANG_VERIFY_ALL=PASS' replay/verify.txt
```

The archived data support the shared checks of the channel tables. The analytic theorem uses no ensemble data. The 5,453 row score table is independent of those files.

## 3. Check the Lean proofs

The supplied `lean-toolchain` selects Lean 4.32.0. Use the existing `lake-manifest.json` without updating it. Mathlib is pinned at `81a5d257c8e410db227a6665ed08f64fea08e997`, and `ym_core` at `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The optional cache download can be omitted for a source build. The command below limits Lean parallelism.

```bash
export LEAN_NUM_THREADS=3
cp "$unit.lean" YangScoreRates.lean yang/
(
  cd yang
  lake exe cache get
  lake build
  lake env lean -DwarningAsError=true -o "$unit.olean" "$unit.lean" > "../replay/$unit.txt"
  LEAN_PATH="$PWD" lake env lean -DwarningAsError=true --run YangScoreRates.lean > ../replay/lean-rates.txt
  cmp ../score.txt ../replay/lean-rates.txt
)
cmp "$unit.txt" "replay/$unit.txt"
grep "^'" "replay/$unit.txt" > replay/axioms.txt
test "$(wc -l < replay/axioms.txt)" -eq 81
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true YangScoreControls.lean > replay/controls.txt
cmp score-controls.txt replay/controls.txt
```

All 81 declarations in `YangScore.txt` use at most `propext`, `Classical.choice` and `Quot.sound`. The six counterexamples and two admission checks in `YangScoreControls.lean` also work with Lean 4.32.0. They test an invalid universal center, a negative margin, strictness at equality and three downward roundings. The full operator and Haar arguments are imported by the index.

The first line of `score.txt` is 5453. The next 5453 lines give the least passing millionth for integer steps from 0 through 5452. At step j the upper coupling is 1.15 + j/10000000. The final two lines are the sum 5018871916 and the one-based weighted sum 13915784623162. The search proof establishes minimality for the stated comparison. The physical norm may be smaller.

For an independent arithmetic check, evaluate `score.wl` in a fresh Wolfram Language kernel. The last expression returns `True` after it checks both rational envelopes, six endpoint tests, all rounding decisions and the SHA-256 of the complete table. The ceiling calculation proposes the integers. Exact sign checks at each integer and its predecessor establish the rounding.

## 4. Rebuild the capsule and the manuscript

The open and SU(3) diagnostic programs run a small SU(2) lattice diagnostic and separate SU(3) finite checks. I include them for comparison. The header in `colliders.txt` records the machine that made the original log. Compare the payload after that header.

```bash
for src in su3_score_collider omsci_open_collider omsci_yang_mills_su3 omsci_ym_score "omsci_${paper}_publish"; do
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
replay/su3_score_collider </dev/null > replay/omega-rates.txt
cmp score.txt replay/omega-rates.txt
for pair in L:62 X:63 XX:61 SS:61 q:61; do
  rc=0
  printf '%s' "${pair%:*}" | replay/su3_score_collider > replay/bad-rate || rc=$?
  test "$rc" -eq "${pair#*:}"
  test ! -s replay/bad-rate
done
reader=replay/omsci_ym_score
emit="replay/omsci_${paper}_publish"
echo "1f488d1c5ddd36c3d48f09dd5533f28cf1bdc547330b8e416ab7bacb8e7c1a29  $paper.packet" | shasum -a 256 -c -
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
  printf 'YANG01/7\n'
  cat replay/axioms.txt
  printf 'CONTROLS\n'
  cat replay/controls.txt
  printf 'COLLIDERS\n'
  cat replay/colliders.txt replay/verify.txt
  printf 'SCORE\n'
  sed -n '1p;2p;2145p;5002p;5454,5456p' replay/omega-rates.txt
  printf 'CHECKSUMS\n'
  shasum -a 256 ym-proofs.tar.gz ym-data.tar.gz YangScoreControls.lean "$unit.lean" "$unit.txt" \
    YangScoreRates.lean su3_score_collider.om score.txt score-controls.txt colliders.txt score-verify.txt
  printf 'END/YANG01\n'
} > replay/regenerated.packet
cmp "$paper.packet" replay/regenerated.packet
```

The expected OMSC01 header values are `0x55e087b03acebb89` for the accumulator and `0x80311665708d84aa` for the root. The full scan and rejection evidence is in `omega_inspector_ym_score_checks.md`. The SHA-256 manifest covers every supplied file other than itself.

### Verification summary

```yaml
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: PASS
```

### Provenance

- `c17027d9b81765e67e59e514b3e719c5ae423250` contains the 16 conditional score modules and the full `su3_score_collider.om` unit.
- `6658ccbb1aa1e8b96f48a94be4bef7abd5a07d43` contains the preceding comparison of conditional link laws.
- The author is M. Drake Stapleton, AIEN. OpenAI Codex assisted with the mathematics, programs, verification and manuscript. The manuscript and figures carry CC BY 4.0. Source files retain their stated licenses. The two archives include their license and notice files.
