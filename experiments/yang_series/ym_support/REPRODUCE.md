# Reproduce the four-lag support test

## Four periodic SU(3) correlators and the limits of spectral inference

Start with [00-ym_support.pdf](00-ym_support.pdf). I use the common prediction and 68 saved chains from the [three-archive analysis](https://doi.org/10.5281/zenodo.25131046). The [thermal bound](https://doi.org/10.5281/zenodo.25130977) enters only in the separate Wilson implication.

The fit held fixed, the family of refits, and the underlying transfer answer three different questions. Look for `frozen`, `robust_grid` and `Chain.every_rate` in the Lean index. The last result constructs reversible chains at every excited rate between zero and one. The probes may change. For the Wilson model, `Contrast.excess_lower` and `Contrast.rate_bound` require six inequalities on the true differences and an observable norm bound. The archived chains do not certify these hypotheses or the continuum mass gap.

## 1. Verify the deposit

Extract `02-Yang-08-Replication.zip` into an empty directory. The first two entries are the PDF and [its LaTeX source](01-ym_support.tex). Alternatively, download the complete set of individual files from Zenodo, including the ZIP. Use the checksum list supplied with the set you chose. The list inside the ZIP covers its contents. The list on Zenodo also covers the ZIP itself. Run these commands there, using one Bash session. The commands need `shasum`, `cmp`, `tar`, a C locale, Git and the Lean toolchain manager elan. A first build needs network access for the compiler, Lean packages and any cache downloads. I used ARM64 Linux for the full Lean build. A fresh build of the complete project is substantial. The calculation in section 4 needs only extraction, the compiler setup and a matching host.

```bash
set -euo pipefail
export LC_ALL=C
shasum -a 256 -c SHA256SUMS.txt
tar -xzf ym-proofs.tar.gz
tar -xzf ym-data.tar.gz
paper=ym_support
unit=YangSupport
mkdir -p replay
sed -n '/^CHECKSUMS$/,/^END\/YANG01$/p' "$paper.packet" | sed '1d;$d' > replay/inputs.sha256
test "$(wc -l < replay/inputs.sha256)" -eq 11
shasum -a 256 -c replay/inputs.sha256
```

I froze the Yang proof sources at `15458f542ae5b95fe53b4d5f95e29dfdd11253b4`. The archive includes 1,293 Lean proof modules, the pinned manifest and 16 Omega programs. The raw data archive comes from Omega Principia at `8f653bb92593767fdbf7fb66ec0a5d64e605069d`. The three groups contain 16, 26 and 26 chains.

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
cmp support-verify.txt replay/verify.txt
grep -Fx 'YANG_VERIFY_ALL=PASS' replay/verify.txt
```

The raw-data comparison checks all 68 chains at the stored precision. The new calculation runs on all six symmetric entries of the matrix for each chain and each of four lags.

## 3. Check the Lean proofs

The supplied `lean-toolchain` selects Lean 4.32.0. Use the existing `lake-manifest.json` without updating it. Mathlib is pinned at `81a5d257c8e410db227a6665ed08f64fea08e997`, and `ym_core` at `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. The optional cache download can be omitted for a source build. The command below limits Lean parallelism.

```bash
export LEAN_NUM_THREADS=3
cp "$unit.lean" yang/
(
  cd yang
  lake exe cache get
  lake build SU3SupportProbes SU3SupportFamily SU3SupportWilson
  lake env lean -DwarningAsError=true -o "$unit.olean" "$unit.lean" > "../replay/$unit.txt"
  lake env lean -DwarningAsError=true --run scripts/ReplaySupport.lean > ../replay/lean.txt
  d=evidence/moving_window
  cat "$d/support-input.txt" "$d/support-archive.in" "$d/support.txt" "$d/support-archive.txt" > ../replay/reference.txt
  cmp ../replay/lean.txt ../replay/reference.txt
)
cmp "$unit.txt" "replay/$unit.txt"
grep "^'" "replay/$unit.txt" > replay/axioms.txt
test "$(wc -l < replay/axioms.txt)" -eq 84
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true YangSupportControls.lean > replay/controls.txt
cmp support-controls.txt replay/controls.txt
echo "731d21e8817084148b9c5231eabadc41be2fefeaccd6fd27e881c9267cb23dd2  replay/lean.txt" | shasum -a 256 -c -
```

The index prints 84 declarations with axiom dependencies. The ten auxiliary checks in `YangSupportControls.lean` include six negative controls. Together the reports use at most `propext`, `Classical.choice` and `Quot.sound`. The project builds only the three targets needed for the index and their dependencies. Lean verifies the matrix theorems, the archive certificates and the finite-chain construction. The data reader and compiled executable have separate checks.

For the optional Wolfram Language cross-check, run `wolframscript -file support.wl` in the extraction directory with a licensed installation. The output begins with ten true values. It checks the endpoint tests, the alternative point, both sets of directions, the rate comparisons and an independent trace calculation on six states. It ends with the signed cap total, both Wilson constants and an approximate maximum discrepancy of 3.6991273783. I evaluated the same calculations in a Wolfram kernel with the integer streams supplied inline.

## 4. Rebuild the capsule and the manuscript

The open and SU(3) diagnostic programs run a small SU(2) lattice diagnostic and separate SU(3) finite checks. I include them for comparison. The header in `colliders.txt` records the machine that made the original log. Compare the payload after that header.

```bash
for src in su3_support_collider omsci_open_collider omsci_yang_mills_su3 omsci_ym_support "omsci_${paper}_publish"; do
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
d=yang/evidence/moving_window
calc=replay/su3_support_collider
cmp su3_support_collider.om yang/src/su3_support_collider.om
"$calc" < "$d/support-input.txt" > replay/fixed
cat "$d/support-archive.in" "$d/matched.matrix" "$d/path1.matrix" "$d/test2.matrix" \
  "$d/matched.correction" "$d/path1.correction" "$d/test2.correction" > replay/refit.in
"$calc" < replay/refit.in > replay/refit
cmp support.txt replay/fixed
cmp support-archive.txt replay/refit
for fault in 27:73 26:74 98:75 224:78 182:79; do
  rc=0
  sed "${fault%:*}s/.*/0/" replay/refit.in > replay/mutated.in
  "$calc" < replay/mutated.in > replay/rejected || rc=$?
  test "$rc" -eq "${fault#*:}"
  test ! -s replay/rejected
done
reader=replay/omsci_ym_support
emit="replay/omsci_${paper}_publish"
echo "c3a11ed77b3b0cf8b57d80d4f78844adbb0a02b626160c0ef6db212ba1c5f0d9  $paper.packet" | shasum -a 256 -c -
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


The fixed output has eight endpoint ticks at scale 10^15, followed by six pivots and 72 block entries. The refit output has 85 numbers. The first two are adjacent ticks for the alternative fit alone. The obstruction for every fit uses twelve archive directions and two matrix multipliers. The last 45 numbers give nine rows of five, each with an excess ceiling in thousandths, a budget in billionths, a trial rate in millionths and two residuals. The first row uses the rate to set its budget. Pivots, entries, margins, cap totals and residuals are reported modulo 1000000007 for comparison. The sign tests use the full integers.

The checks above compare the generated TeX exactly. Font, TeX package and PDF metadata versions can change the resulting PDF bytes. The JSON comparison concerns the input to the upload client. The client adds repository links and Zenodo assigns the identifiers.

## 5. Reconstruct the packet from the individual results

After sections 1 through 4, reproduce the ordering of the SHA-256 lines and compare every byte.

```bash
{
  printf 'YANG01/8\n'
  cat replay/axioms.txt
  printf 'CONTROLS\n'
  cat replay/controls.txt
  printf 'COLLIDERS\n'
  cat replay/colliders.txt replay/verify.txt
  printf 'SUPPORT\n'
  cat replay/fixed replay/refit
  printf 'CHECKSUMS\n'
  shasum -a 256 ym-proofs.tar.gz ym-data.tar.gz YangSupportControls.lean "$unit.lean" "$unit.txt" \
    su3_support_collider.om support.txt support-archive.txt support-controls.txt colliders.txt support-verify.txt
  printf 'END/YANG01\n'
} > replay/regenerated.packet
cmp "$paper.packet" replay/regenerated.packet
```

The OMSC01 header gives `0x08f0bc4d7b376ceb` for the accumulator and `0xb12925d674c3ab88` for the root. The reader checks the ordered evidence and the full packet digest. The evidence file `omega_inspector_ym_support_checks.md` records the independent scans and mutations.

### Verification summary

```yaml
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: PASS
```

### Provenance

- The Yang revision `15458f542ae5b95fe53b4d5f95e29dfdd11253b4` adds 22 proof modules, both exact inputs, the support collider and a Lean replay.
- M. Drake Stapleton, AIEN directed the work. OpenAI Codex developed the construction, proofs, software, checks and manuscript draft. The text and figure are licensed under CC BY 4.0. Software retains its stated licenses. Both archives include their license and notice files.
