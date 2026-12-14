# Volume growth of the thermal partition ratio in SU(3) lattice gauge theory

Open [the preprint](00-ym_volume.pdf) first. The theorem bounds the ratio from below. A crossing in the table is the first certified bit for this bound. The true entropy could exceed one bit earlier.

Extract `02-Yang-09-Replication.zip` and run all blocks in sequence in one Bash session from the extracted directory. Use a fresh folder. The project uses Lean 4.32.0 through elan, Mathlib at the supplied revision, and Lean 4.36.0 for the small independent controls. Allow several GB for Lake. The source revision is `c03e96c498d9acd92cfc845d9adcd01ada5d8c3b`. Software and archive notices are inside the two tar files.

## Verify and extract

```bash
set -euo pipefail
export LC_ALL=C
shasum -a 256 -c SHA256SUMS.txt
tar -xzf ym-proofs.tar.gz
tar -xzf ym-data.tar.gz
paper=ym_volume
unit=YangVolume
mkdir -p replay
sed -n '/^CHECKSUMS$/,/^END\/YANG01$/p' "$paper.packet" | sed '1d;$d' > replay/inputs.sha256
test "$(wc -l < replay/inputs.sha256)" -eq 11
shasum -a 256 -c replay/inputs.sha256
```

## Get the checksummed Omega compiler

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

## Replay the project checks

```bash
(cd yang && PRINCIPIA_ROOT=../principia sh verify.sh) > replay/verify.txt
cmp volume-verify.txt replay/verify.txt
grep -Fx 'YANG_VERIFY_ALL=PASS' replay/verify.txt
```

## Build the mathematical proof

```bash
export LEAN_NUM_THREADS=3
cp "$unit.lean" yang/
(
  cd yang
  lake exe cache get
  lake build SU3VolumeDyadic
  lake env lean -DwarningAsError=true -o "$unit.olean" "$unit.lean" > "../replay/$unit.txt"
  lake env lean -DwarningAsError=true --run scripts/ReplayVolume.lean > ../replay/lean.txt
  d=evidence/moving_window
  cp "$d/volume.txt" ../replay/reference.txt
  cmp ../replay/lean.txt ../replay/reference.txt
)
cmp "$unit.txt" "replay/$unit.txt"
grep "^'" "replay/$unit.txt" > replay/axioms.txt
test "$(wc -l < replay/axioms.txt)" -eq 132
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true YangVolumeControls.lean > replay/controls.txt
cmp volume-controls.txt replay/controls.txt
echo "375b7bd90aa6043716b69ed77cce34bc03285ca37f9366b89d14d5b02fd8816b  replay/lean.txt" | shasum -a 256 -c -
```

## Check Omega against the Lean table and regenerate all projections

```bash
for src in su3_volume_collider omsci_open_collider omsci_yang_mills_su3 omsci_ym_volume "omsci_${paper}_publish"; do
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
calc=replay/su3_volume_collider
cmp su3_volume_collider.om yang/src/su3_volume_collider.om
"$calc" < /dev/null > replay/volume.txt
cmp volume.txt replay/volume.txt
printf L | "$calc" > replay/rows.lean
cmp SU3VolumeRows.lean replay/rows.lean
cmp yang/proofs/SU3VolumeRows.lean replay/rows.lean
rc=0
printf D | "$calc" > replay/rejected || rc=$?
test "$rc" -eq 66
test ! -s replay/rejected
reader=replay/omsci_ym_volume
emit="replay/omsci_${paper}_publish"
echo "05209649b0ae43dabd04c35b4913177ad478c9f040f9b837dac3e40059b1a5ac  $paper.packet" | shasum -a 256 -c -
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

## Reject a damaged capsule

```bash
rc=0
{ printf 'TEX1N'; tail -c +2 "$paper.omp"; } | "$emit" > replay/rejected.tex || rc=$?
test "$rc" -eq 61
test ! -s replay/rejected.tex
```

## Typeset with Tectonic 0.17.0 and the same cached TeX bundle

```bash
SOURCE_DATE_EPOCH=1797076800 tectonic --outdir replay "replay/$paper.tex"
cmp "00-$paper.pdf" "replay/$paper.pdf"
```

## Reconstruct the evidence packet

```bash
{
  printf 'YANG01/9\n'
  cat replay/axioms.txt
  printf 'CONTROLS\n'
  cat replay/controls.txt
  printf 'COLLIDERS\n'
  cat replay/colliders.txt replay/verify.txt
  printf 'VOLUME\n'
  cat replay/volume.txt
  printf 'CHECKSUMS\n'
  shasum -a 256 ym-proofs.tar.gz ym-data.tar.gz YangVolumeControls.lean "$unit.lean" "$unit.txt" \
    su3_volume_collider.om volume.txt SU3VolumeRows.lean volume-controls.txt colliders.txt volume-verify.txt
  printf 'END/YANG01\n'
} > replay/regenerated.packet
cmp "$paper.packet" replay/regenerated.packet
```

A different TeX installation may yield a different PDF. Compare the regenerated TeX before investigating rendering differences. The historical simulation data are included for the full verifier in step three. They are unnecessary for the mathematical proof.

For an independent calculation run `wolframscript -file volume.wl` in the same directory. The final two Boolean values are false because the displaced thresholds 142 and 144 must fail. I checked the Wolfram Language calculation with the same 2,040 integers supplied directly to the evaluator.

Each row gives p, b, q, h and M. The coupling is (pm+b)/q for L=2^m. The kernel checks 408 rows and proves the two implications for every positive m in `RowTest.certified`. The Lean model proves the mathematical statements. Runtime tests compare generated files, digests and negative controls separately.

### Verification summary

```yaml
sorry_count: 0
native_decide_count: 0
axioms: [propext, Classical.choice, Quot.sound]
broken_model_controls: PASS
```

M. Drake Stapleton directed the research. OpenAI Codex developed the proofs, software, experiments and manuscript draft.
