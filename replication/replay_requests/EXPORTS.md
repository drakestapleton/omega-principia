# Rebuilding the 29-module Yang example

The offline verifier checks the recorded trial data. The steps below replace that data with new exports. Start in the root of a fresh extraction or in the repository. Use the same shell for the subsequent blocks. They leave their outputs under a new temporary directory named by `OUT`.

## Inputs and scope

* [Yang](https://interplane.io/drakestapleton/yang) is pinned at `c03e96c498d9acd92cfc845d9adcd01ada5d8c3b`. The files under `yang/proofs` keep the original names and bytes. See `yang/modules.sha256`, `yang/LICENSE` and `yang/NOTICE`.
* [Evidentia](https://interplane.io/drakestapleton/omega-evidentia) revision `7a69d1e8a1a80deb6d86009e2df32048809ce78e` supplies the inventory at `data/yang/yang_c03e96c_manifest.tsv`, copied as `yang/manifest.tsv`. I used the rows with a path under `proofs/` and import tier `PURE_CORE` or `LOCAL_PURE`. The inventory includes 1,337 proof files. The aggregate file `YangPure10.lean` lists all 29 imports in the order used for the export. The small Lean driver `list_mod_consts.lean` prints the requested constant names. Both drivers come from the M2B workspace.
* Use Lean 4.32.0 with the [lean4export source](https://github.com/leanprover/lean4export/tree/4e7915201d3f9f04470d9eae002fa695f7cdc589) at `4e7915201d3f9f04470d9eae002fa695f7cdc589`. Run `lake build` in that checkout with the matching toolchain. Set `EXPORTER` to the absolute path of the resulting `.lake/build/bin/lean4export`.
* Set `INGEST` to the absolute path of `evidentia_l4e_ingest` from `7a69d1e8` on Linux or `61ed15d6` on macOS. Set `KERNEL` to the absolute path of `evidentia_kernel_v2` at `61ed15d6327b2b7d549f6ea6c8b55175175ea467`. Set `OMC` to the native seeded compiler. The tool hashes are in `receipts`, `evidentia-mac.log` and `native`. The two entries for the kernel in `receipts/pins.log` refer to the earlier and later revisions in that order. The ten-module list there is historical. The 29-module list matches `yang/roots.txt`.

## Rebuild the full export and the two minima

Use Bash with the Lean toolchain already on PATH. The unquoted command substitutions below pass lists of individual names from the pinned files. The names here have no whitespace or glob characters.

```sh
set -eu
export LC_ALL=C LEAN_NUM_THREADS=1
d="$PWD/replication/replay_requests"
y="$d/yang"
OUT=$(mktemp -d)
export LEAN_PATH="$OUT"
lean --version | grep 'version 4.32.0'
(cd "$y" && shasum -a 256 -c modules.sha256)
(
  cd "$y"
  while IFS= read -r f; do
    lean --root=proofs -o "$OUT/$f.olean" "proofs/$f.lean"
  done <modules.list
  lean --root=. -o "$OUT/YangPure10.olean" YangPure10.lean
  lean --run list_mod_consts.lean YangPure10 $(cat modules.list) >"$OUT/roots.txt"
  cmp roots.txt "$OUT/roots.txt"
)
for label in roots selected plain; do
  "$EXPORTER" YangPure10 -- $(cat "$y/$label.txt") >"$OUT/$label.ndjson"
  "$INGEST" "$OUT/$label.ndjson" "$OUT/$label.omev2"
done
(cd "$OUT" && shasum -a 256 -c "$d/receipts/apple-files.sha256")
cmp "$OUT/roots.ndjson" "$OUT/selected.ndjson"
cmp "$OUT/roots.omev2" "$OUT/selected.omev2"
gzip -dc "$d/data/all.omev2.gz" | cmp - "$OUT/roots.omev2"
gzip -dc "$d/data/set.omev2.gz" | cmp - "$OUT/plain.omev2"
r=2ff136fd9f4c09f3fd6a046e061988868c4e2ec2d2a3923840e778d603053f8a
s=498f841e823bdef95dae6869eef22b9c1d70892a967bc0b0c5f1d5b03b22c28a
env -i PATH=/usr/bin:/bin "$KERNEL" --verify-v2 "$OUT/roots.omev2" --require-root "$r"
env -i PATH=/usr/bin:/bin "$KERNEL" --verify-v2 "$OUT/plain.omev2" --require-root "$s"
rc=0
env -i PATH=/usr/bin:/bin "$KERNEL" --verify-v2 "$OUT/plain.omev2" --require-root "$r" || rc=$?
test "$rc" = 74
rc=0
env -i PATH=/usr/bin:/bin "$KERNEL" --verify-v2 "$OUT/roots.omev2" --no-axioms --require-root "$r" || rc=$?
test "$rc" = 73
echo YANG_EXPORTS_PASS
```

The last two refusals test the wrong Merkle root and the zero-axiom policy. The imports use `propext`, `Quot.sound` and `Classical.choice`. Lean builds the files. The subsequent kernel processes start with a clean environment and a minimal search path. The release makes no claim about which other programs are installed.

## Project the declaration tables

The native Omega program takes the reference OMEV02 file first, followed by one or more complete OMEV02 files. It indexes hierarchical declaration names, verifies the kind and writes the reference length followed by one length-prefixed word per file. It operates on ingested files. Run the kernel separately to check their proofs.

```sh
case "$(uname -sm)" in
  Darwin\ arm64)
    { printf 'target a64macos\n'; cat "$d/software/project.om"; } | "$OMC" >"$OUT/project"
    chmod +x "$OUT/project"
    codesign -s - -f "$OUT/project" ;;
  Linux\ aarch64|Linux\ arm64)
    "$OMC" <"$d/software/project.om" >"$OUT/project"
    chmod +x "$OUT/project" ;;
  Linux\ x86_64)
    { printf 'target x86linux\n'; cat "$d/software/project.om"; } | "$OMC" >"$OUT/project"
    chmod +x "$OUT/project" ;;
  *) exit 2 ;;
esac
cat "$OUT/roots.omev2" "$OUT/plain.omev2" | "$OUT/project" >"$OUT/set.trace"
cmp "$OUT/set.trace" "$d/data/set.trace"
cat "$OUT/roots.omev2" "$OUT/selected.omev2" | "$OUT/project" >"$OUT/target.trace"
cmp "$OUT/target.trace" "$d/data/target.trace"
sed '12d' "$y/roots.txt" >"$OUT/one.txt"
"$EXPORTER" YangPure10 -- $(cat "$OUT/one.txt") >"$OUT/one.ndjson"
"$INGEST" "$OUT/one.ndjson" "$OUT/one.omev2"
cat "$OUT/roots.omev2" "$OUT/one.omev2" | "$OUT/project" >"$OUT/one.trace"
gzip -dc "$d/data/omissions.trace.gz" | sed -n '1p;13p' | cmp - "$OUT/one.trace"
echo RANK_PROJECTION_PASS
```

The last case omits request 12. The header takes line one of the trace and the twelfth omission is line thirteen. This changes the order without losing declarations.

## Rebuild every isolated request

Keep the filenames numeric even on a case-sensitive volume. `receipts/requests.list` preserves the original name at each index. The following check takes 822 further exporter calls and stores each output pair.

```sh
mkdir "$OUT/numbered"
while IFS=: read -r i name; do
  "$EXPORTER" YangPure10 -- "$name" </dev/null >"$OUT/numbered/$i.ndjson"
  "$INGEST" "$OUT/numbered/$i.ndjson" "$OUT/numbered/$i.omev2" >"$OUT/numbered/$i.log"
done <"$d/receipts/requests.list"
(
  cd "$OUT"
  shasum -a 256 -c "$d/receipts/singles.verified"
  shasum -a 256 -c "$d/receipts/atoms.verified"
  { cat roots.omev2; cut -b67- "$d/receipts/atoms.verified" | xargs cat; } | ./project >requests.trace
  gzip -dc "$d/data/requests.trace.gz" | cmp - requests.trace
)
echo ISOLATED_REQUESTS_PASS
```

For the original filename failure see `controls/case`. The three pairs are 270/295, 303/309 and 545/562. The stronger partition test returns 76 on that trace. The original file-per-name logs contain the three mismatches. The two numbered manifests and the two numbered verification logs refer to the corrected run.

## Re-export all omissions and linked choices

This optional comparison uses 1,334 additional exporter calls. It retains one pair of output files per group and checks the SHA-256 digest of each request list, raw export and ingested file, as well as the entire projected order. The original omission and 405-owner runs used Linux AArch64. The trials with the 409 independent requests included ran on Apple Silicon. The `BRANCH` lines start with the mask number, the first failing request in each background (zero for success) and then the selected request numbers. Each mask uses the eight identifiers on the `VAR` line, least significant bit first.

```sh
(
  cd "$OUT"
  mkdir omit branches dense
  cut -d: -f1 "$d/receipts/requests.list" | sed 's/^/OMIT /' >omit/jobs
  gzip -dc "$d/data/choices.log.gz" | grep '^BRANCH ' >branches/jobs
  gzip -dc "$d/data/dense.log.gz" | grep '^BRANCH ' >dense/jobs
  for folder in omit branches dense; do
    case "$folder" in
      omit) log=omit; trace=omissions ;;
      branches) log=branches; trace=variants ;;
      dense) log=dense-exports; trace=dense ;;
    esac
    gzip -dc "$d/data/$log.log.gz" >"$folder/verified.log"
    head -1 "$d/data/target.trace" >"$folder/results.trace"
    while read -r kind id low high indices; do
      if [ "$folder" = omit ]; then
        sed "${id}d" roots.txt >"$folder/request.txt"
      else
        printf '%s\n' "$indices" | tr ' ' '\n' | sed 's/$/p/' >"$folder/select"
        sed -n -f "$folder/select" roots.txt >"$folder/request.txt"
      fi
      "$EXPORTER" YangPure10 -- $(cat "$folder/request.txt") </dev/null >"$folder/one.ndjson"
      "$INGEST" "$folder/one.ndjson" "$folder/one.omev2" >"$folder/one.log"
      shasum -a 256 "$folder/request.txt" "$folder/one.ndjson" "$folder/one.omev2"
      cat roots.omev2 "$folder/one.omev2" | ./project >"$folder/pair"
      tail -1 "$folder/pair" >>"$folder/results.trace"
    done <"$folder/jobs" >"$folder/rebuilt.sha256"
    grep '^[0-9a-f]\{64\}  ' "$folder/verified.log" | cmp - "$folder/rebuilt.sha256"
    gzip -dc "$d/data/$trace.trace.gz" | cmp - "$folder/results.trace"
    echo "$folder verified"
  done
)
```

The first attempt at omission 711 exceeded the 45-second exporter limit. The incomplete bytes were excluded. `controls/timeout711.log` records the request digest and the incomplete file size and digest. The longer retry and an independent re-export on the Mac agreed on the request list, both file digests and the projected ranks. See `receipts/check711.log` and row 711 of the omission results.

`receipts/nanoda.log` and `receipts/nano284.log` are separate checks of the full and set-minimum exports. Both reported one error printing axioms and zero typechecker errors. The saved configurations use the historical filenames `yang_pure10_v4320.ndjson` for the full export and `plain.ndjson` for the set minimum.
