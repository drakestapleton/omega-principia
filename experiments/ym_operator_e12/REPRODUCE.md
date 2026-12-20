# E12 reproduction

These are bounded CPU commands for Bash on Apple Silicon and AArch64 Linux. Use the repository checkout containing this experiment. Its raw parents were frozen at `676ab57ce95b4c7be92f4368cf84c2aa1a7e1e3f`. The [plan](PLAN.md) has SHA-256 `0b5f83520cd337d3d7ecad3aa748691d611f5540e756602664d9bcdc31a1d988`. The observations had already been used by E11. No later search or optimized bound is described as blind.

## Compiler and evidence

[Tool identities](logs/toolchain.txt) record the installed Omega Harness pin, compiler and proof-tool hashes and executable digests. The pinned Linux compiler is from Omega revision `83b1deb94d587562498b47d2c1aed9ea89c44330`. This experiment uses the installed harness pin, separately from the older Principia publication toolchain. [MCP compilation](logs/compile.jsonl) matched the pinned Linux compiler and all thirteen direct Linux binary hashes. Each Mac source also received the target line and an ad hoc signature. [Cross-host checks](logs/crosscheck.txt) give the Linux source, scan, proof, input and output digests and Mac comparisons. The kernel identity and IO mode are host dependent. Both sealed slabs and theorem listings agree.

[The computation manifest](computation-manifest.json) describes the timed Mac repeat of the independent profiles check. It records the base revision and uncommitted state at execution. The run in this guide writes to a fresh temporary directory. All input formatting below selects or concatenates archived bytes. All scientific calculations are in seeded Omega. Each program must exit zero on its intended inputs. Keep the same shell for the blocks below, starting in `experiments/ym_operator_e12`.

```bash
set -eu
set -o pipefail
export LC_ALL=C
d=$(mktemp -d)
echo "$d"
timeout 55 shasum -a 256 -c INPUTS.sha256 > "$d"/parents
timeout 55 shasum -a 256 -c SHA256SUMS.txt > "$d"/checksums
for k in archive cap common exact_pair interpolate moment profiles sensitivity separator verify witness refinement precision; do
  timeout 12 ~/.local/bin/omega-inspector scan "$k.om" --strict --json > "$d/$k.json"
  cmp "$d/$k.json" "logs/scans/$k.json"
  if [ "$(uname -s)" = Darwin ]; then
    { printf 'target a64macos\n'; cat "$k.om"; } | timeout 15 ~/.local/bin/omc > "$d/$k"
    chmod 700 "$d/$k"
    timeout 12 codesign -fs - "$d/$k"
    timeout 12 codesign -v "$d/$k"
  else
    timeout 15 ~/.local/bin/omc < "$k.om" > "$d/$k"
    chmod 700 "$d/$k"
  fi
done
```

## Positive runs

`archive` reads the trainers, evaluation tables and consecutively numbered chains in grid order. The output starts with 1201. Each grid header contains the extent, eight local weights and eight Grid 1 weights. Each split stores the full sample as index 10, then deletes 0 through 9. Each lag stores the lower triangle in row order. The last line gives projection checks and the maximum discrepancy in trillionths.

`moment` provides frames for four models per grid. `common` starts from the Grid 2 proposals and appends the six checked mixed rows. `verify` uses the original format for independent frames and header 1211 for the common fit. The lag and local holdout columns used by `profiles` come from the same three evaluation files that feed `archive`. The `W` and `PAIR` coefficients are truncated only for this independent check. The higher-precision construction runs first.

```bash
p=../su3_4d_phys_matched_gevp/raw_logs
q=../su3_4d_grid3_blind/raw_logs
cat "$p"/grid1_b585_L12_{train,eval}.txt "$p"/grid1_b585_L12/chain_[01][0-9].txt "$p"/grid2_b60754_L18_{train,eval}.txt "$p"/grid2_b60754_L18/chain_[01][0-9].txt "$q"/grid3_b62662_L24_{train,eval_xfer_g1}.txt "$q"/grid3_b62662_L24/chain_[01][0-9].txt > "$d/in.txt"
timeout 35 "$d/archive" < "$d/in.txt" > "$d/archive.txt"
for k in witness exact_pair cap refinement precision; do
  timeout 50 "$d/$k" </dev/null > "$d/$k.txt"
done
for k in moment separator sensitivity; do
  timeout 90 "$d/$k" < "$d/archive.txt" > "$d/$k.txt"
done
timeout 105 "$d/interpolate" </dev/null > "$d/interpolate.txt"
grep '^VEC [123] ' "$d/moment.txt" | cut -d' ' -f2- > "$d/vectors.txt"
cat "$d/archive.txt" "$d/vectors.txt" > "$d/verify.input"
timeout 15 "$d/verify" < "$d/verify.input" > "$d/verify.txt"
{
  cat "$d/archive.txt"
  grep '^2 ' "$d/vectors.txt"
  grep '^2 2 ' "$d/vectors.txt"
  grep '^2 2 ' "$d/vectors.txt"
  grep '^2 3 ' "$d/vectors.txt"
  for id in 7 8 9 10 11 12; do
    grep '^2 2 ' "$d/vectors.txt"
    grep "^PROFILE $id " "$d/interpolate.txt" | cut -d' ' -f2-
  done
} > "$d/common.input"
timeout 112 "$d/common" < "$d/common.input" > "$d/common.txt"
{
  sed '1s/1201/1211/' "$d/archive.txt"
  grep '^PROFILE ' "$d/interpolate.txt" | cut -d' ' -f2-
  grep '^VEC ' "$d/common.txt" | cut -d' ' -f2-
} > "$d/joint.input"
timeout 15 "$d/verify" < "$d/joint.input" > "$d/joint.txt"
{
 { grep -A7 '^tau[[:space:]]C_base' "$p"/grid1_b585_L12_eval.txt |tail -7
   grep -A10 '^tau[[:space:]]C_base' "$p"/grid2_b60754_L18_eval.txt |tail -10
   grep -A13 '^tau[[:space:]]C_base' "$q"/grid3_b62662_L24_eval_xfer_g1.txt |tail -13
 } |cut -f1,6 |tr -d '.' |tr '\t' ' '
 grep '^W ' "$d"/interpolate.txt |cut -d' ' -f2- |sed -E 's/\.([0-9]{6})[0-9]+$/\1/'
 grep '^PAIR ' "$d"/interpolate.txt |cut -d' ' -f2- |sed -E 's/\.([0-9]{6})[0-9]+$/\1/'
 grep '^PROFILE ' "$d"/interpolate.txt |cut -d' ' -f2-
} >"$d"/audit.input
timeout 15 "$d/profiles" < "$d/audit.input" > "$d/profiles.txt"
for k in archive.txt cap.txt common.txt exact_pair.txt interpolate.txt moment.txt profiles.txt sensitivity.txt separator.txt verify.txt witness.txt joint.txt refinement.txt precision.txt; do
  cmp "$d/$k" "logs/$k"
done
echo 'All 14 numerical outputs match'
```

## Deliberate failures

[controls.txt](logs/controls.txt) records the expected and observed exit statuses and the last line when available. Test a short input, wrong seed, bad headers and an incorrect one-step conclusion about the shifted sign. Then drop or alter a frequency, overspend a mixing budget, deform a polynomial, violate the gap factor, break coefficient reciprocity and relax the separator until it fails. The matrix verifier is challenged by shrinking the radius for the original mixture and changing a frame entry. Profiles are challenged by altered predictions and an altered holdout observation. The five interpolation controls damage the inverse, tighten the envelope, inflate the band, put a node below the gap and raise the dual floor. The last six tests change the half-period, attempt a premature exclusion, weaken the noise allowance, overstate the three-reading bound, move a mass below one and spoil the approximating mixture.

```bash
raw="$d/in.txt"
(
set -eu
tmp=$(mktemp -d)
head -n 105 "$raw" > "$tmp/short"
sed -n '1,160{s/seed=90001 /seed=90002 /;p;}' "$raw" > "$tmp/seed"
sed '1s/1201/1202/' "$d/archive.txt" > "$tmp/header"
sed '1s/1201/1202/' "$d/verify.input" > "$tmp/narrow"
sed '1s/1211/1212/' "$d/joint.input" > "$tmp/tight"
sed 's/96022902 52609141/97022902 52609141/' "$d/verify.input" > "$tmp/vector"
sed 's/386154480031/396154480031/' "$d/audit.input" > "$tmp/pair"
sed 's/605679622863/615679622863/' "$d/audit.input" > "$tmp/profile"
sed 's/0397088805/0597088805/' "$d/audit.input" > "$tmp/reading"
for key in X O R B G L U D H N V; do printf %s "$key" > "$tmp/$key"; done
e12_reject() {
  rc=0
  timeout 105 "$d/$1" < "$tmp/$2" > "$tmp/rejection" 2>&1 || rc=$?
  printf '%s %s expected=%s actual=%s\n' "$1" "$2" "$3" "$rc"
  tail -1 "$tmp/rejection" |cut -c1-115
  test "$rc" = "$3"
}
e12_reject archive short 60
e12_reject archive seed 69
e12_reject moment header 62
e12_reject common header 62
e12_reject witness X 79
e12_reject exact_pair O 79
e12_reject exact_pair R 80
e12_reject exact_pair B 81
e12_reject cap X 79
e12_reject cap G 83
e12_reject sensitivity header 81
e12_reject separator header 79
e12_reject verify narrow 69
e12_reject verify tight 69
e12_reject verify vector 74
e12_reject profiles profile 69
e12_reject profiles reading 79
e12_reject profiles pair 69
e12_reject interpolate X 79
e12_reject interpolate U 84
e12_reject interpolate L 94
e12_reject interpolate G 97
e12_reject interpolate D 84
e12_reject refinement H 71
e12_reject refinement X 79
e12_reject refinement N 72
e12_reject precision X 75
e12_reject precision B 72
e12_reject precision V 76
) > "$d/controls.final29" 2>&1
cmp "$d/controls.final29" logs/controls.txt
echo 'All 29 numerical controls match'
```

## OMEV02 replay

[Formal scope](NUMERICS.md) distinguishes the algebra from the analytic and numerical work. The slab SHA-256 is `b3fed0e132167b187bdaa46647ed68522320585e8281561fda07cfd1d410c9bc`. The command that authors it only encodes the declarations. The kernel checks the bytes separately with the required root. The corrupt-header control works on a copy.

```bash
set -e
out=$(mktemp -d)
timeout 15 ~/.local/bin/evidentia_store author Operator.evp "$out"/check.omev2 > "$out"/author.txt 2>&1
cmp "$out"/check.omev2 Operator.omev2
timeout 12 ~/.local/bin/evidentia_store goals "$out"/check.omev2 > "$out"/goals
cmp "$out"/goals Operator.goals.txt
timeout 18 ~/.local/bin/evidentia_kernel_v2 --verify-v2 "$out"/check.omev2 --no-axioms --require-root 759888279162e2fe7ee1ce6fec77c654a2ece52b00652f92e099dc92dbd59634 > "$out"/kernel.txt 2>&1
(for f in controls/*.evp; do
 k=$(basename "$f" .evp)
 timeout 10 ~/.local/bin/evidentia_store author "$f" "$out/$k.omev2" Operator.omev2 || exit 1
 rc=0
 timeout 14 ~/.local/bin/evidentia_kernel_v2 --verify-v2 "$out/$k.omev2" --no-axioms || rc=$?
 echo "$k rc=$rc"
 case "$k:$rc" in circular:75) ;; circular:*) exit 2;; *:76) ;; *) exit 3;; esac
done
cp Operator.omev2 "$out/corrupt"
printf X |dd of="$out/corrupt" bs=1 count=1 conv=notrunc 2>/dev/null
rc=0; timeout 12 ~/.local/bin/evidentia_kernel_v2 --verify-v2 "$out/corrupt" --no-axioms || rc=$?
echo "header rc=$rc"
test "$rc" = 74 || exit 4
rc=0; timeout 12 ~/.local/bin/evidentia_kernel_v2 --verify-v2 Operator.omev2 --no-axioms --require-root 91f338c52d05778e48598b8f6c3983fc939da5431206223354f86e42470b86bc || rc=$?
echo "stale-root rc=$rc"
test "$rc" = 74 || exit 5) > "$out"/proof-controls.txt 2>&1
cmp "$out/author.txt" logs/author.txt
cmp "$out/proof-controls.txt" logs/proof-controls.txt
if [ "$(uname -s)" = Darwin ]; then
  cmp "$out/kernel.txt" logs/kernel.txt
else
  cmp "$out/kernel.txt" logs/linux-kernel.txt
fi
head -1 "$out/kernel.txt"
```

## Historical checks and scope

The commands below were run on the Mac with an isolated export of the base scripts and dependencies. [The four results](logs/focused.txt) matched the full raw logs retained in [E11](../ym_cross_scale_e11/logs/) byte for byte. The shard is an SU(2) routing check. The SU(3) experiment above uses the actual archived eight-probe data. The three historical gates are separate regression checks.

From the repository root with the historical inputs present, run

```bash
timeout 35 sh run_collider.sh --shard 1 0 1
timeout 35 sh gate.sh --ym-link
timeout 35 sh gate.sh --ym-windows
timeout 35 sh gate.sh --ym-windings
```

The aggregate `--yang-series` path is NOT_RUN because it regenerates historical theorem declarations in `verify_node.sh`. No historical proof was changed. Fresh lattice generation, GPU execution, publication capsules, deposits and site releases are NOT_RUN. The program and notes are a finite experiment with conditional results.
