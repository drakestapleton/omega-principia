#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# verify_node.sh -- 1-command cross-platform OMSC01 (.omp) independent witness node verifier
# Supports: macOS Apple Silicon (arm64), Linux AArch64 (Spark / Pi 5), Linux x86_64 (native & WSL 2)
# Optional: pass --attest to submit a zero-IP cryptographic challenge-response attestation to
#           https://interplane.io/strands/witness (or $WITNESS_URL).
set -eu

ATTEST=0
STRAND=0
MIND=0
REFLECTION=0
ARTISAN=0
REPLAYING=0
ROUTER=0
CHANNEL=0
BATCHED=0
SORTING=0
YANG_ONLY=0
YM_TEST=
for arg in "$@"; do
  case "$arg" in
    --attest) ATTEST=1 ;;
    --om4d02) MIND=1 ;;
    --strand) STRAND=1 ;;
    --replay-requests) REPLAYING=1 ;;
    --router-replay) ROUTER=1 ;;
    --channel-retention) CHANNEL=1 ;;
    --batch-schedules) BATCHED=1 ;;
    --sort-intervals) SORTING=1 ;;
    --artisan-probes) ARTISAN=1 ;;
    --reflection) REFLECTION=1 ;;
    --yang-series) YANG_ONLY=1 ;;
    --ym-link|--ym-windows|--ym-windings) YM_TEST="$arg" ;;
    *) echo "usage: sh verify_node.sh [--attest | --strand | --om4d02 | --reflection | --artisan-probes | --router-replay | --channel-retention | --replay-requests | --batch-schedules | --sort-intervals | --yang-series | --ym-link | --ym-windows | --ym-windings]" >&2; exit 2 ;;
  esac
done
if [ -n "$YM_TEST" ] && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh $YM_TEST" >&2
  exit 2
fi
if { [ "$ROUTER" = 1 ] || [ "$CHANNEL" = 1 ]; } && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh --router-replay | --channel-retention" >&2
  exit 2
fi
if [ "$REPLAYING" = 1 ] && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh --replay-requests" >&2
  exit 2
fi
if [ "$BATCHED" = 1 ] && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh --batch-schedules" >&2
  exit 2
fi
if [ "$SORTING" = 1 ] && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh --sort-intervals" >&2
  exit 2
fi
if [ "$ARTISAN" = 1 ] && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh --artisan-probes" >&2
  exit 2
fi
if [ "$REFLECTION" = 1 ] && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh --reflection" >&2
  exit 2
fi
if [ "$YANG_ONLY" = 1 ] && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh --yang-series" >&2
  exit 2
fi
if [ "$STRAND" = 1 ] && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh --strand" >&2
  exit 2
fi
if [ "$MIND" = 1 ] && [ "$#" -ne 1 ]; then
  echo "usage: sh verify_node.sh --om4d02" >&2
  exit 2
fi

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/omp-node-verify.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

find_or_fetch_omc() {
  if [ -n "${OMC:-}" ] && [ -x "$OMC" ]; then
    printf '%s\n' "$OMC"
    return 0
  fi
  for cand in "$HOME/.local/bin/omc" "$HOME/canon/omega-mv/seed/out/omc" "/usr/local/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  BASE="https://interplane.io/omega/downloads"
  PIN_FILE="$ROOT/TOOLCHAIN_PIN.sha256"
  if [ ! -f "$PIN_FILE" ]; then
    echo "FAIL: missing in-repo compiler pin manifest $PIN_FILE" >&2
    exit 61
  fi
  if [ "$OS" = "Linux" ] && { [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; }; then
    TAR="omega-compiler-dbc6fed8c-linux-x86_64.tar.gz"
    SUM="omega-dbc6fed8c-linux-x86_64.sha256"
    PIN_BIN="omc-dbc6fed8c-linux-x86_64"
  elif [ "$OS" = "Linux" ] && { [ "$ARCH" = "aarch64" ] || [ "$ARCH" = "arm64" ]; }; then
    TAR="omega-compiler-dbc6fed8c-linux-aarch64.tar.gz"
    SUM="omega-dbc6fed8c.sha256"
    PIN_BIN="omc-dbc6fed8c-linux-aarch64"
  elif [ "$OS" = "Darwin" ] && [ "$ARCH" = "arm64" ]; then
    TAR="omega-compiler-dbc6fed8c-macos-arm64.tar.gz"
    SUM="omega-dbc6fed8c-macos-arm64.sha256"
    PIN_BIN="omc-dbc6fed8c-macos-arm64"
  else
    echo "FAIL: unsupported host $OS/$ARCH and no OMC set" >&2
    exit 2
  fi
  PIN_TAR_SHA="$(awk -v k="$TAR" '$1 !~ /^#/ && $2 == k {print $1; exit}' "$PIN_FILE")"
  PIN_BIN_SHA="$(awk -v k="$PIN_BIN" '$1 !~ /^#/ && $2 == k {print $1; exit}' "$PIN_FILE")"
  if [ -z "$PIN_TAR_SHA" ] || [ -z "$PIN_BIN_SHA" ]; then
    echo "FAIL: missing pin entries in $PIN_FILE for $TAR / $PIN_BIN" >&2
    exit 61
  fi
  curl -fsSL "$BASE/$TAR" -o "$WORK/$TAR"
  curl -fsSL "$BASE/$SUM" -o "$WORK/$SUM"
  EXP="$(grep "$TAR" "$WORK/$SUM" | awk '{print $1}' | head -n 1)"
  GOT="$(hash_file "$WORK/$TAR")"
  if [ -z "$EXP" ] || [ "$EXP" != "$GOT" ] || [ "$GOT" != "$PIN_TAR_SHA" ]; then
    echo "FAIL: omc archive SHA-256 mismatch (pin=$PIN_TAR_SHA remote=$EXP got=$GOT)" >&2
    exit 61
  fi
  tar -xzf "$WORK/$TAR" -C "$WORK"
  BIN="$(find "$WORK" -maxdepth 3 -name omc -type f | head -n 1)"
  if [ -z "$BIN" ]; then
    echo "FAIL: omc binary not found in $TAR" >&2
    exit 61
  fi
  GOT_BIN="$(hash_file "$BIN")"
  if [ "$GOT_BIN" != "$PIN_BIN_SHA" ]; then
    echo "FAIL: extracted omc binary SHA-256 mismatch (pin=$PIN_BIN_SHA got=$GOT_BIN)" >&2
    exit 61
  fi
  chmod +x "$BIN"
  if [ "$OS" = "Darwin" ]; then
    codesign -s - -f "$BIN" >/dev/null 2>&1 || true
  fi
  printf '%s\n' "$BIN"
}

OMC_BIN="$(find_or_fetch_omc)"

JOBS="${VERIFY_JOBS:-$(sysctl -n hw.ncpu 2>/dev/null || nproc 2>/dev/null || echo 4)}"
case "$JOBS" in ''|*[!0-9]*|0) JOBS=4 ;; esac
[ "$JOBS" -gt 16 ] && JOBS=16
INFLIGHT=0

compile_native() {
  src="$1"
  out="$2"
  if [ "$OS" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
    { printf 'target x86linux\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
  else
    "$OMC_BIN" < "$src" > "$out"
    chmod +x "$out"
  fi
}

# Focused, offline replay. The same entry point works inside the replication ZIP.
if [ "$STRAND" = 1 ]; then
  STEM=omega_strand_congruence
  SRC="$ROOT/src/omsci_$STEM"
  FIX="$ROOT/replication/strand_congruence"
  LOG="$ROOT/receipts/strand_congruence"
  EXP="$ROOT/experiments/strand_congruence"
  CAP="$ROOT/paper/$STEM.omp"
  TEX="$ROOT/paper/$STEM.tex"
  if [ ! -f "$TEX" ]; then TEX="$ROOT/01-$STEM.tex"; fi
  printf 'strand host=%s/%s compiler_sha256=%s\n' "$OS" "$ARCH" "$(hash_file "$OMC_BIN")"
  for unit in "$SRC.om" "${SRC}_publish.om" "$EXP"/strand_*.om; do
    name=$(basename "$unit" .om)
    compile_native "$unit" "$WORK/$name"
    printf 'unit=%s source_sha256=%s binary_sha256=%s\n' "$name" "$(hash_file "$unit")" "$(hash_file "$WORK/$name")"
  done
  WIT="$WORK/omsci_$STEM"
  PUB="${WIT}_publish"
  "$WIT" </dev/null
  printf CAPS | "$WIT" > "$WORK/regenerated"
  cmp "$CAP" "$WORK/regenerated"
  printf DUMP | "$WIT" > "$WORK/tapes"
  cmp "$FIX/winners.u16le" "$WORK/tapes"
  printf INFO | "$WIT" > "$WORK/results"
  cmp "$LOG/witness.tsv" "$WORK/results"
  { printf DATA; cat "$WORK/tapes"; } | "$WIT" > "$WORK/from-data"
  cmp "$CAP" "$WORK/from-data"
  { printf VERI; cat "$CAP"; } | "$WIT"
  printf FLIP | "$WIT" > "$WORK/flip"
  reject_strand() {
    status=0
    "$1" < "$2" > "$WORK/rejected" || status=$?
    [ "$status" = "$3" ] && [ ! -s "$WORK/rejected" ] || {
      echo "Failed refusal for $(basename "$2"), rc=$status" >&2
      exit 1
    }
    printf 'refused=%s rc=%s bytes=0\n' "$(basename "$2")" "$status"
  }
  { printf VERI; cat "$WORK/flip"; } > "$WORK/invalid-capsule"
  reject_strand "$WIT" "$WORK/invalid-capsule" 61
  for mode in TEX1 ZEN1 CFF1; do
    case "$mode" in
      TEX1) reference="$TEX" ;;
      ZEN1) reference="$ROOT/paper/$STEM.zenodo.json" ;;
      CFF1) reference="$ROOT/paper/$STEM.cff" ;;
    esac
    { printf '%s' "$mode"; cat "$CAP"; } | "$PUB" > "$WORK/published"
    cmp "$reference" "$WORK/published"
    { printf '%s' "$mode"; cat "$WORK/flip"; } > "$WORK/flip-$mode"
    reject_strand "$PUB" "$WORK/flip-$mode" 61
  done
  { printf TEX1; cat "$CAP"; printf X; } > "$WORK/trailing"
  { printf ZEN1; head -c 671 "$CAP"; } > "$WORK/short"
  { printf TEX2; cat "$CAP"; } > "$WORK/mode"
  for mal in trailing short mode; do reject_strand "$PUB" "$WORK/$mal" 61; done
  gzip -dc "$FIX/replays.tsv.gz" > "$WORK/rows"
  gzip -dc "$FIX/runtime.tsv.gz" > "$WORK/direct"
  gzip -dc "$FIX/oracles.log.gz" > "$WORK/oracles"
  grep '^SPCHORD ' "$WORK/oracles" > "$WORK/log-rows"
  cut -d ' ' -f2- "$WORK/direct" > "$WORK/indexed"
  cmp "$WORK/log-rows" "$WORK/indexed"
  for oracle in "$FIX"/controls/*.oracle "$FIX"/m13/*.oracle; do
    grep '^SPCHORD ' "$oracle" | cut -d ' ' -f13,14 | tr ' ' '\t' > "$WORK/observed"
    tail -n 1 "${oracle%.oracle}.replay" | cut -f4,5 > "$WORK/replayed"
    test -s "$WORK/observed"
    cmp "$WORK/observed" "$WORK/replayed"
  done
  cat "$WORK/rows" "$WORK/direct" | "$WORK/strand_scores" > "$WORK/scores"
  cmp "$WORK/scores" "$LOG/scores.tsv"
  grep -E '^(direct rows|comparison)' "$WORK/scores"
  # Replace the first direct observation with the same mask from the other block.
  { cat "$WORK/rows"; sed -n '129p' "$WORK/direct"; tail -n +2 "$WORK/direct"; } > "$WORK/wrong-observation"
  reject_strand "$WORK/strand_scores" "$WORK/wrong-observation" 67
  # Each table comprises two blocks of 128 masks. Each replay has 256 T rows and an S row.
  split -l 65792 -a 1 "$WORK/rows" "$WORK/chunk"
  for phase in a b c d e f g h; do
    "$WORK/strand_pack" < "$WORK/chunk$phase" > "$WORK/$phase.pack"
  done
  cat "$WORK"/?.pack > "$WORK/from-rows"
  cmp "$WORK/tapes" "$WORK/from-rows"
  # The label row of each packed block must match the shifted token input.
  for panels in a:discovery e:second; do
    packed="$WORK/${panels%:*}.pack"
    panel=${panels#*:}
    tail -c 512 "$FIX/inputs/$panel-1.u16le" > "$WORK/labels"
    head -c 512 "$packed" | cmp - "$WORK/labels"
    tail -c 512 "$FIX/inputs/$panel-2.u16le" > "$WORK/labels"
    dd if="$packed" bs=512 skip=129 count=1 2>/dev/null | cmp - "$WORK/labels"
  done
  { printf DATA; cat "$WORK/b.pack" "$WORK/a.pack" "$WORK"/[c-h].pack; } > "$WORK/swapped"
  reject_strand "$WIT" "$WORK/swapped" 61
  cat "$WORK"/[abcdg].pack | "$WORK/strand_history" > "$WORK/rules"
  cmp "$LOG/rules.tsv" "$WORK/rules"
  # Compare all five proof constants in order, without decoding numbers in the shell.
  grep '^proof' "$WORK/rules" | cut -f2 > "$WORK/from-data.hex"
  sed -n 's/^  (\(0x[0-9a-f][0-9a-f]*\) >>> .*/\1/p' "$ROOT/proofs/OmegaStrandCongruence.lean" > "$WORK/from-proof.hex"
  cmp "$WORK/from-data.hex" "$WORK/from-proof.hex"
  echo 'MATCH finite Lean constants obs cap half quarter eighth'
  cat "$WORK"/[abcd].pack "$WORK/d.pack" > "$WORK/incorrect-fill"
  reject_strand "$WORK/strand_history" "$WORK/incorrect-fill" 64
  "$WORK/strand_frontier" < "$WORK/a.pack" > "$WORK/front"
  cmp "$LOG/frontier.tsv" "$WORK/front"
  reject_strand "$WORK/strand_frontier" "$WORK/b.pack" 62
  for pair in a:b:half a:c:quarter a:d:eighth e:f:transfer a:g:full e:h:full-transfer; do
    parent=${pair%%:*}
    tailpair=${pair#*:}
    child=${tailpair%%:*}
    file=${tailpair#*:}
    cat "$WORK/$parent.pack" "$WORK/$child.pack" | "$WORK/strand_pair" > "$WORK/comparison"
    cmp "$LOG/$file.tsv" "$WORK/comparison"
  done
  "$WORK/strand_bracket" > "$WORK/bracket"
  cmp "$LOG/bracket.tsv" "$WORK/bracket"
  status=0
  "$WORK/strand_bracket" 0 > "$WORK/weak" || status=$?
  [ "$status" = 62 ] || exit 1
  printf 'STRAND_CONGRUENCE_NODE_PASS capsule_sha256=%s tapes_sha256=%s\n' "$(hash_file "$CAP")" "$(hash_file "$WORK/tapes")"
  exit 0
fi

verify_artisan_outputs() {
  UP="$WORK/original"
  W="$WORK/witness"
  compile_native "$FIX/upstream/discovered_symbolic.om" "$UP"
  printf 'original_sha256=%s\n' "$(hash_file "$UP")"
  printf CAND | "$W" > "$WORK/table"
  cut -f1,4,5 "$FIX/upstream/A9_DISCOVERY_SUMMARY.tsv" | cmp - "$WORK/table"
  printf PUBL | "$W" > "$WORK/rows"
  tail -n +2 "$FIX/upstream/public_train_a9.tsv" | cut -f2-5 | cmp - "$WORK/rows"
  : > "$WORK/grid.tsv"
  for i in 0 1 2 3 4; do
    printf 'GIN%s' "$i" | "$W" > "$WORK/input"
    printf 'GOT%s' "$i" | "$W" > "$WORK/gold"
    "$UP" < "$WORK/input" > "$WORK/predicted"
    cmp "$WORK/predicted" "$WORK/gold"
    cat "$WORK/predicted" >> "$WORK/grid.tsv"
  done
  [ "$(wc -l < "$WORK/grid.tsv" | tr -d ' ')" = 16641 ] || exit 1
  [ "$(hash_file "$WORK/grid.tsv")" = d535b8c2c5608bf571e17e1e5bed01addc67367a99631546703d98df96d64f58 ] || exit 61
  printf 'grid=16641 rows=12 programs=15 grid_sha256=%s\n' "$(hash_file "$WORK/grid.tsv")"
  rc=0
  printf '2\n' | "$UP" > "$WORK/bad-input" || rc=$?
  [ "$rc" = 2 ] && [ ! -s "$WORK/bad-input" ] || exit 1
  while IFS= read -r pair; do
    code=0
    printf 'PROB%s' "$pair" | "$W" > "$WORK/probe" || code=$?
    printf 'rc=%s ' "$code"
    cat "$WORK/probe"
  done < "$FIX/pairs.txt" > "$WORK/comparisons"
  cmp "$WORK/comparisons" "$FIX/comparisons.log"
  for malformed in 'AB/I' 'S/A' 'ABS/' '/ABS' 'I/A/I' 'ABX/ABS' 'A A/I'; do
    rc=0
    printf 'PROB%s' "$malformed" | "$W" > "$WORK/invalid" || rc=$?
    [ "$rc" = 64 ] && grep -q '^ARTISAN_INVALID ' "$WORK/invalid" || exit 1
  done
  printf 'comparisons=8 malformed=7 original_missing_coordinate_rc=2\n'
}

verify_sort_outputs() {
  H="$FIX/harness"
  # Rebuild the actual public programs. The archived generator has its own compiler pin.
  for h in correct8 correct32 missing8 missing32 suffix8 suffix32 order8 order32 loss8 loss32 \
    correct8extra correct32extra missing8extra missing32extra; do
    compile_native "$H/$h.om" "$WORK/$h"
    rc=0
    "$WORK/$h" </dev/null >"$WORK/sort-out" || rc=$?
    printf '%s rc=%s\n' "$h" "$rc"
    cat "$WORK/sort-out"
  done >"$WORK/generated.log"
  cmp "$WORK/generated.log" "$H/expected.log"
  while IFS= read -r plan; do
    rc=0
    printf 'PLAN%s' "$plan" | "$WORK/witness" >"$WORK/counts" || rc=$?
    printf 'rc=%s ' "$rc"
    cat "$WORK/counts"
  done <"$FIX/plans.txt" >"$WORK/plans.log"
  cmp "$WORK/plans.log" "$FIX/plans.log"
  for malformed in /0 1234567890123/0 11 11/ 11/10 11/1/1 11/1/32 11/1/21 11/1/0a 11/1//; do
    rc=0
    printf 'PLAN%s' "$malformed" | "$WORK/witness" >"$WORK/invalid" || rc=$?
    [ "$rc" = 64 ] && grep -q '^INTERVAL_INVALID ' "$WORK/invalid" || exit 1
  done
  printf 'programs=14 plans=20 malformed=10\n'
}

verify_request_outputs() {
  data="$FIX/data"
  compile_native "$FIX/software/project.om" "$WORK/project"
  gzip -dc "$data/requests.trace.gz" >"$WORK/requests"
  gzip -dc "$data/choices.log.gz" >"$WORK/choices"
  for request in SOLV MASK TABL FULL; do
    { printf %s "$request"; cat "$WORK/requests"; } | "$WORK/witness" >"$WORK/$request"
  done
  cmp "$WORK/SOLV" "$data/order.log"
  cmp "$WORK/MASK" "$WORK/choices"
  gzip -dc "$data/dense.log.gz" | cmp - "$WORK/FULL"
  cmp "$WORK/TABL" "$data/blocks.lean.in"
  sed -n '/^def table : List Block := /,/^  ]$/p' "$ROOT/proofs/ReplayRequests.lean" | cmp - "$WORK/TABL"
  gzip -dc "$data/all.omev2.gz" >"$WORK/all"
  gzip -dc "$data/set.omev2.gz" >"$WORK/set"
  for trace in set target; do
    slab="$WORK/set"
    if [ "$trace" = target ]; then slab="$WORK/all"; fi
    cat "$WORK/all" "$slab" | "$WORK/project" >"$WORK/$trace.trace"
    cmp "$WORK/$trace.trace" "$data/$trace.trace"
  done
  { printf 'CERT822\n'; cat "$WORK/requests" "$WORK/set.trace" "$WORK/target.trace"; } | "$WORK/witness" >"$WORK/ranks"
  cmp "$WORK/ranks" "$data/certificate.log"
  grep '^EXCLUSIVE_RANK 0 ' "$WORK/ranks" | cut -d' ' -f3 | cmp - "$FIX/yang/plain.ids"
  grep '^EXCLUSIVE_RANK 1 ' "$WORK/ranks" | cut -d' ' -f3 | cmp - "$FIX/yang/selected.ids"
  grep -E '^(MINIMUM|RANK_CHECK_PASS)' "$WORK/ranks"
  for plan in plain selected; do
    sed -n "$(sed 's/$/p/' "$FIX/yang/$plan.ids")" "$FIX/yang/roots.txt" | cmp - "$FIX/yang/$plan.txt"
  done
  for list in singles atoms; do
    cut -b1-64 "$FIX/receipts/$list.sha256" >"$WORK/a"
    cut -b1-64 "$FIX/receipts/$list.verified" | cmp - "$WORK/a"
  done
  gzip -dc "$FIX/receipts/ingestions-numbered.log.gz" >"$WORK/ingested"
  gzip -dc "$FIX/receipts/ingestions-spark.log.gz" | cmp - "$WORK/ingested"
  # On a case-insensitive volume three request pairs shared filenames.
  gzip -dc "$FIX/controls/case/colliding.trace.gz" >"$WORK/aliased"
  { printf SOLV; cat "$WORK/aliased"; } | "$WORK/witness" >"$WORK/summary"
  cmp "$WORK/summary" "$FIX/controls/case/collision-result.log"
  grep -E '^(MASKS|ORDERED|FREE|CUTS) ' "$WORK/SOLV" >"$WORK/old"
  grep -E '^(MASKS|ORDERED|FREE|CUTS) ' "$WORK/summary" | cmp - "$WORK/old"
  rc=0
  { printf MASK; cat "$WORK/aliased"; } | "$WORK/witness" >"$WORK/gap" || rc=$?
  [ "$rc" = 76 ] || exit 1
  cmp "$WORK/gap" "$FIX/controls/case/collision-choice.log"
  echo "aliased_names rc=$rc"
  printf 'DIFF822\n' >"$WORK/diff"
  cat "$WORK/requests" >>"$WORK/diff"
  sed -n '1,2p' "$FIX/receipts/apple-files.sha256" | cut -b1-64 >>"$WORK/diff"
  gzip -dc "$data/omit.log.gz" "$data/branches.log.gz" >"$WORK/observations"
  sed -nE 's@^([0-9a-f]{64})  (omit|branches)/one[.](ndjson|omev2)$@\1@p' "$WORK/observations" >>"$WORK/diff"
  gzip -dc "$data/omissions.trace.gz" "$data/variants.trace.gz" >>"$WORK/diff"
  "$WORK/witness" <"$WORK/diff" >"$WORK/actual"
  cmp "$WORK/actual" "$data/comparison.log"
  tail -3 "$WORK/actual"
  printf 'DENS822\n' >"$WORK/extra"
  cat "$WORK/requests" >>"$WORK/extra"
  sed -n '1,2p' "$FIX/receipts/apple-files.sha256" | cut -b1-64 >>"$WORK/extra"
  gzip -dc "$data/dense-exports.log.gz" >"$WORK/observations"
  sed -nE 's@^([0-9a-f]{64})  dense/one[.](ndjson|omev2)$@\1@p' "$WORK/observations" >>"$WORK/extra"
  gzip -dc "$data/dense.trace.gz" >>"$WORK/extra"
  "$WORK/witness" <"$WORK/extra" >"$WORK/actual-full"
  cmp "$WORK/actual-full" "$data/comparison-full.log"
  grep '^COMPARED 1 ' "$WORK/actual-full"
  echo "DENSE_BRANCHES_PASS"
}

verify_batch_outputs() {
  while IFS= read -r plan; do
    printf 'PLAN%s' "$plan" | "$WORK/witness" || exit 1
  done <"$FIX/plans.txt" >"$WORK/plans.log"
  cmp "$WORK/plans.log" "$FIX/plans.log"
  while IFS= read -r malformed; do
    rc=0
    printf 'PLAN%s' "$malformed" | "$WORK/witness" >"$WORK/invalid" || rc=$?
    [ "$rc" = 64 ] && grep -q '^BATCH_INVALID ' "$WORK/invalid" || exit 1
    printf '%s rc=%s\n' "$malformed" "$rc"
  done <"$FIX/malformed.txt" >"$WORK/malformed.log"
  cmp "$WORK/malformed.log" "$FIX/malformed.log"
  printf 'plans=21 malformed=21\n'
}

verify_router_tables() (
  compile_native "$FIX/recount.om" "$WORK/recount"
  compile_native "$FIX/evidence/assembled/qClock.om" "$WORK/aux"
  cd "$FIX/evidence"
  export LC_ALL=C
  cat q4/sense/signs q4/sense/routes q4/sense/stats-mac/2.tsv q4/sense/stats-mac/1.tsv q4/review-mac/all q4/full.tsv q4/revisions/all > "$WORK/recount.in"
  "$WORK/recount" < "$WORK/recount.in" > "$WORK/recount.out"
  cmp "$WORK/recount.out" ../checks/recount.tsv
  tail -2 "$WORK/recount.out"
  LC_ALL=C sed '2s/524288/524287/' "$WORK/recount.in" > "$WORK/recount.bad"
  rc=0; "$WORK/recount" < "$WORK/recount.bad" > "$WORK/recount.reject" || rc=$?
  echo "recount altered rc=$rc"; test "$rc" = 76
  head -c 727 "$WORK/recount.in" > "$WORK/recount.short"
  rc=0; "$WORK/recount" < "$WORK/recount.short" > "$WORK/recount.reject" || rc=$?
  echo "recount short rc=$rc"; test "$rc" = 60
  for t in bench/scan/single bench/scan/book bench/intake/signs bench/intake/cortex bench/intake/digest; do
    "$WORK/aux" 2 < "$t.raw" > "$WORK/medians"
    cmp "$WORK/medians" "$t.tsv"
    echo "$t"; tail -1 "$WORK/medians"
  done
  rc=0; "$WORK/aux" 2 </dev/null > "$WORK/rejected" || rc=$?
  echo "qClock empty rc=$rc"; test "$rc" = 60
)

verify_channel_tables() (
  compile_native "$FIX/recount.om" "$WORK/recount"
  compile_native "$FIX/evidence/assembled/ultraCE.om" "$WORK/aux"
  cd "$FIX/evidence"
  export LC_ALL=C
  cat hold/channel/check-mac/*.tsv hold/channel/result-mac/table.2 omega-loom/receipts/M13_TRANSFER_CHANGES.tsv omega-loom/receipts/M13_TRANSFER_BLOCKS.tsv hold/syntax/roles-mac.1 hold/span/summary-mac/part.2 hold/axes-mac/rows hold/turn/read-mac > "$WORK/recount.in"
  "$WORK/recount" < "$WORK/recount.in" > "$WORK/recount.out"
  cmp "$WORK/recount.out" ../checks/recount.tsv
  tail -2 "$WORK/recount.out"
  LC_ALL=C sed 's/LOST/GAIN/g' "$WORK/recount.in" > "$WORK/recount.bad"
  rc=0; "$WORK/recount" < "$WORK/recount.bad" > "$WORK/recount.reject" || rc=$?
  echo "recount altered rc=$rc"; test "$rc" = 76
  head -c 727 "$WORK/recount.in" > "$WORK/recount.short"
  rc=0; "$WORK/recount" < "$WORK/recount.short" > "$WORK/recount.reject" || rc=$?
  echo "recount short rc=$rc"; test "$rc" = 60
  cat omega-loom/receipts/M13_TRANSFER_CHANGES.tsv omega-loom/receipts/M13_TRANSFER_BLOCKS.tsv > "$WORK/events.in"
  head -n 463 hold/refine/base-mac | cmp - "$WORK/events.in"
  "$WORK/aux" < hold/refine/base-mac > "$WORK/refine"
  cmp "$WORK/refine" hold/refine/full-mac
  tail -2 "$WORK/refine"
  rc=0; head -c 700 hold/refine/base-mac | "$WORK/aux" > "$WORK/rejected" || rc=$?
  echo "ultraCE short rc=$rc"; test "$rc" = 60
)

# Local paper verification. No account, graph or attestation is involved.
if [ -n "$YM_TEST" ] || [ "$ROUTER" = 1 ] || [ "$CHANNEL" = 1 ] || [ "$REPLAYING" = 1 ] || [ "$BATCHED" = 1 ] || [ "$REFLECTION" = 1 ] || [ "$ARTISAN" = 1 ] || [ "$SORTING" = 1 ]; then
  if [ -n "$YM_TEST" ]; then
    PREFIX=YANG_REFUTED
    case "$YM_TEST" in
      --ym-link)
        STEM=ym_link_obstruction
        MANIFEST=608b504b699e1007a0da092b957f6f48576276ad8ce1641ec2f671ad16e34c3b
        CAPSULE=62415eb88a842ab6153e3b234ddf21bad2092174d18f2339b708d6c0d29c368b
        CONTROLS="FULL FLAT"
        DAMAGE='\0030'
        SUMMARY="YANG_PLAQUETTE_PASS calculation controls trace translator" ;;
      --ym-windows)
        STEM=ym_transfer_windows
        MANIFEST=e087b2fa580b6ebed653e1201709a5a6ad6ed500c88ae098f4cefdca0899ab7f
        CAPSULE=7d5b4d29f1d8f06a6481d7bfdf9181ea8bc0f376f4c8f52f13665ab2f285f18d
        CONTROLS="DROP NEXT"
        DAMAGE='\0123'
        SUMMARY="YANG_WINDOWS_PASS calculation controls trace translator" ;;
      --ym-windings)
        STEM=ym_loop_shadows
        MANIFEST=313e0da5d366e5724970d7957f4d2a84a8e169594d83cdd752f7eb4049feda64
        CAPSULE=89437864e159aad0588b43868db3b2b5b805afcb54bf6f4eccfb8c4a8446e792
        CONTROLS="CAPX EQUA"
        DAMAGE='\0356'
        SUMMARY="YANG_WINDINGS_PASS calculation controls trace translator" ;;
    esac
    MODE="$STEM"
  elif [ "$ROUTER" = 1 ]; then
    STEM=qwen4_router_replay
    MANIFEST=a6ffbad571d25988afa604af7960f98f66a50bd0a6837b6740fd792c3649735c
    CAPSULE=488508a33ebbbacf39595f46981d8b997fbec677e0b08243aea7ef9b669bc0ce
    MODE=router-replay
    CONTROLS="EIGH TIES"
    PREFIX=ROUTER_REFUTED
    DAMAGE='\0372'
    SUMMARY="ROUTER_REPLAY_PASS tables controls trace translator"
  elif [ "$CHANNEL" = 1 ]; then
    STEM=channel_retention
    MANIFEST=e4629e629fa1b1a5bd65858a8b833bb66b78f714dc8c0f26f50ff9be0f77bddf
    CAPSULE=11f8973b2ad22b23607de83cb4e3b9acf38454a2e5c76a76dbb7d2961c52ad57
    MODE=channel-retention
    CONTROLS="SWAP GAIN"
    PREFIX=CHANNEL_REFUTED
    DAMAGE='\0217'
    SUMMARY="CHANNEL_REPLAY_PASS tables controls trace translator"
  elif [ "$REPLAYING" = 1 ]; then
    STEM=replay_requests
    MANIFEST=a396c0a6a21e037edcb705ac68563089afe040aaf7c40921ac9eef3f3fc3767d
    CAPSULE=31255bd84d40d4ee00b23dcc61911d35f21c7d9220195bb73a3fbcc1780fc163
    MODE=requests
    CONTROLS="SETS DROP"
    PREFIX=REQUEST_REFUTED
    DAMAGE='\0347'
    SUMMARY="REQUEST_REPLAY_PASS words minima rules exports trace translator"
  elif [ "$BATCHED" = 1 ]; then
    STEM=weighted_batch_schedules
    MANIFEST=91456eec0b30a5d62464deed13f62f4270a1abb5477d528cc69d46a7bfeafadc
    CAPSULE=bda587578259018e3d0e1046e378553726db7509a38f8ea557893f481278b2c4
    MODE=batches
    CONTROLS="LOAD FOUR"
    PREFIX=BATCH_REFUTED
    DAMAGE='\0242'
    SUMMARY="BATCH_REPLAY_PASS intervals orders weighted_edits serpentine trace translator"
  elif [ "$SORTING" = 1 ]; then
    STEM=sorting_interval_counts
    MANIFEST=af619c8084394704004620edc12112532520556a506f8566627d17d1af7ec6ae
    CAPSULE=1236203c32bb8e2602ea7a4c2e540d28a5dde2deb830288614d196f0cdb00b6b
    MODE=intervals
    CONTROLS="SAME WIDE"
    PREFIX=INTERVAL_REFUTED
    DAMAGE='\0351'
    SUMMARY="INTERVAL_REPLAY_PASS panel length_four plans cuts erasures trace translator"
  elif [ "$ARTISAN" = 1 ]; then
    STEM=artisan_symbolic_probes
    MANIFEST=39103726a3a39ac7da7ac8ed833c6e32c6716f4a1f66a2cbbf07ac265d2ccc0d
    CAPSULE=3582fe39131df1b723e7eea4d081c4d57f1a0e0496d82a5884159551704e5902
    MODE=artisan
    CONTROLS="FEW1 TRUN"
    PREFIX=ARTISAN_REFUTED
    DAMAGE='\0335'
    SUMMARY="ARTISAN_REPLAY_PASS table grid comparisons profiles trace translator"
  else
    STEM=omega_immortal_wave1_kernel_omia
    MANIFEST=de48dd05684702922774bcbd9371f10eda271edba9213845583c0b9baa3979a2
    CAPSULE=ebda5b2e38fe9aeda571982dfb7563b881746546574196ec6670505fe169e4fd
    MODE=reflection
    CONTROLS="JOIN DROP"
    PREFIX=REFUTED
    DAMAGE='\0064'
    SUMMARY="REFLECTION_REPLAY_PASS registry inclusion programs prefix trace translator"
  fi
  FIX="$ROOT/replication/$STEM"
  BASE="$ROOT/paper/$STEM"
  [ "$(hash_file "$FIX/INPUTS.sha256")" = "$MANIFEST" ] || exit 61
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$ROOT" && sha256sum -c "$FIX/INPUTS.sha256") >"$WORK/inputs"
  else
    (cd "$ROOT" && shasum -a 256 -c "$FIX/INPUTS.sha256") >"$WORK/inputs"
  fi
  compile_native "$ROOT/src/omsci_$STEM.om" "$WORK/witness"
  compile_native "$ROOT/src/omsci_${STEM}_publish.om" "$WORK/publisher"
  if [ "$ROUTER" = 1 ]; then verify_router_tables; fi
  if [ "$CHANNEL" = 1 ]; then verify_channel_tables; fi
  if [ "$REPLAYING" = 1 ]; then verify_request_outputs; fi
  if [ "$BATCHED" = 1 ]; then verify_batch_outputs; fi
  if [ "$SORTING" = 1 ]; then verify_sort_outputs; fi
  if [ "$ARTISAN" = 1 ]; then verify_artisan_outputs; fi
  printf '%s host=%s/%s omc_sha256=%s witness_sha256=%s publisher_sha256=%s\n' \
    "$MODE" "$OS" "$ARCH" "$(hash_file "$OMC_BIN")" "$(hash_file "$WORK/witness")" "$(hash_file "$WORK/publisher")"
  "$WORK/witness" </dev/null >"$WORK/gates"
  cmp "$WORK/gates" "$FIX/witness.log"
  cat "$WORK/gates"
  printf DATA | "$WORK/witness" >"$WORK/result"
  cmp "$WORK/result" "$FIX/result.log"
  printf TRCE | "$WORK/witness" >"$WORK/trace"
  cmp "$WORK/trace" "$FIX/chain.jsonl"
  for request in $CONTROLS; do
    rc=0
    printf %s "$request" | "$WORK/witness" >"$WORK/out" || rc=$?
    [ "$rc" = 76 ] || exit 1
    grep "^$PREFIX " "$WORK/out"
    if [ -n "$YM_TEST" ]; then
      cmp "$WORK/out" "$FIX/controls/$request.log"
    fi
  done
  printf CAPS | "$WORK/witness" >"$WORK/sealed"
  cmp "$BASE.omp" "$WORK/sealed"
  [ "$(hash_file "$WORK/sealed")" = "$CAPSULE" ] || exit 61
  { printf VERI; cat "$WORK/sealed"; } | "$WORK/witness" >"$WORK/verdict"
  grep -F 'OMSC01_VERIFY: PASS' "$WORK/verdict"
  cp "$WORK/sealed" "$WORK/bad"
  printf '%b' "$DAMAGE" | dd of="$WORK/bad" bs=1 seek=64 conv=notrunc 2>/dev/null
  head -c 671 "$WORK/sealed" >"$WORK/short"
  { cat "$WORK/sealed"; printf x; } >"$WORK/long"
  if [ -n "$YM_TEST" ]; then
    # Reject a short command, a wrong command and a damaged header.
    { printf N; tail -c +2 "$WORK/sealed"; } >"$WORK/header"
    for bad_input in 'DAT' 'NOPE' 'CAPS+' 'TRCE+' 'VERI'; do
      rc=0
      printf %s "$bad_input" | "$WORK/witness" >"$WORK/refusal" || rc=$?
      [ "$rc" = 61 ] && [ ! -s "$WORK/refusal" ] || exit 1
    done
    rc=0
    { printf VERI; cat "$WORK/header"; } | "$WORK/witness" >"$WORK/refusal" || rc=$?
    [ "$rc" = 61 ] || exit 1
    rc=0
    { printf NOPE; cat "$WORK/sealed"; } | "$WORK/publisher" >"$WORK/refusal" || rc=$?
    [ "$rc" = 61 ] && [ ! -s "$WORK/refusal" ] || exit 1
  fi
  for damage in bad short long; do
    rc=0
    { printf VERI; cat "$WORK/$damage"; } | "$WORK/witness" >"$WORK/refusal" || rc=$?
    [ "$rc" = 61 ] || exit 1
  done
  for pair in TEX1:tex ZEN1:zenodo.json CFF1:cff; do
    { printf '%s' "${pair%:*}"; cat "$WORK/sealed"; } | "$WORK/publisher" >"$WORK/out"
    reference="$BASE.${pair#*:}"
    if [ "$pair" = TEX1:tex ] && [ ! -f "$reference" ]; then
      reference="$ROOT/01-$STEM.tex"
    fi
    cmp "$reference" "$WORK/out"
    if [ -n "$YM_TEST" ] && [ "$pair" = TEX1:tex ]; then
      grep -Fqx '\documentclass[10pt,twocolumn]{article}' "$reference"
      grep -Fqx '\usepackage[margin=0.52in]{geometry}' "$reference"
      grep -Fqx '\maketitle' "$reference"
      grep -Fqx '\begin{abstract}' "$reference"
      sed -n 's/^OMSC01_VERIFY: PASS omh08_\(x0=0x[0-9a-f]*\) root_digest=\(0x[0-9a-f]*\)$/\1 \2/p' "$WORK/verdict" >"$WORK/digests"
      read -r x0 digest <"$WORK/digests"
      grep -Fq "$x0" "$reference"
      grep -Fq "root=$digest" "$reference"
    fi
    for damage in bad short long; do
      rc=0
      { printf '%s' "${pair%:*}"; cat "$WORK/$damage"; } | "$WORK/publisher" >"$WORK/refusal" || rc=$?
      printf '%s_%s rc=%s\n' "${pair%:*}" "$damage" "$rc"
      [ "$rc" = 61 ] && [ ! -s "$WORK/refusal" ] || exit 1
    done
  done
  printf '%s omp_sha256=%s\n' "$SUMMARY" "$(hash_file "$WORK/sealed")"
  if [ -n "$YM_TEST" ]; then
    echo "YANG_SERIES_PASS $OS $ARCH $STEM $(hash_file "$WORK/sealed")"
  fi
  exit 0
fi

# The focused lane uses only public fixtures. Keep it separate from --attest.
if [ "$MIND" = 1 ]; then
  FIX="$ROOT/replication/om4d02_obstructions"
  if [ "$(hash_file "$FIX/INPUTS.sha256")" != e2c2fcaf305cc44417df893dc0eb7997d9ae82a427c5229c4c24fdd0604a330d ]; then
    echo "OM4D02 input manifest does not match the witness" >&2
    exit 61
  fi
  cat "$ROOT/src/omsci_om4d02_defs.om" "$ROOT/src/omsci_om4d02_reader.om" \
      "$ROOT/src/omsci_om4d02_collider.om" > "$WORK/om4d02.om"
  compile_native "$WORK/om4d02.om" "$WORK/om4d02"
  printf 'om4d02 host=%s/%s omc_sha256=%s source_sha256=%s executable_sha256=%s\n' \
    "$OS" "$ARCH" "$(hash_file "$OMC_BIN")" "$(hash_file "$WORK/om4d02.om")" "$(hash_file "$WORK/om4d02")"
  "$WORK/om4d02" "$FIX/ring.om4d2" > "$WORK/ring.json"
  cmp "$FIX/ring.json" "$WORK/ring.json"
  "$WORK/om4d02" < "$FIX/ring.om4d2" > "$WORK/pipe.json"
  cmp "$FIX/ring.json" "$WORK/pipe.json"
  printf 'CONTROL\n' | "$WORK/om4d02" > "$WORK/control.json"
  cmp "$FIX/control.json" "$WORK/control.json"
  printf 'ring_sha256=%s result_sha256=%s control_sha256=%s\n' \
    "$(hash_file "$FIX/ring.om4d2")" "$(hash_file "$WORK/ring.json")" "$(hash_file "$WORK/control.json")"

  reject_graph() {
    expected=$1
    bad=$2
    code=0
    "$WORK/om4d02" "$bad" > "$WORK/refusal" 2>"$WORK/diagnostic" || code=$?
    printf 'refusal=%s rc=%s ' "${bad##*/}" "$code"
    cat "$WORK/diagnostic"
    [ "$code" = "$expected" ] && [ ! -s "$WORK/refusal" ] || exit 1
  }
  : > "$WORK/empty"
  printf 'CONTROL\n' > "$WORK/fake-control"
  printf 'OM4D01' > "$WORK/legacy"
  head -c 128 "$FIX/ring.om4d2" > "$WORK/short"
  cp "$FIX/ring.om4d2" "$WORK/corrupt"
  printf '\377' | dd of="$WORK/corrupt" bs=1 seek=256 conv=notrunc 2>/dev/null
  reject_graph 65 "$WORK/empty"
  reject_graph 65 "$WORK/fake-control"
  reject_graph 65 "$WORK/legacy"
  reject_graph 65 "$WORK/short"
  reject_graph 65 "$WORK/corrupt"
  code=0
  printf 'NEGATIVE\n' | "$WORK/om4d02" > "$WORK/refusal" 2>"$WORK/diagnostic" || code=$?
  printf 'refusal=false_pair_claim rc=%s\n' "$code"
  [ "$code" = 76 ] && [ ! -s "$WORK/refusal" ] || exit 1
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$ROOT" && sha256sum -c "$FIX/INPUTS.sha256") > "$WORK/inputs"
  else
    (cd "$ROOT" && shasum -a 256 -c "$FIX/INPUTS.sha256") > "$WORK/inputs"
  fi
  BASE="$ROOT/paper/om4d02_obstructions"
  compile_native "$ROOT/src/omsci_om4d02_obstructions.om" "$WORK/witness"
  compile_native "$ROOT/src/omsci_om4d02_obstructions_publish.om" "$WORK/publisher"
  "$WORK/witness" </dev/null > "$WORK/gates"
  cmp "$WORK/gates" "$FIX/witness.log"
  cat "$WORK/gates"
  printf CAPS | "$WORK/witness" > "$WORK/sealed"
  cmp "$BASE.omp" "$WORK/sealed"
  [ "$(hash_file "$WORK/sealed")" = 7504594b541c78f16803bd379d08301cc93a851e59e34ee21d76f08d1d47fa6d ] || exit 61
  printf TRCE | "$WORK/witness" > "$WORK/events"
  cmp "$FIX/chain.jsonl" "$WORK/events"
  { printf VERI; cat "$WORK/sealed"; } | "$WORK/witness" > "$WORK/verdict"
  grep -F 'OMSC01_VERIFY: PASS' "$WORK/verdict"
  cp "$WORK/sealed" "$WORK/bad"
  printf '\045' | dd of="$WORK/bad" bs=1 seek=64 conv=notrunc 2>/dev/null
  code=0
  { printf VERI; cat "$WORK/bad"; } | "$WORK/witness" > "$WORK/refusal" || code=$?
  [ "$code" = 61 ] || exit 1
  for pair in TEX1:tex ZEN1:zenodo.json CFF1:cff; do
    { printf '%s' "${pair%:*}"; cat "$WORK/sealed"; } | "$WORK/publisher" > "$WORK/projection"
    reference="$BASE.${pair#*:}"
    # The standalone Zenodo ZIP puts the article and its source first.
    if [ "$pair" = TEX1:tex ] && [ ! -f "$reference" ]; then
      reference="$ROOT/01-om4d02_obstructions.tex"
    fi
    cmp "$reference" "$WORK/projection"
    code=0
    { printf '%s' "${pair%:*}"; cat "$WORK/bad"; } | "$WORK/publisher" > "$WORK/refusal" || code=$?
    printf 'tampered_%s rc=%s\n' "${pair%:*}" "$code"
    [ "$code" = 61 ] && [ ! -s "$WORK/refusal" ] || exit 1
  done
  printf 'OM4D02_REPLAY_PASS ring control input_guards witness trace translator omp_sha256=%s\n' "$(hash_file "$WORK/sealed")"
  exit 0
fi

compile_bg() {
  src="$1"
  out="$2"
  ( compile_native "$src" "$out" || printf '%s\n' "$src" >> "$WORK/compile_failed.txt" ) &
  INFLIGHT=$((INFLIGHT + 1))
  if [ "$INFLIGHT" -ge "$JOBS" ]; then
    wait
    INFLIGHT=0
  fi
}

wait_compiles() {
  wait
  INFLIGHT=0
  if [ -s "$WORK/compile_failed.txt" ]; then
    echo "FAIL: parallel omc compilation failed for:" >&2
    cat "$WORK/compile_failed.txt" >&2
    exit 1
  fi
}

# The first six papers share a reader. Rebuild each capsule from its own
# packet, then compare all three projections with the checked-in artifacts.
# Rechecking the mathematical proofs is separate, as described per preprint.
verify_yang_series() (
  set -eu
  evidence="$ROOT/experiments/yang_series"
  reader="$WORK/omsci_yang_series"
  compile_native "$ROOT/src/omsci_yang_series.om" "$reader"
  compile_native "$ROOT/src/su3_shift_collider.om" "$WORK/shift"
  "$WORK/shift" </dev/null > "$WORK/shift-table"
  cmp "$evidence/shift.txt" "$WORK/shift-table"
  for control in L:62 X:63 XX:61 q:61; do
    rc=0
    printf '%s' "${control%:*}" | "$WORK/shift" > "$WORK/bad-shift" || rc=$?
    if [ "$rc" -ne "${control#*:}" ] || [ -s "$WORK/bad-shift" ]; then
      echo "Invalid response to shift control $control" >&2
      exit 1
    fi
  done
  for item in ym_transfer_contraction:YangContraction \
      ym_local_loop:YangLocalLoop \
      ym_plaquette_covariance:YangPlaquette \
      ym_sparse_gap:YangSparseGap \
      ym_thermal_gram:YangThermalGram \
      ym_three_archives:YangThreeArchives \
      ym_score:YangScore \
      ym_support:YangSupport \
      ym_volume:YangVolume; do
    stem=${item%:*}
    unit=${item#*:}
    packet="$evidence/$stem.packet"
    cap="$ROOT/paper/$stem.omp"
    emitter="$WORK/omsci_${stem}_publish"
    controls="$ROOT/proofs/YangSeriesControls.lean"
    if [ "$stem" = ym_score ]; then
      controls="$ROOT/proofs/YangScoreControls.lean"
      reader="$WORK/omsci_ym_score"
      compile_native "$ROOT/src/omsci_ym_score.om" "$reader"
      compile_native "$ROOT/src/su3_score_collider.om" "$WORK/score"
      "$WORK/score" </dev/null > "$WORK/rates"
      cmp "$evidence/score.txt" "$WORK/rates"
      sed -n '1p;2p;2145p;5002p;5454,5456p' "$WORK/rates" > "$WORK/compact"
      printf S | "$WORK/score" > "$WORK/summary"
      cmp "$WORK/compact" "$WORK/summary"
      for control in L:62 X:63 XX:61 SS:61 q:61; do
        rc=0
        printf '%s' "${control%:*}" | "$WORK/score" > "$WORK/rejected" || rc=$?
        if [ "$rc" -ne "${control#*:}" ] || [ -s "$WORK/rejected" ]; then
          echo "Invalid response to score control $control" >&2
          exit 1
        fi
      done
      for input in "$ROOT/proofs/YangScoreRates.lean" "$ROOT/src/su3_score_collider.om" \
          "$evidence/score.txt" "$evidence/score-controls.txt" "$evidence/colliders.txt" \
          "$evidence/score-verify.txt"; do
        grep -Fqx "$(hash_file "$input")  ${input##*/}" "$packet"
      done
      rc=0
      { printf SHOW; sed 's/^998531$/998530/' "$packet"; } | "$reader" > "$WORK/lower" || rc=$?
      if [ "$rc" -ne 108 ] || [ -s "$WORK/lower" ]; then
        echo "Invalid response to reduced score bound" >&2
        exit 1
      fi
    elif [ "$stem" = ym_support ]; then
      controls="$ROOT/proofs/YangSupportControls.lean"
      reader="$WORK/omsci_ym_support"
      compile_native "$ROOT/src/omsci_ym_support.om" "$reader"
      compile_native "$ROOT/src/su3_support_collider.om" "$WORK/support"
      "$WORK/support" < "$evidence/$stem/fixed.in" > "$WORK/fixed"
      "$WORK/support" < "$evidence/$stem/refit.in" > "$WORK/refit"
      cmp "$evidence/support.txt" "$WORK/fixed"
      cmp "$evidence/support-archive.txt" "$WORK/refit"
      for input in "$ROOT/src/su3_support_collider.om" "$evidence/support.txt" \
          "$evidence/support-archive.txt" "$evidence/support-controls.txt" \
          "$evidence/colliders.txt" "$evidence/support-verify.txt"; do
        grep -Fqx "$(hash_file "$input")  ${input##*/}" "$packet"
      done
      for fault in '27:73' '26:74' '98:75' '224:78' '182:79'; do
        rc=0
        sed "${fault%:*}s/.*/0/" "$evidence/$stem/refit.in" > "$WORK/modified"
        "$WORK/support" < "$WORK/modified" > "$WORK/rejected" || rc=$?
        if [ "$rc" -ne "${fault#*:}" ] || [ -s "$WORK/rejected" ]; then
          echo "Invalid response to support control $fault" >&2
          exit 1
        fi
      done
      rc=0
      { printf SHOW; sed 's/^570179944703185$/570179944703184/' "$packet"; } | "$reader" > "$WORK/lower" || rc=$?
      if [ "$rc" -ne 108 ] || [ -s "$WORK/lower" ]; then
        echo "Invalid response to reduced support ceiling" >&2
        exit 1
      fi
      rc=0
      { printf SHOW; sed 's/^COLLIDER_HOST/cOLLIDER_HOST/' "$packet"; } | "$reader" > "$WORK/altered" || rc=$?
      if [ "$rc" -ne 61 ] || [ -s "$WORK/altered" ]; then
        echo "Altered support receipt passed the packet digest check" >&2
        exit 1
      fi
    elif [ "$stem" = ym_volume ]; then
      controls="$ROOT/proofs/YangVolumeControls.lean"
      reader="$WORK/omsci_ym_volume"
      compile_native "$ROOT/src/omsci_ym_volume.om" "$reader"
      compile_native "$ROOT/src/su3_volume_collider.om" "$WORK/volume"
      "$WORK/volume" </dev/null > "$WORK/volume.txt"
      cmp "$evidence/volume.txt" "$WORK/volume.txt"
      printf L | "$WORK/volume" > "$WORK/rows.lean"
      cmp "$evidence/$stem/SU3VolumeRows.lean" "$WORK/rows.lean"
      printf 'Q 0 6 1 4\n' | "$WORK/volume" > "$WORK/query"
      printf '0 6 1 4 143\n' | cmp - "$WORK/query"
      for input in "$ROOT/src/su3_volume_collider.om" "$evidence/volume.txt" \
          "$evidence/$stem/SU3VolumeRows.lean" "$evidence/volume-controls.txt" \
          "$evidence/colliders.txt" "$evidence/volume-verify.txt"; do
        grep -Fqx "$(hash_file "$input")  ${input##*/}" "$packet"
      done
      for fault in 'D:66' 'Q 0 6 0 4\n:61' 'Q 1 0 8 129\n:61' 'Q 0 0 1 4\n:61' 'Q 0 6 1 4\nX:61'; do
        rc=0
        printf '%b' "${fault%:*}" | "$WORK/volume" > "$WORK/rejected" || rc=$?
        if [ "$rc" -ne "${fault#*:}" ] || [ -s "$WORK/rejected" ]; then
          echo "Invalid response to volume control $fault" >&2
          exit 1
        fi
      done
      for spec in 's/^0 6 1 4 143$/0 6 1 4 142/:108' 's/^COLLIDER_HOST/cOLLIDER_HOST/:61'; do
        rc=0
        { printf SHOW; sed "${spec%:*}" "$packet"; } | "$reader" > "$WORK/rejected" || rc=$?
        if [ "$rc" -ne "${spec#*:}" ] || [ -s "$WORK/rejected" ]; then
          echo "Altered volume certificate passed control $spec" >&2
          exit 1
        fi
      done
    else
      reader="$WORK/omsci_yang_series"
    fi
    for input in "$controls" "$ROOT/proofs/$unit.lean" "$evidence/$unit.txt"; do
      grep -Fqx "$(hash_file "$input")  ${input##*/}" "$packet"
    done
    { printf SHOW; cat "$packet"; } | "$reader" > "$WORK/report"
    cmp "$evidence/$stem.witness.txt" "$WORK/report"
    grep -Fq " sha256=$(hash_file "$packet") " "$WORK/report"
    { printf CAPS; cat "$packet"; } | "$reader" > "$WORK/series.omp"
    cmp "$cap" "$WORK/series.omp"
    { printf VERI; cat "$cap"; } | "$reader"
    compile_native "$ROOT/src/omsci_${stem}_publish.om" "$emitter"
    for spec in TEX1:tex ZEN1:zenodo.json CFF1:cff; do
      { printf '%s' "${spec%:*}"; cat "$cap"; } | "$emitter" > "$WORK/emitted"
      cmp "$ROOT/paper/$stem.${spec#*:}" "$WORK/emitted"
    done
    # The public SU(3) papers use the Principia two-column article. Compare
    # the printed receipt against the regenerated witness, not a stored copy.
    tex="$ROOT/paper/$stem.tex"
    grep -Fqx '\documentclass[10pt,twocolumn]{article}' "$tex"
    grep -Fqx '\usepackage[margin=0.55in]{geometry}' "$tex"
    grep -Fqx '\maketitle' "$tex"
    grep -Fqx '\begin{abstract}' "$tex"
    grep -Fqx '\end{abstract}' "$tex"
    stamp="$(sed -n 's/^YANG01 .* \(x0=0x[0-9a-f]*\) \(root=0x[0-9a-f]*\) .*/OMSC01: \1 | \2/p' "$WORK/report")"
    if [ -z "$stamp" ] || ! grep -Fq "$stamp" "$tex"; then
      echo "Incorrect printed capsule identity for $stem" >&2
      exit 1
    fi
    # 'N' differs by one bit from the leading 'O'.
    rc=0
    { printf TEX1N; tail -c +2 "$cap"; } | "$emitter" > "$WORK/rejected" || rc=$?
    if [ "$rc" != 61 ] || [ -s "$WORK/rejected" ]; then
      echo "Invalid capsule accepted for $stem" >&2
      exit 1
    fi
    echo "YANG_SERIES_PASS $OS $ARCH $stem $(hash_file "$cap")"
  done
)
verify_yang_series
for study in --ym-link --ym-windows --ym-windings; do
  OMC="$OMC_BIN" sh "$ROOT/verify_node.sh" "$study"
done
if [ "$YANG_ONLY" = 1 ]; then exit 0; fi

compile_bg "$ROOT/src/omsci_core.om"        "$WORK/omsci_core"
compile_bg "$ROOT/src/omega_pnp.om"         "$WORK/omega_pnp"
compile_bg "$ROOT/src/omsci_omega_trace.om" "$WORK/omsci_omega_trace"
compile_bg "$ROOT/src/omega_lhc.om"         "$WORK/omega_lhc"
compile_bg "$ROOT/src/omsci_failure_collider.om" "$WORK/omsci_failure_collider"
compile_bg "$ROOT/src/omsci_quantum_sorting.om"  "$WORK/omsci_quantum_sorting"
compile_bg "$ROOT/src/omsci_qcircuit_lookahead.om" "$WORK/omsci_qcircuit_lookahead"
compile_bg "$ROOT/src/omsci_horizon_idastar.om" "$WORK/omsci_horizon_idastar"
compile_bg "$ROOT/src/omsci_gb10_vfio_collider.om" "$WORK/omsci_gb10_vfio_collider"
compile_bg "$ROOT/src/omsci_cern_open_discovery.om" "$WORK/omsci_cern_open_discovery"
compile_bg "$ROOT/src/omsci_dfs_hybrid_frontier.om" "$WORK/omsci_dfs_hybrid_frontier"
compile_bg "$ROOT/src/omsci_swap_fiber_asymptotic.om" "$WORK/omsci_swap_fiber_asymptotic"
compile_bg "$ROOT/src/omsci_sp_t3_quantum_sorting.om" "$WORK/omsci_sp_t3_quantum_sorting"
compile_bg "$ROOT/src/omsci_bsd_collider.om" "$WORK/omsci_bsd_collider"
compile_bg "$ROOT/src/omsci_bsd_cassels_tate_4selmer.om" "$WORK/omsci_bsd_cassels_tate_4selmer"
compile_bg "$ROOT/src/omsci_bsd_noncm_murmuration_harmonics.om" "$WORK/omsci_bsd_noncm_murmuration_harmonics"
compile_bg "$ROOT/src/omsci_bsd_cubic_twist_3selmer.om" "$WORK/omsci_bsd_cubic_twist_3selmer"
compile_bg "$ROOT/src/omsci_abc_frey_szpiro_bsd_collider.om" "$WORK/omsci_abc_frey_szpiro_bsd_collider"
compile_bg "$ROOT/src/omsci_bsd_rank4_higher_derivatives.om" "$WORK/omsci_bsd_rank4_higher_derivatives"
compile_bg "$ROOT/src/omsci_discrete_quantum_tur_collider.om" "$WORK/omsci_discrete_quantum_tur_collider"
compile_bg "$ROOT/src/omsci_omega_million_uring.om" "$WORK/omsci_omega_million_uring"
compile_bg "$ROOT/src/omsci_matmul_universal_lb.om" "$WORK/omsci_matmul_universal_lb"
compile_bg "$ROOT/src/omsci_hec_n6_seven_new_facet_orbits.om" "$WORK/omsci_hec_n6_seven_new_facet_orbits"
compile_bg "$ROOT/src/omsci_qec_stabilizer_world_records.om" "$WORK/omsci_qec_stabilizer_world_records"
compile_bg "$ROOT/src/omsci_matmul_dyadic_world_records.om" "$WORK/omsci_matmul_dyadic_world_records"
compile_bg "$ROOT/src/omsci_hec_n7_nine_new_facet_orbits.om" "$WORK/omsci_hec_n7_nine_new_facet_orbits"
compile_bg "$ROOT/src/omsci_substrate_intelligence_empirical.om" "$WORK/omsci_substrate_intelligence_empirical"
compile_bg "$ROOT/src/omsci_vpvnp_borda_hilbert.om" "$WORK/omsci_vpvnp_borda_hilbert"
compile_bg "$ROOT/src/omsci_andw_nine_cwc_world_records.om" "$WORK/omsci_andw_nine_cwc_world_records"
compile_bg "$ROOT/src/omsci_ips_boolean_bridge.om" "$WORK/omsci_ips_boolean_bridge"
compile_bg "$ROOT/src/omsci_neural_timeless_decoder.om" "$WORK/omsci_neural_timeless_decoder"
compile_bg "$ROOT/src/omsci_valiant_rigidity.om" "$WORK/omsci_valiant_rigidity"
compile_bg "$ROOT/src/omsci_cat0_mat_contraction.om" "$WORK/omsci_cat0_mat_contraction"
compile_bg "$ROOT/src/omsci_riemann_jensen_dbn.om" "$WORK/omsci_riemann_jensen_dbn"
compile_bg "$ROOT/src/omsci_smolensky_williams.om" "$WORK/omsci_smolensky_williams"
compile_bg "$ROOT/src/omsci_yang_mills_canyon.om" "$WORK/omsci_yang_mills_canyon"
compile_bg "$ROOT/src/omsci_hec_n8_five_new_facet_orbits.om" "$WORK/omsci_hec_n8_five_new_facet_orbits"
compile_bg "$ROOT/src/omsci_flag_k7_matrix_lifting.om" "$WORK/omsci_flag_k7_matrix_lifting"
compile_bg "$ROOT/src/omsci_navier_stokes_dyadic_bkm.om" "$WORK/omsci_navier_stokes_dyadic_bkm"
compile_bg "$ROOT/src/omsci_yang_mills_su3.om" "$WORK/omsci_yang_mills_su3"
compile_bg "$ROOT/src/omsci_gct_kronecker_spd.om" "$WORK/omsci_gct_kronecker_spd"
compile_bg "$ROOT/src/omsci_bsd_higher_rank.om" "$WORK/omsci_bsd_higher_rank"
compile_bg "$ROOT/src/omsci_yang_mills_rg_transfer.om" "$WORK/omsci_yang_mills_rg_transfer"
compile_bg "$ROOT/src/omsci_monotone_kw_razborov_tardos.om" "$WORK/omsci_monotone_kw_razborov_tardos"
compile_bg "$ROOT/src/omsci_autocorr_sidon_sdp.om" "$WORK/omsci_autocorr_sidon_sdp"
compile_bg "$ROOT/src/omsci_hodge_algebraic_cycles.om" "$WORK/omsci_hodge_algebraic_cycles"
compile_bg "$ROOT/src/omsci_yang_mills_uv_af.om" "$WORK/omsci_yang_mills_uv_af"
compile_bg "$ROOT/src/omsci_pvsnp_algebrization_mcsp.om" "$WORK/omsci_pvsnp_algebrization_mcsp"
compile_bg "$ROOT/src/omsci_abc_szpiro_ramanujan.om" "$WORK/omsci_abc_szpiro_ramanujan"
compile_bg "$ROOT/src/omsci_pvsnp_proof_complexity_tfnp.om" "$WORK/omsci_pvsnp_proof_complexity_tfnp"
compile_bg "$ROOT/src/omsci_collatz_syracuse_steiner.om" "$WORK/omsci_collatz_syracuse_steiner"
compile_bg "$ROOT/src/omsci_yang_mills_bpst.om" "$WORK/omsci_yang_mills_bpst"
compile_bg "$ROOT/src/omsci_matmul_tensor_rank_lb.om" "$WORK/omsci_matmul_tensor_rank_lb"
compile_bg "$ROOT/src/omsci_yang_mills_closed_surface.om" "$WORK/omsci_yang_mills_closed_surface"
compile_bg "$ROOT/src/omsci_riemann_jensen_d456.om" "$WORK/omsci_riemann_jensen_d456"
compile_bg "$ROOT/src/omsci_yang_mills_su3_closed_surface.om" "$WORK/omsci_yang_mills_su3_closed_surface"
compile_bg "$ROOT/src/omsci_ns_high_shell.om" "$WORK/omsci_ns_high_shell"
compile_bg "$ROOT/src/omsci_bmc_exact_cert.om" "$WORK/omsci_bmc_exact_cert"
compile_bg "$ROOT/src/omsci_omega_singularity_fabric.om" "$WORK/omsci_omega_singularity_fabric"
compile_bg "$ROOT/src/omsci_trillion_droid_om2_fabric.om" "$WORK/omsci_trillion_droid_om2_fabric"
compile_bg "$ROOT/src/omsci_hec_n8_deep_frontier.om" "$WORK/omsci_hec_n8_deep_frontier"
compile_bg "$ROOT/src/omsci_fmm_zt_additions_collider.om" "$WORK/omsci_fmm_zt_additions_collider"
compile_bg "$ROOT/src/omsci_brouwer_cwc_d12_world_records.om" "$WORK/omsci_brouwer_cwc_d12_world_records"
compile_bg "$ROOT/src/omsci_signed_difference_sets_29_world_records.om" "$WORK/omsci_signed_difference_sets_29_world_records"
compile_bg "$ROOT/src/omsci_fmm_zt_additions_wave2_collider.om" "$WORK/omsci_fmm_zt_additions_wave2_collider"
compile_bg "$ROOT/src/omsci_omzk01_goldilocks_fp2_stark.om" "$WORK/omsci_omzk01_goldilocks_fp2_stark"
compile_bg "$ROOT/src/omsci_labs_17_world_records_n228_268.om" "$WORK/omsci_labs_17_world_records_n228_268"
compile_bg "$ROOT/src/omsci_labs_16_world_records_n270_300.om" "$WORK/omsci_labs_16_world_records_n270_300"
compile_bg "$ROOT/src/omsci_omfhe01_rlwe_bfv_n4096_depth2.om" "$WORK/omsci_omfhe01_rlwe_bfv_n4096_depth2"
compile_bg "$ROOT/src/omsci_butson_hadamard_bh46_bh74_6.om" "$WORK/omsci_butson_hadamard_bh46_bh74_6"
compile_bg "$ROOT/src/omsci_labs_14_world_records_n318_391.om" "$WORK/omsci_labs_14_world_records_n318_391"
compile_bg "$ROOT/src/omsci_omfhe02_rlwe_bfv_n8192_depth4.om" "$WORK/omsci_omfhe02_rlwe_bfv_n8192_depth4"
compile_bg "$ROOT/src/omsci_labs_10_world_records_n204_537.om" "$WORK/omsci_labs_10_world_records_n204_537"
compile_bg "$ROOT/src/omsci_omzk03_labs234_fp2_stark.om" "$WORK/omsci_omzk03_labs234_fp2_stark"
compile_bg "$ROOT/src/omsci_butson_hadamard_bh122_6.om" "$WORK/omsci_butson_hadamard_bh122_6"
compile_bg "$ROOT/src/omsci_labs_8_world_records_n235_442.om" "$WORK/omsci_labs_8_world_records_n235_442"
compile_bg "$ROOT/src/omsci_omzk04_bh46_fp2_stark.om" "$WORK/omsci_omzk04_bh46_fp2_stark"
compile_bg "$ROOT/src/omsci_omfhe03_labs235_depth2_bfv.om" "$WORK/omsci_omfhe03_labs235_depth2_bfv"
compile_bg "$ROOT/src/omsci_can_ca333_t4_k24_v3_world_record.om" "$WORK/omsci_can_ca333_t4_k24_v3_world_record"
compile_bg "$ROOT/src/omsci_labs_7_world_records_n528_586.om" "$WORK/omsci_labs_7_world_records_n528_586"
compile_bg "$ROOT/src/omsci_omzk05_bh122_fp2_stark.om" "$WORK/omsci_omzk05_bh122_fp2_stark"
compile_bg "$ROOT/src/omsci_omzk06_can333_fp2_stark.om" "$WORK/omsci_omzk06_can333_fp2_stark"
compile_bg "$ROOT/src/omsci_omfhe04_rlwe_bfv_n16384_depth6.om" "$WORK/omsci_omfhe04_rlwe_bfv_n16384_depth6"
compile_bg "$ROOT/src/omsci_butson_hadamard_bh202_6.om" "$WORK/omsci_butson_hadamard_bh202_6"
compile_bg "$ROOT/src/omsci_butson_hadamard_bh110_bh146_6.om" "$WORK/omsci_butson_hadamard_bh110_bh146_6"
compile_bg "$ROOT/src/omsci_can_ca270_t4_k18_v3_world_record.om" "$WORK/omsci_can_ca270_t4_k18_v3_world_record"
compile_bg "$ROOT/src/omsci_omzk07_labs586_fp2_stark.om" "$WORK/omsci_omzk07_labs586_fp2_stark"
compile_bg "$ROOT/src/omsci_integer_welch_superposition_collider.om" "$WORK/omsci_integer_welch_superposition_collider"
wait_compiles

"$WORK/omsci_core" < /dev/null >/dev/null

CAPSULES="
$ROOT/paper/inaugural.omp
$ROOT/paper/vpvnp_audit.omp
$ROOT/paper/silicon_collider.omp
$ROOT/paper/pnp_witt_frontier.omp
$ROOT/paper/pnp_quadrillion_cumulant.omp
$ROOT/paper/omega_principia.omp
$ROOT/paper/continuation_collider.omp
$ROOT/paper/zero_c_edge_tls13.omp
$ROOT/paper/driverless_smmu_vfio_gb10.omp
$ROOT/paper/non_english_om2_droids.omp
$ROOT/paper/wave_particle_loop.omp
$ROOT/paper/bell_compression_collider.omp
$ROOT/paper/clockfree_layers.omp
$ROOT/paper/omega_trace_debugger.omp
$ROOT/paper/oz_mrmoe.omp
$ROOT/paper/omega_trace.omp
$ROOT/paper/clockfree_sorting_collider.omp
$ROOT/paper/omega_pnp_debugger.omp
$ROOT/paper/photon_pair_collider.omp
$ROOT/paper/causal_lightcone_entropy.omp
$ROOT/paper/lhc_silicon_collider.omp
$ROOT/paper/point_of_failure_collider.omp
$ROOT/paper/super_shannon_quantum_sorting.omp
$ROOT/paper/quantum_circuit_decoherence_lookahead.omp
$ROOT/paper/horizon_lookahead_admissible_idastar.omp
$ROOT/paper/gb10_vfio_silicon_collider.omp
$ROOT/paper/cern_open_discovery.omp
$ROOT/paper/super_shannon_dfs_hybrid_frontier.omp
$ROOT/paper/su2_4d_lattice.omp
$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.omp
$ROOT/paper/sp_cancellation_t3_quantum_sorting.omp
$ROOT/paper/bsd_collider.omp
$ROOT/paper/bsd_cassels_tate_4selmer.omp
$ROOT/paper/bsd_noncm_murmuration_harmonics.omp
$ROOT/paper/bsd_cubic_twist_3selmer.omp
$ROOT/paper/abc_frey_szpiro_bsd_collider.omp
$ROOT/paper/bsd_rank4_higher_derivatives.omp
$ROOT/paper/discrete_quantum_tur_collider.omp
$ROOT/paper/integer_welch_superposition_collider.omp
$ROOT/paper/matmul_universal_lb.omp
$ROOT/paper/hec_n6_seven_new_facet_orbits.omp
$ROOT/paper/qec_stabilizer_world_records.omp
$ROOT/paper/matmul_dyadic_world_records.omp
$ROOT/paper/hec_n7_nine_new_facet_orbits.omp
$ROOT/paper/substrate_intelligence_empirical_collider.omp
$ROOT/paper/vpvnp_borda_hilbert_frontier.omp
$ROOT/paper/andw_nine_cwc_world_records.omp
$ROOT/paper/ips_boolean_bridge.omp
$ROOT/paper/neural_timeless_om2_code_decoder.omp
$ROOT/paper/valiant_rigidity_barriers.omp
$ROOT/paper/cat0_metric_frontier.omp
$ROOT/paper/riemann_jensen_debruijn_newman_collider.omp
$ROOT/paper/smolensky_williams_ac0p.omp
$ROOT/paper/yang_mills_crossover_canyon_collider.omp
$ROOT/paper/hec_n8_five_new_facet_orbits.omp
$ROOT/paper/flag_k7_matrix_lifting.omp
$ROOT/paper/navier_stokes_dyadic_bkm_collider.omp
$ROOT/paper/yang_mills_su3_mass_gap_collider.omp
$ROOT/paper/gct_kronecker_spd_collider.omp
$ROOT/paper/bsd_higher_rank_regulator_collider.omp
$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.omp
$ROOT/paper/monotone_kw_razborov_tardos_collider.omp
$ROOT/paper/autocorr_sidon_sector_sdp.omp
$ROOT/paper/hodge_algebraic_cycles_collider.omp
$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.omp
$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.omp
$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.omp
$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.omp
$ROOT/paper/collatz_syracuse_steiner_cycle_collider.omp
$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.omp
$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp
$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp
$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp
$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp
$ROOT/paper/navier_stokes_high_shell_blowup_cert.omp
$ROOT/paper/boolean_multiplicative_complexity_exact_cert.omp
$ROOT/paper/omega_singularity_fabric.omp
$ROOT/paper/trillion_droid_om2_fabric.omp
$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.omp
$ROOT/paper/fmm_zt_additions_collider.omp
$ROOT/paper/brouwer_cwc_d12_world_records.omp
$ROOT/paper/signed_difference_sets_29_world_records.omp
$ROOT/paper/fmm_zt_additions_wave2_collider.omp
$ROOT/paper/omzk01_goldilocks_fp2_stark.omp
$ROOT/paper/labs_17_world_records_n228_268.omp
$ROOT/paper/labs_16_world_records_n270_300.omp
$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.omp
$ROOT/paper/butson_hadamard_bh46_bh74_6.omp
$ROOT/paper/labs_14_world_records_n318_391.omp
$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.omp
$ROOT/paper/labs_10_world_records_n204_537.omp
$ROOT/paper/omzk03_labs234_fp2_stark.omp
$ROOT/paper/butson_hadamard_bh122_6.omp
$ROOT/paper/labs_8_world_records_n235_442.omp
$ROOT/paper/omzk04_bh46_fp2_stark.omp
$ROOT/paper/omfhe03_labs235_depth2_bfv.omp
$ROOT/paper/can_ca333_t4_k24_v3_world_record.omp
$ROOT/paper/labs_7_world_records_n528_586.omp
$ROOT/paper/omzk05_bh122_fp2_stark.omp
$ROOT/paper/omzk06_can333_fp2_stark.omp
$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.omp
$ROOT/paper/butson_hadamard_bh202_6.omp
$ROOT/paper/butson_hadamard_bh110_bh146_6.omp
$ROOT/paper/can_ca270_t4_k18_v3_world_record.omp
$ROOT/paper/omzk07_labs586_fp2_stark.omp
"

CNT=0
: > "$WORK/all_capsules.bin"
for c in $CAPSULES; do
  if [ ! -f "$c" ]; then
    echo "FAIL: missing capsule $c" >&2
    exit 61
  fi
  SZ="$(wc -c < "$c" | tr -d ' ')"
  if [ "$SZ" -ne 672 ]; then
    echo "FAIL: capsule $c size=$SZ (expected 672)" >&2
    exit 61
  fi
  { printf 'VERI'; cat "$c"; } | "$WORK/omsci_core" >/dev/null
  cat "$c" >> "$WORK/all_capsules.bin"
  CNT=$((CNT + 1))
done

# 1-bit tamper negative control on omega_pnp_debugger.omp -> must exit 61
cp "$ROOT/paper/omega_pnp_debugger.omp" "$WORK/tamper.omp"
dd if="$WORK/tamper.omp" bs=1 count=1 skip=600 2>/dev/null | od -An -tu1 | awk '{printf "%c", ($1 + 1) % 256}' | dd of="$WORK/tamper.omp" bs=1 count=1 seek=600 conv=notrunc 2>/dev/null
set +e
{ printf 'VERI'; cat "$WORK/tamper.omp"; } | "$WORK/omsci_core" >/dev/null 2>&1
TAMPER_RC="$?"
set -e
if [ "$TAMPER_RC" -lt 61 ] || [ "$TAMPER_RC" -gt 66 ]; then
  echo "FAIL: 1-bit tamper did not return fail-closed rc 61..66 (got $TAMPER_RC)" >&2
  exit 1
fi

# Live host-ISA regeneration bit-exact parity checks
printf 'CAPS' | "$WORK/omega_pnp" > "$WORK/regen_pnp.omp"
cmp -s "$ROOT/paper/omega_pnp_debugger.omp" "$WORK/regen_pnp.omp"
printf 'CAPS' | "$WORK/omsci_omega_trace" > "$WORK/regen_trace.omp"
cmp -s "$ROOT/paper/omega_trace.omp" "$WORK/regen_trace.omp"
printf 'CAPS' | "$WORK/omega_lhc" > "$WORK/regen_lhc.omp"
cmp -s "$ROOT/paper/lhc_silicon_collider.omp" "$WORK/regen_lhc.omp"
printf 'CAPS' | "$WORK/omsci_failure_collider" > "$WORK/regen_failure.omp"
cmp -s "$ROOT/paper/point_of_failure_collider.omp" "$WORK/regen_failure.omp"
printf 'CAPS' | "$WORK/omsci_quantum_sorting" > "$WORK/regen_quantum.omp"
cmp -s "$ROOT/paper/super_shannon_quantum_sorting.omp" "$WORK/regen_quantum.omp"
printf 'CAPS' | "$WORK/omsci_qcircuit_lookahead" > "$WORK/regen_qcircuit.omp"
cmp -s "$ROOT/paper/quantum_circuit_decoherence_lookahead.omp" "$WORK/regen_qcircuit.omp"
printf 'CAPS' | "$WORK/omsci_horizon_idastar" > "$WORK/regen_horizon.omp"
cmp -s "$ROOT/paper/horizon_lookahead_admissible_idastar.omp" "$WORK/regen_horizon.omp"
printf 'CAPS' | "$WORK/omsci_gb10_vfio_collider" > "$WORK/regen_gb10_vfio.omp"
cmp -s "$ROOT/paper/gb10_vfio_silicon_collider.omp" "$WORK/regen_gb10_vfio.omp"
printf 'CAPS' | "$WORK/omsci_cern_open_discovery" > "$WORK/regen_cern_open.omp"
cmp -s "$ROOT/paper/cern_open_discovery.omp" "$WORK/regen_cern_open.omp"
printf 'CAPS' | "$WORK/omsci_dfs_hybrid_frontier" > "$WORK/regen_dfs_hybrid.omp"
cmp -s "$ROOT/paper/super_shannon_dfs_hybrid_frontier.omp" "$WORK/regen_dfs_hybrid.omp"
printf 'CAPS' | "$WORK/omsci_swap_fiber_asymptotic" > "$WORK/regen_swap_fiber.omp"
cmp -s "$ROOT/paper/swap_fiber_asymptotic_quantum_sorting.omp" "$WORK/regen_swap_fiber.omp"
printf 'CAPS' | "$WORK/omsci_sp_t3_quantum_sorting" > "$WORK/regen_sp_t3.omp"
cmp -s "$ROOT/paper/sp_cancellation_t3_quantum_sorting.omp" "$WORK/regen_sp_t3.omp"
"$WORK/omsci_bsd_collider" "$WORK/regen_bsd.omp" >/dev/null
cmp -s "$ROOT/paper/bsd_collider.omp" "$WORK/regen_bsd.omp"
"$WORK/omsci_bsd_cassels_tate_4selmer" "$WORK/regen_ct4s.omp" >/dev/null
cmp -s "$ROOT/paper/bsd_cassels_tate_4selmer.omp" "$WORK/regen_ct4s.omp"
"$WORK/omsci_bsd_noncm_murmuration_harmonics" "$WORK/regen_noncm.omp" >/dev/null
cmp -s "$ROOT/paper/bsd_noncm_murmuration_harmonics.omp" "$WORK/regen_noncm.omp"
"$WORK/omsci_bsd_cubic_twist_3selmer" "$WORK/regen_cubic3s.omp" >/dev/null
cmp -s "$ROOT/paper/bsd_cubic_twist_3selmer.omp" "$WORK/regen_cubic3s.omp"
"$WORK/omsci_abc_frey_szpiro_bsd_collider" "$WORK/regen_abc_frey.omp" >/dev/null
cmp -s "$ROOT/paper/abc_frey_szpiro_bsd_collider.omp" "$WORK/regen_abc_frey.omp"
"$WORK/omsci_bsd_rank4_higher_derivatives" "$WORK/regen_bsd_rank4.omp" >/dev/null
cmp -s "$ROOT/paper/bsd_rank4_higher_derivatives.omp" "$WORK/regen_bsd_rank4.omp"
printf 'CAPS' | "$WORK/omsci_discrete_quantum_tur_collider" > "$WORK/regen_dqt.omp"
cmp -s "$ROOT/paper/discrete_quantum_tur_collider.omp" "$WORK/regen_dqt.omp"
printf 'CAPS' | "$WORK/omsci_omega_million_uring" > "$WORK/regen_om_uring.omp"
cmp -s "$ROOT/paper/omega_million_uring_collider.omp" "$WORK/regen_om_uring.omp"
printf 'CAPS' | "$WORK/omsci_matmul_universal_lb" > "$WORK/regen_matmul_lb.omp"
cmp -s "$ROOT/paper/matmul_universal_lb.omp" "$WORK/regen_matmul_lb.omp"
printf 'CAPS' | "$WORK/omsci_hec_n6_seven_new_facet_orbits" > "$WORK/regen_hec6.omp"
cmp -s "$ROOT/paper/hec_n6_seven_new_facet_orbits.omp" "$WORK/regen_hec6.omp"
printf 'CAPS' | "$WORK/omsci_qec_stabilizer_world_records" > "$WORK/regen_qec.omp"
cmp -s "$ROOT/paper/qec_stabilizer_world_records.omp" "$WORK/regen_qec.omp"
printf 'CAPS' | "$WORK/omsci_matmul_dyadic_world_records" > "$WORK/regen_matmul_ub.omp"
cmp -s "$ROOT/paper/matmul_dyadic_world_records.omp" "$WORK/regen_matmul_ub.omp"
printf 'CAPS' | "$WORK/omsci_hec_n7_nine_new_facet_orbits" > "$WORK/regen_hec7.omp"
cmp -s "$ROOT/paper/hec_n7_nine_new_facet_orbits.omp" "$WORK/regen_hec7.omp"
printf 'CAPS' | "$WORK/omsci_substrate_intelligence_empirical" > "$WORK/regen_sub.omp"
cmp -s "$ROOT/paper/substrate_intelligence_empirical_collider.omp" "$WORK/regen_sub.omp"
printf 'CAPS' | "$WORK/omsci_vpvnp_borda_hilbert" > "$WORK/regen_borda.omp"
cmp -s "$ROOT/paper/vpvnp_borda_hilbert_frontier.omp" "$WORK/regen_borda.omp"
printf 'CAPS' | "$WORK/omsci_andw_nine_cwc_world_records" > "$WORK/regen_andw.omp"
cmp -s "$ROOT/paper/andw_nine_cwc_world_records.omp" "$WORK/regen_andw.omp"
printf 'CAPS' | "$WORK/omsci_ips_boolean_bridge" > "$WORK/regen_ips.omp"
cmp -s "$ROOT/paper/ips_boolean_bridge.omp" "$WORK/regen_ips.omp"
"$WORK/omsci_neural_timeless_decoder" </dev/null >/dev/null 3>"$WORK/regen_neural80.omp"
cmp -s "$ROOT/paper/neural_timeless_om2_code_decoder.omp" "$WORK/regen_neural80.omp"
printf 'CAPS' | "$WORK/omsci_valiant_rigidity" > "$WORK/regen_valiant.omp"
cmp -s "$ROOT/paper/valiant_rigidity_barriers.omp" "$WORK/regen_valiant.omp"
printf 'CAPS' | "$WORK/omsci_cat0_mat_contraction" > "$WORK/regen_cat0.omp"
cmp -s "$ROOT/paper/cat0_metric_frontier.omp" "$WORK/regen_cat0.omp"
printf 'CAPS' | "$WORK/omsci_riemann_jensen_dbn" > "$WORK/regen_riemann.omp"
cmp -s "$ROOT/paper/riemann_jensen_debruijn_newman_collider.omp" "$WORK/regen_riemann.omp"
printf 'CAPS' | "$WORK/omsci_smolensky_williams" > "$WORK/regen_smol.omp"
cmp -s "$ROOT/paper/smolensky_williams_ac0p.omp" "$WORK/regen_smol.omp"
printf 'CAPS' | "$WORK/omsci_yang_mills_canyon" > "$WORK/regen_ymc.omp"
cmp -s "$ROOT/paper/yang_mills_crossover_canyon_collider.omp" "$WORK/regen_ymc.omp"
printf 'CAPS' | "$WORK/omsci_hec_n8_five_new_facet_orbits" > "$WORK/regen_hec8.omp"
cmp -s "$ROOT/paper/hec_n8_five_new_facet_orbits.omp" "$WORK/regen_hec8.omp"
printf 'CAPS' | "$WORK/omsci_flag_k7_matrix_lifting" > "$WORK/regen_flag7.omp"
cmp -s "$ROOT/paper/flag_k7_matrix_lifting.omp" "$WORK/regen_flag7.omp"
printf 'CAPS' | "$WORK/omsci_navier_stokes_dyadic_bkm" > "$WORK/regen_nsbkm.omp"
cmp -s "$ROOT/paper/navier_stokes_dyadic_bkm_collider.omp" "$WORK/regen_nsbkm.omp"
printf 'CAPS' | "$WORK/omsci_yang_mills_su3" > "$WORK/regen_ymsu3.omp"
cmp -s "$ROOT/paper/yang_mills_su3_mass_gap_collider.omp" "$WORK/regen_ymsu3.omp"
printf 'CAPS' | "$WORK/omsci_gct_kronecker_spd" > "$WORK/regen_gct.omp"
cmp -s "$ROOT/paper/gct_kronecker_spd_collider.omp" "$WORK/regen_gct.omp"
printf 'CAPS' | "$WORK/omsci_bsd_higher_rank" > "$WORK/regen_bsd5.omp"
cmp -s "$ROOT/paper/bsd_higher_rank_regulator_collider.omp" "$WORK/regen_bsd5.omp"
printf 'CAPS' | "$WORK/omsci_yang_mills_rg_transfer" > "$WORK/regen_ymrg.omp"
cmp -s "$ROOT/paper/yang_mills_multi_scale_rg_transfer_collider.omp" "$WORK/regen_ymrg.omp"
printf 'CAPS' | "$WORK/omsci_monotone_kw_razborov_tardos" > "$WORK/regen_mkw.omp"
cmp -s "$ROOT/paper/monotone_kw_razborov_tardos_collider.omp" "$WORK/regen_mkw.omp"
printf 'CAPS' | "$WORK/omsci_autocorr_sidon_sdp" > "$WORK/regen_autocorr.omp"
cmp -s "$ROOT/paper/autocorr_sidon_sector_sdp.omp" "$WORK/regen_autocorr.omp"
printf 'CAPS' | "$WORK/omsci_hodge_algebraic_cycles" > "$WORK/regen_hodge.omp"
cmp -s "$ROOT/paper/hodge_algebraic_cycles_collider.omp" "$WORK/regen_hodge.omp"
printf 'CAPS' | "$WORK/omsci_yang_mills_uv_af" > "$WORK/regen_ymuv.omp"
cmp -s "$ROOT/paper/yang_mills_uv_asymptotic_freedom_collider.omp" "$WORK/regen_ymuv.omp"
printf 'CAPS' | "$WORK/omsci_pvsnp_algebrization_mcsp" > "$WORK/regen_alg.omp"
cmp -s "$ROOT/paper/pvsnp_algebrization_mcsp_barriers_collider.omp" "$WORK/regen_alg.omp"
printf 'CAPS' | "$WORK/omsci_abc_szpiro_ramanujan" > "$WORK/regen_abc.omp"
cmp -s "$ROOT/paper/abc_szpiro_ramanujan_satotate_collider.omp" "$WORK/regen_abc.omp"
printf 'CAPS' | "$WORK/omsci_pvsnp_proof_complexity_tfnp" > "$WORK/regen_tfnp.omp"
cmp -s "$ROOT/paper/pvsnp_proof_complexity_tfnp_collider.omp" "$WORK/regen_tfnp.omp"
printf 'CAPS' | "$WORK/omsci_collatz_syracuse_steiner" > "$WORK/regen_collatz.omp"
cmp -s "$ROOT/paper/collatz_syracuse_steiner_cycle_collider.omp" "$WORK/regen_collatz.omp"
printf 'CAPS' | "$WORK/omsci_yang_mills_bpst" > "$WORK/regen_ymbpst.omp"
cmp -s "$ROOT/paper/yang_mills_bpst_instanton_bogomolny_collider.omp" "$WORK/regen_ymbpst.omp"
printf 'CAPS' | "$WORK/omsci_matmul_tensor_rank_lb" > "$WORK/regen_matmul_lb2.omp"
cmp -s "$ROOT/paper/matmul_tensor_rank_and_lower_bound_breakthrough.omp" "$WORK/regen_matmul_lb2.omp"
printf 'CAPS' | "$WORK/omsci_yang_mills_closed_surface" > "$WORK/regen_ymcs.omp"
cmp -s "$ROOT/paper/yang_mills_4d_closed_surface_canyon_breakthrough.omp" "$WORK/regen_ymcs.omp"
printf 'CAPS' | "$WORK/omsci_riemann_jensen_d456" > "$WORK/regen_rj456.omp"
cmp -s "$ROOT/paper/riemann_jensen_d4_d5_d6_high_shift_cert.omp" "$WORK/regen_rj456.omp"
printf 'CAPS' | "$WORK/omsci_yang_mills_su3_closed_surface" > "$WORK/regen_ym_su3_cs.omp"
cmp -s "$ROOT/paper/yang_mills_4d_su3_closed_surface_canyon_breakthrough.omp" "$WORK/regen_ym_su3_cs.omp"
printf 'CAPS' | "$WORK/omsci_ns_high_shell" > "$WORK/regen_ns_hs.omp"
cmp -s "$ROOT/paper/navier_stokes_high_shell_blowup_cert.omp" "$WORK/regen_ns_hs.omp"
printf 'CAPS' | "$WORK/omsci_bmc_exact_cert" > "$WORK/regen_bmc.omp"
cmp -s "$ROOT/paper/boolean_multiplicative_complexity_exact_cert.omp" "$WORK/regen_bmc.omp"
printf 'CAPS' | "$WORK/omsci_omega_singularity_fabric" > "$WORK/regen_osf.omp"
cmp -s "$ROOT/paper/omega_singularity_fabric.omp" "$WORK/regen_osf.omp"
printf 'CAPS' | "$WORK/omsci_trillion_droid_om2_fabric" > "$WORK/regen_tdf.omp"
cmp -s "$ROOT/paper/trillion_droid_om2_fabric.omp" "$WORK/regen_tdf.omp"
printf 'CAPS' | "$WORK/omsci_hec_n8_deep_frontier" > "$WORK/regen_hecd.omp"
cmp -s "$ROOT/paper/hec_n8_deep_frontier_and_n9_first_orbit.omp" "$WORK/regen_hecd.omp"
printf 'CAPS' | "$WORK/omsci_fmm_zt_additions_collider" > "$WORK/regen_fmm1.omp"
cmp -s "$ROOT/paper/fmm_zt_additions_collider.omp" "$WORK/regen_fmm1.omp"
printf 'CAPS' | "$WORK/omsci_brouwer_cwc_d12_world_records" > "$WORK/regen_cwc12.omp"
cmp -s "$ROOT/paper/brouwer_cwc_d12_world_records.omp" "$WORK/regen_cwc12.omp"
printf 'CAPS' | "$WORK/omsci_signed_difference_sets_29_world_records" > "$WORK/regen_sds29.omp"
cmp -s "$ROOT/paper/signed_difference_sets_29_world_records.omp" "$WORK/regen_sds29.omp"
printf 'CAPS' | "$WORK/omsci_fmm_zt_additions_wave2_collider" > "$WORK/regen_fmm2.omp"
cmp -s "$ROOT/paper/fmm_zt_additions_wave2_collider.omp" "$WORK/regen_fmm2.omp"
printf 'CAPS' | "$WORK/omsci_omzk01_goldilocks_fp2_stark" > "$WORK/regen_omzk01.omp"
cmp -s "$ROOT/paper/omzk01_goldilocks_fp2_stark.omp" "$WORK/regen_omzk01.omp"
printf 'CAPS' | "$WORK/omsci_labs_17_world_records_n228_268" > "$WORK/regen_labs17.omp"
cmp -s "$ROOT/paper/labs_17_world_records_n228_268.omp" "$WORK/regen_labs17.omp"
printf 'CAPS' | "$WORK/omsci_labs_16_world_records_n270_300" > "$WORK/regen_labs16.omp"
cmp -s "$ROOT/paper/labs_16_world_records_n270_300.omp" "$WORK/regen_labs16.omp"
printf 'CAPS' | "$WORK/omsci_omfhe01_rlwe_bfv_n4096_depth2" > "$WORK/regen_omfhe01.omp"
cmp -s "$ROOT/paper/omfhe01_rlwe_bfv_n4096_depth2.omp" "$WORK/regen_omfhe01.omp"
printf 'CAPS' | "$WORK/omsci_butson_hadamard_bh46_bh74_6" > "$WORK/regen_bh1.omp"
cmp -s "$ROOT/paper/butson_hadamard_bh46_bh74_6.omp" "$WORK/regen_bh1.omp"
printf 'CAPS' | "$WORK/omsci_labs_14_world_records_n318_391" > "$WORK/regen_labs14.omp"
cmp -s "$ROOT/paper/labs_14_world_records_n318_391.omp" "$WORK/regen_labs14.omp"
printf 'CAPS' | "$WORK/omsci_omfhe02_rlwe_bfv_n8192_depth4" > "$WORK/regen_omfhe02.omp"
cmp -s "$ROOT/paper/omfhe02_rlwe_bfv_n8192_depth4.omp" "$WORK/regen_omfhe02.omp"
printf 'CAPS' | "$WORK/omsci_labs_10_world_records_n204_537" > "$WORK/regen_labs10.omp"
cmp -s "$ROOT/paper/labs_10_world_records_n204_537.omp" "$WORK/regen_labs10.omp"
printf 'CAPS' | "$WORK/omsci_omzk03_labs234_fp2_stark" > "$WORK/regen_omzk03.omp"
cmp -s "$ROOT/paper/omzk03_labs234_fp2_stark.omp" "$WORK/regen_omzk03.omp"
printf 'CAPS' | "$WORK/omsci_butson_hadamard_bh122_6" > "$WORK/regen_bh122.omp"
cmp -s "$ROOT/paper/butson_hadamard_bh122_6.omp" "$WORK/regen_bh122.omp"
printf 'CAPS' | "$WORK/omsci_labs_8_world_records_n235_442" > "$WORK/regen_labs8.omp"
cmp -s "$ROOT/paper/labs_8_world_records_n235_442.omp" "$WORK/regen_labs8.omp"
printf 'CAPS' | "$WORK/omsci_omzk04_bh46_fp2_stark" > "$WORK/regen_omzk04.omp"
cmp -s "$ROOT/paper/omzk04_bh46_fp2_stark.omp" "$WORK/regen_omzk04.omp"
printf 'CAPS' | "$WORK/omsci_omfhe03_labs235_depth2_bfv" > "$WORK/regen_omfhe03.omp"
cmp -s "$ROOT/paper/omfhe03_labs235_depth2_bfv.omp" "$WORK/regen_omfhe03.omp"
printf 'CAPS' | "$WORK/omsci_can_ca333_t4_k24_v3_world_record" > "$WORK/regen_ca333.omp"
cmp -s "$ROOT/paper/can_ca333_t4_k24_v3_world_record.omp" "$WORK/regen_ca333.omp"
printf 'CAPS' | "$WORK/omsci_labs_7_world_records_n528_586" > "$WORK/regen_labs7.omp"
cmp -s "$ROOT/paper/labs_7_world_records_n528_586.omp" "$WORK/regen_labs7.omp"
printf 'CAPS' | "$WORK/omsci_omzk05_bh122_fp2_stark" > "$WORK/regen_omzk05.omp"
cmp -s "$ROOT/paper/omzk05_bh122_fp2_stark.omp" "$WORK/regen_omzk05.omp"
printf 'CAPS' | "$WORK/omsci_omzk06_can333_fp2_stark" > "$WORK/regen_omzk06.omp"
cmp -s "$ROOT/paper/omzk06_can333_fp2_stark.omp" "$WORK/regen_omzk06.omp"
printf 'CAPS' | "$WORK/omsci_omfhe04_rlwe_bfv_n16384_depth6" > "$WORK/regen_omfhe04.omp"
cmp -s "$ROOT/paper/omfhe04_rlwe_bfv_n16384_depth6.omp" "$WORK/regen_omfhe04.omp"
printf 'CAPS' | "$WORK/omsci_butson_hadamard_bh202_6" > "$WORK/regen_bh202.omp"
cmp -s "$ROOT/paper/butson_hadamard_bh202_6.omp" "$WORK/regen_bh202.omp"
printf 'CAPS' | "$WORK/omsci_butson_hadamard_bh110_bh146_6" > "$WORK/regen_bh110.omp"
cmp -s "$ROOT/paper/butson_hadamard_bh110_bh146_6.omp" "$WORK/regen_bh110.omp"
printf 'CAPS' | "$WORK/omsci_can_ca270_t4_k18_v3_world_record" > "$WORK/regen_ca270.omp"
cmp -s "$ROOT/paper/can_ca270_t4_k18_v3_world_record.omp" "$WORK/regen_ca270.omp"
printf 'CAPS' | "$WORK/omsci_omzk07_labs586_fp2_stark" > "$WORK/regen_omzk07.omp"
cmp -s "$ROOT/paper/omzk07_labs586_fp2_stark.omp" "$WORK/regen_omzk07.omp"
printf 'CAPS' | "$WORK/omsci_integer_welch_superposition_collider" > "$WORK/regen_welch.omp"
cmp -s "$ROOT/paper/integer_welch_superposition_collider.omp" "$WORK/regen_welch.omp"

AGG_SHA="$(hash_file "$WORK/all_capsules.bin")"
echo "OMP_NODE_WITNESS_PASS os=$OS arch=$ARCH capsules=$CNT regen_parity=87/87 tamper_rc=$TAMPER_RC agg_sha256=$AGG_SHA"

if [ "$ATTEST" -eq 1 ]; then
  WITNESS_URL="${WITNESS_URL:-https://interplane.io/strands/witness}"
  compile_native "$ROOT/src/omsci_witness_prove.om" "$WORK/omsci_witness_prove"
  OS_ARCH="${OS}-${ARCH}"
  if [ "${GITHUB_ACTIONS:-}" = "true" ]; then
    NODE_SEED="ci-provider:github-actions:${OS_ARCH}"
  elif [ "${GITLAB_CI:-}" = "true" ]; then
    NODE_SEED="ci-provider:gitlab-ci:${OS_ARCH}"
  elif [ -r /etc/machine-id ]; then
    NODE_SEED="machine:$(tr -d ' \n\r' < /etc/machine-id):${OS_ARCH}"
  elif [ "$OS" = "Darwin" ] && command -v ioreg >/dev/null 2>&1; then
    UUID="$(ioreg -rd1 -c IOPlatformExpertDevice 2>/dev/null | awk -F'"' '/IOPlatformUUID/{print $4; exit}')"
    NODE_SEED="darwin:${UUID:-$(hostname)}:${OS_ARCH}"
  else
    NODE_SEED="host:$(hostname):${OS_ARCH}"
  fi
  NODE_ID="$(printf 'NID1%s' "$NODE_SEED" | "$WORK/omsci_witness_prove")"
  CHAL="$(curl -fsSL --max-time 15 "${WITNESS_URL}/challenge")"
  CHAL_TAG="$(printf '%s\n' "$CHAL" | awk '{print $1}')"
  NONCE="$(printf '%s\n' "$CHAL" | awk '{print $2}')"
  OFF="$(printf '%s\n' "$CHAL" | awk '{print $3}')"
  if [ "$CHAL_TAG" != "CHAL" ] || [ -z "$NONCE" ] || [ -z "$OFF" ]; then
    echo "FAIL: invalid witness challenge response: $CHAL" >&2
    exit 61
  fi
  B0=$(( (OFF / 16777216) % 256 ))
  B1=$(( (OFF / 65536) % 256 ))
  B2=$(( (OFF / 256) % 256 ))
  B3=$(( OFF % 256 ))
  O0="$(printf '%03o' "$B0")"
  O1="$(printf '%03o' "$B1")"
  O2="$(printf '%03o' "$B2")"
  O3="$(printf '%03o' "$B3")"
  PROOF="$({ printf 'PRV1%s%s' "$NONCE" "$NODE_ID"; printf "\\${O0}\\${O1}\\${O2}\\${O3}"; cat "$WORK/all_capsules.bin"; } | "$WORK/omsci_witness_prove")"
  RESP="$(curl -fsSL --max-time 15 -X POST \
    -H "Content-Type: application/x-www-form-urlencoded" \
    --data "node_id=${NODE_ID}&os_arch=${OS_ARCH}&capsules=${CNT}&agg_sha256=${AGG_SHA}&nonce=${NONCE}&proof=${PROOF}" \
    "$WITNESS_URL")"
  echo "OMP_NODE_ATTEST_PASS url=$WITNESS_URL os_arch=$OS_ARCH node_id=$NODE_ID resp=$RESP"
fi
