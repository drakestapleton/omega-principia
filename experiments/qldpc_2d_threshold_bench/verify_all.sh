#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Reproducible local/Spark verifier for experiments/qldpc_2d_threshold_bench
set -eu

DIR="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"

OMC_BIN="${OMC:-}"
if [ -z "$OMC_BIN" ]; then
  for cand in "$HOME/.local/bin/omc" "$HOME/omega-mv/seed/out/omc" "$(command -v omc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      OMC_BIN="$cand"
      break
    fi
  done
fi
[ -x "$OMC_BIN" ] || { echo "FAIL: omc not found" >&2; exit 2; }

INSP="${OMEGA_INSPECTOR:-$(command -v omega-inspector 2>/dev/null || echo "$HOME/.local/bin/omega-inspector")}"
[ -x "$INSP" ] || { echo "FAIL: omega-inspector not found" >&2; exit 2; }

WORK="$(mktemp -d "${TMPDIR:-/tmp}/qldpc-verify.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

compile_om() {
  src="$1"
  out="$2"
  if [ "$OS" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  else
    "$OMC_BIN" < "$src" > "$out"
    chmod +x "$out"
  fi
}

echo "=== 1. OMEGA-INSPECTOR STRICT SCAN ==="
"$INSP" scan --strict --json "$DIR/qldpc_verify_export.om"
"$INSP" scan --strict --json "$DIR/qldpc_orbit_search.om"

echo "=== 2. PURE-OM-2 VERIFIER + NEGATIVE CONTROLS ==="
compile_om "$DIR/qldpc_verify_export.om" "$WORK/qldpc_verify_export"
"$WORK/qldpc_verify_export" 0 > "$WORK/verify.out"
cat "$WORK/verify.out"
VHASH="$(hash_file "$WORK/verify.out")"
echo "VERIFY_STDOUT_SHA256=$VHASH"
[ "$VHASH" = "8a8a93b8a2f1f5861219e24fe121264630d1cbd723c509dc7edf4064d8442c64" ] || { echo "FAIL: stdout hash mismatch"; exit 1; }

echo "=== 3. PURE-OM-2 ORBIT SEARCH PARITY ==="
compile_om "$DIR/qldpc_orbit_search.om" "$WORK/qldpc_orbit_search"
"$WORK/qldpc_orbit_search" 15 9 4000 8 40 1200 20261207 0 > "$WORK/orbit.out"
OHASH="$(hash_file "$WORK/orbit.out")"
echo "ORBIT_STDOUT_SHA256=$OHASH"
[ "$OHASH" = "bb3041a4cfd83e38ed77dcc50621083b34c63163df3428d43776c1c91777388c" ] || { echo "FAIL: orbit hash mismatch"; exit 1; }

echo "=== 4. CHECK 32 PURE-OM-2 EXPORTS MATCH COMMITTED FILES ==="
for row in "0:bb15x6_180_8_16:16" "1:bb18x6_216_12_12:12" "2:bb12x9_216_8_14:14" "3:bb12x6_144_12_12:12" "4:bb6x6_72_12_6:6" "5:bb9x6_108_8_10:10" "6:bb15x3_90_8_10:10" "7:bb12x12_288_12_18:18"; do
  cid="${row%%:*}"
  rest="${row#*:}"
  name="${rest%%:*}"
  rnd="${rest#*:}"
  "$WORK/qldpc_verify_export" 1 "$cid" > "$WORK/${name}_HX.mtx"
  "$WORK/qldpc_verify_export" 2 "$cid" > "$WORK/${name}_HZ.mtx"
  "$WORK/qldpc_verify_export" 3 "$cid" > "$WORK/${name}_meta.tsv"
  "$WORK/qldpc_verify_export" 4 "$cid" "$rnd" > "$WORK/${name}_noiseless_r${rnd}.stim"
  cmp -s "$WORK/${name}_HX.mtx" "$DIR/exports/${name}_HX.mtx"
  cmp -s "$WORK/${name}_HZ.mtx" "$DIR/exports/${name}_HZ.mtx"
  cmp -s "$WORK/${name}_meta.tsv" "$DIR/exports/${name}_meta.tsv"
  cmp -s "$WORK/${name}_noiseless_r${rnd}.stim" "$DIR/exports/${name}_noiseless_r${rnd}.stim"
done
echo "EXPORTS_32_OF_32_MATCH_PASS"

echo "=== 5. STIM NOISELESS & NEGATIVE CONTROL VALIDATION ==="
PY="${QLDPC_PYTHON:-$HOME/.local/qldpc-venv/bin/python}"
if [ -x "$PY" ]; then
  "$PY" "$DIR/validate_stim_circuits.py" --exports-dir "$DIR/exports"
else
  echo "SKIP: $PY not found (set QLDPC_PYTHON)"
  exit 3
fi

echo "=== 6. RE-COMPUTE THRESHOLD & QUBIT-SAVINGS SUMMARY ==="
"$PY" "$DIR/analyze_threshold_results.py" "$DIR/results" >/dev/null
echo "ALL_QLDPC_2D_THRESHOLD_BENCH_CHECKS_PASS"
