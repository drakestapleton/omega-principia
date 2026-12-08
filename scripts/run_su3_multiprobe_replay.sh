#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/run_su3_multiprobe_replay.sh
# Compiles the pure seeded OM-2 4D SU(3) 8-probe engine, blinded discovery selector, and untouched
# holdout head-to-head evaluator; runs self-tests (unitarity, all-8 APE gauge invariance across
# R=1,2,3, exact <=1e-14 temporal locality across all 8 probes, Haar beta=0); verifies SHA256SUMS.txt
# across all 24 verbatim Spark raw chain logs; and replays both the Haar negative control and the
# two-stage blinded discovery -> freeze -> untouched holdout head-to-head evaluation live.
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
mkdir -p "$ROOT/build"

find_omc() {
  if [ -n "${OMC:-}" ] && [ -x "$OMC" ]; then
    printf '%s\n' "$OMC"
    return 0
  fi
  for cand in "$HOME/.local/bin/omc" "$HOME/canon/omega-mv/seed/out/omc" "$HOME/workspace/omega-mv/seed/out/omc" "$(command -v omc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  echo "FAIL: omc compiler not found" >&2
  exit 1
}

OMC_BIN="$(find_omc)"

compile_om() {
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

echo "[1/5] Compiling pure seeded OM-2 engine, blinded selector, and holdout evaluator ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/su3_multiprobe_time_sep.om" "$ROOT/build/su3_multiprobe_time_sep"
compile_om "$ROOT/src/su3_multiprobe_select.om"   "$ROOT/build/su3_multiprobe_select"
compile_om "$ROOT/src/su3_multiprobe_eval.om"     "$ROOT/build/su3_multiprobe_eval"

echo "[2/5] Running engine self-test (unitarity + all-8 R=1,2,3 APE gauge inv + all-8 temporal locality + Haar)..."
"$ROOT/build/su3_multiprobe_time_sep" self-test

LOGS="$ROOT/experiments/su3_4d_multiprobe_head_to_head/raw_logs"
echo "[3/5] Verifying SHA256SUMS.txt across all archived Spark raw chain logs and receipts..."
(cd "$LOGS" && if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi)

echo "[4/5] Replaying Haar beta=0 blinded negative control (L=8, 4 discovery chains, 8 probes)..."
"$ROOT/build/su3_multiprobe_select" 8 4 \
  "$LOGS"/haar_b0_L8/chain_0.txt "$LOGS"/haar_b0_L8/chain_1.txt \
  "$LOGS"/haar_b0_L8/chain_2.txt "$LOGS"/haar_b0_L8/chain_3.txt

echo "[5/5] Replaying interacting 4D SU(3) (beta=5.85, L=12): Stage 1 Blinded Discovery -> Freeze -> Stage 2 Untouched Holdout..."
"$ROOT/build/su3_multiprobe_select" 12 8 \
  "$LOGS"/su3_b585_L12/chain_0.txt "$LOGS"/su3_b585_L12/chain_1.txt \
  "$LOGS"/su3_b585_L12/chain_2.txt "$LOGS"/su3_b585_L12/chain_3.txt \
  "$LOGS"/su3_b585_L12/chain_4.txt "$LOGS"/su3_b585_L12/chain_5.txt \
  "$LOGS"/su3_b585_L12/chain_6.txt "$LOGS"/su3_b585_L12/chain_7.txt

"$ROOT/build/su3_multiprobe_eval" 12 3 5 8 \
  "$LOGS"/su3_b585_L12/chain_8.txt  "$LOGS"/su3_b585_L12/chain_9.txt \
  "$LOGS"/su3_b585_L12/chain_10.txt "$LOGS"/su3_b585_L12/chain_11.txt \
  "$LOGS"/su3_b585_L12/chain_12.txt "$LOGS"/su3_b585_L12/chain_13.txt \
  "$LOGS"/su3_b585_L12/chain_14.txt "$LOGS"/su3_b585_L12/chain_15.txt

echo "=== UNBLINDING PROBE KEY ==="
"$ROOT/build/su3_multiprobe_time_sep" reveal-key
echo "MULTIPROBE_REPLAY_ALL_OK"
