#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/run_su3_frozen_p03_p05_replay.sh
# Compiles the pure seeded OM-2 high-statistics frozen-pair engine & analyzer (P03 vs frozen P05),
# runs self-tests (unitarity, gauge invariance, exact <=1e-14 temporal locality, Haar beta=0),
# verifies SHA256SUMS.txt of all 16 verbatim fresh long-warmup Spark chains (3,200 configs),
# and replays the complete analysis live.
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

echo "[1/4] Compiling pure seeded OM-2 frozen-pair engine & analyzer ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/su3_frozen_p03_p05.om"         "$ROOT/build/su3_frozen_p03_p05"
compile_om "$ROOT/src/su3_frozen_p03_p05_analyze.om" "$ROOT/build/su3_frozen_p03_p05_analyze"

echo "[2/4] Running engine self-test (unitarity + P03/P05 gauge inv + exact temporal locality + Haar)..."
"$ROOT/build/su3_frozen_p03_p05" self-test

LOGS="$ROOT/experiments/su3_4d_frozen_p03_p05/raw_logs"
echo "[3/4] Verifying SHA256SUMS.txt across all 16 fresh long-warmup Spark chains (3,200 configs)..."
(cd "$LOGS" && if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi)

echo "[4/4] Replaying 3,200-config frozen P03 vs P05 plateau analysis live..."
"$ROOT/build/su3_frozen_p03_p05_analyze" 12 16 \
  "$LOGS"/b585_L12/chain_0.txt  "$LOGS"/b585_L12/chain_1.txt  \
  "$LOGS"/b585_L12/chain_2.txt  "$LOGS"/b585_L12/chain_3.txt  \
  "$LOGS"/b585_L12/chain_4.txt  "$LOGS"/b585_L12/chain_5.txt  \
  "$LOGS"/b585_L12/chain_6.txt  "$LOGS"/b585_L12/chain_7.txt  \
  "$LOGS"/b585_L12/chain_8.txt  "$LOGS"/b585_L12/chain_9.txt  \
  "$LOGS"/b585_L12/chain_10.txt "$LOGS"/b585_L12/chain_11.txt \
  "$LOGS"/b585_L12/chain_12.txt "$LOGS"/b585_L12/chain_13.txt \
  "$LOGS"/b585_L12/chain_14.txt "$LOGS"/b585_L12/chain_15.txt
echo "FROZEN_P03_P05_REPLAY_OK"
