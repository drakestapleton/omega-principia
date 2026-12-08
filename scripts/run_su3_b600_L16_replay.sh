#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/run_su3_b600_L16_replay.sh
# Compiles the pure seeded OM-2 beta=6.00 L=16 physically matched probe engine & analyzer,
# runs strict L=6 self-tests (unitarity, R=1,2,4 gauge inv through nApe=17, exact temporal
# locality, Haar), verifies SHA256SUMS.txt of all 16 fresh Spark chains (1,920 16^4 configs),
# and replays the complete scaling analysis live.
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

echo "[1/4] Compiling pure seeded OM-2 beta=6.00 L=16 engine & analyzer ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/su3_b600_L16_matched.om" "$ROOT/build/su3_b600_L16_matched"
compile_om "$ROOT/src/su3_b600_L16_analyze.om" "$ROOT/build/su3_b600_L16_analyze"

echo "[2/4] Running strict L=6 self-test (unitarity + R=1,2,4 gauge inv + exact temporal locality + Haar)..."
"$ROOT/build/su3_b600_L16_matched" self-test

LOGS="$ROOT/experiments/su3_4d_b600_L16_matched/raw_logs"
echo "[3/4] Verifying SHA256SUMS.txt across all 16 fresh beta=6.00 L=16 Spark chains (1,920 configs)..."
(cd "$LOGS" && if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi)

echo "[4/4] Replaying 1,920-config beta=6.00 L=16 matched-probe scaling analysis live..."
"$ROOT/build/su3_b600_L16_analyze" 16 16 \
  "$LOGS"/b600_L16/chain_0.txt  "$LOGS"/b600_L16/chain_1.txt  \
  "$LOGS"/b600_L16/chain_2.txt  "$LOGS"/b600_L16/chain_3.txt  \
  "$LOGS"/b600_L16/chain_4.txt  "$LOGS"/b600_L16/chain_5.txt  \
  "$LOGS"/b600_L16/chain_6.txt  "$LOGS"/b600_L16/chain_7.txt  \
  "$LOGS"/b600_L16/chain_8.txt  "$LOGS"/b600_L16/chain_9.txt  \
  "$LOGS"/b600_L16/chain_10.txt "$LOGS"/b600_L16/chain_11.txt \
  "$LOGS"/b600_L16/chain_12.txt "$LOGS"/b600_L16/chain_13.txt \
  "$LOGS"/b600_L16/chain_14.txt "$LOGS"/b600_L16/chain_15.txt
echo "B600_L16_REPLAY_OK"
