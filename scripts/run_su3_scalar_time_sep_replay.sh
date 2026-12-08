#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/run_su3_scalar_time_sep_replay.sh
# Compiles pure seeded OM-2 4D SU(3) scalar time-separation engine & analyzer,
# runs self-tests (unitarity, R=1/R=2 APE gauge invariance, exact 0.0 temporal locality, Haar),
# verifies SHA256SUMS.txt of all 22 verbatim Spark fresh-seed chain logs, and replays all 3 ensembles.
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

echo "[1/4] Compiling pure seeded OM-2 engine & analyzer ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/su3_scalar_probe_time_sep.om" "$ROOT/build/su3_scalar_probe_time_sep"
compile_om "$ROOT/src/su3_scalar_probe_analyze.om"  "$ROOT/build/su3_scalar_probe_analyze"

echo "[2/4] Running engine self-test (unitarity + R=1/2 APE gauge inv + exact temporal locality + Haar)..."
"$ROOT/build/su3_scalar_probe_time_sep" self-test

LOGS="$ROOT/experiments/su3_4d_scalar_time_sep/raw_logs"
echo "[3/4] Verifying SHA256SUMS.txt across all archived Spark raw chain logs..."
(cd "$LOGS" && if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi)

echo "[4/4] Replaying all three ensembles live from verbatim raw chain logs..."
echo "=== ENSEMBLE C: HAAR BETA=0 NEGATIVE CONTROL (L=8, 4 chains, 160 cfgs) ==="
"$ROOT/build/su3_scalar_probe_analyze" 8 4 "$LOGS"/haar_b0_L8/chain_0.txt "$LOGS"/haar_b0_L8/chain_1.txt "$LOGS"/haar_b0_L8/chain_2.txt "$LOGS"/haar_b0_L8/chain_3.txt
echo "=== ENSEMBLE A: COARSE BETA=5.75 L=10 (1.52 fm, R=1, nApe=4, 8 chains, 960 cfgs) ==="
"$ROOT/build/su3_scalar_probe_analyze" 10 8 "$LOGS"/coarse_b575_L10/chain_0.txt "$LOGS"/coarse_b575_L10/chain_1.txt "$LOGS"/coarse_b575_L10/chain_2.txt "$LOGS"/coarse_b575_L10/chain_3.txt "$LOGS"/coarse_b575_L10/chain_4.txt "$LOGS"/coarse_b575_L10/chain_5.txt "$LOGS"/coarse_b575_L10/chain_6.txt "$LOGS"/coarse_b575_L10/chain_7.txt
echo "=== ENSEMBLE B: FINER BETA=5.85 L=12 (1.48 fm, R=1, nApe=6, 10 chains, 800 cfgs) ==="
"$ROOT/build/su3_scalar_probe_analyze" 12 10 "$LOGS"/fine_b585_L12/chain_0.txt "$LOGS"/fine_b585_L12/chain_1.txt "$LOGS"/fine_b585_L12/chain_2.txt "$LOGS"/fine_b585_L12/chain_3.txt "$LOGS"/fine_b585_L12/chain_4.txt "$LOGS"/fine_b585_L12/chain_5.txt "$LOGS"/fine_b585_L12/chain_6.txt "$LOGS"/fine_b585_L12/chain_7.txt "$LOGS"/fine_b585_L12/chain_8.txt "$LOGS"/fine_b585_L12/chain_9.txt
