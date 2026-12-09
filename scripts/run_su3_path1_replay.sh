#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/run_su3_path1_replay.sh
# Single-command deterministic replay for Test 2 (Path 1: beta=6.00, L=16, N=26,000):
#   1. Resolves omc compiler and compiles pure seeded OM-2 CPU reference & analyzer
#      from experiments/su3_4d_b600_L16_path1_26k/test2/src.
#   2. Runs su3_path1_cpu_ref16 self-test (unitarity, R=1,2,4 16-pass APE gauge inv,
#      temporal locality, Haar control).
#   3. Verifies test2/raw_logs/SHA256SUMS.txt across all 26 chains (chain_0..chain_25).
#   4. Runs su3_path1_analyze and verifies numerical parity via scripts/verify_path1_oracle.py.
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOGS="${1:-$ROOT/experiments/su3_4d_b600_L16_path1_26k/test2/raw_logs}"
K="${2:-26}"
L="${3:-16}"
OS="$(uname -s)"
ARCH="$(uname -m)"
mkdir -p "$ROOT/build"

find_omc() {
  if [ -n "${OMC:-}" ] && [ -x "$OMC" ]; then
    printf '%s\n' "$OMC"
    return 0
  fi
  for cand in \
    "$HOME/.local/bin/omc" \
    "$HOME/canon/omega-mv/seed/out/omc" \
    "$HOME/workspace/omega-mv/seed/out/omc" \
    "$(command -v omc 2>/dev/null || true)"; do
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

SRC_DIR="$ROOT/experiments/su3_4d_b600_L16_path1_26k/test2/src"

echo "[1/5] Compiling pure seeded OM-2 Path-1 CPU reference & analyzer ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$SRC_DIR/su3_path1_cpu_ref16.om" "$ROOT/build/su3_path1_cpu_ref16"
compile_om "$SRC_DIR/su3_path1_analyze.om" "$ROOT/build/su3_path1_analyze"

echo "[2/5] Running su3_path1_cpu_ref16 self-test (16-pass APE + L=6 invariants)..."
"$ROOT/build/su3_path1_cpu_ref16" self-test

echo "[3/5] Verifying SHA256SUMS.txt in $LOGS..."
if [ ! -f "$LOGS/SHA256SUMS.txt" ]; then
  echo "FAIL: missing $LOGS/SHA256SUMS.txt" >&2
  exit 1
fi
(cd "$LOGS" && if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi)

echo "[4/5] Running su3_path1_analyze on K=$K L=$L chains..."
set --
i=0
while [ "$i" -lt "$K" ]; do
  cfile="$LOGS/chain_${i}.txt"
  if [ ! -f "$cfile" ]; then
    echo "FAIL: missing $cfile" >&2
    exit 1
  fi
  set -- "$@" "$cfile"
  i=$((i + 1))
done

ANA_OUT="$ROOT/build/su3_path1_analyze_out.txt"
"$ROOT/build/su3_path1_analyze" "$L" "$K" "$@" | tee "$ANA_OUT"

echo "[5/5] Verifying independent Python oracle parity..."
python3 "$ROOT/scripts/verify_path1_oracle.py" \
  --chains-dir "$LOGS" \
  --L "$L" \
  --K "$K" \
  --analyze-out "$ANA_OUT"

echo "PATH1_REPLAY_OK"
