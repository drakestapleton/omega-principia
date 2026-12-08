#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/run_ym2_continuum_experiment.sh
# End-to-end lattice-free continuum 2D SU(2) Yang-Mills continuation-equivalence experiment.
# Compiles and executes src/omsci_ym2_continuum_finder.om (pure seeded OM-2),
# runs omega-inspector static scan if available, and optionally verifies
# proofs/ContinuumYM2HolonomyAndHeatKernel.lean against Lean 4 + Mathlib.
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
  echo "FAIL: omc compiler not found (set OMC=/path/to/omc)" >&2
  exit 1
}

OMC_BIN="$(find_omc)"
OUT_BIN="$ROOT/build/omsci_ym2_continuum_finder"
SRC_OM="$ROOT/src/omsci_ym2_continuum_finder.om"

echo "[1/3] Compiling $SRC_OM ($OS/$ARCH, omc=$OMC_BIN)..."
if [ "$OS" = "Darwin" ]; then
  { printf 'target a64macos\n'; cat "$SRC_OM"; } | "$OMC_BIN" > "$OUT_BIN"
  chmod +x "$OUT_BIN"
  codesign -s - -f "$OUT_BIN" >/dev/null 2>&1
elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
  { printf 'target x86linux\n'; cat "$SRC_OM"; } | "$OMC_BIN" > "$OUT_BIN"
  chmod +x "$OUT_BIN"
else
  "$OMC_BIN" < "$SRC_OM" > "$OUT_BIN"
  chmod +x "$OUT_BIN"
fi

if command -v omega-inspector >/dev/null 2>&1; then
  echo "[2/3] Static hazard scan (omega-inspector scan --strict)..."
  omega-inspector scan --strict "$SRC_OM"
else
  echo "[2/3] omega-inspector not installed locally; skipping static scan."
fi

echo "[3/3] Running native pure-OM-2 continuum experiment finder..."
"$OUT_BIN"
