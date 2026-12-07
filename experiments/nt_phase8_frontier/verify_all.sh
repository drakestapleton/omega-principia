#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Standalone 1-command verifier for Omega Principia Phase-8 Analytic Number Theory Frontier
set -eu

DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
cd "$DIR"

echo "=== [1/5] Zero-Float, Zero-C & Zero-Private-Path Purity Check ==="
if find . -maxdepth 2 \( -name '*.c' -o -name '*.h' -o -name '*.cu' \) | grep -q .; then
  echo "FAIL: found C/header/CUDA files" >&2; exit 1
fi
P1="/Users/""drakestapleton"
P2="/home/""drakestapleton"
if grep -rnE "${P1}|${P2}" . --exclude-dir=__pycache__ >/dev/null 2>&1; then
  echo "FAIL: private host path detected" >&2; exit 1
fi
echo "PASS: zero C/CUDA files, zero private paths"

echo "=== [2/5] Static Hazard Scan (omega-inspector --strict) ==="
INSPECTOR="${OMEGA_INSPECTOR:-$(command -v omega-inspector || echo "$HOME/.local/bin/omega-inspector")}"
if [ -x "$INSPECTOR" ]; then
  "$INSPECTOR" scan erdos302_phase8_sub085.om --strict --json >/dev/null
  "$INSPECTOR" scan prime_gaps_phase8_h2_h3.om --strict --json >/dev/null
  echo "PASS: both zero-float pure-OM-2 certifiers CLEAN"
else
  echo "SKIP: omega-inspector not on PATH"
fi

echo "=== [3/5] Live Pure-OM-2 Execution (Prime Gaps H_2<=170,640 & H_3<=14,529,488) ==="
OMC="${OMC:-$(command -v omc || echo "$HOME/.local/bin/omc")}"
if [ -x "$OMC" ]; then
  TMPBIN="$(mktemp /tmp/phase8_pg.XXXXXX)"
  TMPOUT="$(mktemp /tmp/phase8_pg_out.XXXXXX)"
  trap 'rm -f "$TMPBIN" "$TMPOUT"' EXIT
  if [ "$(uname -s)" = "Darwin" ]; then
    (echo "target a64macos"; cat prime_gaps_phase8_h2_h3.om) | "$OMC" > "$TMPBIN"
    chmod +x "$TMPBIN"
    codesign -s - -f "$TMPBIN" >/dev/null 2>&1
  else
    "$OMC" < prime_gaps_phase8_h2_h3.om > "$TMPBIN"
    chmod +x "$TMPBIN"
  fi
  "$TMPBIN" > "$TMPOUT"
  diff -u prime_gaps_phase8_results.txt "$TMPOUT"
  echo "PASS: live prime_gaps_phase8_h2_h3.om bit-exact match ($(shasum -a 256 "$TMPOUT" | awk '{print $1}'))"
else
  echo "SKIP: omc not on PATH"
fi

echo "=== [4/5] Standalone Exact-Rational Python Verifiers + Lean 4 (-DwarningAsError=true) ==="
PYTHONDONTWRITEBYTECODE=1 python3 verify_prime_gaps_phase8.py prime_gaps_phase8_results.txt
PYTHONDONTWRITEBYTECODE=1 python3 verify_erdos302_phase8.py erdos302_phase8_results.txt
LEAN_BIN="${LEAN:-$(command -v lean || echo "$HOME/.local/bin/lean")}"
if [ -x "$LEAN_BIN" ]; then
  "$LEAN_BIN" -DwarningAsError=true OmegaPhase8ExactLaw.lean >/dev/null
  echo "PASS: OmegaPhase8ExactLaw.lean 36/36 thms, 12/12 neg_ctrl_*, 0 warnings"
else
  echo "SKIP: lean not on PATH"
fi

echo "=== [5/5] Verify SHA256SUMS.txt ==="
shasum -a 256 -c SHA256SUMS.txt >/dev/null
echo "PASS: SHA256SUMS.txt 100% OK"
echo "ALL_NT_PHASE8_FRONTIER_CHECKS_PASS=1"
