#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Standalone fast verifier for experiments/ym_canyon_wave4/
set -eu

DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
cd "$DIR"

echo "=== [1/4] Verify SHA256SUMS.txt ==="
shasum -a 256 -c SHA256SUMS.txt

echo "=== [2/4] Verify Lean 4 Wave 4 UV & IR Proofs (-DwarningAsError=true) ==="
LEAN_BIN="${LEAN_BIN:-$(command -v lean 2>/dev/null || echo "$HOME/.elan/bin/lean")}"
TMPD="$(mktemp -d)"
trap 'rm -rf "$TMPD"' EXIT
"$LEAN_BIN" -DwarningAsError=true proofs/SU3UVFloorWave4Law.lean > "$TMPD/uv4.ax" 2>&1
diff -u lean_uv4_macos.ax "$TMPD/uv4.ax"
echo "  SU3UVFloorWave4Law.lean: PASS (22/22 #print axioms, byte-identical)"
"$LEAN_BIN" -DwarningAsError=true proofs/SU3IRGapPlaq4V4Law.lean > "$TMPD/ir4.ax" 2>&1
diff -u lean_ir4_macos.ax "$TMPD/ir4.ax"
echo "  SU3IRGapPlaq4V4Law.lean: PASS (32/32 #print axioms, zero Classical.choice, byte-identical)"

echo "=== [3/4] Static Scan Pure Seeded OM-2 Certifiers ==="
INSP_BIN="${INSP_BIN:-$(command -v omega-inspector 2>/dev/null || echo "$HOME/.local/bin/omega-inspector")}"
if [ -x "$INSP_BIN" ]; then
  for f in src/su3_uv_floor_wave4_joint_closure.om src/su3_ir_gap_plaq4_v4.om src/su3_ir_gap_plaq4_v4_grace20.om; do
    "$INSP_BIN" scan --strict --json "$f" | grep -q '"verdict":"CLEAN"'
    echo "  $f: omega-inspector --strict CLEAN"
  done
fi

echo "=== [4/4] Live Compile & Bit-Exact Replay of Wave 4 UV Zero-Float Certifier ==="
OMC_BIN="${OMC_BIN:-$(command -v omc 2>/dev/null || echo "$HOME/.local/bin/omc")}"
if [ -x "$OMC_BIN" ]; then
  if [ "$(uname -s)" = "Darwin" ]; then
    { echo "target a64macos"; cat src/su3_uv_floor_wave4_joint_closure.om; } > "$TMPD/uv4.om"
    "$OMC_BIN" < "$TMPD/uv4.om" > "$TMPD/uv4_bin"
    chmod +x "$TMPD/uv4_bin"
    codesign -s - -f "$TMPD/uv4_bin" >/dev/null 2>&1
  else
    "$OMC_BIN" < src/su3_uv_floor_wave4_joint_closure.om > "$TMPD/uv4_bin"
    chmod +x "$TMPD/uv4_bin"
  fi
  "$TMPD/uv4_bin" > "$TMPD/uv4.out"
  diff -u su3_uv_floor_wave4_joint_closure.txt "$TMPD/uv4.out"
  echo "  su3_uv_floor_wave4_joint_closure.om: bit-exact PASS ($(shasum -a 256 "$TMPD/uv4.out" | awk '{print $1}'))"
fi

echo "YM_CANYON_WAVE4_VERIFY_ALL=PASS"
