#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Pure Seeded OM-2 zero-Python verification script for
# experiments/ym_beta6_badblock_test/os_allblock_ti/ (CPU_ONLY)
set -eu

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
SRC_DIR="$SCRIPT_DIR/src"
LOG_DIR="$SCRIPT_DIR/raw_logs"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/ym_osblock_verify.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT INT TERM

OS_NAME="$(uname -s)"
if [ "$OS_NAME" = "Darwin" ]; then
  OMC="${OMC:-$HOME/.local/bin/omc}"
  NEED_TARGET=1
  REF_SFX="mac"
else
  OMC="${OMC:-$HOME/omega-mv/seed/out/omc}"
  NEED_TARGET=0
  REF_SFX="spark"
fi
INSPECTOR="${OMEGA_INSPECTOR:-$HOME/.local/bin/omega-inspector}"

echo "=== YM_OSBLOCK_TI VERIFY_ALL (os=$OS_NAME omc=$OMC CPU_ONLY) ==="

compile_om() {
  src="$1"
  out="$2"
  if [ "$NEED_TARGET" -eq 1 ]; then
    { printf 'target a64macos\n'; cat "$src"; } > "$TMP_DIR/in.om"
    "$OMC" < "$TMP_DIR/in.om" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  else
    "$OMC" < "$src" > "$out"
    chmod +x "$out"
  fi
}

echo "[1/5] Static omega-inspector --strict scan on all 3 pure OM-2 sources..."
if [ -x "$INSPECTOR" ]; then
  for pair in \
    "su3_osblock_beta0_exact.om:omega_inspector_beta0.json" \
    "su3_osblock_ti.om:omega_inspector_ti.json" \
    "su3_osblock_analyze.om:omega_inspector_analyze.json"; do
    f="${pair%%:*}"
    j="${pair##*:}"
    "$INSPECTOR" scan "$SRC_DIR/$f" --strict --json > "$TMP_DIR/$j"
    grep -q '"verdict":"CLEAN"' "$TMP_DIR/$j"
    echo "  CLEAN: src/$f"
  done
else
  echo "  NOTE: omega-inspector not at $INSPECTOR; checking committed JSON reports..."
  for j in omega_inspector_beta0.json omega_inspector_ti.json omega_inspector_analyze.json; do
    grep -q '"verdict":"CLEAN"' "$LOG_DIR/$j"
  done
fi

echo "[2/5] Compiling all 3 pure OM-2 binaries..."
compile_om "$SRC_DIR/su3_osblock_beta0_exact.om" "$TMP_DIR/beta0"
compile_om "$SRC_DIR/su3_osblock_ti.om" "$TMP_DIR/osblock_ti"
compile_om "$SRC_DIR/su3_osblock_analyze.om" "$TMP_DIR/analyze"

echo "[3/5] Re-executing deterministic certifier, self-tests & analyzer (0-byte diff check)..."
"$TMP_DIR/beta0" > "$TMP_DIR/beta0.out"
diff -u "$LOG_DIR/beta0_exact_${REF_SFX}.txt" "$TMP_DIR/beta0.out"
echo "  EXACT_0_DIFF: su3_osblock_beta0_exact"

"$TMP_DIR/osblock_ti" self-test > "$TMP_DIR/selftest.out"
diff -u "$LOG_DIR/osblock_ti_selftest_${REF_SFX}.txt" "$TMP_DIR/selftest.out"
echo "  EXACT_0_DIFF: su3_osblock_ti self-test"

"$TMP_DIR/analyze" self-test > "$TMP_DIR/analyze_selftest.out"
diff -u "$LOG_DIR/analyze_selftest_${REF_SFX}.txt" "$TMP_DIR/analyze_selftest.out"
echo "  EXACT_0_DIFF: su3_osblock_analyze self-test"

"$TMP_DIR/analyze" < "$LOG_DIR/all_runs_summary.txt" > "$TMP_DIR/analyze.out"
diff -u "$LOG_DIR/analyze_${REF_SFX}.txt" "$TMP_DIR/analyze.out"
echo "  EXACT_0_DIFF: su3_osblock_analyze full-log replay"

echo "[4/5] Cross-platform MacBook == Spark log parity check..."
for base in beta0_exact osblock_ti_selftest analyze_selftest analyze; do
  diff -u "$LOG_DIR/${base}_mac.txt" "$LOG_DIR/${base}_spark.txt"
done
echo "  PARITY_4_OF_4=EXACT_0_DIFF"

echo "[5/5] Verifying SHA256SUMS.txt manifest..."
(
  cd "$SCRIPT_DIR"
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS.txt
  else
    sha256sum -c SHA256SUMS.txt
  fi
)

echo "VERIFY_ALL_PASS"
