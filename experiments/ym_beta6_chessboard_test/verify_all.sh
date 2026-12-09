#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Pure Seeded OM-2 + Lean 4 zero-Python end-to-end verification script for
# experiments/ym_beta6_chessboard_test/ and proofs/Su3Beta6ChebyshevMajorantLaw.lean
set -eu

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../.." && pwd)"
SRC_DIR="$SCRIPT_DIR/src"
LOG_DIR="$SCRIPT_DIR/raw_logs"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/ym_beta6_chess_verify.XXXXXX")"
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
LEAN_BIN="${LEAN_BIN:-$HOME/.elan/bin/lean}"

echo "=== YM_BETA6_CHESSBOARD_TEST VERIFY_ALL (os=$OS_NAME omc=$OMC) ==="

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

echo "[1/6] Static omega-inspector --strict scan on all 6 pure OM-2 sources..."
for f in \
  chebyshev_majorant_cert.om \
  chebyshev_root_factors.om \
  su3_beta6_L8_majorant_mc.om \
  su3_beta0_haar_torus_exact.om \
  su3_chessboard_ti.om \
  su3_chessboard_analyze.om; do
  "$INSPECTOR" scan "$SRC_DIR/$f" --strict --json > "$TMP_DIR/insp_$f.json"
  echo "  CLEAN: src/$f"
done

echo "[2/6] Compiling all 6 pure OM-2 binaries..."
compile_om "$SRC_DIR/chebyshev_majorant_cert.om" "$TMP_DIR/cheb_cert"
compile_om "$SRC_DIR/chebyshev_root_factors.om" "$TMP_DIR/root_factors"
compile_om "$SRC_DIR/su3_beta6_L8_majorant_mc.om" "$TMP_DIR/L8_mc"
compile_om "$SRC_DIR/su3_beta0_haar_torus_exact.om" "$TMP_DIR/beta0"
compile_om "$SRC_DIR/su3_chessboard_ti.om" "$TMP_DIR/chess_ti"
compile_om "$SRC_DIR/su3_chessboard_analyze.om" "$TMP_DIR/analyze"

echo "[3/6] Re-executing deterministic certifiers, self-tests & analyzer (0-byte diff check)..."
"$TMP_DIR/cheb_cert" > "$TMP_DIR/cheb_cert.out"
diff -u "$LOG_DIR/chebyshev_cert_${REF_SFX}.txt" "$TMP_DIR/cheb_cert.out"
echo "  EXACT_0_DIFF: chebyshev_majorant_cert"

"$TMP_DIR/root_factors" > "$TMP_DIR/root_factors.out"
diff -u "$LOG_DIR/root_factors_${REF_SFX}.txt" "$TMP_DIR/root_factors.out"
echo "  EXACT_0_DIFF: chebyshev_root_factors"

"$TMP_DIR/L8_mc" self-test > "$TMP_DIR/L8_mc_selftest.out"
diff -u "$LOG_DIR/L8_mc_selftest_${REF_SFX}.txt" "$TMP_DIR/L8_mc_selftest.out"
echo "  EXACT_0_DIFF: su3_beta6_L8_majorant_mc self-test"

"$TMP_DIR/beta0" > "$TMP_DIR/beta0.out"
diff -u "$LOG_DIR/beta0_exact_${REF_SFX}.txt" "$TMP_DIR/beta0.out"
echo "  EXACT_0_DIFF: su3_beta0_haar_torus_exact"

"$TMP_DIR/chess_ti" self-test > "$TMP_DIR/chess_ti_selftest.out"
diff -u "$LOG_DIR/chess_ti_selftest_${REF_SFX}.txt" "$TMP_DIR/chess_ti_selftest.out"
echo "  EXACT_0_DIFF: su3_chessboard_ti self-test"

"$TMP_DIR/analyze" < "$LOG_DIR/all_runs_summary.txt" > "$TMP_DIR/analyze.out"
diff -u "$LOG_DIR/analyze_${REF_SFX}.txt" "$TMP_DIR/analyze.out"
echo "  EXACT_0_DIFF: su3_chessboard_analyze"

echo "[4/6] Cross-platform MacBook == Spark log parity check..."
for base in chebyshev_cert root_factors L8_mc_selftest beta0_exact chess_ti_selftest analyze lean; do
  diff -u "$LOG_DIR/${base}_mac.txt" "$LOG_DIR/${base}_spark.txt"
done
echo "  PARITY_7_OF_7=EXACT_0_DIFF"

echo "[5/6] Standalone Lean 4 formal proof check (-DwarningAsError=true, 0 sorry, 0 native_decide)..."
"$LEAN_BIN" -DwarningAsError=true "$REPO_ROOT/proofs/Su3Beta6ChebyshevMajorantLaw.lean" > "$TMP_DIR/lean.out"
diff -u "$LOG_DIR/lean_${REF_SFX}.txt" "$TMP_DIR/lean.out"
echo "  EXACT_0_DIFF: proofs/Su3Beta6ChebyshevMajorantLaw.lean"

echo "[6/6] Verifying SHA256SUMS.txt manifest..."
(
  cd "$SCRIPT_DIR"
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -c SHA256SUMS.txt
  else
    sha256sum -c SHA256SUMS.txt
  fi
)

echo "VERIFY_ALL_PASS"
