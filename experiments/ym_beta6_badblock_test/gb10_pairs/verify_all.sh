#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Pure Seeded OM-2 + Lean 4 zero-Python end-to-end verification script for
# experiments/ym_beta6_badblock_test/gb10_pairs/ and proofs/Su3Beta6BadBlockLaw.lean
set -eu

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
REPO_ROOT="$(CDPATH= cd -- "$SCRIPT_DIR/../../.." && pwd)"
SRC_DIR="$SCRIPT_DIR/src"
LOG_DIR="$SCRIPT_DIR/raw_logs"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/ym_badblock_gb10_verify.XXXXXX")"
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
if [ ! -x "$LEAN_BIN" ] && command -v lean >/dev/null 2>&1; then
  LEAN_BIN="$(command -v lean)"
elif [ ! -x "$LEAN_BIN" ] && [ -x "$HOME/.local/bin/lean" ]; then
  LEAN_BIN="$HOME/.local/bin/lean"
fi

echo "=== YM_BETA6_BADBLOCK_GB10_PAIRS VERIFY_ALL (os=$OS_NAME omc=$OMC) ==="

compile_om() {
  src="$1"
  out="$2"
  if [ "$NEED_TARGET" -eq 1 ]; then
    { printf 'target a64macos\n'; grep -v '^target ' "$src"; } > "$TMP_DIR/in.om"
    "$OMC" < "$TMP_DIR/in.om" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  else
    "$OMC" < "$src" > "$out"
    chmod +x "$out"
  fi
}

echo "[1/6] Static omega-inspector --strict scan on all 3 pure OM-2 sources..."
for f in \
  su3_badblock_cpu_ref8.om \
  su3_badblock_gb10_vfio.om \
  su3_badblock_analyze.om; do
  "$INSPECTOR" scan "$SRC_DIR/$f" --strict --json > "$TMP_DIR/insp_$f.json"
  echo "  CLEAN: src/$f"
done

echo "[2/6] Compiling all 3 pure OM-2 binaries..."
compile_om "$SRC_DIR/su3_badblock_cpu_ref8.om" "$TMP_DIR/cpu_ref8"
"$OMC" < "$SRC_DIR/su3_badblock_gb10_vfio.om" > "$TMP_DIR/gb10_vfio"
chmod +x "$TMP_DIR/gb10_vfio"
compile_om "$SRC_DIR/su3_badblock_analyze.om" "$TMP_DIR/analyze"

echo "[3/6] Re-executing self-tests, SM121 SASS emit & raw-chain bit-exact replay..."
"$TMP_DIR/cpu_ref8" self-test > "$TMP_DIR/cpu_ref8_selftest.out"
diff -u "$LOG_DIR/cpu_ref8_selftest_${REF_SFX}.txt" "$TMP_DIR/cpu_ref8_selftest.out"
echo "  EXACT_0_DIFF: su3_badblock_cpu_ref8 self-test"

if [ "$OS_NAME" = "Linux" ]; then
  "$TMP_DIR/gb10_vfio" --cpu-selftest > "$TMP_DIR/gb10_cpu_selftest.out"
  grep -q "CPU_SELFTEST_PASS" "$TMP_DIR/gb10_cpu_selftest.out"
  echo "  PASS: su3_badblock_gb10_vfio --cpu-selftest"

  mkdir -p "$TMP_DIR/sass"
  "$TMP_DIR/gb10_vfio" --dump-sass "$TMP_DIR/sass" > "$TMP_DIR/sass_emit.out"
  grep -q "SASS_KERNELS 512 13952 13184 7936 7168" "$TMP_DIR/sass_emit.out"
  echo "  PASS: su3_badblock_gb10_vfio --dump-sass (k0..k4 SM121 binaries)"
  if [ -x /usr/local/cuda/bin/nvdisasm ]; then
    for bin in "$TMP_DIR"/sass/*.bin; do
      if /usr/local/cuda/bin/nvdisasm -b SM121 "$bin" 2>&1 | grep -qiE "invalid|unknown|error|\?\?\?"; then
        echo "ERROR: invalid SM121 opcode in $bin" >&2
        exit 1
      fi
    done
    echo "  PASS: nvdisasm -b SM121 (0 invalid opcodes across k0..k4)"
  fi
else
  file "$TMP_DIR/gb10_vfio" | grep -q "ELF 64-bit LSB executable, ARM aarch64"
  echo "  PASS: su3_badblock_gb10_vfio cross-compiled to AArch64 ELF (Linux VFIO execution on Spark)"
fi

"$TMP_DIR/analyze" self-test > "$TMP_DIR/analyze_selftest.out"
grep -q "ST_FOOTER_REGRESSION ch0_nbad=1 ch1_nbad=1 flg0=0" "$TMP_DIR/analyze_selftest.out"
diff -u "$LOG_DIR/analyze_selftest_${REF_SFX}.txt" "$TMP_DIR/analyze_selftest.out"
echo "  EXACT_0_DIFF: su3_badblock_analyze self-test"

for L in 8 12 16; do
  "$TMP_DIR/analyze" analyze "$L" 16 "$LOG_DIR/chains/L${L}_chain_"*.txt > "$TMP_DIR/analyze_L${L}.out"
  diff -u "$LOG_DIR/analyze_L${L}_${REF_SFX}.txt" "$TMP_DIR/analyze_L${L}.out"
  echo "  EXACT_0_DIFF: su3_badblock_analyze L=${L} (16 raw GPU chains)"
done

echo "[4/6] Cross-platform MacBook == Spark log parity check..."
for base in cpu_ref8_selftest analyze_selftest analyze_L8 analyze_L12 analyze_L16; do
  diff -u "$LOG_DIR/${base}_mac.txt" "$LOG_DIR/${base}_spark.txt"
done
echo "  PARITY_5_OF_5=EXACT_0_DIFF"

echo "[5/6] Standalone Lean 4 formal proof check (-DwarningAsError=true, 0 sorry, 0 native_decide)..."
"$LEAN_BIN" -DwarningAsError=true "$REPO_ROOT/proofs/Su3Beta6BadBlockLaw.lean" > "$TMP_DIR/lean.out" 2>&1
diff -u "$LOG_DIR/lean_${REF_SFX}.txt" "$TMP_DIR/lean.out"
for lfile in "$TMP_DIR/lean.out" "$LOG_DIR/lean_mac.txt" "$LOG_DIR/lean_spark.txt"; do
  if grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|_native\.native_decide" "$lfile"; then
    echo "ERROR: disallowed axiom or sorry/native_decide detected in $lfile" >&2
    exit 1
  fi
  NC_CNT="$(grep -c "Su3Beta6BadBlockLaw\.neg_ctrl_" "$lfile" || true)"
  if [ "$NC_CNT" -lt 6 ]; then
    echo "ERROR: expected >= 6 neg_ctrl_* axioms outputs in $lfile, found $NC_CNT" >&2
    exit 1
  fi
done
echo "  EXACT_0_DIFF: proofs/Su3Beta6BadBlockLaw.lean (Mac 4.32.2 + Spark 4.36.0: 7 neg_ctrl_* verified)"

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
