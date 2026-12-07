#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# Offline / Local Verification Gate for experiments/gb10_fp64_on_bf16_live/
# Runs on macOS ARM64 (Apple Silicon) or Linux AArch64 (DGX Spark) with ZERO GPU touch.
set -eu

DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
cd "$DIR"

echo "=== 1. Purity & Privacy Audit (zero C/GCC/CUDA/Python, zero private paths/IPs) ==="
BAD_EXT=$(find src -type f \( -name '*.c' -o -name '*.h' -o -name '*.cpp' -o -name '*.cu' -o -name '*.py' \) || true)
if [ -n "$BAD_EXT" ]; then
  echo "FAIL: forbidden source file(s) found: $BAD_EXT" >&2
  exit 1
fi
if grep -rn -E "/Users/|/home/|192\.168\.|100\.64\." src/ logs/ RECEIPT.md 2>/dev/null; then
  echo "FAIL: private path or raw IP leaked!" >&2
  exit 1
fi
echo "PURITY_AND_PRIVACY=PASS"

echo "=== 2. omega-inspector Strict Static Scan (4/4 pure seeded OM-2 sources) ==="
INSPECTOR="${OMEGA_INSPECTOR:-$(command -v omega-inspector || printf '%s/.local/bin/omega-inspector' "$HOME")}"
for f in src/emit_grace_fp64_neon_ir.om src/gb10_rns_fp64_live.om src/grace20_fp64_baseline.om src/rns_fp64_cpu_ref.om; do
  "$INSPECTOR" scan --strict "$f" >/dev/null
  echo "  CLEAN: $f"
done

echo "=== 3. Live Native Pure-OM-2 Exact CPU Oracle Parity (MacBook == Spark) ==="
OMC="${OMC:-$(command -v omc || printf '%s/.local/bin/omc' "$HOME")}"
TMP_BIN="/tmp/rns_fp64_cpu_ref_verify_$$"
TMP_OUT="/tmp/rns_fp64_cpu_ref_out_$$.txt"
trap 'rm -f "$TMP_BIN" "$TMP_OUT"' EXIT
OS=$(uname -s)
if [ "$OS" = "Darwin" ]; then
  { printf 'target a64macos\n'; cat src/rns_fp64_cpu_ref.om; } | "$OMC" > "$TMP_BIN"
  chmod +x "$TMP_BIN"
  codesign -s - -f "$TMP_BIN" >/dev/null 2>&1
else
  "$OMC" < src/rns_fp64_cpu_ref.om > "$TMP_BIN"
  chmod +x "$TMP_BIN"
fi
"$TMP_BIN" > "$TMP_OUT"
diff -u "$TMP_OUT" logs/cpu_ref_mac.txt
diff -u "$TMP_OUT" logs/cpu_ref_spark.txt
echo "CPU_ORACLE_PARITY=PASS (master_hash=0x5e1046a279362e99)"

echo "=== 4. Spark Live Log Invariant Checks ==="
grep -q "GB10_RNS_FP64_LIVE_ALL_PASS=1" logs/gb10_live_spark.txt
grep -q "GB10_RNS_FP64_LIVE_ALL_PASS=1" logs/gb10_live_spark_repeat.txt
grep -q "RC=0 REPEAT_RC=0 PID_PRE=194864 PID_POST=194864 NVIDIA_MODS=0 DMESG_BASE=1520 DMESG_AFTER=1520 XID_DELTA=0 POST_TEST_VEC_RC=0" logs/gb10_live_spark.txt
grep -q "HOST_DIRECT_CRT_SELFTEST: PASS" logs/gb10_selftest_spark.txt
grep -q "GRACE20_NEON_FP64_BASELINE: PASS" logs/grace20_fp64_spark.txt
grep -q "B=256 full=512x512 .* ulp_max=0 mism=0 checked=262144 tamper_mism=65536 hash=0x1f2ec7b6ec3e2ba0" logs/gb10_live_spark.txt
grep -q "B=512 full=1024x1024 .* ulp_max=0 mism=0 checked=1048576 tamper_mism=262144 hash=0x49779fd8f0b6ba45" logs/gb10_live_spark.txt
echo "LIVE_LOG_INVARIANTS=PASS"

echo "=== 5. SHA256SUMS.txt Integrity Check ==="
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c SHA256SUMS.txt
else
  shasum -a 256 -c SHA256SUMS.txt
fi
echo "GB10_FP64_ON_BF16_LOCAL_VERIFY_ALL=PASS"
