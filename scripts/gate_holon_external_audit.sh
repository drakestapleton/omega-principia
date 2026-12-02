#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/gate_holon_external_audit.sh -- Reproducible OMSC01 gate for the CIRISAI/CIRISHolon external audit
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

mkdir -p experiments/holon_external_audit

echo "[1/7] omega-inspector strict scan on clean-room .om sources"
omega-inspector scan src/omsci_holon_external_audit.om --strict --json
omega-inspector scan src/omsci_holon_external_audit_publish.om --strict --json

echo "[2/7] Compile & execute pure-OM-2 witness engine (macOS ARM64)"
{ printf 'target a64macos\n'; cat src/omsci_holon_external_audit.om; } | omc > experiments/holon_external_audit/omsci_holon_external_audit.macos
chmod +x experiments/holon_external_audit/omsci_holon_external_audit.macos
codesign -s - -f experiments/holon_external_audit/omsci_holon_external_audit.macos >/dev/null 2>&1
./experiments/holon_external_audit/omsci_holon_external_audit.macos </dev/null
printf 'CAPS' | ./experiments/holon_external_audit/omsci_holon_external_audit.macos > paper/holon_external_audit.omp

echo "[3/7] Verify 672-byte OMSC01 capsule + 1-bit tamper control"
omega-inspector verify-capsule paper/holon_external_audit.omp
cp paper/holon_external_audit.omp experiments/holon_external_audit/tamper.omp
python3 -c '
p = "experiments/holon_external_audit/tamper.omp"
b = bytearray(open(p, "rb").read())
b[32 + 2*64 + 32] ^= 1
open(p, "wb").write(b)
'
set +e
omega-inspector verify-capsule experiments/holon_external_audit/tamper.omp >/dev/null 2>&1
TRC=$?
set -e
rm -f experiments/holon_external_audit/tamper.omp
if [ "$TRC" -ne 61 ]; then
  echo "FAIL: expected rc=61 on 1-bit tamper, got rc=$TRC" >&2
  exit 1
fi
echo "  1-bit tamper rejected with rc=61 PASS"

echo "[4/7] Compile & run fail-closed S9 publisher"
{ printf 'target a64macos\n'; cat src/omsci_holon_external_audit_publish.om; } | omc > experiments/holon_external_audit/omsci_holon_external_audit_publish.macos
chmod +x experiments/holon_external_audit/omsci_holon_external_audit_publish.macos
codesign -s - -f experiments/holon_external_audit/omsci_holon_external_audit_publish.macos >/dev/null 2>&1
{ printf 'TEX1'; cat paper/holon_external_audit.omp; } | ./experiments/holon_external_audit/omsci_holon_external_audit_publish.macos > paper/holon_external_audit.tex
{ printf 'ZEN1'; cat paper/holon_external_audit.omp; } | ./experiments/holon_external_audit/omsci_holon_external_audit_publish.macos > paper/holon_external_audit.zenodo.json
{ printf 'CFF1'; cat paper/holon_external_audit.omp; } | ./experiments/holon_external_audit/omsci_holon_external_audit_publish.macos > paper/holon_external_audit.CITATION.cff
jq . paper/holon_external_audit.zenodo.json >/dev/null

echo "[5/7] Build PDF via tectonic and assert OVERFULL_HBOX == 0 + sole-author voice"
tectonic --keep-logs -o paper paper/holon_external_audit.tex >/dev/null 2>&1
OVF="$(grep -c 'Overfull \\hbox' paper/holon_external_audit.log || true)"
rm -f paper/holon_external_audit.log
if [ "$OVF" -ne 0 ]; then
  echo "FAIL: OVERFULL_HBOX=$OVF (must be 0)" >&2
  exit 1
fi
if grep -inE '\b(we|our|ours|ourselves|us)\b' paper/holon_external_audit.tex; then
  echo "FAIL: plural pronoun found in sole-author manuscript" >&2
  exit 1
fi
echo "  OVERFULL_HBOX=0 and sole-author voice PASS"

echo "[6/7] Verify Spark bit-exact .omp parity & Lean 4.36.0 proof"
MAC_SHA="$(shasum -a 256 paper/holon_external_audit.omp | awk '{print $1}')"
scp -q -o ConnectTimeout=8 src/omsci_holon_external_audit.om proofs/HolonExternalAuditLaw.lean spark:/tmp/
SPARK_SHA="$(ssh -o ConnectTimeout=8 spark 'OMC=$(command -v omc || ls ~/.local/bin/omc ~/omega-mv/seed/out/omc 2>/dev/null | head -n 1); "$OMC" < /tmp/omsci_holon_external_audit.om > /tmp/omsci_holon_external_audit.spark && chmod +x /tmp/omsci_holon_external_audit.spark && printf "CAPS" | /tmp/omsci_holon_external_audit.spark > /tmp/holon_external_audit.spark.omp && sha256sum /tmp/holon_external_audit.spark.omp | awk "{print \$1}"')"
if [ "$MAC_SHA" != "$SPARK_SHA" ]; then
  echo "FAIL: .omp SHA-256 mismatch mac=$MAC_SHA spark=$SPARK_SHA" >&2
  exit 1
fi
echo "  MacBook == Spark .omp SHA-256: $MAC_SHA PASS"
ssh -o ConnectTimeout=8 spark 'export PATH="$HOME/.elan/bin:$PATH"; lean /tmp/HolonExternalAuditLaw.lean'

echo "[7/7] Run omega-receipt-lint (check + HTTP 200 URLs)"
node "$HOME/workspace/omega-harness/cli/dist/receipt-lint-cli.js" all receipts/holon_external_audit_receipt.md

echo "GATE_HOLON_EXTERNAL_AUDIT: PASS"
