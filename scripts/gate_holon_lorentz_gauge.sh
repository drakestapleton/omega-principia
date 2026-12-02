#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/gate_holon_lorentz_gauge.sh -- End-to-end verification gate for Track 3
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"
mkdir -p build experiments/holon_lorentz_gauge

echo "=== 1. omega-inspector strict scan (all 4 Pure OM-2 sources) ==="
for f in \
  src/omsci_holon_lorentz_gauge.om \
  src/omsci_holon_lorentz_gauge_20core.om \
  src/omsci_holon_lorentz_gauge_sm121_1pflop.om \
  src/omsci_holon_lorentz_gauge_publish.om; do
  omega-inspector scan --strict --json "$f"
done

echo "=== 2. Compile & run MacBook collider + seal 672-byte OMSC01 capsule ==="
{ printf 'target a64macos\n'; cat src/omsci_holon_lorentz_gauge.om; } | omc > build/omsci_holon_lorentz_gauge
chmod +x build/omsci_holon_lorentz_gauge
codesign -s - -f build/omsci_holon_lorentz_gauge >/dev/null 2>&1
./build/omsci_holon_lorentz_gauge < /dev/null > experiments/holon_lorentz_gauge/macbook_run.log
printf 'CAPS' | ./build/omsci_holon_lorentz_gauge > paper/holon_lorentz_gauge.omp
MAC_SHA="$(shasum -a 256 paper/holon_lorentz_gauge.omp | awk '{print $1}')"
omega-inspector verify-capsule paper/holon_lorentz_gauge.omp

echo "=== 3. Fail-closed publisher + 1-bit tamper rejection (rc=61) ==="
{ printf 'target a64macos\n'; cat src/omsci_holon_lorentz_gauge_publish.om; } | omc > build/omsci_holon_lorentz_gauge_publish
chmod +x build/omsci_holon_lorentz_gauge_publish
codesign -s - -f build/omsci_holon_lorentz_gauge_publish >/dev/null 2>&1
{ printf 'TEX '; cat paper/holon_lorentz_gauge.omp; } | ./build/omsci_holon_lorentz_gauge_publish > paper/holon_lorentz_gauge.tex
{ printf 'ZEN '; cat paper/holon_lorentz_gauge.omp; } | ./build/omsci_holon_lorentz_gauge_publish > paper/holon_lorentz_gauge.zenodo.json
{ printf 'CFF '; cat paper/holon_lorentz_gauge.omp; } | ./build/omsci_holon_lorentz_gauge_publish > paper/holon_lorentz_gauge.cff
jq . paper/holon_lorentz_gauge.zenodo.json >/dev/null

# 1-bit tamper control on capsule
cp paper/holon_lorentz_gauge.omp build/tampered_holon_lorentz_gauge.omp
python3 -c '
p="build/tampered_holon_lorentz_gauge.omp"
b=bytearray(open(p,"rb").read())
b[64]^=1
open(p,"wb").write(b)
'
set +e
{ printf 'TEX '; cat build/tampered_holon_lorentz_gauge.omp; } | ./build/omsci_holon_lorentz_gauge_publish >/dev/null 2>&1
TAMPER_RC=$?
set -e
echo "TAMPER_RC=$TAMPER_RC"
[ "$TAMPER_RC" -eq 61 ] || { echo "FAIL: expected tamper rc=61, got $TAMPER_RC" >&2; exit 1; }

echo "=== 4. PDF build (OVERFULL_HBOX: 0) & solo-author voice check ==="
tectonic -X compile paper/holon_lorentz_gauge.tex > experiments/holon_lorentz_gauge/tectonic.log 2>&1
OF="$(grep -c 'Overfull \\hbox' experiments/holon_lorentz_gauge/tectonic.log || true)"
VOICE="$(grep -iwoE '\b(we|our|ours|ourselves|us)\b' paper/holon_lorentz_gauge.tex | wc -l | tr -d ' ')"
echo "OVERFULL_HBOX=$OF VOICE_PLURAL=$VOICE"
[ "$OF" -eq 0 ] || { echo "FAIL: overfull hbox $OF" >&2; exit 1; }
[ "$VOICE" -eq 0 ] || { echo "FAIL: plural pronoun count $VOICE" >&2; exit 1; }

echo "=== 5. Spark Lean 4.36.0 & 2-node bit-exact .omp parity ==="
scp -q -o ConnectTimeout=8 proofs/HolonLorentzGaugeLaw.lean src/omsci_holon_lorentz_gauge.om spark:/tmp/holon_lorentz_gauge_spark/
SPARK_SHA="$(ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 spark 'set -eu
cd /tmp/holon_lorentz_gauge_spark
nice -n 10 ~/.elan/bin/lean HolonLorentzGaugeLaw.lean >/dev/null
~/canon/omega-mv/seed/out/omc < omsci_holon_lorentz_gauge.om > holon_lorentz_gauge
chmod +x holon_lorentz_gauge
printf "CAPS" | ./holon_lorentz_gauge > holon_lorentz_gauge.omp
~/.local/bin/omega-inspector verify-capsule holon_lorentz_gauge.omp >/dev/null
sha256sum holon_lorentz_gauge.omp | awk "{print \$1}"
')"
echo "MAC_SHA=$MAC_SHA"
echo "SPARK_SHA=$SPARK_SHA"
[ "$MAC_SHA" = "$SPARK_SHA" ] || { echo "FAIL: 2-node capsule parity mismatch" >&2; exit 1; }

echo "=== 6. 2026-11-28 Receipt & URL Lint ==="
node ~/workspace/omega-harness/cli/dist/receipt-lint-cli.js all receipts/holon_lorentz_gauge_receipt.md

echo "GATE_HOLON_LORENTZ_GAUGE: PASS"
