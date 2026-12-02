#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/gate_holon_omega_bench.sh -- Reproducible Track 4 gate (Pure OM-2, WASM, OMSC01, tectonic, receipt-lint)
set -eu
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. omega-inspector scan --strict on all 4 Track 4 .om sources ==="
for f in \
  src/omsci_holon_omega_bench_core.om \
  src/omsci_holon_omega_bench.om \
  src/omsci_holon_omega_bench_sm121.om \
  src/omsci_holon_omega_bench_publish.om; do
  omega-inspector scan "$f" --strict --json
done

echo "=== 2. Compile & run Pure OM-2 benchmark + seal 672-byte OMSC01 capsule ==="
{ printf 'target a64macos\n'; cat src/omsci_holon_omega_bench.om; } | ~/.local/bin/omc > /tmp/holon_omega_bench_macos
chmod +x /tmp/holon_omega_bench_macos && codesign -s - -f /tmp/holon_omega_bench_macos
/tmp/holon_omega_bench_macos < /dev/null
printf 'CAPS' | /tmp/holon_omega_bench_macos > paper/holon_omega_bench.omp
omega-inspector verify-capsule paper/holon_omega_bench.omp --json
shasum -a 256 paper/holon_omega_bench.omp

echo "=== 3. Single-source Pure-Omega WASM compile & live Node.js parity ==="
if [ ! -x /tmp/irwasm-macos ]; then
  { printf 'target a64macos\n'; cat ~/workspace/omega-mv/seed/wasm/irwasm.om; } | ~/.local/bin/omc > /tmp/irwasm-macos
  chmod +x /tmp/irwasm-macos && codesign -s - -f /tmp/irwasm-macos
fi
{ printf 'ir\n'; cat src/omsci_holon_omega_bench_core.om; } | ~/.local/bin/omc > /tmp/holon_core.osc
/tmp/irwasm-macos < /tmp/holon_core.osc > experiments/holon_omega_bench/holon_omega_bench_core.wasm
node -e '
const fs = require("fs");
const b = fs.readFileSync("experiments/holon_omega_bench/holon_omega_bench_core.wasm");
const e = new WebAssembly.Instance(new WebAssembly.Module(b)).exports;
const got = "0x" + BigInt.asUintN(64, e.benchall()).toString(16);
if (got !== "0x2d4409ac88b96b4d") { console.error("WASM PARITY FAIL:", got); process.exit(1); }
console.log("WASM_PARITY PASS bytes=" + b.length + " benchall=" + got);
'

echo "=== 4. Fail-closed S9 PUBLISH, 1-bit tamper rc=61, tectonic OVERFULL_HBOX=0, sole-author check ==="
{ printf 'target a64macos\n'; cat src/omsci_holon_omega_bench_publish.om; } | ~/.local/bin/omc > /tmp/holon_omega_bench_publish
chmod +x /tmp/holon_omega_bench_publish && codesign -s - -f /tmp/holon_omega_bench_publish
{ printf 'TEX '; cat paper/holon_omega_bench.omp; } | /tmp/holon_omega_bench_publish > paper/holon_omega_bench.tex
{ printf 'ZEN '; cat paper/holon_omega_bench.omp; } | /tmp/holon_omega_bench_publish > paper/holon_omega_bench.zenodo.json
{ printf 'CFF '; cat paper/holon_omega_bench.omp; } | /tmp/holon_omega_bench_publish > paper/holon_omega_bench.cff
jq . paper/holon_omega_bench.zenodo.json >/dev/null
cp paper/holon_omega_bench.omp /tmp/tamper_gate.omp
node -e 'const fs=require("fs"); const b=fs.readFileSync("/tmp/tamper_gate.omp"); b[192]^=1; fs.writeFileSync("/tmp/tamper_gate.omp", b);'
set +e
{ printf 'TEX '; cat /tmp/tamper_gate.omp; } | /tmp/holon_omega_bench_publish > /tmp/tamper_gate.tex
TRC=$?
set -e
if [ "$TRC" -ne 61 ] || [ -s /tmp/tamper_gate.tex ]; then
  echo "FAIL: tamper control expected rc=61 and 0 bytes, got rc=$TRC"
  exit 1
fi
tectonic -X compile --keep-logs paper/holon_omega_bench.tex >/dev/null 2>&1
OVF=$(grep -c 'Overfull \\hbox' paper/holon_omega_bench.log || true)
rm -f paper/holon_omega_bench.log
if [ "$OVF" -ne 0 ]; then
  echo "FAIL: OVERFULL_HBOX=$OVF"
  exit 1
fi
WE_CNT=$(grep -iowE 'we|our|us|ourselves' paper/holon_omega_bench.tex | wc -l | tr -d ' ')
if [ "$WE_CNT" -ne 0 ]; then
  echo "FAIL: sole-author voice violation count=$WE_CNT"
  exit 1
fi
echo "PUBLISH_GATE PASS tamper_rc=61 OVERFULL_HBOX=0 WE_OUR_US=0"

echo "=== 5. 2026-11-28 Receipt Linter ==="
node ~/workspace/omega-harness/cli/dist/receipt-lint-cli.js all receipts/holon_omega_bench_receipt.md
echo "GATE_HOLON_OMEGA_BENCH: PASS"
