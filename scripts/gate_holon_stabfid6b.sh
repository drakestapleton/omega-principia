#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/gate_holon_stabfid6b.sh -- Full Track 1 (STABFID-6B) verification gate
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
EXP="$ROOT/experiments/holon_stabfid6b"
mkdir -p "$EXP"

OMC="${OMC:-$HOME/.local/bin/omc}"
SPARK_HOST="${SPARK_HOST:-spark}"

echo "=== 1. omega-inspector static scans ==="
omega-inspector scan --strict --json "$ROOT/src/omsci_holon_stabfid6b.om"
omega-inspector scan --strict --json "$ROOT/src/omsci_holon_stabfid6b_publish.om"
omega-inspector scan --strict --json "$ROOT/src/omsci_holon_stabfid6b_sm121_1pflop.om"

echo "=== 2. MacBook Pure-OM-2 Verifier & 672-byte Capsule ==="
{ printf 'target a64macos\n'; cat "$ROOT/src/omsci_holon_stabfid6b.om"; } | "$OMC" > "$EXP/omsci_holon_stabfid6b_mac"
chmod +x "$EXP/omsci_holon_stabfid6b_mac"
codesign -s - -f "$EXP/omsci_holon_stabfid6b_mac" >/dev/null 2>&1
"$EXP/omsci_holon_stabfid6b_mac" < /dev/null
printf 'CAPS' | "$EXP/omsci_holon_stabfid6b_mac" > "$ROOT/paper/holon_stabfid6b.omp"
MAC_SHA="$(shasum -a 256 "$ROOT/paper/holon_stabfid6b.omp" | awk '{print $1}')"
omega-inspector verify-capsule "$ROOT/paper/holon_stabfid6b.omp"

echo "=== 3. Spark Bit-Exact Capsule Parity & Lean 4.36.0 ==="
SPARK_SHA="$(ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 "$SPARK_HOST" 'mkdir -p /tmp/holon_stabfid6b_spark && cat > /tmp/holon_stabfid6b_spark/omsci_holon_stabfid6b.om && cd /tmp/holon_stabfid6b_spark && ~/canon/omega-mv/seed/out/omc < omsci_holon_stabfid6b.om > omsci_holon_stabfid6b && chmod +x omsci_holon_stabfid6b && ./omsci_holon_stabfid6b < /dev/null >/dev/null && printf CAPS | ./omsci_holon_stabfid6b > holon_stabfid6b.omp && sha256sum holon_stabfid6b.omp | awk "{print \$1}"' < "$ROOT/src/omsci_holon_stabfid6b.om")"
[ "$MAC_SHA" = "$SPARK_SHA" ] || { echo "FAIL: capsule parity mismatch ($MAC_SHA vs $SPARK_SHA)" >&2; exit 1; }
echo "PARITY_PASS: $MAC_SHA"
ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 "$SPARK_HOST" 'mkdir -p /tmp/holon_stabfid6b_spark && cat > /tmp/holon_stabfid6b_spark/HolonStabfid6bLaw.lean && ~/.elan/bin/lean /tmp/holon_stabfid6b_spark/HolonStabfid6bLaw.lean' < "$ROOT/proofs/HolonStabfid6bLaw.lean"

echo "=== 4. Fail-Closed Publisher, Voice Check, & Tectonic PDF ==="
{ printf 'target a64macos\n'; cat "$ROOT/src/omsci_holon_stabfid6b_publish.om"; } | "$OMC" > "$EXP/omsci_holon_stabfid6b_publish_mac"
chmod +x "$EXP/omsci_holon_stabfid6b_publish_mac"
codesign -s - -f "$EXP/omsci_holon_stabfid6b_publish_mac" >/dev/null 2>&1
{ printf 'TEX '; cat "$ROOT/paper/holon_stabfid6b.omp"; } | "$EXP/omsci_holon_stabfid6b_publish_mac" > "$ROOT/paper/holon_stabfid6b.tex"
{ printf 'ZENO'; cat "$ROOT/paper/holon_stabfid6b.omp"; } | "$EXP/omsci_holon_stabfid6b_publish_mac" > "$ROOT/paper/holon_stabfid6b.zenodo.json"
{ printf 'CFF '; cat "$ROOT/paper/holon_stabfid6b.omp"; } | "$EXP/omsci_holon_stabfid6b_publish_mac" > "$ROOT/paper/holon_stabfid6b.cff"
jq empty "$ROOT/paper/holon_stabfid6b.zenodo.json"
PLURAL="$(grep -oiE '\b(we|our|us|ourselves)\b' "$ROOT/paper/holon_stabfid6b.tex" | wc -l | tr -d ' ')"
[ "$PLURAL" -eq 0 ] || { echo "FAIL: plural pronouns found ($PLURAL)" >&2; exit 1; }
tectonic -X compile "$ROOT/paper/holon_stabfid6b.tex" --outdir "$ROOT/paper" 2>&1 | tee "$EXP/tectonic.log"
OVERFULL="$(grep -c 'Overfull \\hbox' "$EXP/tectonic.log" || true)"
[ "$OVERFULL" -eq 0 ] || { echo "FAIL: OVERFULL_HBOX=$OVERFULL" >&2; exit 1; }

echo "=== 5. Audit Receipt & URL Linter ==="
node "$HOME/workspace/omega-harness/cli/dist/receipt-lint-cli.js" all "$ROOT/receipts/holon_stabfid6b_receipt.md"
echo "HOLON_STABFID6B_GATE: ALL PASS"
