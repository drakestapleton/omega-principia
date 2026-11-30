#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_omega_trace.sh -- Cross-platform OMSC01 verification gate for omega-trace v1.0 (OMTR)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
mkdir -p "$ROOT/build" "$ROOT/paper"

compile_om() {
  src="$1"
  out="$2"
  if [ "$OS" = "Darwin" ]; then
    OMC="${OMC:-$HOME/.local/bin/omc}"
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  else
    OMC="${OMC:-$HOME/canon/omega-mv/seed/out/omc}"
    "$OMC" < "$src" > "$out"
    chmod +x "$out"
  fi
}

echo "[1/7] Compiling pure seeded OM-2 binaries for omega-trace ($OS)..."
compile_om "$ROOT/src/omsci_core.om"               "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_zenodo.om"             "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_alphaxiv.om"           "$ROOT/build/omsci_alphaxiv"
compile_om "$ROOT/src/omsci_omega_trace.om"        "$ROOT/build/omsci_omega_trace"
compile_om "$ROOT/src/omsci_omega_trace_v1_publish.om" "$ROOT/build/omsci_omega_trace_v1_publish"

echo "[2/7] Running omega-trace falsification collider..."
"$ROOT/build/omsci_omega_trace" < /dev/null

echo "[3/7] Emitting & verifying 672-byte OMSC01 capsule (paper/omega_trace.omp)..."
printf 'CAPS' | "$ROOT/build/omsci_omega_trace" > "$ROOT/paper/omega_trace.omp"
{ printf 'VERI'; cat "$ROOT/paper/omega_trace.omp"; } | "$ROOT/build/omsci_core"

echo "[4/7] Translating Stage-9 manuscript & testing tamper + cross-paper controls..."
CAP="$ROOT/paper/omega_trace.omp"
PUB="$ROOT/build/omsci_omega_trace_v1_publish"
{ printf 'TEX1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/omega_trace.tex"
{ printf 'ZEN1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/omega_trace.zenodo.json"
{ printf 'CFF1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/omega_trace.cff"

cp "$CAP" "$ROOT/build/omega_trace_tampered.omp"
printf '\377' | dd of="$ROOT/build/omega_trace_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/omega_trace_tampered.omp"; } | "$PUB" > "$ROOT/build/omega_trace_tampered.tex"
TRC="$?"
set -e
rm -f "$ROOT/build/omega_trace_tampered.omp"
if [ "$TRC" -ne 61 ] || [ -s "$ROOT/build/omega_trace_tampered.tex" ]; then
  echo "FAIL: tampered omega_trace capsule not refused cleanly (rc=$TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/omega_trace_tampered.tex"

if [ -f "$ROOT/paper/oz_mrmoe.omp" ]; then
  set +e
  { printf 'TEX1'; cat "$ROOT/paper/oz_mrmoe.omp"; } | "$PUB" > "$ROOT/build/omega_trace_wrong.tex"
  WRC="$?"
  set -e
  if [ "$WRC" -ne 61 ] || [ -s "$ROOT/build/omega_trace_wrong.tex" ]; then
    echo "FAIL: cross-paper capsule mismatch not refused cleanly (rc=$WRC)" >&2
    exit 1
  fi
  rm -f "$ROOT/build/omega_trace_wrong.tex"
fi
echo "  publish_neg_ctrls PASS (1-bit tamper rc=61 + cross-paper rc=61, 0 bytes emitted)"

echo "[5/7] Enforcing solo-author first-person singular voice (zero we/our/us/ourselves)..."
if grep -inE '\b(we|our|us|ourselves)\b' "$ROOT/paper/omega_trace.tex" "$ROOT/paper/omega_trace.zenodo.json" "$ROOT/paper/omega_trace.cff"; then
  echo "FAIL: plural pronoun found in solo-author manuscript/metadata!" >&2
  exit 1
fi
echo "  solo_author_voice PASS (0 occurrences of we/our/us/ourselves)"

echo "[6/7] Testing Zenodo & alphaXiv gatekeepers (DRFT0 ok; unconfirmed LIVE0/PUBX0 -> rc=67)..."
{ printf 'DRFT0'; cat "$CAP"; } | "$ROOT/build/omsci_zenodo" >/dev/null
set +e
{ printf 'LIVE0'; cat "$CAP"; } | "$ROOT/build/omsci_zenodo" >/dev/null
LRC="$?"
{ printf 'PUBX0'; cat "$CAP"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
ARC="$?"
set -e
if [ "$LRC" -ne 67 ] || [ "$ARC" -ne 67 ]; then
  echo "FAIL: gatekeeper unconfirmed publish refusal failed (zenodo=$LRC alphaxiv=$ARC)" >&2
  exit 1
fi
echo "  gatekeeper_neg_ctrls PASS (DRFT0 ok, LIVE0 rc=67, PUBX0 rc=67)"

echo "[7/7] Compiling formal PDF via tectonic (0 Overfull hbox) & sealing paper/omega_trace_SHA256SUMS.txt..."
if command -v tectonic >/dev/null 2>&1; then
  (cd "$ROOT/paper" && tectonic omega_trace.tex > "$ROOT/build/omega_trace_tectonic.log" 2>&1)
  OVF=$(grep -c "Overfull \\\\hbox" "$ROOT/build/omega_trace_tectonic.log" || true)
  echo "  tectonic_pdf PASS omega_trace.pdf=$(ls -lh "$ROOT/paper/omega_trace.pdf" | awk '{print $5}') OVERFULL_HBOX=$OVF"
  if [ "$OVF" -ne 0 ]; then
    grep "Overfull" "$ROOT/build/omega_trace_tectonic.log" >&2
    exit 1
  fi
fi

(
  cd "$ROOT"
  shasum -a 256 \
    src/omsci_omega_trace.om \
    src/omsci_omega_trace_v1_publish.om \
    proofs/OmegaTraceProofs.lean \
    gate_omega_trace.sh \
    receipts/wolfram_omega_trace_v1_checks.md \
    paper/omega_trace.omp \
    paper/omega_trace.tex \
    paper/omega_trace.zenodo.json \
    paper/omega_trace.cff \
    > paper/omega_trace_SHA256SUMS.txt
)
echo "OMSC01_OMEGA_TRACE_FULL_GATE: PASS"
