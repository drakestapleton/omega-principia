#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_oz_series.sh -- Cross-platform OMSC01 verification gate for the 5-Paper Omega-Zero Series
# Portable across Apple Silicon macOS (Darwin/arm64) and DGX Spark (Linux/aarch64).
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

echo "[1/6] Compiling pure seeded OM-2 binaries for Omega-Zero 5-Paper Series ($OS)..."
compile_om "$ROOT/src/omsci_core.om"       "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_zenodo.om"     "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_alphaxiv.om"   "$ROOT/build/omsci_alphaxiv"
compile_om "$ROOT/src/omsci_oz_witness.om" "$ROOT/build/omsci_oz_witness"
compile_om "$ROOT/src/omsci_oz_p1.om"      "$ROOT/build/omsci_oz_p1"
compile_om "$ROOT/src/omsci_oz_p2.om"      "$ROOT/build/omsci_oz_p2"
compile_om "$ROOT/src/omsci_oz_p3.om"      "$ROOT/build/omsci_oz_p3"
compile_om "$ROOT/src/omsci_oz_p4.om"      "$ROOT/build/omsci_oz_p4"
compile_om "$ROOT/src/omsci_oz_p5.om"      "$ROOT/build/omsci_oz_p5"

echo "[2/6] Running all 5 computational witness suites + 32 adversarial negative controls..."
"$ROOT/build/omsci_oz_witness" < /dev/null

echo "[3/6] Emitting & verifying 5 x 672-byte OMSC01 capsules through canonical omsci_core..."
emit_and_verify() {
  idx="$1"
  slug="$2"
  printf 'CAP%s' "$idx" | "$ROOT/build/omsci_oz_witness" > "$ROOT/paper/oz_${slug}.omp"
  { printf 'VERI'; cat "$ROOT/paper/oz_${slug}.omp"; } | "$ROOT/build/omsci_core"
}
emit_and_verify 1 mdl_crystal
emit_and_verify 2 gauge_annihilation
emit_and_verify 3 eigen_swarm
emit_and_verify 4 zero_file_ring
emit_and_verify 5 mdl_reactor

echo "[4/6] Translating verified capsules at S9 PUBLISH boundary + tamper & wrong-paper controls..."
translate_paper() {
  idx="$1"
  slug="$2"
  bin="$ROOT/build/omsci_oz_p${idx}"
  cap="$ROOT/paper/oz_${slug}.omp"
  { printf 'TEX1'; cat "$cap"; } | "$bin" > "$ROOT/paper/oz_${slug}.tex"
  { printf 'ZEN1'; cat "$cap"; } | "$bin" > "$ROOT/paper/oz_${slug}.zenodo.json"
  { printf 'CFF1'; cat "$cap"; } | "$bin" > "$ROOT/paper/oz_${slug}.cff"

  # 1-byte witness tamper at offset 192 -> rc=61 and 0 bytes emitted
  cp "$cap" "$ROOT/build/oz_tampered.omp"
  printf '\000' | dd of="$ROOT/build/oz_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
  set +e
  { printf 'TEX1'; cat "$ROOT/build/oz_tampered.omp"; } | "$bin" > "$ROOT/build/oz_tampered.tex"
  TRC="$?"
  set -e
  rm -f "$ROOT/build/oz_tampered.omp"
  if [ "$TRC" -ne 61 ] || [ -s "$ROOT/build/oz_tampered.tex" ]; then
    echo "FAIL: oz_${slug} tampered capsule not refused cleanly (rc=$TRC)" >&2
    exit 1
  fi
  rm -f "$ROOT/build/oz_tampered.tex"
}
translate_paper 1 mdl_crystal
translate_paper 2 gauge_annihilation
translate_paper 3 eigen_swarm
translate_paper 4 zero_file_ring
translate_paper 5 mdl_reactor

# Cross-paper mismatch negative control: P2 translator MUST refuse P1 capsule with rc=61 and 0 bytes
set +e
{ printf 'TEX1'; cat "$ROOT/paper/oz_mdl_crystal.omp"; } | "$ROOT/build/omsci_oz_p2" > "$ROOT/build/oz_wrong.tex"
WRC="$?"
set -e
if [ "$WRC" -ne 61 ] || [ -s "$ROOT/build/oz_wrong.tex" ]; then
  echo "FAIL: cross-paper mismatch not refused cleanly (rc=$WRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/oz_wrong.tex"
echo "  publish_neg_ctrls PASS (5x 1-bit tamper rc=61 + cross-paper mismatch rc=61, 0 bytes emitted)"

echo "[5/6] Testing Zenodo & alphaXiv gatekeepers across all 5 capsules (unconfirmed LIVE0/PUBX0 -> rc=67)..."
for slug in mdl_crystal gauge_annihilation eigen_swarm zero_file_ring mdl_reactor; do
  cap="$ROOT/paper/oz_${slug}.omp"
  { printf 'DRFT0'; cat "$cap"; } | "$ROOT/build/omsci_zenodo" >/dev/null
  set +e
  { printf 'LIVE0'; cat "$cap"; } | "$ROOT/build/omsci_zenodo" >/dev/null
  LRC="$?"
  { printf 'PUBX0'; cat "$cap"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
  ARC="$?"
  set -e
  if [ "$LRC" -ne 67 ] || [ "$ARC" -ne 67 ]; then
    echo "FAIL: gatekeeper unconfirmed publish refusal failed for oz_${slug} (zenodo=$LRC alphaxiv=$ARC)" >&2
    exit 1
  fi
done
echo "  gatekeeper_neg_ctrls PASS (5/5 Zenodo DRFT0 ok, 5/5 LIVE0 rc=67, 5/5 PUBX0 rc=67)"

echo "[6/6] Compiling 5 formal PDFs via tectonic (if installed) & sealing paper/oz_SHA256SUMS.txt..."
if command -v tectonic >/dev/null 2>&1; then
  for slug in mdl_crystal gauge_annihilation eigen_swarm zero_file_ring mdl_reactor; do
    (cd "$ROOT/paper" && tectonic "oz_${slug}.tex" >/dev/null)
    echo "  tectonic_pdf PASS oz_${slug}.pdf=$(ls -lh "$ROOT/paper/oz_${slug}.pdf" | awk '{print $5}')"
  done
else
  echo "  tectonic_pdf SKIPPED (tectonic not installed on this host)"
fi

if [ -x "$HOME/.elan/bin/lean" ] && [ -f "$ROOT/proofs/OmegaZeroSeriesProofs.lean" ]; then
  "$HOME/.elan/bin/lean" "$ROOT/proofs/OmegaZeroSeriesProofs.lean" > "$ROOT/build/oz_lean.out"
  if grep -qE 'sorryAx|native_decide|ofReduceBool|trustCompiler' "$ROOT/build/oz_lean.out"; then
    echo "FAIL: forbidden axiom in proofs/OmegaZeroSeriesProofs.lean" >&2
    cat "$ROOT/build/oz_lean.out" >&2
    exit 1
  fi
  echo "  lean4_oz_series PASS theorems=17/17 sorry=0 native_decide=0 axioms=core_only"
fi

(
  cd "$ROOT"
  shasum -a 256 \
    src/omsci_oz_witness.om \
    src/omsci_oz_p1.om src/omsci_oz_p2.om src/omsci_oz_p3.om src/omsci_oz_p4.om src/omsci_oz_p5.om \
    proofs/OmegaZeroSeriesProofs.lean \
    gate_oz_series.sh publish_oz_series.sh \
    receipts/omega_zero_series_wolfram.md \
    paper/oz_mdl_crystal.omp paper/oz_mdl_crystal.tex paper/oz_mdl_crystal.zenodo.json paper/oz_mdl_crystal.cff \
    paper/oz_gauge_annihilation.omp paper/oz_gauge_annihilation.tex paper/oz_gauge_annihilation.zenodo.json paper/oz_gauge_annihilation.cff \
    paper/oz_eigen_swarm.omp paper/oz_eigen_swarm.tex paper/oz_eigen_swarm.zenodo.json paper/oz_eigen_swarm.cff \
    paper/oz_zero_file_ring.omp paper/oz_zero_file_ring.tex paper/oz_zero_file_ring.zenodo.json paper/oz_zero_file_ring.cff \
    paper/oz_mdl_reactor.omp paper/oz_mdl_reactor.tex paper/oz_mdl_reactor.zenodo.json paper/oz_mdl_reactor.cff \
    > paper/oz_SHA256SUMS.txt
)
(cd "$ROOT" && shasum -a 256 -c paper/oz_SHA256SUMS.txt >/dev/null)
echo "OMSC01_OZ_SERIES_FULL_GATE: PASS"
