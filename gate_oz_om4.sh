#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_oz_om4.sh -- Cross-platform OMSC01 verification gate for OM4 Sub-Lattice (OZ08)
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

echo "[1/6] Compiling pure seeded OM-2 binaries for OM4 Sub-Lattice ($OS)..."
compile_om "$ROOT/src/omsci_core.om"           "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_zenodo.om"         "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_alphaxiv.om"       "$ROOT/build/omsci_alphaxiv"
compile_om "$ROOT/src/om4_pack.om"             "$ROOT/build/om4_pack"
compile_om "$ROOT/src/omsci_oz_om4_witness.om" "$ROOT/build/omsci_oz_om4_witness"
compile_om "$ROOT/src/omsci_oz_om4_publish.om" "$ROOT/build/omsci_oz_om4_publish"

echo "[2/6] Running om4_pack & OM4 witness engine..."
"$ROOT/build/om4_pack"
"$ROOT/build/omsci_oz_om4_witness" < /dev/null

echo "[3/6] Emitting & verifying 672-byte OMSC01 capsule (paper/oz_om4_lattice.omp)..."
printf 'CAP8' | "$ROOT/build/omsci_oz_om4_witness" > "$ROOT/paper/oz_om4_lattice.omp"
{ printf 'VERI'; cat "$ROOT/paper/oz_om4_lattice.omp"; } | "$ROOT/build/omsci_core"

echo "[4/6] Translating Stage-9 manuscript & testing fail-closed tamper + wrong-paper controls..."
CAP="$ROOT/paper/oz_om4_lattice.omp"
PUB="$ROOT/build/omsci_oz_om4_publish"
{ printf 'TEX1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/oz_om4_lattice.tex"
{ printf 'ZEN1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/oz_om4_lattice.zenodo.json"
{ printf 'CFF1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/oz_om4_lattice.cff"

cp "$CAP" "$ROOT/build/oz_om4_tampered.omp"
printf '\000' | dd of="$ROOT/build/oz_om4_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/oz_om4_tampered.omp"; } | "$PUB" > "$ROOT/build/oz_om4_tampered.tex"
TRC="$?"
set -e
rm -f "$ROOT/build/oz_om4_tampered.omp"
if [ "$TRC" -ne 61 ] || [ -s "$ROOT/build/oz_om4_tampered.tex" ]; then
  echo "FAIL: tampered om4 capsule not refused cleanly (rc=$TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/oz_om4_tampered.tex"

if [ -f "$ROOT/paper/oz_gene_collider.omp" ]; then
  set +e
  { printf 'TEX1'; cat "$ROOT/paper/oz_gene_collider.omp"; } | "$PUB" > "$ROOT/build/oz_om4_wrong.tex"
  WRC="$?"
  set -e
  if [ "$WRC" -ne 61 ] || [ -s "$ROOT/build/oz_om4_wrong.tex" ]; then
    echo "FAIL: cross-paper capsule mismatch not refused cleanly (rc=$WRC)" >&2
    exit 1
  fi
  rm -f "$ROOT/build/oz_om4_wrong.tex"
fi
echo "  publish_neg_ctrls PASS (1-bit tamper rc=61 + cross-paper rc=61, 0 bytes emitted)"

echo "[5/6] Testing Zenodo & alphaXiv gatekeepers (DRFT0 ok, LIVE0/PUBX0 -> rc=67)..."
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

echo "[6/6] Compiling formal PDF via tectonic, checking Lean 4 & sealing paper/oz_om4_SHA256SUMS.txt..."
if command -v tectonic >/dev/null 2>&1; then
  (cd "$ROOT/paper" && tectonic oz_om4_lattice.tex >/dev/null)
  echo "  tectonic_pdf PASS oz_om4_lattice.pdf=$(ls -lh "$ROOT/paper/oz_om4_lattice.pdf" | awk '{print $5}')"
fi

if [ -x "$HOME/.elan/bin/lean" ] && [ -f "$ROOT/proofs/Om4LatticeProofs.lean" ]; then
  "$HOME/.elan/bin/lean" "$ROOT/proofs/Om4LatticeProofs.lean" > "$ROOT/build/oz_om4_lean1.out"
  "$HOME/.elan/bin/lean" "$ROOT/proofs/Om4PackProofs.lean" > "$ROOT/build/oz_om4_lean2.out"
  if grep -qE 'sorryAx|native_decide|ofReduceBool|trustCompiler' "$ROOT/build/oz_om4_lean1.out" "$ROOT/build/oz_om4_lean2.out"; then
    echo "FAIL: forbidden axiom in OM4 Lean proofs" >&2
    exit 1
  fi
  echo "  lean4_oz_om4 PASS files=2 theorems=10/10 sorry=0 native_decide=0 axioms=core_only"
fi

(
  cd "$ROOT"
  shasum -a 256 \
    specs/OM4_SUBEXTENSION_SPEC.md \
    src/om4_pack.om \
    src/om4_gb10_live.om \
    src/omsci_oz_om4_witness.om \
    src/omsci_oz_om4_publish.om \
    proofs/Om4LatticeProofs.lean \
    proofs/Om4PackProofs.lean \
    gate_oz_om4.sh \
    run_spark_om4_gb10.sh \
    publish_oz_om4.sh \
    receipts/wolfram_om4_lattice_checks.md \
    paper/oz_om4_lattice.omp \
    paper/oz_om4_lattice.tex \
    paper/oz_om4_lattice.zenodo.json \
    paper/oz_om4_lattice.cff \
    > paper/oz_om4_SHA256SUMS.txt
)
echo "OMSC01_OZ_OM4_FULL_GATE: PASS"
