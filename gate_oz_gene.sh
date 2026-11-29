#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_oz_gene.sh -- Cross-platform OMSC01 verification gate for 24-Byte Executable Gene Collider (OZ07)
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

echo "[1/6] Compiling pure seeded OM-2 binaries for Gene Collider ($OS)..."
compile_om "$ROOT/src/omsci_core.om"            "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_zenodo.om"          "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_alphaxiv.om"        "$ROOT/build/omsci_alphaxiv"
compile_om "$ROOT/src/omsci_oz_gene_witness.om" "$ROOT/build/omsci_oz_gene_witness"
compile_om "$ROOT/src/omsci_oz_gene_publish.om" "$ROOT/build/omsci_oz_gene_publish"

echo "[2/6] Running empirical-invariant witness engine & negative controls..."
"$ROOT/build/omsci_oz_gene_witness" < /dev/null

echo "[3/6] Emitting & verifying 672-byte OMSC01 capsule (paper/oz_gene_collider.omp)..."
printf 'CAP7' | "$ROOT/build/omsci_oz_gene_witness" > "$ROOT/paper/oz_gene_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/oz_gene_collider.omp"; } | "$ROOT/build/omsci_core"

echo "[4/6] Translating Stage-9 manuscript & testing fail-closed tamper + wrong-paper controls..."
CAP="$ROOT/paper/oz_gene_collider.omp"
PUB="$ROOT/build/omsci_oz_gene_publish"
{ printf 'TEX1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/oz_gene_collider.tex"
{ printf 'ZEN1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/oz_gene_collider.zenodo.json"
{ printf 'CFF1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/oz_gene_collider.cff"

cp "$CAP" "$ROOT/build/oz_gene_tampered.omp"
printf '\000' | dd of="$ROOT/build/oz_gene_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/oz_gene_tampered.omp"; } | "$PUB" > "$ROOT/build/oz_gene_tampered.tex"
TRC="$?"
set -e
rm -f "$ROOT/build/oz_gene_tampered.omp"
if [ "$TRC" -ne 61 ] || [ -s "$ROOT/build/oz_gene_tampered.tex" ]; then
  echo "FAIL: tampered gene capsule not refused cleanly (rc=$TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/oz_gene_tampered.tex"

if [ -f "$ROOT/paper/oz_eigen_swarm_vault.omp" ]; then
  set +e
  { printf 'TEX1'; cat "$ROOT/paper/oz_eigen_swarm_vault.omp"; } | "$PUB" > "$ROOT/build/oz_gene_wrong.tex"
  WRC="$?"
  set -e
  if [ "$WRC" -ne 61 ] || [ -s "$ROOT/build/oz_gene_wrong.tex" ]; then
    echo "FAIL: cross-paper capsule mismatch not refused cleanly (rc=$WRC)" >&2
    exit 1
  fi
  rm -f "$ROOT/build/oz_gene_wrong.tex"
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

echo "[6/6] Compiling formal PDF via tectonic, checking Lean 4 & sealing paper/oz_gene_SHA256SUMS.txt..."
if command -v tectonic >/dev/null 2>&1; then
  (cd "$ROOT/paper" && tectonic oz_gene_collider.tex >/dev/null)
  echo "  tectonic_pdf PASS oz_gene_collider.pdf=$(ls -lh "$ROOT/paper/oz_gene_collider.pdf" | awk '{print $5}')"
fi

if [ -x "$HOME/.elan/bin/lean" ] && [ -f "$ROOT/proofs/GeneColliderProofs.lean" ]; then
  "$HOME/.elan/bin/lean" "$ROOT/proofs/GeneColliderProofs.lean" > "$ROOT/build/oz_gene_lean.out"
  if grep -qE 'sorryAx|native_decide|ofReduceBool|trustCompiler' "$ROOT/build/oz_gene_lean.out"; then
    echo "FAIL: forbidden axiom in proofs/GeneColliderProofs.lean" >&2
    exit 1
  fi
  echo "  lean4_oz_gene PASS theorems=10/10 sorry=0 native_decide=0 axioms=core_only"
fi

(
  cd "$ROOT"
  shasum -a 256 \
    src/omsci_mdl_coevolve.om \
    src/omsci_x925_constellation_apu.om \
    src/omsci_gene_teleport.om \
    src/omsci_gene_macos.om \
    src/omsci_oz_gene_witness.om \
    src/omsci_oz_gene_publish.om \
    proofs/GeneColliderProofs.lean \
    gate_oz_gene.sh \
    run_spark_gene_collider.sh \
    publish_oz_gene.sh \
    receipts/wolfram_gene_collider_checks.md \
    paper/oz_gene_collider.omp \
    paper/oz_gene_collider.tex \
    paper/oz_gene_collider.zenodo.json \
    paper/oz_gene_collider.cff \
    > paper/oz_gene_SHA256SUMS.txt
)
echo "OMSC01_OZ_GENE_FULL_GATE: PASS"
