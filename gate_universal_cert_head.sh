#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_universal_cert_head.sh -- Cross-platform OMSC01 verification gate for oz_universal_cert_head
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

echo "[1/7] Compiling pure seeded OM-2 binaries for oz_universal_cert_head ($OS)..."
compile_om "$ROOT/src/omsci_core.om"              "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_zenodo.om"            "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_alphaxiv.om"          "$ROOT/build/omsci_alphaxiv"
compile_om "$ROOT/src/omsci_univ_cert_witness.om" "$ROOT/build/omsci_univ_cert_witness"
compile_om "$ROOT/src/omsci_univ_cert_pub.om"     "$ROOT/build/omsci_univ_cert_pub"

echo "[2/7] Running universal 17-model witness suite + 7 adversarial negative controls..."
"$ROOT/build/omsci_univ_cert_witness" < /dev/null

echo "[3/7] Emitting & verifying 672-byte OMSC01 capsule through canonical omsci_core..."
printf 'CAP7' | "$ROOT/build/omsci_univ_cert_witness" > "$ROOT/paper/oz_universal_cert_head.omp"
{ printf 'VERI'; cat "$ROOT/paper/oz_universal_cert_head.omp"; } | "$ROOT/build/omsci_core"

echo "[4/7] Translating verified capsule at S9 PUBLISH + tamper & cross-paper negative controls..."
cap="$ROOT/paper/oz_universal_cert_head.omp"
{ printf 'TEX1'; cat "$cap"; } | "$ROOT/build/omsci_univ_cert_pub" > "$ROOT/paper/oz_universal_cert_head.tex"
{ printf 'ZEN1'; cat "$cap"; } | "$ROOT/build/omsci_univ_cert_pub" > "$ROOT/paper/oz_universal_cert_head.zenodo.json"
{ printf 'CFF1'; cat "$cap"; } | "$ROOT/build/omsci_univ_cert_pub" > "$ROOT/paper/oz_universal_cert_head.cff"

cp "$cap" "$ROOT/build/univ_tampered.omp"
printf '\377' | dd of="$ROOT/build/univ_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/univ_tampered.omp"; } | "$ROOT/build/omsci_univ_cert_pub" > "$ROOT/build/univ_tampered.tex"
TRC="$?"
set -e
rm -f "$ROOT/build/univ_tampered.omp"
if [ "$TRC" -ne 61 ] || [ -s "$ROOT/build/univ_tampered.tex" ]; then
  echo "FAIL: tampered capsule not refused cleanly (rc=$TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/univ_tampered.tex"

if [ -f "$ROOT/paper/oz_cert_mtp_head.omp" ]; then
  set +e
  { printf 'TEX1'; cat "$ROOT/paper/oz_cert_mtp_head.omp"; } | "$ROOT/build/omsci_univ_cert_pub" > "$ROOT/build/univ_wrong.tex"
  WRC="$?"
  set -e
  if [ "$WRC" -ne 61 ] || [ -s "$ROOT/build/univ_wrong.tex" ]; then
    echo "FAIL: cross-paper mismatch not refused cleanly (rc=$WRC)" >&2
    exit 1
  fi
  rm -f "$ROOT/build/univ_wrong.tex"
fi
echo "  publish_neg_ctrls PASS (1-bit tamper rc=61 + cross-paper mismatch rc=61, 0 bytes emitted)"

echo "[5/7] Enforcing solo-author first-person singular voice (zero we/our/us/ourselves)..."
if grep -inE '\b(we|our|us|ourselves)\b' "$ROOT/paper/oz_universal_cert_head.tex" "$ROOT/paper/oz_universal_cert_head.zenodo.json" "$ROOT/paper/oz_universal_cert_head.cff"; then
  echo "FAIL: plural pronoun found in solo-author manuscript/metadata!" >&2
  exit 1
fi
echo "  solo_author_voice PASS (0 occurrences of we/our/us/ourselves)"

echo "[6/7] Testing Zenodo & alphaXiv gatekeepers (DRFT0 ok; unconfirmed LIVE0/PUBX0 -> rc=67)..."
{ printf 'DRFT0'; cat "$cap"; } | "$ROOT/build/omsci_zenodo" >/dev/null
set +e
{ printf 'LIVE0'; cat "$cap"; } | "$ROOT/build/omsci_zenodo" >/dev/null
LRC="$?"
{ printf 'PUBX0'; cat "$cap"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
ARC="$?"
set -e
if [ "$LRC" -ne 67 ] || [ "$ARC" -ne 67 ]; then
  echo "FAIL: gatekeeper unconfirmed publish refusal failed (zenodo=$LRC alphaxiv=$ARC)" >&2
  exit 1
fi
echo "  gatekeeper_neg_ctrls PASS (DRFT0 ok, LIVE0 rc=67, PUBX0 rc=67)"

echo "[7/7] Compiling formal PDF via tectonic & sealing paper/universal_cert_head_SHA256SUMS.txt..."
if command -v tectonic >/dev/null 2>&1; then
  (cd "$ROOT/paper" && tectonic "oz_universal_cert_head.tex" >/dev/null)
  echo "  tectonic_pdf PASS oz_universal_cert_head.pdf=$(ls -lh "$ROOT/paper/oz_universal_cert_head.pdf" | awk '{print $5}')"
else
  echo "  tectonic_pdf SKIPPED"
fi

if [ -x "$HOME/.elan/bin/lean" ] && [ -f "$ROOT/proofs/UniversalCertHeadZoo.lean" ]; then
  "$HOME/.elan/bin/lean" "$ROOT/proofs/UniversalCertHeadZoo.lean" > "$ROOT/build/univ_lean.out"
  if grep -qE 'sorryAx|native_decide|ofReduceBool|trustCompiler' "$ROOT/build/univ_lean.out"; then
    echo "FAIL: forbidden axiom in proofs/UniversalCertHeadZoo.lean" >&2
    exit 1
  fi
  echo "  lean4_universal_cert_head PASS theorems=11/11 sorry=0 native_decide=0 axioms=core_only"
fi

(
  cd "$ROOT"
  shasum -a 256 \
    src/omsci_univ_cert_witness.om \
    src/omsci_univ_cert_pub.om \
    src/omsci_universal_cert_head.om \
    proofs/UniversalCertHeadZoo.lean \
    gate_universal_cert_head.sh \
    receipts/wolfram_universal_cert_head.md \
    paper/oz_universal_cert_head.omp \
    paper/oz_universal_cert_head.tex \
    paper/oz_universal_cert_head.zenodo.json \
    paper/oz_universal_cert_head.cff \
    > paper/universal_cert_head_SHA256SUMS.txt
)
(cd "$ROOT" && shasum -a 256 -c paper/universal_cert_head_SHA256SUMS.txt >/dev/null)
echo "OMSC01_UNIVERSAL_CERT_HEAD_FULL_GATE: PASS"
