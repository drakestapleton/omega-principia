#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate.sh -- End-to-end cross-platform verification gate for OMSC01 (macOS ARM64 & Linux AArch64)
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

echo "[1/6] Compiling pure seeded OM-2 binaries (zero C, zero Python)..."
compile_om "$ROOT/src/omsci_core.om"     "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_publish.om"  "$ROOT/build/omsci_publish"
compile_om "$ROOT/src/omsci_zenodo.om"   "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_alphaxiv.om" "$ROOT/build/omsci_alphaxiv"

echo "[2/6] Running OMSC01 core epistemic engine + 6 adversarial negative controls..."
"$ROOT/build/omsci_core" < /dev/null

echo "[3/6] Emitting & cryptographically verifying 672-byte inaugural.omp capsule..."
printf 'CAPS' | "$ROOT/build/omsci_core" > "$ROOT/paper/inaugural.omp"
{ printf 'VERI'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_core"

echo "[4/6] Translating verified .omp at S9 PUBLISH boundary (paper.tex, .zenodo.json, CITATION.cff)..."
{ printf 'TEX1'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/paper/paper.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/paper/.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/paper/CITATION.cff"

# Negative control on omsci_publish: 1-byte tampered S2 witness (offset 192) must fail with rc=61 and 0 stdout
cp "$ROOT/paper/inaugural.omp" "$ROOT/build/tampered.omp"
printf '\000' | dd of="$ROOT/build/tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/tampered.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/build/tampered.tex"
TRC="$?"
set -e
rm -f "$ROOT/build/tampered.omp"
if [ "$TRC" -ne 61 ] || [ -s "$ROOT/build/tampered.tex" ]; then
  echo "FAIL: tampered capsule was not refused cleanly (rc=$TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/tampered.tex"
echo "  publish_neg_ctrl_tampered_capsule PASS rc=61 bytes_emitted=0"

echo "[5/6] Testing Zenodo & alphaXiv gatekeepers (dry-run + unconfirmed LIVE0/PUBX0 refusal rc=67)..."
"$ROOT/publish_zenodo.sh" --sandbox --dry-run
set +e
{ printf 'LIVE0'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_zenodo" >/dev/null
LRC="$?"
set -e
if [ "$LRC" -ne 67 ]; then
  echo "FAIL: Zenodo LIVE without explicit flag was not refused with rc=67 (got $LRC)" >&2
  exit 1
fi
echo "  zenodo_neg_ctrl_unconfirmed_live PASS rc=67"

"$ROOT/alphaxiv_bridge.sh" publish --publish --dry-run >/dev/null
set +e
{ printf 'PUBX0'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
ARC="$?"
set -e
if [ "$ARC" -ne 67 ]; then
  echo "FAIL: alphaXiv PUBX without explicit flag was not refused with rc=67 (got $ARC)" >&2
  exit 1
fi
echo "  alphaxiv_neg_ctrl_unconfirmed_publish PASS rc=67"

echo "[6/6] Compiling formal PDF via tectonic (if installed) & sealing SHA256SUMS.txt..."
if command -v tectonic >/dev/null 2>&1; then
  (cd "$ROOT/paper" && tectonic paper.tex >/dev/null)
  echo "  tectonic_pdf PASS $(ls -lh "$ROOT/paper/paper.pdf" | awk '{print $5}')"
else
  echo "  tectonic_pdf SKIPPED (tectonic not installed on this host)"
fi

(
  cd "$ROOT"
  shasum -a 256 \
    LICENSE NOTICE \
    src/omsci_core.om src/omsci_publish.om src/omsci_zenodo.om src/omsci_alphaxiv.om \
    proofs/OmsciSoundness.lean \
    gate.sh publish_zenodo.sh alphaxiv_bridge.sh \
    paper/inaugural.omp paper/paper.tex paper/.zenodo.json paper/CITATION.cff \
    > SHA256SUMS.txt
)
shasum -a 256 -c "$ROOT/SHA256SUMS.txt" >/dev/null
echo "OMSC01_FULL_GATE: PASS"
