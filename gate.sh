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
compile_om "$ROOT/src/omsci_core.om"             "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_publish.om"          "$ROOT/build/omsci_publish"
compile_om "$ROOT/src/omsci_zenodo.om"           "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_alphaxiv.om"         "$ROOT/build/omsci_alphaxiv"
compile_om "$ROOT/src/omsci_vpvnp_audit.om"      "$ROOT/build/omsci_vpvnp_audit"
compile_om "$ROOT/src/omsci_vpvnp_publish.om"    "$ROOT/build/omsci_vpvnp_publish"
compile_om "$ROOT/src/omsci_collider.om"         "$ROOT/build/omsci_collider"
compile_om "$ROOT/src/omsci_collider_publish.om" "$ROOT/build/omsci_collider_publish"
compile_om "$ROOT/src/omsci_pnp_m7.om"           "$ROOT/build/omsci_pnp_m7"
compile_om "$ROOT/src/omsci_pnp_publish.om"      "$ROOT/build/omsci_pnp_publish"
compile_om "$ROOT/src/omsci_pnp_m8.om"           "$ROOT/build/omsci_pnp_m8"
compile_om "$ROOT/src/omsci_pnp_m8_publish.om"   "$ROOT/build/omsci_pnp_m8_publish"
compile_om "$ROOT/src/omsci_principia.om"        "$ROOT/build/omsci_principia"
compile_om "$ROOT/src/omsci_principia_publish.om" "$ROOT/build/omsci_principia_publish"
if [ "$OS" = "Linux" ]; then
  compile_om "$ROOT/src/omsci_collider_20core.om" "$ROOT/build/omsci_collider_20core"
  compile_om "$ROOT/src/omsci_pnp_m7_20core.om"   "$ROOT/build/omsci_pnp_m7_20core"
  compile_om "$ROOT/src/omsci_pnp_m8_20core.om"   "$ROOT/build/omsci_pnp_m8_20core"
fi

echo "[2/6] Running OMSC01 core epistemic engine + 6 adversarial negative controls..."
"$ROOT/build/omsci_core" < /dev/null

echo "[3/6] Emitting & cryptographically verifying 672-byte inaugural, vpvnp_audit & silicon_collider capsules..."
printf 'CAPS' | "$ROOT/build/omsci_core" > "$ROOT/paper/inaugural.omp"
{ printf 'VERI'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_vpvnp_audit" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_vpvnp_audit" > "$ROOT/paper/vpvnp_audit.omp"
{ printf 'VERI'; cat "$ROOT/paper/vpvnp_audit.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_collider" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_collider" > "$ROOT/paper/silicon_collider.omp"
{ printf 'VERI'; cat "$ROOT/paper/silicon_collider.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pnp_m7" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pnp_m7" > "$ROOT/paper/pnp_witt_frontier.omp"
{ printf 'VERI'; cat "$ROOT/paper/pnp_witt_frontier.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_pnp_m8" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_pnp_m8" > "$ROOT/paper/pnp_quadrillion_cumulant.omp"
{ printf 'VERI'; cat "$ROOT/paper/pnp_quadrillion_cumulant.omp"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_principia" < /dev/null
printf 'CAPS' | "$ROOT/build/omsci_principia" > "$ROOT/paper/omega_principia.omp"
{ printf 'VERI'; cat "$ROOT/paper/omega_principia.omp"; } | "$ROOT/build/omsci_core"

echo "[4/6] Translating verified .omp capsules at S9 PUBLISH boundary..."
{ printf 'TEX1'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/paper/paper.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/paper/.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/inaugural.omp"; } | "$ROOT/build/omsci_publish" > "$ROOT/paper/CITATION.cff"
{ printf 'TEX1'; cat "$ROOT/paper/vpvnp_audit.omp"; } | "$ROOT/build/omsci_vpvnp_publish" > "$ROOT/paper/vpvnp_audit.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/vpvnp_audit.omp"; } | "$ROOT/build/omsci_vpvnp_publish" > "$ROOT/paper/vpvnp_audit.zenodo.json"
{ printf 'TEX1'; cat "$ROOT/paper/silicon_collider.omp"; } | "$ROOT/build/omsci_collider_publish" > "$ROOT/paper/silicon_collider.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/silicon_collider.omp"; } | "$ROOT/build/omsci_collider_publish" > "$ROOT/paper/silicon_collider.zenodo.json"
{ printf 'TEX1'; cat "$ROOT/paper/pnp_witt_frontier.omp"; } | "$ROOT/build/omsci_pnp_publish" > "$ROOT/paper/pnp_witt_frontier.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/pnp_witt_frontier.omp"; } | "$ROOT/build/omsci_pnp_publish" > "$ROOT/paper/pnp_witt_frontier.zenodo.json"
{ printf 'TEX1'; cat "$ROOT/paper/pnp_quadrillion_cumulant.omp"; } | "$ROOT/build/omsci_pnp_m8_publish" > "$ROOT/paper/pnp_quadrillion_cumulant.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/pnp_quadrillion_cumulant.omp"; } | "$ROOT/build/omsci_pnp_m8_publish" > "$ROOT/paper/pnp_quadrillion_cumulant.zenodo.json"
{ printf 'TEX1'; cat "$ROOT/paper/omega_principia.omp"; } | "$ROOT/build/omsci_principia_publish" > "$ROOT/paper/omega_principia.tex"
{ printf 'ZEN1'; cat "$ROOT/paper/omega_principia.omp"; } | "$ROOT/build/omsci_principia_publish" > "$ROOT/paper/omega_principia.zenodo.json"
{ printf 'CFF1'; cat "$ROOT/paper/omega_principia.omp"; } | "$ROOT/build/omsci_principia_publish" > "$ROOT/paper/omega_principia.cff"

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
  (cd "$ROOT/paper" && tectonic paper.tex >/dev/null && tectonic vpvnp_audit.tex >/dev/null && tectonic silicon_collider.tex >/dev/null && tectonic pnp_witt_frontier.tex >/dev/null && tectonic pnp_quadrillion_cumulant.tex >/dev/null && tectonic omega_principia.tex >/dev/null)
  echo "  tectonic_pdf PASS paper.pdf=$(ls -lh "$ROOT/paper/paper.pdf" | awk '{print $5}') vpvnp_audit.pdf=$(ls -lh "$ROOT/paper/vpvnp_audit.pdf" | awk '{print $5}') silicon_collider.pdf=$(ls -lh "$ROOT/paper/silicon_collider.pdf" | awk '{print $5}') pnp_witt_frontier.pdf=$(ls -lh "$ROOT/paper/pnp_witt_frontier.pdf" | awk '{print $5}') pnp_quadrillion_cumulant.pdf=$(ls -lh "$ROOT/paper/pnp_quadrillion_cumulant.pdf" | awk '{print $5}') omega_principia.pdf=$(ls -lh "$ROOT/paper/omega_principia.pdf" | awk '{print $5}')"
else
  echo "  tectonic_pdf SKIPPED (tectonic not installed on this host)"
fi

(
  cd "$ROOT"
  shasum -a 256 \
    LICENSE NOTICE \
    src/omsci_core.om src/omsci_publish.om src/omsci_zenodo.om src/omsci_alphaxiv.om \
    src/omsci_vpvnp_audit.om src/omsci_vpvnp_publish.om \
    src/omsci_collider.om src/omsci_collider_20core.om src/omsci_collider_publish.om \
    src/omsci_pnp_m7.om src/omsci_pnp_m7_20core.om src/omsci_pnp_publish.om \
    src/omsci_pnp_m8.om src/omsci_pnp_m8_20core.om src/omsci_pnp_m8_publish.om \
    src/omsci_principia.om src/omsci_principia_publish.om \
    proofs/OmsciSoundness.lean proofs/VpVnpAuditControls.lean proofs/SiliconCollider.lean proofs/PnpWittBarrier.lean proofs/PnpCumulantObstr.lean proofs/OmegaPrincipia.lean \
    receipts/wolfram_collider_checks.md receipts/wolfram_pnp_frontier_checks.md receipts/wolfram_pnp_m8_cumulant_checks.md receipts/wolfram_omega_principia_checks.md \
    gate.sh publish_zenodo.sh publish_bundle.sh alphaxiv_bridge.sh \
    paper/inaugural.omp paper/paper.tex paper/.zenodo.json paper/CITATION.cff \
    paper/vpvnp_audit.omp paper/vpvnp_audit.tex paper/vpvnp_audit.zenodo.json \
    paper/silicon_collider.omp paper/silicon_collider.tex paper/silicon_collider.zenodo.json \
    paper/pnp_witt_frontier.omp paper/pnp_witt_frontier.tex paper/pnp_witt_frontier.zenodo.json \
    paper/pnp_quadrillion_cumulant.omp paper/pnp_quadrillion_cumulant.tex paper/pnp_quadrillion_cumulant.zenodo.json \
    paper/omega_principia.omp paper/omega_principia.tex paper/omega_principia.zenodo.json paper/omega_principia.cff \
    > SHA256SUMS.txt
)
shasum -a 256 -c "$ROOT/SHA256SUMS.txt" >/dev/null
echo "OMSC01_FULL_GATE: PASS"
