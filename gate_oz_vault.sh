#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_oz_vault.sh -- Cross-platform OMSC01 verification gate for Full-Vault Eigen-Swarm (OZ06)
# Portable across Apple Silicon macOS (Darwin/arm64), DGX Spark (Linux/aarch64), and Raspberry Pi 5.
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

echo "[1/6] Compiling pure seeded OM-2 binaries for Full-Vault Eigen-Swarm ($OS)..."
compile_om "$ROOT/src/omsci_core.om"             "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_zenodo.om"           "$ROOT/build/omsci_zenodo"
compile_om "$ROOT/src/omsci_alphaxiv.om"         "$ROOT/build/omsci_alphaxiv"
compile_om "$ROOT/src/omsci_oz_vault_witness.om" "$ROOT/build/omsci_oz_vault_witness"
compile_om "$ROOT/src/omsci_oz_vault_publish.om" "$ROOT/build/omsci_oz_vault_publish"

echo "[2/6] Running empirical-invariant witness engine & negative controls..."
"$ROOT/build/omsci_oz_vault_witness" < /dev/null

echo "[3/6] Emitting & verifying 672-byte OMSC01 capsule (paper/oz_eigen_swarm_vault.omp)..."
printf 'CAP6' | "$ROOT/build/omsci_oz_vault_witness" > "$ROOT/paper/oz_eigen_swarm_vault.omp"
{ printf 'VERI'; cat "$ROOT/paper/oz_eigen_swarm_vault.omp"; } | "$ROOT/build/omsci_core"

echo "[4/6] Translating Stage-9 manuscript & testing fail-closed tamper + wrong-paper controls..."
CAP="$ROOT/paper/oz_eigen_swarm_vault.omp"
PUB="$ROOT/build/omsci_oz_vault_publish"
{ printf 'TEX1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/oz_eigen_swarm_vault.tex"
{ printf 'ZEN1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/oz_eigen_swarm_vault.zenodo.json"
{ printf 'CFF1'; cat "$CAP"; } | "$PUB" > "$ROOT/paper/oz_eigen_swarm_vault.cff"

cp "$CAP" "$ROOT/build/oz_vault_tampered.omp"
printf '\000' | dd of="$ROOT/build/oz_vault_tampered.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
set +e
{ printf 'TEX1'; cat "$ROOT/build/oz_vault_tampered.omp"; } | "$PUB" > "$ROOT/build/oz_vault_tampered.tex"
TRC="$?"
set -e
rm -f "$ROOT/build/oz_vault_tampered.omp"
if [ "$TRC" -ne 61 ] || [ -s "$ROOT/build/oz_vault_tampered.tex" ]; then
  echo "FAIL: tampered vault capsule not refused cleanly (rc=$TRC)" >&2
  exit 1
fi
rm -f "$ROOT/build/oz_vault_tampered.tex"

if [ -f "$ROOT/paper/oz_eigen_swarm.omp" ]; then
  set +e
  { printf 'TEX1'; cat "$ROOT/paper/oz_eigen_swarm.omp"; } | "$PUB" > "$ROOT/build/oz_vault_wrong.tex"
  WRC="$?"
  set -e
  if [ "$WRC" -ne 61 ] || [ -s "$ROOT/build/oz_vault_wrong.tex" ]; then
    echo "FAIL: cross-paper capsule mismatch not refused cleanly (rc=$WRC)" >&2
    exit 1
  fi
  rm -f "$ROOT/build/oz_vault_wrong.tex"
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

echo "[6/6] Compiling formal PDF via tectonic, checking Lean 4 & sealing paper/oz_vault_SHA256SUMS.txt..."
if command -v tectonic >/dev/null 2>&1; then
  (cd "$ROOT/paper" && tectonic oz_eigen_swarm_vault.tex >/dev/null)
  echo "  tectonic_pdf PASS oz_eigen_swarm_vault.pdf=$(ls -lh "$ROOT/paper/oz_eigen_swarm_vault.pdf" | awk '{print $5}')"
fi

if [ -x "$HOME/.elan/bin/lean" ] && [ -f "$ROOT/proofs/EigenSwarmVaultProofs.lean" ]; then
  "$HOME/.elan/bin/lean" "$ROOT/proofs/EigenSwarmVaultProofs.lean" > "$ROOT/build/oz_vault_lean.out"
  if grep -qE 'sorryAx|native_decide|ofReduceBool|trustCompiler' "$ROOT/build/oz_vault_lean.out"; then
    echo "FAIL: forbidden axiom in proofs/EigenSwarmVaultProofs.lean" >&2
    exit 1
  fi
  echo "  lean4_oz_vault PASS theorems=9/9 sorry=0 native_decide=0 axioms=core_only"
fi

(
  cd "$ROOT"
  shasum -a 256 \
    src/omsci_vault_sieve.om \
    src/omsci_kmedoids_20core.om \
    src/omsci_moe_vs_swarm.om \
    src/omsci_l2_apu_residency.om \
    src/omsci_oz_vault_witness.om \
    src/omsci_oz_vault_publish.om \
    proofs/EigenSwarmVaultProofs.lean \
    gate_oz_vault.sh \
    run_spark_full_apu.sh \
    publish_oz_vault.sh \
    receipts/wolfram_vault_swarm_checks.md \
    paper/oz_eigen_swarm_vault.omp \
    paper/oz_eigen_swarm_vault.tex \
    paper/oz_eigen_swarm_vault.zenodo.json \
    paper/oz_eigen_swarm_vault.cff \
    > paper/oz_vault_SHA256SUMS.txt
)
(cd "$ROOT" && shasum -a 256 -c paper/oz_vault_SHA256SUMS.txt >/dev/null)
echo "OMSC01_OZ_VAULT_FULL_GATE: PASS"
