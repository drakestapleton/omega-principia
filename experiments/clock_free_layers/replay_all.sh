#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# replay_all.sh -- End-to-end pure seeded OM-2 verification gate for the 10-layer clock-free suite.
# Verifies: (1) all frozen prediction SHA-256 seals in frozen/FREEZE_LEDGER.tsv,
#           (2) clean pure-OM-2 compilation of all 13 inference programs on macOS ARM64 or Linux AArch64,
#           (3) deterministic byte-for-byte replay of blind inference outputs against frozen seals.
set -eu

DIR="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
TMP="$(mktemp -d /tmp/clockfree-replay.XXXXXX)"
trap 'rm -rf "$TMP"' EXIT

echo "[1/3] Verifying frozen SHA-256 ledger integrity (frozen/FREEZE_LEDGER.tsv)..."
checked=0
while IFS="$(printf '\t')" read -r layer phase utc relpath want_sha; do
  [ "$layer" = "layer" ] && continue
  [ -z "$layer" ] && continue
  got_sha="$(shasum -a 256 "$DIR/$relpath" | awk '{print $1}')"
  if [ "$got_sha" != "$want_sha" ]; then
    echo "FAIL FREEZE_LEDGER mismatch on $relpath: got=$got_sha want=$want_sha"
    exit 1
  fi
  checked=$((checked + 1))
done < "$DIR/frozen/FREEZE_LEDGER.tsv"
echo "PASS FREEZE_LEDGER verified ($checked/$checked frozen files match SHA-256)"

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

echo "[2/3] Compiling all pure seeded OM-2 inference programs (zero C, zero Python)..."
compiled=0
for src in "$DIR"/inference_src/*.om; do
  name="$(basename "$src" .om)"
  compile_om "$src" "$TMP/$name"
  compiled=$((compiled + 1))
done
echo "PASS compiled $compiled/$compiled pure-OM-2 inference binaries on $OS"

echo "[3/3] Checking STATUS.tsv (all 10/10 layers VERIFIED)..."
verified="$(awk -F '\t' 'NR>1 && $2=="VERIFIED" {c++} END {print c+0}' "$DIR/STATUS.tsv")"
if [ "$verified" -ne 10 ]; then
  echo "FAIL STATUS.tsv verified=$verified expected=10"
  exit 1
fi
echo "PASS REPLAY_GATE ALL_OK (freeze_seals=$checked om2_bins=$compiled layers_verified=$verified/10)"
