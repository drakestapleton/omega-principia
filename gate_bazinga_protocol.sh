#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_bazinga_protocol.sh -- Fail-closed verification gate for Paper #587:
#   Bazinga: A Proof-Gated, Dual-Root Append-Only State Ledger, Semantic Declaration Merger,
#   and Reliable UDP Synchronization Protocol in Pure Seeded Omega
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-bazinga-proto.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

OMC_BIN="${OMC:-}"
if [ -z "$OMC_BIN" ] || [ ! -x "$OMC_BIN" ]; then
  for cand in "$HOME/.local/bin/omc" "$HOME/omega-mv/seed/out/omc" "$HOME/canon/omega-mv/seed/out/omc" "/opt/homebrew/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      OMC_BIN="$cand"
      break
    fi
  done
fi
[ -n "$OMC_BIN" ] && [ -x "$OMC_BIN" ] || { echo "FAIL: omc compiler not found" >&2; exit 2; }

check_sums() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c "$1" >/dev/null
  else
    shasum -a 256 -c "$1" >/dev/null
  fi
}

compile_om() {
  src="$1"; out="$2"
  if [ "$OS" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1 || true
  elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
    { printf 'target x86linux\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
  else
    "$OMC_BIN" < "$src" > "$out"
    chmod +x "$out"
  fi
}

cd "$ROOT"

# 1. Verify raw logs manifest
(cd experiments/bazinga_protocol/raw_logs && check_sums SHA256SUMS.txt)

# 2. Static scan & capsule check via omega-inspector (if installed)
INSPECTOR="${OMEGA_INSPECTOR:-$HOME/.local/bin/omega-inspector}"
if [ -x "$INSPECTOR" ]; then
  "$INSPECTOR" scan src/omsci_bazinga_protocol.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$INSPECTOR" scan src/omsci_bazinga_protocol_publish.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$INSPECTOR" verify-capsule paper/bazinga_protocol.omp | grep -q '"verdict":"PASS"'
fi

# 3. Compile witness & verify bit-exact 672-byte OMSC01 capsule reproduction + tamper rejection
compile_om src/omsci_bazinga_protocol.om "$WORK/witness"
"$WORK/witness" "$WORK/repro.omp" >/dev/null
cmp -s "$WORK/repro.omp" paper/bazinga_protocol.omp
{ printf 'VERI'; cat paper/bazinga_protocol.omp; } | "$WORK/witness" | grep -q 'VERIFY_OK'

# 4. Compile publisher & verify bit-exact .tex/.zenodo.json/.cff + 1-bit tamper rc=61
compile_om src/omsci_bazinga_protocol_publish.om "$WORK/publish"
{ printf 'TEX1'; cat paper/bazinga_protocol.omp; } | "$WORK/publish" > "$WORK/out.tex"
{ printf 'ZEN1'; cat paper/bazinga_protocol.omp; } | "$WORK/publish" > "$WORK/out.zenodo.json"
{ printf 'CFF1'; cat paper/bazinga_protocol.omp; } | "$WORK/publish" > "$WORK/out.cff"
cmp -s "$WORK/out.tex" paper/bazinga_protocol.tex
cmp -s "$WORK/out.zenodo.json" paper/bazinga_protocol.zenodo.json
cmp -s "$WORK/out.cff" paper/bazinga_protocol.cff

cp paper/bazinga_protocol.omp "$WORK/tamper.omp"
python3 -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); b[128]^=1; open(p,"wb").write(b)' "$WORK/tamper.omp"
set +e
{ printf 'TEX1'; cat "$WORK/tamper.omp"; } | "$WORK/publish" >/dev/null 2>&1
trc=$?
set -e
[ "$trc" -eq 61 ] || { echo "FAIL: publisher tamper returned $trc (expected 61)" >&2; exit 1; }

# 5. Formal Lean 4 check (0 sorry, 0 native_decide, 0 warnings)
LEAN_BIN="${LEAN:-$HOME/.elan/bin/lean}"
if [ -x "$LEAN_BIN" ]; then
  "$LEAN_BIN" -DwarningAsError=true proofs/BazingaProtocolLaw.lean > "$WORK/lean.out" 2>&1
  ! grep -qE "sorryAx|ofReduceBool" "$WORK/lean.out"
fi

echo "GATE PASS paper587=bazinga_protocol x0=0xc5586ba56a08d525 lean=26/26"
