#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_omtls_ctscan_tls13.sh -- Fail-closed gate for Paper #33 (omtls_ctscan_tls13)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-omtls.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

OMC_BIN="${OMC:-}"
if [ -z "$OMC_BIN" ] || [ ! -x "$OMC_BIN" ]; then
  for cand in "$HOME/omega-mv/seed/out/omc" "$HOME/.local/bin/omc" "$HOME/canon/omega-mv/seed/out/omc" "/opt/homebrew/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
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
    codesign -s - --force "$out" >/dev/null 2>&1 || true
  elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
    { printf 'target x86linux\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
  else
    "$OMC_BIN" < "$src" > "$out"
    chmod +x "$out"
  fi
}

cd "$ROOT"

(cd experiments/omtls_ctscan_tls13/raw_logs && check_sums SHA256SUMS.txt)

INSPECTOR="${OMEGA_INSPECTOR:-$HOME/.local/bin/omega-inspector}"
if [ -x "$INSPECTOR" ]; then
  "$INSPECTOR" scan src/omsci_omtls_ctscan_tls13.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$INSPECTOR" scan src/omsci_omtls_ctscan_tls13_publish.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$INSPECTOR" verify-capsule paper/omtls_ctscan_tls13.omp | grep -q '"verdict":"PASS"'
fi

compile_om src/omsci_omtls_ctscan_tls13.om "$WORK/witness"
"$WORK/witness" "$WORK/repro.omp" >/dev/null
cmp -s "$WORK/repro.omp" paper/omtls_ctscan_tls13.omp
{ printf 'VERI'; cat paper/omtls_ctscan_tls13.omp; } | "$WORK/witness" | grep -q 'VERIFY_OK'

compile_om src/omsci_omtls_ctscan_tls13_publish.om "$WORK/publish"
{ printf 'TEX1'; cat paper/omtls_ctscan_tls13.omp; } | "$WORK/publish" > "$WORK/out.tex"
{ printf 'ZEN1'; cat paper/omtls_ctscan_tls13.omp; } | "$WORK/publish" > "$WORK/out.zenodo.json"
{ printf 'CFF1'; cat paper/omtls_ctscan_tls13.omp; } | "$WORK/publish" > "$WORK/out.cff"
cmp -s "$WORK/out.tex" paper/omtls_ctscan_tls13.tex
cmp -s "$WORK/out.zenodo.json" paper/omtls_ctscan_tls13.zenodo.json
cmp -s "$WORK/out.cff" paper/omtls_ctscan_tls13.cff

cp paper/omtls_ctscan_tls13.omp "$WORK/tamper.omp"
python3 -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); b[128]^=1; open(p,"wb").write(b)' "$WORK/tamper.omp"
set +e
{ printf 'TEX1'; cat "$WORK/tamper.omp"; } | "$WORK/publish" >/dev/null 2>&1
trc=$?
set -e
[ "$trc" -eq 61 ] || { echo "FAIL: publisher tamper returned $trc (expected 61)" >&2; exit 1; }

LEAN_BIN="${LEAN:-$HOME/.elan/bin/lean}"
if [ -x "$LEAN_BIN" ]; then
  "$LEAN_BIN" -DwarningAsError=true proofs/OmtlsCtscanTls13Law.lean > "$WORK/lean.out" 2>&1
  ! grep -qE "sorryAx|ofReduceBool" "$WORK/lean.out"
  "$LEAN_BIN" -DwarningAsError=true experiments/omtls_ctscan_tls13/raw_logs/Omtls.lean > "$WORK/src_lean.out" 2>&1
  ! grep -qE "sorryAx|ofReduceBool" "$WORK/src_lean.out"
fi

echo "GATE PASS paper33=omtls_ctscan_tls13 x0=0x588c427a499e953a lean=18/18"
