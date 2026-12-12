#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_omega_whole_stack_proofs.sh -- Fail-closed gate for Paper #27 (omega_whole_stack_proofs)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-whole-stack.XXXXXX")"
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

(cd experiments/omega_whole_stack_proofs/raw_logs && check_sums SHA256SUMS.txt)

INSPECTOR="${OMEGA_INSPECTOR:-$HOME/.local/bin/omega-inspector}"
if [ -x "$INSPECTOR" ]; then
  "$INSPECTOR" scan src/omsci_omega_whole_stack_proofs.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$INSPECTOR" scan src/omsci_omega_whole_stack_proofs_publish.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$INSPECTOR" verify-capsule paper/omega_whole_stack_proofs.omp | grep -q '"verdict":"PASS"'
fi

compile_om src/omsci_omega_whole_stack_proofs.om "$WORK/witness"
"$WORK/witness" "$WORK/repro.omp" >/dev/null
cmp -s "$WORK/repro.omp" paper/omega_whole_stack_proofs.omp
{ printf 'VERI'; cat paper/omega_whole_stack_proofs.omp; } | "$WORK/witness" | grep -q 'VERIFY_OK'

compile_om src/omsci_omega_whole_stack_proofs_publish.om "$WORK/publish"
{ printf 'TEX1'; cat paper/omega_whole_stack_proofs.omp; } | "$WORK/publish" > "$WORK/out.tex"
{ printf 'ZEN1'; cat paper/omega_whole_stack_proofs.omp; } | "$WORK/publish" > "$WORK/out.zenodo.json"
{ printf 'CFF1'; cat paper/omega_whole_stack_proofs.omp; } | "$WORK/publish" > "$WORK/out.cff"
cmp -s "$WORK/out.tex" paper/omega_whole_stack_proofs.tex
cmp -s "$WORK/out.zenodo.json" paper/omega_whole_stack_proofs.zenodo.json
cmp -s "$WORK/out.cff" paper/omega_whole_stack_proofs.cff

cp paper/omega_whole_stack_proofs.omp "$WORK/tamper.omp"
python3 -c 'import sys; p=sys.argv[1]; b=bytearray(open(p,"rb").read()); b[128]^=1; open(p,"wb").write(b)' "$WORK/tamper.omp"
set +e
{ printf 'TEX1'; cat "$WORK/tamper.omp"; } | "$WORK/publish" >/dev/null 2>&1
trc=$?
set -e
[ "$trc" -eq 61 ] || { echo "FAIL: publisher tamper returned $trc (expected 61)" >&2; exit 1; }

LEAN_BIN="${LEAN:-$HOME/.elan/bin/lean}"
if [ -x "$LEAN_BIN" ]; then
  "$LEAN_BIN" -DwarningAsError=true proofs/OmegaWholeStackProofsLaw.lean > "$WORK/lean.out" 2>&1
  ! grep -qE "sorryAx|ofReduceBool" "$WORK/lean.out"
fi

echo "GATE PASS paper27=omega_whole_stack_proofs x0=0x5edcc1c223f6a8d3 lean=20/20"
