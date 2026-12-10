#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_omega_exit_2126_proc.sh -- Fail-closed verification gate for Paper #583:
#   Proof-Carrying 2126 Pure-Omega Engineering Process & Closed-Loop Telemetry Routing on omega-exit
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-exit2126.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

OMC_BIN="${OMC:-$HOME/workspace/p2126/bin/omc}"
[ -x "$OMC_BIN" ] || OMC_BIN="$(command -v omc)"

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
(cd experiments/omega_exit_2126_proc/raw_logs && sha256sum -c SHA256SUMS.txt >/dev/null)

# 2. Static scan via omega-inspector (if installed)
if [ -x "$HOME/.local/bin/omega-inspector" ]; then
  "$HOME/.local/bin/omega-inspector" scan src/omsci_omega_exit_2126_proc.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$HOME/.local/bin/omega-inspector" scan src/omsci_omega_exit_2126_proc_publish.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$HOME/.local/bin/omega-inspector" verify-capsule paper/omega_exit_2126_proc.omp | grep -q '"verdict":"PASS"'
fi

# 3. Compile witness & verify bit-exact 672-byte OMSC01 capsule reproduction + runtime guards
compile_om src/omsci_omega_exit_2126_proc.om "$WORK/witness"
"$WORK/witness" >/dev/null
"$WORK/witness" "$WORK/repro.omp"
cmp -s "$WORK/repro.omp" paper/omega_exit_2126_proc.omp

# 4. Compile publisher & verify bit-exact .tex / .zenodo.json / .cff + fail-closed 1-bit tamper rc=61
compile_om src/omsci_omega_exit_2126_proc_publish.om "$WORK/pub"
{ printf 'TEX1'; cat paper/omega_exit_2126_proc.omp; } | "$WORK/pub" > "$WORK/p.tex"
{ printf 'ZEN1'; cat paper/omega_exit_2126_proc.omp; } | "$WORK/pub" > "$WORK/p.zenodo.json"
{ printf 'CFF1'; cat paper/omega_exit_2126_proc.omp; } | "$WORK/pub" > "$WORK/p.cff"
cmp -s "$WORK/p.tex" paper/omega_exit_2126_proc.tex
cmp -s "$WORK/p.zenodo.json" paper/omega_exit_2126_proc.zenodo.json
cmp -s "$WORK/p.cff" paper/omega_exit_2126_proc.cff

python3 -c 'import sys; d=bytearray(open(sys.argv[1],"rb").read()); d[192]^=1; open(sys.argv[2],"wb").write(d)' \
  paper/omega_exit_2126_proc.omp "$WORK/bad.omp"
set +e
{ printf 'TEX1'; cat "$WORK/bad.omp"; } | "$WORK/pub" > "$WORK/bad.out"
trc=$?
set -e
[ "$trc" -eq 61 ] && [ ! -s "$WORK/bad.out" ]

# 5. Lean 4.36.0 zero-warning, zero-sorry check (when lean is present)
if [ -x "$HOME/.elan/bin/lean" ]; then
  "$HOME/.elan/bin/lean" -DwarningAsError=true proofs/OmegaExit2126Proc.lean > "$WORK/lean.out" 2>&1
  ! grep -Eq "sorryAx|ofReduceBool|trustCompiler|warning:|error:" "$WORK/lean.out"
fi

echo "GATE_OMEGA_EXIT_2126_PROC: PASS (capsule=$(sha256sum paper/omega_exit_2126_proc.omp | awk '{print $1}'))"
