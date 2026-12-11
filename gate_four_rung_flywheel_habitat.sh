#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_four_rung_flywheel_habitat.sh -- Fail-closed verification gate for Paper #584:
#   The Four-Rung Closed-Loop Machine-Native Habitat: Live GB10 RLVR/SFT Breakthrough,
#   Cross-ISA OMBN01 Bounties, Bare-Metal OMAP01.EFI, and Deterministic ECP5-85F Silicon
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-4rung.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

OMC_BIN="${OMC:-$HOME/.local/bin/omc}"
[ -x "$OMC_BIN" ] || OMC_BIN="$(command -v omc)"

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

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
(cd experiments/four_rung_flywheel_habitat/raw_logs && check_sums SHA256SUMS.txt)

# 2. Static scan & capsule check via omega-inspector (if installed)
if [ -x "$HOME/.local/bin/omega-inspector" ]; then
  "$HOME/.local/bin/omega-inspector" scan src/omsci_four_rung_flywheel_habitat.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$HOME/.local/bin/omega-inspector" scan src/omsci_four_rung_flywheel_habitat_publish.om --strict --json | grep -q '"verdict":"CLEAN"'
  "$HOME/.local/bin/omega-inspector" verify-capsule paper/four_rung_flywheel_habitat.omp | grep -q '"verdict":"PASS"'
fi

# 3. Compile witness & verify bit-exact 672-byte OMSC01 capsule reproduction + runtime guards
compile_om src/omsci_four_rung_flywheel_habitat.om "$WORK/witness"
"$WORK/witness" </dev/null >/dev/null
"$WORK/witness" "$WORK/repro.omp"
cmp -s "$WORK/repro.omp" paper/four_rung_flywheel_habitat.omp
{ printf 'VERI'; cat paper/four_rung_flywheel_habitat.omp; } | "$WORK/witness" | grep -q 'VERIFY_OK'

# 3b. Bundle corruption negative controls (every forged metric must trap rc=108)
BUNDLE="experiments/four_rung_flywheel_habitat/raw_logs/four_rung_flywheel_habitat_live_bundle.txt"
for pat in \
  's/collisions=0/collisions=1/' \
  's/xid_delta=0/xid_delta=1/' \
  's/forged_credit=0/forged_credit=1/' \
  's/unsafe_mmio_writes=0/unsafe_mmio_writes=1/' \
  's/illegal_grants=0/illegal_grants=1/' \
  's/stage1_eq_stage2=1/stage1_eq_stage2=0/' \
  's/mixed_fails=0/mixed_fails=1/' \
  's/propext/sorryAx/'; do
  sed "$pat" "$BUNDLE" > "$WORK/bad_bundle.txt"
  set +e
  "$WORK/witness" --in "$WORK/bad_bundle.txt" >/dev/null 2>&1
  brc=$?
  set -e
  [ "$brc" -eq 108 ] || { echo "FAIL: bundle negative control ($pat) returned rc=$brc (expected 108)" >&2; exit 1; }
done

# 4. Compile publisher & verify bit-exact .tex / .zenodo.json / .cff + fail-closed 1-bit tamper rc=61
compile_om src/omsci_four_rung_flywheel_habitat_publish.om "$WORK/pub"
{ printf 'TEX1'; cat paper/four_rung_flywheel_habitat.omp; } | "$WORK/pub" > "$WORK/p.tex"
{ printf 'ZEN1'; cat paper/four_rung_flywheel_habitat.omp; } | "$WORK/pub" > "$WORK/p.zenodo.json"
{ printf 'CFF1'; cat paper/four_rung_flywheel_habitat.omp; } | "$WORK/pub" > "$WORK/p.cff"
cmp -s "$WORK/p.tex" paper/four_rung_flywheel_habitat.tex
cmp -s "$WORK/p.zenodo.json" paper/four_rung_flywheel_habitat.zenodo.json
cmp -s "$WORK/p.cff" paper/four_rung_flywheel_habitat.cff

# Pure-POSIX 1-bit flip at byte 192 (zero Python)
b192="$(od -An -tu1 -j 192 -N 1 paper/four_rung_flywheel_habitat.omp | awk '{print $1}')"
f192=$((b192 ^ 1))
{
  dd if=paper/four_rung_flywheel_habitat.omp bs=1 count=192 2>/dev/null
  printf "\\$(printf '%03o' "$f192")"
  dd if=paper/four_rung_flywheel_habitat.omp bs=1 skip=193 2>/dev/null
} > "$WORK/bad.omp"
set +e
{ printf 'TEX1'; cat "$WORK/bad.omp"; } | "$WORK/pub" > "$WORK/bad.out"
trc=$?
set -e
[ "$trc" -eq 61 ] && [ ! -s "$WORK/bad.out" ]

# 5. Lean 4 zero-warning, zero-sorry, zero-native_decide check (when lean is present)
if [ -x "$HOME/.elan/bin/lean" ]; then
  "$HOME/.elan/bin/lean" -DwarningAsError=true proofs/FourRungFlywheelHabitatLaw.lean > "$WORK/lean.out" 2>&1
  ! grep -Eq "sorryAx|ofReduceBool|trustCompiler|warning:|error:" "$WORK/lean.out"
fi

echo "GATE_FOUR_RUNG_FLYWHEEL_HABITAT: PASS (capsule=$(hash_file paper/four_rung_flywheel_habitat.omp))"
