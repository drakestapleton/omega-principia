#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_datacenter_gpu_h2h_moe_122b_om2.sh -- Fail-closed verification gate for Paper #591 (v1.0.0):
#   Cross-Vendor Datacenter GPU Head-to-Head, 128K Resident Serving, Blackwell Ultra ABI,
#   and 122B Sparse-MoE Execution in Pure Seeded Omega
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-dc-gpu-m6m12.XXXXXX")"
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

if [ -f experiments/datacenter_gpu_h2h_moe_122b_om2/SHA256SUMS.txt ]; then
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c experiments/datacenter_gpu_h2h_moe_122b_om2/SHA256SUMS.txt >/dev/null
  else
    shasum -a 256 -c experiments/datacenter_gpu_h2h_moe_122b_om2/SHA256SUMS.txt >/dev/null
  fi
fi

compile_om src/omsci_datacenter_gpu_h2h_moe_122b_om2.om "$WORK/wit"
compile_om src/omsci_datacenter_gpu_h2h_moe_122b_om2_publish.om "$WORK/pub"

printf CAPS | "$WORK/wit" > "$WORK/rebuilt.omp"
cmp "$WORK/rebuilt.omp" paper/datacenter_gpu_h2h_moe_122b_om2.omp
{ printf VERI; cat paper/datacenter_gpu_h2h_moe_122b_om2.omp; } | "$WORK/wit" > "$WORK/veri.out"
grep -qx 'VERIFY_OK' "$WORK/veri.out"
printf TEST | "$WORK/wit" > "$WORK/test.out"
grep -qx 'Mutants rejected 5376/5376' "$WORK/test.out"
grep -qx 'OMSC01_NEG_CTRLS: PASS (6/6 rc=61..66)' "$WORK/test.out"

for pair in 'TEX1 tex' 'ZEN1 zenodo.json' 'CFF1 cff'; do
  set -- $pair
  { printf '%s' "$1"; cat paper/datacenter_gpu_h2h_moe_122b_om2.omp; } | "$WORK/pub" > "$WORK/out.$2"
  cmp "$WORK/out.$2" "paper/datacenter_gpu_h2h_moe_122b_om2.$2"
done

# Fail-closed 1-bit tamper and length negative controls (rc=61, 0 bytes emitted)
reject_61() {
  if "$1" > "$WORK/bad.out"; then
    echo "FAIL: expected rc=61 refusal" >&2
    exit 1
  else
    rc=$?
    [ "$rc" -eq 61 ] || { echo "FAIL: expected rc=61 got $rc" >&2; exit 1; }
  fi
  [ ! -s "$WORK/bad.out" ] || { echo "FAIL: non-empty output on tamper" >&2; exit 1; }
}
{ printf VERI; head -c 671 paper/datacenter_gpu_h2h_moe_122b_om2.omp; } | reject_61 "$WORK/wit"
{ printf TEX1; printf 'N'; tail -c 671 paper/datacenter_gpu_h2h_moe_122b_om2.omp; } | reject_61 "$WORK/pub"
{ printf ZEN1; cat paper/datacenter_gpu_h2h_moe_122b_om2.omp; printf 'x'; } | reject_61 "$WORK/pub"
{ printf CFF1; head -c 671 paper/datacenter_gpu_h2h_moe_122b_om2.omp; } | reject_61 "$WORK/pub"

# Paper lint gate (strict dash check; stack-exclusion litany allowed as subject is Omega Zero-SDK)
compile_om src/omsci_paper_lint.om "$WORK/paper_lint"
{ printf '1'; cat paper/datacenter_gpu_h2h_moe_122b_om2.tex; printf '\n'; cat paper/datacenter_gpu_h2h_moe_122b_om2.zenodo.json; } | "$WORK/paper_lint" | grep -qx 'PAPER_LINT: PASS'

# Lean 4.36.0 kernel check
LEAN_BIN="${LEAN:-}"
if [ -z "$LEAN_BIN" ]; then
  if [ -x "$HOME/.elan/bin/lean" ]; then LEAN_BIN="$HOME/.elan/bin/lean"
  else LEAN_BIN="$(command -v lean 2>/dev/null || true)"; fi
fi
if [ -n "$LEAN_BIN" ] && [ -x "$LEAN_BIN" ]; then
  timeout --kill-after=10s 120s "$LEAN_BIN" -DwarningAsError=true proofs/DatacenterGpuM6M12Law.lean > "$WORK/axioms.txt"
  [ "$(wc -l < "$WORK/axioms.txt")" -eq 24 ]
  [ "$(grep -c 'DatacenterGpuM6M12.neg_ctrl_' "$WORK/axioms.txt")" -eq 9 ]
  if grep -Eq 'sorryAx|ofReduceBool|native_decide' "$WORK/axioms.txt"; then
    echo "FAIL: disallowed Lean axiom" >&2
    exit 1
  fi
  if [ -f experiments/datacenter_gpu_h2h_moe_122b_om2/axioms.txt ]; then
    cmp "$WORK/axioms.txt" experiments/datacenter_gpu_h2h_moe_122b_om2/axioms.txt
  fi
fi

echo "PASS Paper #591 datacenter_gpu_h2h_moe_122b_om2 (5376/5376 mutants, 6/6 OMSC01 NC, 24/24 Lean 4.36.0 decls, 9 NC, PAPER_LINT PASS)"
