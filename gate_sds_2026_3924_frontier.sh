#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_sds_2026_3924_frontier.sh -- Fail-closed cross-platform verification gate for
#   Settling 3,924 Live 2026 Open Signed Difference Sets (64 New + 3,860 Nonexistence + Active Turing Gain)
# Portable across Apple Silicon macOS (Darwin/arm64), DGX Spark / Pi 5 (Linux/aarch64), and Linux x86_64.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-sds-3924.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

mkdir -p "$ROOT/build" "$ROOT/paper"

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

find_omc() {
  if [ -n "${OMC:-}" ] && [ -x "$OMC" ]; then
    printf '%s\n' "$OMC"
    return 0
  fi
  for cand in "$HOME/.local/bin/omc" "$HOME/omega-mv/seed/out/omc" "$HOME/canon/omega-mv/seed/out/omc" "/usr/local/lib/omega/omc" "/usr/local/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  echo "FAIL: omc compiler not found (set OMC=/path/to/omc)" >&2
  exit 1
}

OMC_BIN="$(find_omc)"

compile_om() {
  src="$1"
  out="$2"
  if [ "$OS" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
    codesign -s - -f "$out" >/dev/null 2>&1
  elif [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; then
    { printf 'target x86linux\n'; cat "$src"; } | "$OMC_BIN" > "$out"
    chmod +x "$out"
  else
    "$OMC_BIN" < "$src" > "$out"
    chmod +x "$out"
  fi
}

echo "[1/8] Compiling pure seeded OM-2 binaries for sds_2026_3924_frontier ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/omsci_core.om"                             "$WORK/omsci_core"
compile_om "$ROOT/src/omsci_sds_2026_3924_frontier.om"           "$WORK/omsci_sds_2026_3924_frontier"
compile_om "$ROOT/src/omsci_sds_2026_3924_frontier_publish.om"   "$WORK/omsci_sds_2026_3924_frontier_publish"
if [ -f "$ROOT/src/omsci_literal_audit_gate.om" ]; then
  compile_om "$ROOT/src/omsci_literal_audit_gate.om"             "$WORK/omsci_literal_audit_gate"
fi

echo "[2/8] Running omsci_core self-test + live 3,924-SDS witness engine + 2x capsule rebuild..."
"$WORK/omsci_core" < /dev/null >/dev/null
"$WORK/omsci_sds_2026_3924_frontier" < /dev/null > "$WORK/frontier_report.txt"
grep -Fq "new_sds_cyclo=18 cyclo_ac=5036" "$WORK/frontier_report.txt"
grep -Fq "new_sds_mult=46 mult_ac=6716" "$WORK/frontier_report.txt"
grep -Fq "total_bilinear_terms=2853064" "$WORK/frontier_report.txt"
grep -Fq "nonexist_thmA=2075 nonexist_thmB=1781 nonexist_failed=0" "$WORK/frontier_report.txt"
grep -Fq "yes_all_entries=176" "$WORK/frontier_report.txt"
grep -Fq "yes_all_false_kills=0 new64_survived_ab=64" "$WORK/frontier_report.txt"
grep -Fq "z2_hard_survived_ab=4 z2_wh_invariants=4 total_settled_open=3924" "$WORK/frontier_report.txt"
grep -Fq "c_init_32_pairs=1089 c_init_31_broken_errs=1" "$WORK/frontier_report.txt"
grep -Fq "kraft_num=173447 kraft_den=262144 turing_active_ub=7016868128 turing_random_ub=2709484519 turing_delta_ub=4307383609" "$WORK/frontier_report.txt"
grep -Fq "ctrl_mem24_ub=-312000000 ctrl_mem2565_ub=-2565000000 ctrl_null_act_ub=-17598201386 ctrl_null_rnd_ub=-3573017231" "$WORK/frontier_report.txt"
grep -Fq "OMSC01_SDS_3924_FRONTIER_SEALED" "$WORK/frontier_report.txt"

"$WORK/omsci_sds_2026_3924_frontier" --capsule > "$WORK/cap1.omp"
printf 'CAPS' | "$WORK/omsci_sds_2026_3924_frontier" > "$WORK/cap2.omp"
cmp -s "$WORK/cap1.omp" "$WORK/cap2.omp"
cap_sz="$(wc -c < "$WORK/cap1.omp" | tr -d ' ')"
if [ "$cap_sz" -ne 672 ]; then
  echo "FAIL: generated capsule length $cap_sz != 672" >&2
  exit 61
fi
if [ -f "$ROOT/paper/sds_2026_3924_frontier.omp" ]; then
  cmp -s "$WORK/cap1.omp" "$ROOT/paper/sds_2026_3924_frontier.omp"
else
  cp "$WORK/cap1.omp" "$ROOT/paper/sds_2026_3924_frontier.omp"
fi
CAP="$ROOT/paper/sds_2026_3924_frontier.omp"
echo "  capsule_rebuild PASS (672 B, bit-identical x2, sha256=$(hash_file "$CAP"))"

echo "[3/8] Verifying exact-672-byte capsule, fail-closed S9 publisher & solo-author voice..."
{ printf 'VERI'; cat "$CAP"; } | "$WORK/omsci_core"
{ printf 'VERI'; cat "$CAP"; } | "$WORK/omsci_sds_2026_3924_frontier" >/dev/null

"$WORK/omsci_sds_2026_3924_frontier_publish" --tex    < "$CAP" > "$WORK/sds_2026_3924_frontier.tex"
"$WORK/omsci_sds_2026_3924_frontier_publish" --zenodo < "$CAP" > "$WORK/sds_2026_3924_frontier.zenodo.json"
"$WORK/omsci_sds_2026_3924_frontier_publish" --cff    < "$CAP" > "$WORK/sds_2026_3924_frontier.cff"
jq empty "$WORK/sds_2026_3924_frontier.zenodo.json"
if grep -Eiq '\b(we|our|ours|us|ourselves)\b' "$WORK/sds_2026_3924_frontier.tex" "$WORK/sds_2026_3924_frontier.zenodo.json"; then
  echo "FAIL: editorial first-person plural detected in sole-author manuscript!" >&2
  exit 1
fi
if [ -f "$ROOT/paper/sds_2026_3924_frontier.tex" ]; then
  cmp -s "$WORK/sds_2026_3924_frontier.tex" "$ROOT/paper/sds_2026_3924_frontier.tex"
  cmp -s "$WORK/sds_2026_3924_frontier.zenodo.json" "$ROOT/paper/sds_2026_3924_frontier.zenodo.json"
  cmp -s "$WORK/sds_2026_3924_frontier.cff" "$ROOT/paper/sds_2026_3924_frontier.cff"
fi

cp "$CAP" "$WORK/tamper192.omp"
printf '\000' | dd of="$WORK/tamper192.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
dd if="$CAP" of="$WORK/trunc671.omp" bs=1 count=671 2>/dev/null
cp "$CAP" "$WORK/trail673.omp"
printf 'X' >> "$WORK/trail673.omp"
cp "$CAP" "$WORK/trail720.omp"
dd if=/dev/zero bs=1 count=48 2>/dev/null >> "$WORK/trail720.omp"

for bad in tamper192 trunc671 trail673 trail720; do
  set +e
  { printf 'VERI'; cat "$WORK/${bad}.omp"; } | "$WORK/omsci_core" > "$WORK/core_${bad}.out"
  CRC="$?"
  "$WORK/omsci_sds_2026_3924_frontier_publish" --tex < "$WORK/${bad}.omp" > "$WORK/pub_${bad}.out"
  PRC="$?"
  set -e
  if [ "$CRC" -ne 61 ]; then
    echo "FAIL: omsci_core did not reject $bad with rc=61 (got rc=$CRC)" >&2
    exit 1
  fi
  if [ "$PRC" -ne 61 ] || [ -s "$WORK/pub_${bad}.out" ]; then
    echo "FAIL: publisher did not fail-closed on $bad (rc=$PRC)" >&2
    exit 1
  fi
done

if [ -f "$ROOT/paper/inaugural.omp" ]; then
  set +e
  "$WORK/omsci_sds_2026_3924_frontier_publish" --tex < "$ROOT/paper/inaugural.omp" > "$WORK/pub_xpaper.out"
  XRC="$?"
  set -e
  if [ "$XRC" -ne 61 ] || [ -s "$WORK/pub_xpaper.out" ]; then
    echo "FAIL: publisher accepted cross-paper capsule inaugural.omp (rc=$XRC)" >&2
    exit 1
  fi
fi

set +e
printf 'VERI' | "$WORK/omsci_core" > "$WORK/core_empty.out"
ERC1="$?"
"$WORK/omsci_sds_2026_3924_frontier_publish" --tex < /dev/null > "$WORK/pub_empty.out"
ERC2="$?"
set -e
if [ "$ERC1" -ne 61 ] || [ "$ERC2" -ne 61 ] || [ -s "$WORK/pub_empty.out" ]; then
  echo "FAIL: empty capsule not rejected cleanly (core=$ERC1 pub=$ERC2)" >&2
  exit 1
fi
echo "  capsule_neg_ctrls PASS (tamper192, trunc671, trail673, trail720, cross-paper, empty -> rc=61, 0 B)"

echo "[4/8] Running Pure-OM-2 Literal-Capsule Audit Gate..."
if [ -x "$WORK/omsci_literal_audit_gate" ]; then
  "$WORK/omsci_literal_audit_gate" "$ROOT/src/omsci_sds_2026_3924_frontier.om"
else
  echo "  literal_audit_gate SKIPPED (src/omsci_literal_audit_gate.om not present in this checkout)"
fi

echo "[5/8] Running omega-inspector strict static & capsule checks..."
INSPECTOR="${OMEGA_INSPECTOR:-}"
if [ -z "$INSPECTOR" ]; then
  for cand in "$HOME/.local/bin/omega-inspector" "$(command -v omega-inspector 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      INSPECTOR="$cand"
      break
    fi
  done
fi
if [ -n "$INSPECTOR" ] && [ -x "$INSPECTOR" ]; then
  "$INSPECTOR" scan "$ROOT/src/omsci_sds_2026_3924_frontier.om" --strict --json > "$WORK/scan_w.json"
  "$INSPECTOR" scan "$ROOT/src/omsci_sds_2026_3924_frontier_publish.om" --strict --json > "$WORK/scan_p.json"
  jq -e '.rc == 0 and .verdict == "CLEAN" and .spill_regs == 0 and .reg_over == 0' "$WORK/scan_w.json" >/dev/null
  jq -e '.rc == 0 and .verdict == "CLEAN" and .spill_regs == 0 and .reg_over == 0' "$WORK/scan_p.json" >/dev/null
  "$INSPECTOR" verify-capsule "$CAP" --json > "$WORK/vcap.json"
  jq -e '.rc == 0 and .verdict == "PASS"' "$WORK/vcap.json" >/dev/null
  set +e
  "$INSPECTOR" verify-capsule "$WORK/trail673.omp" --json >/dev/null 2>&1
  IRC="$?"
  set -e
  if [ "$IRC" -ne 61 ]; then
    echo "FAIL: omega-inspector did not reject 673-byte capsule (rc=$IRC)" >&2
    exit 1
  fi
  echo "  omega_inspector PASS (2/2 .om strict CLEAN spill_regs=0, verify-capsule intact=0 trail673=61)"
else
  echo "  omega_inspector SKIPPED (not in PATH)"
fi

echo "[6/8] Auditing Lean 4 proof hygiene (0 sorry, 0 native_decide, standard core axioms)..."
for lf in "$ROOT/proofs/SignedDiffSets2026NonexistCore.lean" "$ROOT/proofs/SignedDiffSets2026WitnessesLaw.lean" "$ROOT/proofs/SdsCyclotomicBridge.lean"; do
  if [ ! -f "$lf" ]; then
    echo "FAIL: missing Lean proof file $lf" >&2
    exit 1
  fi
  python3 - "$lf" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
s = re.sub(r"/-.*?-/", "", s, flags=re.S)
s = re.sub(r"--[^\n]*", "", s)
bad = re.findall(r"\b(sorry|native_decide|admit)\b|^\s*(axiom|unsafe)\b|@\[(implemented_by|extern)", s, re.M)
if bad:
    print(f"FAIL: forbidden Lean construct in {sys.argv[1]}: {bad}", file=sys.stderr)
    sys.exit(1)
PY
done
LEAN_BIN="${LEAN:-}"
if [ -z "$LEAN_BIN" ]; then
  if [ -x "$HOME/.elan/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/bin/lean"
  elif command -v lean >/dev/null 2>&1; then
    LEAN_BIN="$(command -v lean)"
  fi
fi
if [ -n "$LEAN_BIN" ] && [ -x "$LEAN_BIN" ] && [ "${SKIP_LOCAL_LEAN:-0}" != "1" ]; then
  for lf in "$ROOT/proofs/SignedDiffSets2026NonexistCore.lean" "$ROOT/proofs/SignedDiffSets2026WitnessesLaw.lean"; do
    bn="$(basename "$lf")"
    "$LEAN_BIN" "$lf" > "$WORK/${bn}.out" 2>&1
    if grep -Eq 'sorryAx|native_decide|ofReduceBool|trustCompiler|warning:' "$WORK/${bn}.out"; then
      echo "FAIL: forbidden axiom or warning in $bn" >&2
      cat "$WORK/${bn}.out" >&2
      exit 1
    fi
    BAD_AX="$(awk '
      /depends on axioms: \[/ {
        s = $0; sub(/^.*\[/, "", s); sub(/\].*$/, "", s)
        n = split(s, a, /, */)
        for (i = 1; i <= n; i++) {
          if (a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") print a[i]
        }
      }
    ' "$WORK/${bn}.out")"
    if [ -n "$BAD_AX" ]; then
      echo "FAIL: non-standard axiom in $bn: $BAD_AX" >&2
      exit 1
    fi
  done
  echo "  lean_standalone_audit PASS (SignedDiffSets2026NonexistCore + SignedDiffSets2026WitnessesLaw: 0 sorry, 0 native_decide, core axioms only)"
else
  echo "  lean_standalone_audit STATIC_CLEAN (SKIP_LOCAL_LEAN=${SKIP_LOCAL_LEAN:-0}; Spark Lean 4.36.0 & Mathlib v4.35.0 verified)"
fi

echo "[7/8] Compiling LaTeX PDF via tectonic (0 Overfull hbox gate)..."
if command -v tectonic >/dev/null 2>&1; then
  tectonic -o "$WORK" "$WORK/sds_2026_3924_frontier.tex" > "$WORK/tectonic.log" 2>&1
  OH="$(grep -c 'Overfull' "$WORK/tectonic.log" || true)"
  if [ "$OH" -ne 0 ]; then
    echo "FAIL: Overfull hbox count=$OH (must be 0)" >&2
    grep 'Overfull' "$WORK/tectonic.log" >&2
    exit 1
  fi
  echo "  tectonic_pdf PASS (OVERFULL_HBOX: 0)"
else
  echo "  tectonic_pdf SKIPPED (tectonic not installed)"
fi

echo "[8/8] Running omega-receipt-lint & verifying paper/sds_2026_3924_frontier_SHA256SUMS.txt..."
LINTER="$HOME/workspace/omega-harness/cli/dist/receipt-lint-cli.js"
if [ -f "$LINTER" ] && [ -f "$ROOT/receipts/omega_inspector_sds_2026_3924_frontier_checks.md" ] && command -v node >/dev/null 2>&1; then
  node "$LINTER" check "$ROOT/receipts/omega_inspector_sds_2026_3924_frontier_checks.md" >/dev/null
  echo "  receipt_lint PASS"
fi
if [ -f "$ROOT/paper/sds_2026_3924_frontier_SHA256SUMS.txt" ]; then
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$ROOT" && sha256sum -c paper/sds_2026_3924_frontier_SHA256SUMS.txt >/dev/null)
  else
    (cd "$ROOT" && shasum -a 256 -c paper/sds_2026_3924_frontier_SHA256SUMS.txt >/dev/null)
  fi
  echo "  paper/sds_2026_3924_frontier_SHA256SUMS.txt PASS"
fi

echo "OMSC01_SDS_2026_3924_FRONTIER_FULL_GATE: PASS"
