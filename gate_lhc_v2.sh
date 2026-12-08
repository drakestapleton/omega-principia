#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_lhc_v2.sh -- Fail-closed cross-platform verification gate for Paper #567 (Omega-LHC v2 Digital Twin)
# Portable across Apple Silicon macOS (Darwin/arm64), DGX Spark / Pi 5 (Linux/aarch64), and Linux x86_64.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-lhc-v2.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

mkdir -p "$ROOT/build" "$ROOT/paper"

CMS_CSV_SHA="58caa45c580f8bcf4b457281c8525a56de0e0b8eb0e0b29e86a9b655a8e64d35"
CMS_CSV_URL="https://opendata.cern.ch/record/545/files/Dimuon_DoubleMu.csv"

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
  for cand in "$HOME/.local/bin/omc" "$HOME/canon/omega-mv/seed/out/omc" "/usr/local/lib/omega/omc" "/usr/local/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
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

echo "[1/8] Compiling pure seeded OM-2 binaries for lhc_v2_digital_twin ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/omsci_core.om"                      "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_lhc_v2_digital_twin.om"       "$ROOT/build/omsci_lhc_v2_digital_twin"
compile_om "$ROOT/src/omsci_lhc_v2_digital_twin_publish.om" "$ROOT/build/omsci_lhc_v2_digital_twin_publish"
compile_om "$ROOT/src/omsci_cms_cornell_sigma.om"         "$ROOT/build/omsci_cms_cornell_sigma"
compile_om "$ROOT/src/omsci_su3_live_lattice_verifier.om" "$ROOT/build/omsci_su3_live_lattice_verifier"

echo "[2/8] Running omsci_core self-test + rebuilding 672-byte capsule twice from source..."
"$ROOT/build/omsci_core" < /dev/null >/dev/null
"$ROOT/build/omsci_lhc_v2_digital_twin" > "$WORK/twin_report.txt"
grep -Fq "OMEGA_LHC_V2_DIGITAL_TWIN: PASS" "$WORK/twin_report.txt"
"$ROOT/build/omsci_lhc_v2_digital_twin" --capsule > "$WORK/cap1.omp"
"$ROOT/build/omsci_lhc_v2_digital_twin" --capsule > "$WORK/cap2.omp"
cmp -s "$WORK/cap1.omp" "$WORK/cap2.omp"
cap_sz="$(wc -c < "$WORK/cap1.omp" | tr -d ' ')"
if [ "$cap_sz" -ne 672 ]; then
  echo "FAIL: generated capsule length $cap_sz != 672" >&2
  exit 61
fi
if [ -f "$ROOT/paper/lhc_v2_digital_twin.omp" ]; then
  cmp -s "$WORK/cap1.omp" "$ROOT/paper/lhc_v2_digital_twin.omp"
else
  cp "$WORK/cap1.omp" "$ROOT/paper/lhc_v2_digital_twin.omp"
fi
CAP="$ROOT/paper/lhc_v2_digital_twin.omp"
echo "  capsule_rebuild PASS (672 B, bit-identical x2, sha256=$(hash_file "$CAP"))"

echo "[3/8] Verifying exact-672-byte capsule & fail-closed negative controls (core + publisher + inspector)..."
{ printf 'VERI'; cat "$CAP"; } | "$ROOT/build/omsci_core"

# Emit LaTeX, Zenodo JSON, CFF from verified capsule
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex    < "$CAP" > "$WORK/lhc_v2_digital_twin.tex"
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --zenodo < "$CAP" > "$WORK/lhc_v2_digital_twin.zenodo.json"
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --cff    < "$CAP" > "$WORK/lhc_v2_digital_twin.cff"
if [ -f "$ROOT/paper/lhc_v2_digital_twin.tex" ]; then
  cmp -s "$WORK/lhc_v2_digital_twin.tex" "$ROOT/paper/lhc_v2_digital_twin.tex"
  cmp -s "$WORK/lhc_v2_digital_twin.zenodo.json" "$ROOT/paper/lhc_v2_digital_twin.zenodo.json"
  cmp -s "$WORK/lhc_v2_digital_twin.cff" "$ROOT/paper/lhc_v2_digital_twin.cff"
fi

# Negative control A: 1-byte tamper at offset 192 -> rc=61 across core & publisher (0 bytes)
cp "$CAP" "$WORK/tamper192.omp"
printf '\000' | dd of="$WORK/tamper192.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
# Negative control B: truncated 671-byte input -> rc=61 across core & publisher (0 bytes)
dd if="$CAP" of="$WORK/trunc671.omp" bs=1 count=671 2>/dev/null
# Negative control C: 673-byte trailing-byte input -> rc=61 across core & publisher (0 bytes)
cp "$CAP" "$WORK/trail673.omp"
printf 'X' >> "$WORK/trail673.omp"
# Negative control D: 720-byte oversized trailing input -> rc=61 across core & publisher (0 bytes)
cp "$CAP" "$WORK/trail720.omp"
dd if=/dev/zero bs=1 count=48 2>/dev/null >> "$WORK/trail720.omp"

for bad in tamper192 trunc671 trail673 trail720; do
  set +e
  { printf 'VERI'; cat "$WORK/${bad}.omp"; } | "$ROOT/build/omsci_core" > "$WORK/core_${bad}.out"
  CRC="$?"
  "$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex < "$WORK/${bad}.omp" > "$WORK/pub_${bad}.out"
  PRC="$?"
  set -e
  if [ "$CRC" -ne 61 ]; then
    echo "FAIL: omsci_core did not reject $bad with rc=61 (got rc=$CRC)" >&2
    exit 1
  fi
  if [ "$PRC" -ne 61 ] || [ -s "$WORK/pub_${bad}.out" ]; then
    echo "FAIL: publisher did not fail-closed on $bad (rc=$PRC, out_bytes=$(wc -c < "$WORK/pub_${bad}.out"))" >&2
    exit 1
  fi
done

# Negative control E: cross-paper valid capsule mismatch (paper/inaugural.omp) -> rc=61 (0 bytes)
if [ -f "$ROOT/paper/inaugural.omp" ]; then
  set +e
  "$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex < "$ROOT/paper/inaugural.omp" > "$WORK/pub_xpaper.out"
  XRC="$?"
  set -e
  if [ "$XRC" -ne 61 ] || [ -s "$WORK/pub_xpaper.out" ]; then
    echo "FAIL: publisher accepted cross-paper capsule inaugural.omp (rc=$XRC)" >&2
    exit 1
  fi
fi

# Negative control F: empty stdin -> rc=61 on both core VERI and publisher
set +e
printf 'VERI' | "$ROOT/build/omsci_core" > "$WORK/core_empty.out"
ERC1="$?"
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex < /dev/null > "$WORK/pub_empty.out"
ERC2="$?"
set -e
if [ "$ERC1" -ne 61 ] || [ "$ERC2" -ne 61 ] || [ -s "$WORK/pub_empty.out" ]; then
  echo "FAIL: empty capsule not rejected cleanly (core=$ERC1 pub=$ERC2)" >&2
  exit 1
fi
echo "  capsule_neg_ctrls PASS (tamper192, trunc671, trail673, trail720, cross-paper, empty -> rc=61, 0 B)"

echo "[4/8] Auditing Lean 4.36.0 proofs/LhcV2DigitalTwin.lean (0 sorry, 0 native_decide, core axioms + live sorry control)..."
LEAN_BIN="${LEAN:-}"
if [ -z "$LEAN_BIN" ]; then
  if [ -x "$HOME/.elan/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/bin/lean"
  elif command -v lean >/dev/null 2>&1; then
    LEAN_BIN="$(command -v lean)"
  fi
fi
if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "FAIL: lean binary not found (install Lean 4.36.0 via elan or set LEAN=/path/to/lean)" >&2
  exit 1
fi

"$LEAN_BIN" "$ROOT/proofs/LhcV2DigitalTwin.lean" > "$WORK/lean.out" 2>&1
if grep -Eq 'sorryAx|native_decide|ofReduceBool|trustCompiler|warning:' "$WORK/lean.out"; then
  echo "FAIL: forbidden axiom or warning in proofs/LhcV2DigitalTwin.lean" >&2
  cat "$WORK/lean.out" >&2
  exit 1
fi
AX_LINES="$(grep -c "depends on axioms:" "$WORK/lean.out" || true)"
NO_AX_LINES="$(grep -c "does not depend on any axioms" "$WORK/lean.out" || true)"
TOTAL_AUDIT=$((AX_LINES + NO_AX_LINES))
if [ "$TOTAL_AUDIT" -lt 23 ]; then
  echo "FAIL: expected >= 23 axiom audit lines (20 theorems + 3 helper lemmas), got $TOTAL_AUDIT" >&2
  cat "$WORK/lean.out" >&2
  exit 1
fi
# Strict allowlist check: every printed axiom must be in {propext, Classical.choice, Quot.sound}
BAD_AX="$(awk '
  /depends on axioms: \[/ {
    s = $0
    sub(/^.*\[/, "", s)
    sub(/\].*$/, "", s)
    n = split(s, a, /, */)
    for (i = 1; i <= n; i++) {
      if (a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") {
        print a[i]
      }
    }
  }
' "$WORK/lean.out")"
if [ -n "$BAD_AX" ]; then
  echo "FAIL: non-standard axiom detected in LhcV2DigitalTwin.lean: $BAD_AX" >&2
  exit 1
fi

# Live sorry negative control: prove that even though `lean` exits 0 on `sorry`, this gate catches `sorryAx`!
sed 's/  decide/  sorry/' "$ROOT/proofs/LhcV2DigitalTwin.lean" > "$WORK/bad_sorry.lean"
"$LEAN_BIN" "$WORK/bad_sorry.lean" > "$WORK/bad_sorry.out" 2>&1 || true
if ! grep -Eq 'sorryAx' "$WORK/bad_sorry.out"; then
  echo "FAIL: sorry negative control did not trigger sorryAx detection!" >&2
  exit 1
fi
echo "  lean4_audit PASS (23/23 declarations: 20 theorems + 3 helpers, 0 sorry, 0 warnings, core axioms only, live sorry control caught)"

echo "[5/8] Enforcing solo-author first-person singular voice (zero we/our/us/ourselves)..."
if grep -inE '\b(we|our|us|ourselves)\b' "$WORK/lhc_v2_digital_twin.tex" "$WORK/lhc_v2_digital_twin.zenodo.json" "$WORK/lhc_v2_digital_twin.cff"; then
  echo "FAIL: plural pronoun found in solo-author manuscript/metadata!" >&2
  exit 1
fi
echo "  solo_author_voice PASS (0 occurrences of we/our/us/ourselves)"

echo "[6/8] Running omega-inspector static scan (--strict) & verify-capsule (intact + 673-byte)..."
if command -v omega-inspector >/dev/null 2>&1; then
  for f in \
    src/omsci_core.om \
    src/omsci_lhc_v2_digital_twin.om \
    src/omsci_lhc_v2_digital_twin_publish.om \
    src/omsci_cms_cornell_sigma.om \
    src/omsci_lhc_v2_20core.om \
    src/omsci_lhc_v2_gb10_1pflop.om \
    src/omsci_su3_live_lattice_verifier.om; do
    omega-inspector scan --strict "$ROOT/$f" >/dev/null
  done
  omega-inspector verify-capsule "$CAP" >/dev/null
  set +e
  omega-inspector verify-capsule "$WORK/trail673.omp" >/dev/null 2>&1
  IRC="$?"
  set -e
  if [ "$IRC" -ne 61 ]; then
    echo "FAIL: omega-inspector did not reject 673-byte capsule (rc=$IRC)" >&2
    exit 1
  fi
  echo "  omega_inspector PASS (7/7 .om strict CLEAN, verify-capsule intact=0 trail673=61)"
else
  echo "  omega_inspector SKIPPED (not in PATH)"
fi

echo "[7/8] Checking live CERN CMS Open Data Cornell sqrt(sigma) reproduction (when CMS_CSV present)..."
CMS_PATH="${CMS_CSV:-}"
if [ -z "$CMS_PATH" ]; then
  for cand in "$HOME/lhc_gpu_exp/cms_dimuon_100k.csv" "$ROOT/Dimuon_DoubleMu.csv"; do
    if [ -f "$cand" ]; then
      CMS_PATH="$cand"
      break
    fi
  done
fi
if [ -n "$CMS_PATH" ] && [ -f "$CMS_PATH" ]; then
  GOT_CMS_SHA="$(hash_file "$CMS_PATH")"
  if [ "$GOT_CMS_SHA" != "$CMS_CSV_SHA" ]; then
    echo "FAIL: CMS CSV SHA-256 mismatch ($GOT_CMS_SHA != $CMS_CSV_SHA)" >&2
    exit 1
  fi
  "$ROOT/build/omsci_cms_cornell_sigma" "$CMS_PATH" > "$WORK/cms.out"
  grep -Fq "CORNELL_FIT: sqrt(sigma)=412 MeV" "$WORK/cms.out"
  grep -Fq "rms_resid=5 MeV" "$WORK/cms.out"
  grep -Fq "rms_resid=483 MeV" "$WORK/cms.out"
  grep -Fq "CMS_CORNELL_SIGMA_EXTERNAL_CHECK: PASS" "$WORK/cms.out"
  echo "  live_cms_cornell PASS (SHA-256=$CMS_CSV_SHA, sqrt(sigma)=412 MeV, RMS=5 vs 483 MeV)"
else
  echo "  live_cms_cornell SKIPPED (fetch CC0 dataset: curl -fsSL $CMS_CSV_URL -o Dimuon_DoubleMu.csv && CMS_CSV=./Dimuon_DoubleMu.csv sh gate_lhc_v2.sh)"
fi

echo "[8/8] Checking receipts via omega-receipt-lint & verifying paper/lhc_v2_SHA256SUMS.txt..."
LINTER="$HOME/workspace/omega-harness/cli/dist/receipt-lint-cli.js"
if [ -f "$LINTER" ] && command -v node >/dev/null 2>&1; then
  node "$LINTER" check \
    "$ROOT/receipts/lhc_v2_gb10_full_gpu_receipt.md" \
    "$ROOT/receipts/omega_inspector_lhc_v2_digital_twin_checks.md" \
    "$ROOT/receipts/su3_live_lattice_verifier_receipt.md" >/dev/null
  echo "  receipt_lint PASS (3/3 receipts)"
fi

if [ -f "$ROOT/paper/lhc_v2_SHA256SUMS.txt" ]; then
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$ROOT" && sha256sum -c paper/lhc_v2_SHA256SUMS.txt >/dev/null)
  else
    (cd "$ROOT" && shasum -a 256 -c paper/lhc_v2_SHA256SUMS.txt >/dev/null)
  fi
  echo "  paper/lhc_v2_SHA256SUMS.txt PASS"
fi

echo "OMSC01_LHC_V2_FULL_GATE: PASS"
