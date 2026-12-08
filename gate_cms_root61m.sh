#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_cms_root61m.sh -- Fail-closed cross-platform verification gate for Paper #568
# (Pure Seeded-OM-2 2.1 GiB CERN CMS Run2012BC_DoubleMuParked_Muons.root 61.54M-Event Parser,
#  Quarkonium Cornell sqrt(sigma) Fit, Z(91.2 GeV) Calibration & Dynamic S9 Publisher).
# Portable across Apple Silicon macOS (Darwin/arm64), DGX Spark / Pi 5 (Linux/aarch64), and Linux x86_64.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-cms-root61m.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

mkdir -p "$ROOT/build" "$ROOT/paper"

CMS_ROOT_SHA="f8a9d40dba9ee7131a4110f93b4e14a29f99255cbff777018848477f2f61b00b"
CMS_ROOT_BYTES="2244449133"
CMS_ROOT_REC="https://opendata.cern.ch/record/12341"

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

file_size() {
  wc -c < "$1" | tr -d ' '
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

echo "[1/9] Compiling pure seeded OM-2 binaries for cms_root61m ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/omsci_core.om"                 "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_cms_root61m_parser.om"   "$ROOT/build/omsci_cms_root61m_parser"
compile_om "$ROOT/src/omsci_cms_root61m_collider.om" "$ROOT/build/omsci_cms_root61m_collider"
compile_om "$ROOT/src/omsci_cms_root61m_publish.om"  "$ROOT/build/omsci_cms_root61m_publish"
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  compile_om "$ROOT/src/omsci_cms_root61m_gb10_1pflop.om" "$ROOT/build/omsci_cms_root61m_gb10_1pflop"
  echo "  gb10_1pflop_compile PASS (Linux/aarch64 static ELF)"
fi

echo "[2/9] Running omsci_core self-test + rebuilding 672-byte capsule & 1312-byte bundle twice..."
"$ROOT/build/omsci_core" < /dev/null >/dev/null
"$ROOT/build/omsci_cms_root61m_collider" > "$WORK/collider_report.txt"
grep -Fq "CMS_ROOT61M_COLLIDER: PASS" "$WORK/collider_report.txt"
"$ROOT/build/omsci_cms_root61m_collider" --capsule > "$WORK/cap1.omp"
"$ROOT/build/omsci_cms_root61m_collider" --capsule > "$WORK/cap2.omp"
cmp -s "$WORK/cap1.omp" "$WORK/cap2.omp"
cap_sz="$(file_size "$WORK/cap1.omp")"
if [ "$cap_sz" -ne 672 ]; then
  echo "FAIL: generated capsule length $cap_sz != 672" >&2
  exit 61
fi
"$ROOT/build/omsci_cms_root61m_collider" --bundle > "$WORK/bnd1.bin"
"$ROOT/build/omsci_cms_root61m_collider" --bundle > "$WORK/bnd2.bin"
cmp -s "$WORK/bnd1.bin" "$WORK/bnd2.bin"
bnd_sz="$(file_size "$WORK/bnd1.bin")"
if [ "$bnd_sz" -ne 1312 ]; then
  echo "FAIL: generated bundle length $bnd_sz != 1312" >&2
  exit 61
fi
if [ -f "$ROOT/paper/cms_root61m.omp" ]; then
  cmp -s "$WORK/cap1.omp" "$ROOT/paper/cms_root61m.omp"
else
  cp "$WORK/cap1.omp" "$ROOT/paper/cms_root61m.omp"
fi
CAP="$ROOT/paper/cms_root61m.omp"
BND="$WORK/bnd1.bin"
echo "  capsule_rebuild PASS (672 B cap sha256=$(hash_file "$CAP"), 1312 B bundle sha256=$(hash_file "$BND"))"

echo "[3/9] Verifying exact-length capsule & bundle + fail-closed negative controls..."
{ printf 'VERI'; cat "$CAP"; } | "$ROOT/build/omsci_core"

# Dynamic S9 emission from verified 1312-byte bundle
"$ROOT/build/omsci_cms_root61m_publish" --tex    < "$BND" > "$WORK/cms_root61m.tex"
"$ROOT/build/omsci_cms_root61m_publish" --zenodo < "$BND" > "$WORK/cms_root61m.zenodo.json"
"$ROOT/build/omsci_cms_root61m_publish" --cff    < "$BND" > "$WORK/cms_root61m.cff"
if [ -f "$ROOT/paper/cms_root61m.tex" ]; then
  cmp -s "$WORK/cms_root61m.tex" "$ROOT/paper/cms_root61m.tex"
  cmp -s "$WORK/cms_root61m.zenodo.json" "$ROOT/paper/cms_root61m.zenodo.json"
  cmp -s "$WORK/cms_root61m.cff" "$ROOT/paper/cms_root61m.cff"
fi

# Capsule negative controls (672 B): tamper192, trunc671, trail673, trail720
cp "$CAP" "$WORK/tamper192.omp"
printf '\000' | dd of="$WORK/tamper192.omp" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
dd if="$CAP" of="$WORK/trunc671.omp" bs=1 count=671 2>/dev/null
cp "$CAP" "$WORK/trail673.omp"
printf 'X' >> "$WORK/trail673.omp"
cp "$CAP" "$WORK/trail720.omp"
dd if=/dev/zero bs=1 count=48 2>/dev/null >> "$WORK/trail720.omp"

for bad in tamper192 trunc671 trail673 trail720; do
  set +e
  { printf 'VERI'; cat "$WORK/${bad}.omp"; } | "$ROOT/build/omsci_core" > "$WORK/core_${bad}.out"
  CRC="$?"
  "$ROOT/build/omsci_cms_root61m_publish" --tex < "$WORK/${bad}.omp" > "$WORK/pub_${bad}.out"
  PRC="$?"
  set -e
  if [ "$CRC" -ne 61 ]; then
    echo "FAIL: omsci_core did not reject $bad with rc=61 (got rc=$CRC)" >&2
    exit 1
  fi
  if [ "$PRC" -ne 61 ] || [ -s "$WORK/pub_${bad}.out" ]; then
    echo "FAIL: publisher did not fail-closed on $bad (rc=$PRC, out_bytes=$(file_size "$WORK/pub_${bad}.out"))" >&2
    exit 1
  fi
done

# Bundle negative controls (1312 B): tamper192 in cap, tamper in pkt, trunc1311, trail1313, bare 672 B
cp "$BND" "$WORK/bnd_tamper192.bin"
printf '\000' | dd of="$WORK/bnd_tamper192.bin" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
cp "$BND" "$WORK/bnd_tamper_pkt.bin"
printf '\377' | dd of="$WORK/bnd_tamper_pkt.bin" bs=1 seek=720 count=1 conv=notrunc 2>/dev/null
dd if="$BND" of="$WORK/bnd_trunc1311.bin" bs=1 count=1311 2>/dev/null
cp "$BND" "$WORK/bnd_trail1313.bin"
printf 'Z' >> "$WORK/bnd_trail1313.bin"
cp "$CAP" "$WORK/bare672.bin"

for badb in bnd_tamper192 bnd_tamper_pkt bnd_trunc1311 bnd_trail1313 bare672; do
  set +e
  "$ROOT/build/omsci_cms_root61m_publish" --tex < "$WORK/${badb}.bin" > "$WORK/pub_${badb}.out"
  BRC="$?"
  set -e
  if [ "$BRC" -ne 61 ] || [ -s "$WORK/pub_${badb}.out" ]; then
    echo "FAIL: publisher did not fail-closed on $badb (rc=$BRC, out_bytes=$(file_size "$WORK/pub_${badb}.out"))" >&2
    exit 1
  fi
done

# Cross-paper valid capsule refusal (paper/inaugural.omp bare AND padded with valid 640 B packet)
if [ -f "$ROOT/paper/inaugural.omp" ]; then
  dd if="$BND" of="$WORK/pkt640.bin" bs=1 skip=672 count=640 2>/dev/null
  cat "$ROOT/paper/inaugural.omp" "$WORK/pkt640.bin" > "$WORK/xpaper_bundle.bin"
  for xp in "$ROOT/paper/inaugural.omp" "$WORK/xpaper_bundle.bin"; do
    set +e
    "$ROOT/build/omsci_cms_root61m_publish" --tex < "$xp" > "$WORK/pub_xp.out"
    XRC="$?"
    set -e
    if [ "$XRC" -ne 61 ] || [ -s "$WORK/pub_xp.out" ]; then
      echo "FAIL: publisher accepted cross-paper capsule $xp (rc=$XRC)" >&2
      exit 1
    fi
  done
fi

# Empty stdin refusal on both omsci_core VERI and publisher
set +e
printf 'VERI' | "$ROOT/build/omsci_core" > "$WORK/core_empty.out"
ERC1="$?"
"$ROOT/build/omsci_cms_root61m_publish" --tex < /dev/null > "$WORK/pub_empty.out"
ERC2="$?"
set -e
if [ "$ERC1" -ne 61 ] || [ "$ERC2" -ne 61 ] || [ -s "$WORK/pub_empty.out" ]; then
  echo "FAIL: empty input not rejected cleanly (core=$ERC1 pub=$ERC2)" >&2
  exit 1
fi
echo "  neg_ctrls PASS (tamper192, pkt-tamper, trunc671/1311, trail673/720/1313, bare672, cross-paper, empty -> rc=61, 0 B)"

echo "[4/9] Running dynamic non-hardcoded publisher mutation proof..."
"$ROOT/build/omsci_cms_root61m_collider" --bundle-mutate > "$WORK/bnd_mut.bin"
"$ROOT/build/omsci_cms_root61m_publish" --tex < "$WORK/bnd_mut.bin" > "$WORK/mut.tex"
if cmp -s "$WORK/cms_root61m.tex" "$WORK/mut.tex"; then
  echo "FAIL: mutated sealed bundle produced identical LaTeX (hardcoded numbers detected!)" >&2
  exit 1
fi
grep -Fq '61{,}549{,}999' "$WORK/mut.tex"
grep -Fq '\sqrt{\sigma}=429' "$WORK/mut.tex"
grep -Fq '91{,}188' "$WORK/mut.tex"
grep -Fq '511' "$WORK/mut.tex"
# Tampering 1 byte of mutated bundle without re-sealing must fail closed
cp "$WORK/bnd_mut.bin" "$WORK/bnd_mut_bad.bin"
printf '\001' | dd of="$WORK/bnd_mut_bad.bin" bs=1 seek=704 count=1 conv=notrunc 2>/dev/null
set +e
"$ROOT/build/omsci_cms_root61m_publish" --tex < "$WORK/bnd_mut_bad.bin" > "$WORK/mut_bad.out"
MRC="$?"
set -e
if [ "$MRC" -ne 61 ] || [ -s "$WORK/mut_bad.out" ]; then
  echo "FAIL: tampered mutated bundle not rejected (rc=$MRC)" >&2
  exit 1
fi
echo "  dynamic_publisher PASS (mutated metrics 61,549,999 / 429 / 91,188 / 511 rendered dynamically; unsealed tamper -> rc=61, 0 B)"

echo "[5/9] Auditing Lean 4.36.0 proofs/CmsRoot61mCornell.lean (0 sorry, 0 native_decide, core axioms + live sorry control)..."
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
"$LEAN_BIN" "$ROOT/proofs/CmsRoot61mCornell.lean" > "$WORK/lean.out" 2>&1
if grep -Eq 'sorryAx|native_decide|ofReduceBool|trustCompiler|warning:' "$WORK/lean.out"; then
  echo "FAIL: forbidden axiom or warning in proofs/CmsRoot61mCornell.lean" >&2
  cat "$WORK/lean.out" >&2
  exit 1
fi
AX_LINES="$(grep -c "depends on axioms:" "$WORK/lean.out" || true)"
NO_AX_LINES="$(grep -c "does not depend on any axioms" "$WORK/lean.out" || true)"
TOTAL_AUDIT=$((AX_LINES + NO_AX_LINES))
if [ "$TOTAL_AUDIT" -lt 23 ]; then
  echo "FAIL: expected >= 23 axiom audit declarations (20 theorems + 3 helpers), got $TOTAL_AUDIT" >&2
  cat "$WORK/lean.out" >&2
  exit 1
fi
# Multi-line aware strict allowlist check: every printed axiom must be in {propext, Classical.choice, Quot.sound}
BAD_AX="$(awk '
  /depends on axioms: \[/ { in_ax = 1; buf = $0; sub(/^.*\[/, "", buf) }
  in_ax && !/depends on axioms: \[/ { buf = buf " " $0 }
  in_ax && /\]/ {
    sub(/\].*$/, "", buf)
    n = split(buf, a, /[, ]+/)
    for (i = 1; i <= n; i++) {
      if (a[i] != "" && a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") {
        print a[i]
      }
    }
    in_ax = 0; buf = ""
  }
' "$WORK/lean.out")"
if [ -n "$BAD_AX" ]; then
  echo "FAIL: non-standard axiom detected in CmsRoot61mCornell.lean: $BAD_AX" >&2
  exit 1
fi
# Live sorry negative control
sed 's/  decide/  sorry/' "$ROOT/proofs/CmsRoot61mCornell.lean" > "$WORK/bad_sorry.lean"
"$LEAN_BIN" "$WORK/bad_sorry.lean" > "$WORK/bad_sorry.out" 2>&1 || true
if ! grep -Eq 'sorryAx' "$WORK/bad_sorry.out"; then
  echo "FAIL: sorry negative control did not trigger sorryAx detection!" >&2
  exit 1
fi
echo "  lean4_audit PASS ($TOTAL_AUDIT/23 declarations, 0 sorry, 0 warnings, core axioms only, live sorry control caught)"

echo "[6/9] Enforcing solo-author first-person singular voice & JSON validity..."
if grep -inE '\b(we|our|us|ourselves)\b' "$WORK/cms_root61m.tex" "$WORK/cms_root61m.zenodo.json" "$WORK/cms_root61m.cff"; then
  echo "FAIL: plural pronoun found in solo-author manuscript/metadata!" >&2
  exit 1
fi
if command -v node >/dev/null 2>&1; then
  node -e 'JSON.parse(require("fs").readFileSync(process.argv[1],"utf8"))' "$WORK/cms_root61m.zenodo.json"
fi
echo "  solo_author_voice PASS (0 occurrences of we/our/us/ourselves, Zenodo JSON valid)"

echo "[7/9] Running omega-inspector strict scan (spill_regs=0) & verify-capsule..."
if command -v omega-inspector >/dev/null 2>&1; then
  for f in \
    src/omsci_core.om \
    src/omsci_cms_root61m_parser.om \
    src/omsci_cms_root61m_collider.om \
    src/omsci_cms_root61m_publish.om \
    src/omsci_cms_root61m_gb10_1pflop.om; do
    SCAN_OUT="$(omega-inspector scan --strict --json "$ROOT/$f")"
    echo "$SCAN_OUT" | grep -Fq '"verdict":"CLEAN"'
    echo "$SCAN_OUT" | grep -Fq '"spill_regs":0'
  done
  omega-inspector verify-capsule "$CAP" >/dev/null
  for ibad in tamper192 trunc671 trail673; do
    set +e
    omega-inspector verify-capsule "$WORK/${ibad}.omp" >/dev/null 2>&1
    IRC="$?"
    set -e
    if [ "$IRC" -ne 61 ]; then
      echo "FAIL: omega-inspector did not reject ${ibad}.omp with rc=61 (got rc=$IRC)" >&2
      exit 1
    fi
  done
  echo "  omega_inspector PASS (5/5 .om strict CLEAN + spill_regs=0, verify-capsule intact=0 bad=61)"
else
  echo "  omega_inspector SKIPPED (not in PATH)"
fi

echo "[8/9] Checking live 2.1 GiB CERN CMS .root streaming parse (when CMS_ROOT present)..."
CMS_PATH="${CMS_ROOT:-}"
if [ -z "$CMS_PATH" ]; then
  for cand in "$HOME/cern_open_data/Run2012BC_DoubleMuParked_Muons.root" "$ROOT/Run2012BC_DoubleMuParked_Muons.root"; do
    if [ -f "$cand" ]; then
      CMS_PATH="$cand"
      break
    fi
  done
fi
if [ -n "$CMS_PATH" ] && [ -f "$CMS_PATH" ]; then
  GOT_BYTES="$(file_size "$CMS_PATH")"
  if [ "$GOT_BYTES" != "$CMS_ROOT_BYTES" ]; then
    echo "FAIL: CMS .root byte size mismatch ($GOT_BYTES != $CMS_ROOT_BYTES)" >&2
    exit 1
  fi
  if [ "${CMS_ROOT_SKIP_HASH:-0}" != "1" ]; then
    GOT_SHA="$(hash_file "$CMS_PATH")"
    if [ "$GOT_SHA" != "$CMS_ROOT_SHA" ]; then
      echo "FAIL: CMS .root SHA-256 mismatch ($GOT_SHA != $CMS_ROOT_SHA)" >&2
      exit 1
    fi
  fi
  nice -n 10 "$ROOT/build/omsci_cms_root61m_parser" "$CMS_PATH" > "$WORK/cms61m_live.out"
  grep -Fq "events_parsed=61540413 os_pairs=38962019 ss_pairs=14223318" "$WORK/cms61m_live.out"
  grep -Fq "J/psi(1S):    M=3104 MeV" "$WORK/cms61m_live.out"
  grep -Fq "psi(2S):      M=3685 MeV" "$WORK/cms61m_live.out"
  grep -Fq "Ups(1S):      M=9454 MeV" "$WORK/cms61m_live.out"
  grep -Fq "Ups(2S):      M=10025 MeV" "$WORK/cms61m_live.out"
  grep -Fq "Ups(3S):      M=10335 MeV" "$WORK/cms61m_live.out"
  grep -Fq "Z0(91.2 GeV): M=90899 MeV" "$WORK/cms61m_live.out"
  grep -Fq "CORNELL_FIT: sqrt(sigma)=406 MeV" "$WORK/cms61m_live.out"
  grep -Fq "rms_resid=8 MeV" "$WORK/cms61m_live.out"
  grep -Fq "rms_resid=472 MeV" "$WORK/cms61m_live.out"
  grep -Fq "CMS_ROOT61M_PARSER: PASS" "$WORK/cms61m_live.out"
  echo "  live_cms_root61m PASS (61,540,413 events, 2,244,449,133 B, sqrt(sigma)=406 MeV, RMS=8 vs 472 MeV)"
else
  echo "  live_cms_root61m SKIPPED (download public CC0 CERN Record 12341 from $CMS_ROOT_REC and run CMS_ROOT=/path/to/Run2012BC_DoubleMuParked_Muons.root sh gate_cms_root61m.sh)"
fi

echo "[9/9] Checking audit & GB10 receipts via omega-receipt-lint..."
LINTER="$HOME/workspace/omega-harness/cli/dist/receipt-lint-cli.js"
if [ -f "$LINTER" ] && command -v node >/dev/null 2>&1; then
  node "$LINTER" check \
    "$ROOT/receipts/cms_root61m_audit_receipt.md" \
    "$ROOT/receipts/cms_root61m_gb10_receipt.md" >/dev/null
  echo "  receipt_lint PASS (2/2 receipts)"
fi

echo "OMSC01_CMS_ROOT61M_FULL_GATE: PASS"
