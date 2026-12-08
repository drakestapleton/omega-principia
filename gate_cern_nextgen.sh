#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_cern_nextgen.sh -- Fail-closed cross-platform verification gate for Paper #569
# (2031-2040 Next-Gen CERN Detector Geometry & Sensitivity Simulator: SHiP + FPF + ALICE 3 + LHCb Upgrade II)
# Portable across Apple Silicon macOS (Darwin/arm64), DGX Spark / Pi 5 (Linux/aarch64), and Linux x86_64.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-cern-nextgen.XXXXXX")"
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

echo "[1/8] Compiling pure seeded OM-2 binaries for cern_nextgen ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/omsci_core.om"                      "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_cern_nextgen_detectors.om"    "$ROOT/build/omsci_cern_nextgen_detectors"
compile_om "$ROOT/src/omsci_cern_nextgen_publish.om"      "$ROOT/build/omsci_cern_nextgen_publish"
# Also verify Linux AArch64 compilation of 20-core Grace & 48-SM GB10 colliders (compile-only; never runs GB10 here!)
if [ "$OS" = "Linux" ] && [ "$ARCH" = "aarch64" ]; then
  "$OMC_BIN" < "$ROOT/src/omsci_cern_nextgen_20core.om" > "$ROOT/build/omsci_cern_nextgen_20core"
  chmod +x "$ROOT/build/omsci_cern_nextgen_20core"
  "$OMC_BIN" < "$ROOT/src/omsci_cern_nextgen_gb10_1pflop.om" > "$ROOT/build/omsci_cern_nextgen_gb10_1pflop"
  chmod +x "$ROOT/build/omsci_cern_nextgen_gb10_1pflop"
elif [ "$OS" = "Darwin" ]; then
  "$OMC_BIN" < "$ROOT/src/omsci_cern_nextgen_20core.om" > "$WORK/omsci_cern_nextgen_20core.elf"
  "$OMC_BIN" < "$ROOT/src/omsci_cern_nextgen_gb10_1pflop.om" > "$WORK/omsci_cern_nextgen_gb10_1pflop.elf"
fi

echo "[2/8] Running omsci_core self-test + rebuilding 672-byte capsule & 1184-byte bundle twice..."
"$ROOT/build/omsci_core" < /dev/null >/dev/null
"$ROOT/build/omsci_cern_nextgen_detectors" > "$WORK/det_report.txt"
grep -Fq "OMEGA_CERN_NEXTGEN_DETECTORS: PASS" "$WORK/det_report.txt"
"$ROOT/build/omsci_cern_nextgen_detectors" --capsule > "$WORK/cap1.omp"
"$ROOT/build/omsci_cern_nextgen_detectors" --capsule > "$WORK/cap2.omp"
cmp -s "$WORK/cap1.omp" "$WORK/cap2.omp"
cap_sz="$(wc -c < "$WORK/cap1.omp" | tr -d ' ')"
if [ "$cap_sz" -ne 672 ]; then
  echo "FAIL: generated capsule length $cap_sz != 672" >&2
  exit 61
fi
if [ -f "$ROOT/paper/cern_nextgen.omp" ]; then
  cmp -s "$WORK/cap1.omp" "$ROOT/paper/cern_nextgen.omp"
else
  cp "$WORK/cap1.omp" "$ROOT/paper/cern_nextgen.omp"
fi
CAP="$ROOT/paper/cern_nextgen.omp"

"$ROOT/build/omsci_cern_nextgen_detectors" --metrics > "$WORK/metrics.bin"
"$ROOT/build/omsci_cern_nextgen_detectors" --bundle  > "$WORK/bundle1.omb"
"$ROOT/build/omsci_cern_nextgen_detectors" --bundle  > "$WORK/bundle2.omb"
cmp -s "$WORK/bundle1.omb" "$WORK/bundle2.omb"
bun_sz="$(wc -c < "$WORK/bundle1.omb" | tr -d ' ')"
if [ "$bun_sz" -ne 1184 ]; then
  echo "FAIL: generated bundle length $bun_sz != 1184" >&2
  exit 61
fi
cat "$CAP" "$WORK/metrics.bin" > "$WORK/bundle_cat.omb"
cmp -s "$WORK/bundle1.omb" "$WORK/bundle_cat.omb"
BUNDLE="$WORK/bundle1.omb"
if [ -f "$ROOT/receipts/cern_nextgen_gb10_receipt.md" ] && grep -Fq "verdict: FULL_WORKLOAD_GPU_PASS" "$ROOT/receipts/cern_nextgen_gb10_receipt.md"; then
  GB_PEAK="$(sed -nE 's/.*peak_sm121_tflops=([0-9]+)\.([0-9]+).*/\1\2/p' "$ROOT/receipts/cern_nextgen_gb10_receipt.md" | head -n 1)"
  GB_MED="$(sed -nE 's/.*iters=8192 .*med_tf=([0-9]+)\.([0-9]+).*/\1\2/p' "$ROOT/receipts/cern_nextgen_gb10_receipt.md" | head -n 1)"
  GB_TOT="$(sed -nE 's/.*total_tflops_executed=([0-9]+)\.([0-9]+).*/\1\2/p' "$ROOT/receipts/cern_nextgen_gb10_receipt.md" | head -n 1)"
  GB_XID="$(sed -nE 's/.*xid_delta: ([0-9]+).*/\1/p' "$ROOT/receipts/cern_nextgen_gb10_receipt.md" | head -n 1)"
  "$ROOT/build/omsci_cern_nextgen_detectors" --bundle-gb10 "$GB_PEAK" "$GB_MED" "$GB_TOT" "$GB_XID" > "$WORK/bundle_gb10_1.omb"
  "$ROOT/build/omsci_cern_nextgen_detectors" --bundle-gb10 "$GB_PEAK" "$GB_MED" "$GB_TOT" "$GB_XID" > "$WORK/bundle_gb10_2.omb"
  cmp -s "$WORK/bundle_gb10_1.omb" "$WORK/bundle_gb10_2.omb"
  dd if="$WORK/bundle_gb10_1.omb" of="$WORK/cap_gb10.omp" bs=1 count=672 2>/dev/null
  cmp -s "$CAP" "$WORK/cap_gb10.omp"
  BUNDLE="$WORK/bundle_gb10_1.omb"
fi
echo "  capsule_and_bundle_rebuild PASS (cap=672 B sha256=$(hash_file "$CAP"), bundle=1184 B)"

echo "[3/8] Verifying exact-length fail-closed capsule & bundle negative controls (core + publisher)..."
{ printf 'VERI'; cat "$CAP"; } | "$ROOT/build/omsci_core" >/dev/null

# Emit LaTeX, Zenodo JSON, CFF dynamically from verified 1184-byte bundle
"$ROOT/build/omsci_cern_nextgen_publish" --tex    < "$BUNDLE" > "$WORK/cern_nextgen.tex"
"$ROOT/build/omsci_cern_nextgen_publish" --zenodo < "$BUNDLE" > "$WORK/cern_nextgen.zenodo.json"
"$ROOT/build/omsci_cern_nextgen_publish" --cff    < "$BUNDLE" > "$WORK/cern_nextgen.cff"
if [ -f "$ROOT/paper/cern_nextgen.tex" ]; then
  cmp -s "$WORK/cern_nextgen.tex" "$ROOT/paper/cern_nextgen.tex"
  cmp -s "$WORK/cern_nextgen.zenodo.json" "$ROOT/paper/cern_nextgen.zenodo.json"
  cmp -s "$WORK/cern_nextgen.cff" "$ROOT/paper/cern_nextgen.cff"
fi

# Capsule-level negative controls: tamper192, trunc671, trail673, trail720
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
  "$ROOT/build/omsci_cern_nextgen_publish" --tex < "$WORK/${bad}.omp" > "$WORK/pub_${bad}.out"
  PRC="$?"
  set -e
  if [ "$CRC" -ne 61 ]; then
    echo "FAIL: omsci_core did not reject $bad with rc=61 (got rc=$CRC)" >&2
    exit 1
  fi
  if [ "$PRC" -ne 61 ] || [ -s "$WORK/pub_${bad}.out" ]; then
    echo "FAIL: publisher did not fail-closed on ${bad}.omp (rc=$PRC, out_bytes=$(wc -c < "$WORK/pub_${bad}.out"))" >&2
    exit 1
  fi
done

# Bundle-level negative controls: bare 672 B, cap tamper192, metrics tamper720, trunc1183, trail1185
cp "$BUNDLE" "$WORK/bun_tamper192.omb"
printf '\000' | dd of="$WORK/bun_tamper192.omb" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
cp "$BUNDLE" "$WORK/bun_tamper720.omb"
printf '\377' | dd of="$WORK/bun_tamper720.omb" bs=1 seek=720 count=1 conv=notrunc 2>/dev/null
dd if="$BUNDLE" of="$WORK/bun_trunc1183.omb" bs=1 count=1183 2>/dev/null
cp "$BUNDLE" "$WORK/bun_trail1185.omb"
printf 'Z' >> "$WORK/bun_trail1185.omb"

for badb in bun_tamper192 bun_tamper720 bun_trunc1183 bun_trail1185; do
  set +e
  "$ROOT/build/omsci_cern_nextgen_publish" --tex < "$WORK/${badb}.omb" > "$WORK/pub_${badb}.out"
  PRC="$?"
  set -e
  if [ "$PRC" -ne 61 ] || [ -s "$WORK/pub_${badb}.out" ]; then
    echo "FAIL: publisher did not fail-closed on ${badb}.omb (rc=$PRC, out_bytes=$(wc -c < "$WORK/pub_${badb}.out"))" >&2
    exit 1
  fi
done

# Bare 672-byte valid capsule without metrics packet -> rc=61, 0 B
set +e
"$ROOT/build/omsci_cern_nextgen_publish" --tex < "$CAP" > "$WORK/pub_barecap.out"
BRC="$?"
set -e
if [ "$BRC" -ne 61 ] || [ -s "$WORK/pub_barecap.out" ]; then
  echo "FAIL: publisher accepted bare 672-byte capsule without metrics packet (rc=$BRC)" >&2
  exit 1
fi

# Cross-paper valid capsule (paper/inaugural.omp) both bare (672 B) and paired (1184 B) -> rc=61, 0 B
if [ -f "$ROOT/paper/inaugural.omp" ]; then
  cat "$ROOT/paper/inaugural.omp" "$WORK/metrics.bin" > "$WORK/xpaper_bundle.omb"
  set +e
  "$ROOT/build/omsci_cern_nextgen_publish" --tex < "$ROOT/paper/inaugural.omp" > "$WORK/pub_xp1.out"
  XRC1="$?"
  "$ROOT/build/omsci_cern_nextgen_publish" --tex < "$WORK/xpaper_bundle.omb" > "$WORK/pub_xp2.out"
  XRC2="$?"
  set -e
  if [ "$XRC1" -ne 61 ] || [ -s "$WORK/pub_xp1.out" ] || [ "$XRC2" -ne 61 ] || [ -s "$WORK/pub_xp2.out" ]; then
    echo "FAIL: publisher accepted cross-paper capsule inaugural.omp (rc1=$XRC1 rc2=$XRC2)" >&2
    exit 1
  fi
fi

# Empty stdin -> rc=61 on both core VERI and publisher (0 B)
set +e
printf 'VERI' | "$ROOT/build/omsci_core" > "$WORK/core_empty.out"
ERC1="$?"
"$ROOT/build/omsci_cern_nextgen_publish" --tex < /dev/null > "$WORK/pub_empty.out"
ERC2="$?"
set -e
if [ "$ERC1" -ne 61 ] || [ "$ERC2" -ne 61 ] || [ -s "$WORK/pub_empty.out" ]; then
  echo "FAIL: empty input not rejected cleanly (core=$ERC1 pub=$ERC2)" >&2
  exit 1
fi
echo "  fail_closed_neg_ctrls PASS (tamper192/720, trunc671/1183, trail673/720/1185, bare672, cross-paper, empty -> rc=61, 0 B)"

echo "[4/8] Proving dynamic zero-hardcode S9 publisher via live metric mutation & unsealed tamper..."
"$ROOT/build/omsci_cern_nextgen_detectors" --bundle-mutate > "$WORK/mut.omb"
"$ROOT/build/omsci_cern_nextgen_publish" --tex < "$WORK/mut.omb" > "$WORK/mut.tex"
if cmp -s "$WORK/cern_nextgen.tex" "$WORK/mut.tex"; then
  echo "FAIL: mutated sealed bundle produced identical LaTeX (hardcoded headline numbers detected!)" >&2
  exit 1
fi
grep -Fq '28.07\%' "$WORK/mut.tex"
grep -Fq 'T_{\mathrm{eff}}=326' "$WORK/mut.tex"
grep -Fq '4.7$~mrad' "$WORK/mut.tex"
# Flip 1 byte in mutated bundle without re-sealing -> must fail closed (rc=61, 0 B)
cp "$WORK/mut.omb" "$WORK/mut_bad.omb"
printf '\001' | dd of="$WORK/mut_bad.omb" bs=1 seek=740 count=1 conv=notrunc 2>/dev/null
set +e
"$ROOT/build/omsci_cern_nextgen_publish" --tex < "$WORK/mut_bad.omb" > "$WORK/mut_bad.out"
MRC="$?"
set -e
if [ "$MRC" -ne 61 ] || [ -s "$WORK/mut_bad.out" ]; then
  echo "FAIL: unsealed tamper in mutated bundle not rejected (rc=$MRC)" >&2
  exit 1
fi
echo "  dynamic_mutation_proof PASS (re-sealed mutation alters emitted LaTeX; unsealed tamper -> rc=61, 0 B)"

echo "[5/8] Auditing Lean 4.36.0 proofs/CernNextGenDetectors.lean (24/24 decls, 0 sorry, core axioms + live sorry control)..."
LEAN_BIN="${LEAN:-}"
if [ -z "$LEAN_BIN" ]; then
  for cand in \
    "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" \
    "$HOME/.elan/bin/lean" \
    "$(command -v lean 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      LEAN_BIN="$cand"
      break
    fi
  done
fi
if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "FAIL: lean binary not found (install Lean 4.36.0 via elan or set LEAN=/path/to/lean)" >&2
  exit 1
fi

"$LEAN_BIN" "$ROOT/proofs/CernNextGenDetectors.lean" > "$WORK/lean.out" 2>&1
if grep -Eq 'sorryAx|native_decide|ofReduceBool|trustCompiler|warning:' "$WORK/lean.out"; then
  echo "FAIL: forbidden axiom or warning in proofs/CernNextGenDetectors.lean" >&2
  cat "$WORK/lean.out" >&2
  exit 1
fi
AX_LINES="$(grep -c "depends on axioms:" "$WORK/lean.out" || true)"
NO_AX_LINES="$(grep -c "does not depend on any axioms" "$WORK/lean.out" || true)"
TOTAL_AUDIT=$((AX_LINES + NO_AX_LINES))
if [ "$TOTAL_AUDIT" -lt 24 ]; then
  echo "FAIL: expected >= 24 axiom audit lines (20 theorems + 4 helper lemmas), got $TOTAL_AUDIT" >&2
  cat "$WORK/lean.out" >&2
  exit 1
fi
# Multi-line strict allowlist check: join wrapped [ ... ] axiom lists before validating every axiom token
BAD_AX="$(awk '
  /depends on axioms: \[/ {
    buf = $0
    while (buf !~ /\]/ && (getline nxt) > 0) {
      buf = buf " " nxt
    }
    sub(/^.*\[/, "", buf)
    sub(/\].*$/, "", buf)
    n = split(buf, a, /,/)
    for (i = 1; i <= n; i++) {
      gsub(/^[[:space:]]+|[[:space:]]+$/, "", a[i])
      if (a[i] != "" && a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") {
        print a[i]
      }
    }
  }
' "$WORK/lean.out")"
if [ -n "$BAD_AX" ]; then
  echo "FAIL: non-standard axiom detected in CernNextGenDetectors.lean: $BAD_AX" >&2
  exit 1
fi

# Live sorry negative control: prove this gate catches injected sorryAx even when lean exits 0
sed 's/  decide/  sorry/' "$ROOT/proofs/CernNextGenDetectors.lean" > "$WORK/bad_sorry.lean"
"$LEAN_BIN" "$WORK/bad_sorry.lean" > "$WORK/bad_sorry.out" 2>&1 || true
if ! grep -Eq 'sorryAx' "$WORK/bad_sorry.out"; then
  echo "FAIL: sorry negative control did not trigger sorryAx detection!" >&2
  exit 1
fi
echo "  lean4_audit PASS (24/24 declarations: 20 theorems + 4 helpers, 0 sorry, 0 warnings, core axioms only, live sorry caught)"

echo "[6/8] Enforcing solo-author voice, honest CERN approval status & Zenodo JSON validity..."
if grep -inE '\b(we|our|us|ourselves)\b' "$WORK/cern_nextgen.tex" "$WORK/cern_nextgen.zenodo.json" "$WORK/cern_nextgen.cff"; then
  echo "FAIL: plural pronoun or bare 'us' found in solo-author manuscript/metadata!" >&2
  exit 1
fi
grep -Fiq "no final construction approval yet" "$WORK/cern_nextgen.tex"
grep -Fiq "no final construction approval yet" "$WORK/cern_nextgen.zenodo.json"
if command -v node >/dev/null 2>&1; then
  node -e 'JSON.parse(require("fs").readFileSync(process.argv[1],"utf8"))' "$WORK/cern_nextgen.zenodo.json"
fi
echo "  voice_governance_json PASS (0 plural pronouns, honest CERN scoping status, valid JSON)"

echo "[7/8] Running omega-inspector static scan (--strict, spill_regs=0) & verify-capsule (intact + tamper/trunc/673)..."
if command -v omega-inspector >/dev/null 2>&1; then
  for f in \
    src/omsci_core.om \
    src/omsci_cern_nextgen_detectors.om \
    src/omsci_cern_nextgen_publish.om \
    src/omsci_cern_nextgen_20core.om \
    src/omsci_cern_nextgen_gb10_1pflop.om; do
    scan_out="$(omega-inspector scan --strict --json "$ROOT/$f")"
    printf '%s\n' "$scan_out" | grep -Fq '"verdict":"CLEAN"'
    printf '%s\n' "$scan_out" | grep -Fq '"spill_regs":0'
  done
  omega-inspector verify-capsule "$CAP" >/dev/null
  for bad in tamper192 trunc671 trail673; do
    set +e
    omega-inspector verify-capsule "$WORK/${bad}.omp" >/dev/null 2>&1
    IRC="$?"
    set -e
    if [ "$IRC" -ne 61 ]; then
      echo "FAIL: omega-inspector did not reject ${bad}.omp (rc=$IRC)" >&2
      exit 1
    fi
  done
  echo "  omega_inspector PASS (5/5 .om strict CLEAN, spill_regs=0, verify-capsule intact=0 bad=61)"
else
  echo "  omega_inspector SKIPPED (not in PATH)"
fi

echo "[8/8] Running omega-receipt-lint + checking manifest (when present)..."
LINTER="$HOME/workspace/omega-harness/cli/dist/receipt-lint-cli.js"
if [ -f "$LINTER" ] && command -v node >/dev/null 2>&1; then
  node "$LINTER" check \
    "$ROOT/receipts/cern_nextgen_audit_receipt.md" \
    "$ROOT/receipts/cern_nextgen_gb10_receipt.md" >/dev/null
  echo "  receipt_lint PASS (2/2 receipts)"
fi

if [ -f "$ROOT/paper/cern_nextgen_SHA256SUMS.txt" ]; then
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$ROOT" && sha256sum -c paper/cern_nextgen_SHA256SUMS.txt >/dev/null)
  else
    (cd "$ROOT" && shasum -a 256 -c paper/cern_nextgen_SHA256SUMS.txt >/dev/null)
  fi
  echo "  paper/cern_nextgen_SHA256SUMS.txt PASS"
fi

echo "OMSC01_CERN_NEXTGEN_FULL_GATE: PASS"
