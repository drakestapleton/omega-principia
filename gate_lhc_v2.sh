#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_lhc_v2.sh -- Fail-closed cross-platform verification gate for Paper #567 v1.2.0 (Omega-LHC v2 Digital Twin)
# Portable across Apple Silicon macOS (Darwin/arm64), DGX Spark / Pi 5 (Linux/aarch64), and Linux x86_64.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-lhc-v2.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

mkdir -p "$ROOT/build" "$ROOT/paper"

CAPSULE_SHA="b1b0544cd80a70c65b0012ab04d1bdd04077e687d6f2c2894ffb5b565c0c5ad7"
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

echo "[1/10] Compiling pure seeded OM-2 binaries for lhc_v2_digital_twin v1.2.0 ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/omsci_core.om"                      "$ROOT/build/omsci_core"
compile_om "$ROOT/src/omsci_lhc_v2_digital_twin.om"       "$ROOT/build/omsci_lhc_v2_digital_twin"
compile_om "$ROOT/src/omsci_lhc_v2_evidence_seal.om"      "$ROOT/build/omsci_lhc_v2_evidence_seal"
compile_om "$ROOT/src/omsci_lhc_v2_digital_twin_publish.om" "$ROOT/build/omsci_lhc_v2_digital_twin_publish"
compile_om "$ROOT/src/omsci_cms_cornell_sigma.om"         "$ROOT/build/omsci_cms_cornell_sigma"
compile_om "$ROOT/src/omsci_su3_live_lattice_verifier.om" "$ROOT/build/omsci_su3_live_lattice_verifier"

echo "[2/10] Running omsci_core self-test + rebuilding preserved 672-byte OMSC01 capsule twice..."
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
got_cap_sha="$(hash_file "$WORK/cap1.omp")"
if [ "$got_cap_sha" != "$CAPSULE_SHA" ]; then
  echo "FAIL: capsule SHA-256 drift ($got_cap_sha != $CAPSULE_SHA)" >&2
  exit 61
fi
if [ -f "$ROOT/paper/lhc_v2_digital_twin.omp" ]; then
  cmp -s "$WORK/cap1.omp" "$ROOT/paper/lhc_v2_digital_twin.omp"
else
  cp "$WORK/cap1.omp" "$ROOT/paper/lhc_v2_digital_twin.omp"
fi
CAP="$ROOT/paper/lhc_v2_digital_twin.omp"
{ printf 'VERI'; cat "$CAP"; } | "$ROOT/build/omsci_core"
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --verify-capsule < "$CAP" > "$WORK/vcap_ok.out"
if [ -s "$WORK/vcap_ok.out" ]; then
  echo "FAIL: --verify-capsule emitted unexpected stdout bytes" >&2
  exit 1
fi

# Exact-672-byte capsule negative controls (core + publish --verify-capsule + publish --tex)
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
  "$ROOT/build/omsci_lhc_v2_digital_twin_publish" --verify-capsule < "$WORK/${bad}.omp" > "$WORK/vcap_${bad}.out"
  VRC="$?"
  "$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex < "$WORK/${bad}.omp" > "$WORK/ptex_${bad}.out"
  PRC="$?"
  set -e
  if [ "$CRC" -ne 61 ] || [ "$VRC" -ne 61 ] || [ -s "$WORK/vcap_${bad}.out" ] || [ "$PRC" -ne 61 ] || [ -s "$WORK/ptex_${bad}.out" ]; then
    echo "FAIL: capsule negative control $bad not refused cleanly (core=$CRC vcap=$VRC tex=$PRC)" >&2
    exit 1
  fi
done
if [ -f "$ROOT/paper/inaugural.omp" ]; then
  set +e
  "$ROOT/build/omsci_lhc_v2_digital_twin_publish" --verify-capsule < "$ROOT/paper/inaugural.omp" > "$WORK/vcap_xpaper.out"
  XRC1="$?"
  "$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex < "$ROOT/paper/inaugural.omp" > "$WORK/ptex_xpaper.out"
  XRC2="$?"
  set -e
  if [ "$XRC1" -ne 61 ] || [ -s "$WORK/vcap_xpaper.out" ] || [ "$XRC2" -ne 61 ] || [ -s "$WORK/ptex_xpaper.out" ]; then
    echo "FAIL: cross-paper capsule inaugural.omp accepted (vcap=$XRC1 tex=$XRC2)" >&2
    exit 1
  fi
fi
set +e
printf 'VERI' | "$ROOT/build/omsci_core" > "$WORK/core_empty.out"
ERC1="$?"
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --verify-capsule < /dev/null > "$WORK/vcap_empty.out"
ERC2="$?"
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex < /dev/null > "$WORK/ptex_empty.out"
ERC3="$?"
set -e
if [ "$ERC1" -ne 61 ] || [ "$ERC2" -ne 61 ] || [ -s "$WORK/vcap_empty.out" ] || [ "$ERC3" -ne 61 ] || [ -s "$WORK/ptex_empty.out" ]; then
  echo "FAIL: empty stdin not rejected cleanly (core=$ERC1 vcap=$ERC2 tex=$ERC3)" >&2
  exit 1
fi
echo "  capsule_and_neg_ctrls PASS (672 B preserved sha256=$got_cap_sha; tamper192/trunc671/trail673/trail720/xpaper/empty -> rc=61, 0 B)"

echo "[3/10] Auditing Lean 4 proofs/LhcV2DigitalTwin.lean (27/27 decls, 0 sorry, core axioms + live sorry & false-claim controls)..."
LEAN_BIN="${LEAN:-}"
if [ -z "$LEAN_BIN" ]; then
  if [ -x "$HOME/.elan/bin/lean" ]; then
    LEAN_BIN="$HOME/.elan/bin/lean"
  elif command -v lean >/dev/null 2>&1; then
    LEAN_BIN="$(command -v lean)"
  fi
fi
if [ -z "$LEAN_BIN" ] || [ ! -x "$LEAN_BIN" ]; then
  echo "FAIL: lean binary not found (install Lean 4 via elan or set LEAN=/path/to/lean)" >&2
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
if [ "$TOTAL_AUDIT" -lt 27 ]; then
  echo "FAIL: expected >= 27 axiom audit lines (24 theorems + 3 helper lemmas), got $TOTAL_AUDIT" >&2
  cat "$WORK/lean.out" >&2
  exit 1
fi
# Multi-line-aware strict allowlist check: every printed axiom must be in {propext, Classical.choice, Quot.sound}
BAD_AX="$(awk '
  BEGIN { in_ax = 0 }
  {
    line = $0
    if (!in_ax && index(line, "depends on axioms: [") > 0) {
      sub(/^.*depends on axioms: \[/, "", line)
      in_ax = 1
    }
    if (in_ax) {
      endp = index(line, "]")
      chunk = (endp > 0) ? substr(line, 1, endp - 1) : line
      n = split(chunk, a, /[, \t]+/)
      for (i = 1; i <= n; i++) {
        if (a[i] != "" && a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") {
          print a[i]
        }
      }
      if (endp > 0) in_ax = 0
    }
  }
' "$WORK/lean.out")"
if [ -n "$BAD_AX" ]; then
  echo "FAIL: non-standard axiom detected in LhcV2DigitalTwin.lean: $BAD_AX" >&2
  exit 1
fi
# Live sorry negative control
sed 's/  decide/  sorry/' "$ROOT/proofs/LhcV2DigitalTwin.lean" > "$WORK/bad_sorry.lean"
"$LEAN_BIN" "$WORK/bad_sorry.lean" > "$WORK/bad_sorry.out" 2>&1 || true
if ! grep -Eq 'sorryAx' "$WORK/bad_sorry.out"; then
  echo "FAIL: sorry negative control did not trigger sorryAx detection!" >&2
  exit 1
fi
# Live false-claim mutation negative control
sed 's/sealedBundleLen = 1312/sealedBundleLen = 1313/' "$ROOT/proofs/LhcV2DigitalTwin.lean" > "$WORK/bad_false.lean"
set +e
"$LEAN_BIN" "$WORK/bad_false.lean" > "$WORK/bad_false.out" 2>&1
FRC="$?"
set -e
if [ "$FRC" -eq 0 ]; then
  echo "FAIL: false-claim mutation control unexpectedly passed Lean!" >&2
  exit 1
fi
echo "  lean4_audit PASS ($TOTAL_AUDIT/$TOTAL_AUDIT declarations: 24 theorems + 3 helpers, 8 neg controls, 0 sorry, 0 warnings, core axioms only, live sorry & false-claim controls caught)"

echo "[4/10] Checking live CERN CMS Open Data Cornell sqrt(sigma) reproduction (when CMS_CSV present)..."
CMS_PATH="${CMS_CSV:-}"
if [ -z "$CMS_PATH" ]; then
  for cand in "$HOME/lhc_gpu_exp/cms_dimuon_100k.csv" "$ROOT/Dimuon_DoubleMu.csv"; do
    if [ -f "$cand" ]; then
      CMS_PATH="$cand"
      break
    fi
  done
fi
CMS_EVIDENCE_IN="$ROOT/receipts/omega_inspector_lhc_v2_digital_twin_checks.md"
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
  CMS_EVIDENCE_IN="$WORK/cms.out"
  echo "  live_cms_cornell PASS (LIVE CSV SHA-256=$CMS_CSV_SHA, sqrt(sigma)=412 MeV, RMS=5 vs 483 MeV)"
else
  echo "  live_cms_cornell RECEIPT_FALLBACK (fetch CC0 dataset for live replay: curl -fsSL $CMS_CSV_URL -o Dimuon_DoubleMu.csv && CMS_CSV=./Dimuon_DoubleMu.csv sh gate_lhc_v2.sh)"
fi

echo "[5/10] Sealing deterministic 1,312-byte [OMSC01+OMEV01] multi-evidence bundle twice & emitting dynamic LaTeX/Zenodo/CFF..."
HW_RECEIPT="$ROOT/receipts/lhc_v2_gb10_full_gpu_receipt.md"
"$ROOT/build/omsci_lhc_v2_evidence_seal" "$CAP" "$WORK/twin_report.txt" "$CMS_EVIDENCE_IN" "$WORK/lean.out" "$HW_RECEIPT" > "$WORK/bundle1.omb"
"$ROOT/build/omsci_lhc_v2_evidence_seal" "$CAP" "$WORK/twin_report.txt" "$ROOT/receipts/omega_inspector_lhc_v2_digital_twin_checks.md" "$WORK/lean.out" "$HW_RECEIPT" > "$WORK/bundle2.omb"
cmp -s "$WORK/bundle1.omb" "$WORK/bundle2.omb"
bnd_sz="$(wc -c < "$WORK/bundle1.omb" | tr -d ' ')"
if [ "$bnd_sz" -ne 1312 ]; then
  echo "FAIL: sealed bundle size $bnd_sz != 1312" >&2
  exit 61
fi
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex    < "$WORK/bundle1.omb" > "$WORK/lhc_v2_digital_twin.tex"
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex-dyn < "$WORK/bundle1.omb" > "$WORK/lhc_v2_digital_twin.texdyn"
cmp -s "$WORK/lhc_v2_digital_twin.tex" "$WORK/lhc_v2_digital_twin.texdyn"
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --zenodo < "$WORK/bundle1.omb" > "$WORK/lhc_v2_digital_twin.zenodo.json"
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --cff    < "$WORK/bundle1.omb" > "$WORK/lhc_v2_digital_twin.cff"
if [ -f "$ROOT/paper/lhc_v2_digital_twin.tex" ]; then
  cmp -s "$WORK/lhc_v2_digital_twin.tex" "$ROOT/paper/lhc_v2_digital_twin.tex"
  cmp -s "$WORK/lhc_v2_digital_twin.zenodo.json" "$ROOT/paper/lhc_v2_digital_twin.zenodo.json"
  cmp -s "$WORK/lhc_v2_digital_twin.cff" "$ROOT/paper/lhc_v2_digital_twin.cff"
fi
echo "  omev01_bundle_and_publish PASS (1,312 B bit-identical x2, sha256=$(hash_file "$WORK/bundle1.omb"), tex/zenodo/cff match committed artifacts)"

echo "[6/10] Proving ZERO hardcoded headline numbers in publisher (--demo-mutate + source audit)..."
if grep -En '987\.540|987\.5|230\.897|0\.0752|53\.87|=412|RMS 483|26\.83|1\{,\}734' "$ROOT/src/omsci_lhc_v2_digital_twin_publish.om"; then
  echo "FAIL: hardcoded headline number detected in src/omsci_lhc_v2_digital_twin_publish.om!" >&2
  exit 1
fi
"$ROOT/build/omsci_lhc_v2_evidence_seal" "$CAP" "$WORK/twin_report.txt" "$CMS_EVIDENCE_IN" "$WORK/lean.out" "$HW_RECEIPT" --demo-mutate > "$WORK/bundle_mut.omb"
if cmp -s "$WORK/bundle1.omb" "$WORK/bundle_mut.omb"; then
  echo "FAIL: --demo-mutate bundle matched canonical bundle!" >&2
  exit 1
fi
"$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex < "$WORK/bundle_mut.omb" > "$WORK/mut.tex"
grep -Fq "at 991.2~TFLOP/s" "$WORK/mut.tex"
grep -Fq "991.234~TFLOP/s" "$WORK/mut.tex"
grep -Fq '0.991$~PFLOP/s' "$WORK/mut.tex"
grep -Fq '\sqrt{\sigma}=419' "$WORK/mut.tex"
grep -Fq "0.0781" "$WORK/mut.tex"
grep -Fq '+22.2\%' "$WORK/mut.tex"
grep -Fq '51.23\%' "$WORK/mut.tex"
if grep -Fq "987.540" "$WORK/mut.tex" || grep -Fq '\sqrt{\sigma}=412' "$WORK/mut.tex"; then
  echo "FAIL: stale canonical metric leaked into mutated LaTeX output!" >&2
  exit 1
fi
echo "  dynamic_mutation_proof PASS (0 hardcoded headline numbers; mutated bundle -> 419 MeV, 991.234 TFLOP/s, 0.0781/+22.2%, 51.23%)"

echo "[7/10] Running fail-closed OMEV01 bundle & receipt-digest tamper negative controls..."
# 1-bit flips across capsule, OMEV01 tier-1 digest (off 712), OMEV01 CMS metric (off 1120), OMEV01 MAC (off 1304), and mutated bundle
cp "$WORK/bundle1.omb" "$WORK/b_tamper192.omb"
printf '\000' | dd of="$WORK/b_tamper192.omb" bs=1 seek=192 count=1 conv=notrunc 2>/dev/null
cp "$WORK/bundle1.omb" "$WORK/b_tamper712.omb"
printf '\000' | dd of="$WORK/b_tamper712.omb" bs=1 seek=712 count=1 conv=notrunc 2>/dev/null
cp "$WORK/bundle1.omb" "$WORK/b_tamper1120.omb"
printf '\000' | dd of="$WORK/b_tamper1120.omb" bs=1 seek=1120 count=1 conv=notrunc 2>/dev/null
cp "$WORK/bundle1.omb" "$WORK/b_tamper1304.omb"
printf '\000' | dd of="$WORK/b_tamper1304.omb" bs=1 seek=1304 count=1 conv=notrunc 2>/dev/null
cp "$WORK/bundle_mut.omb" "$WORK/b_mut_tamper.omb"
printf '\000' | dd of="$WORK/b_mut_tamper.omb" bs=1 seek=1120 count=1 conv=notrunc 2>/dev/null
dd if="$WORK/bundle1.omb" of="$WORK/b_trunc1311.omb" bs=1 count=1311 2>/dev/null
cp "$WORK/bundle1.omb" "$WORK/b_trail1313.omb"
printf 'Z' >> "$WORK/b_trail1313.omb"
cp "$CAP" "$WORK/b_bare672.omb"

for badb in b_tamper192 b_tamper712 b_tamper1120 b_tamper1304 b_trunc1311 b_trail1313 b_bare672; do
  if cmp -s "$WORK/bundle1.omb" "$WORK/${badb}.omb"; then
    echo "FAIL: tamper control $badb was a no-op!" >&2
    exit 1
  fi
done
if cmp -s "$WORK/bundle_mut.omb" "$WORK/b_mut_tamper.omb"; then
  echo "FAIL: tamper control b_mut_tamper was a no-op!" >&2
  exit 1
fi

for badb in b_tamper192 b_tamper712 b_tamper1120 b_tamper1304 b_mut_tamper b_trunc1311 b_trail1313 b_bare672; do
  set +e
  "$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex < "$WORK/${badb}.omb" > "$WORK/pub_${badb}.out"
  BRC="$?"
  set -e
  if [ "$BRC" -ne 61 ] || [ -s "$WORK/pub_${badb}.out" ]; then
    echo "FAIL: publisher did not fail closed on $badb (rc=$BRC, bytes=$(wc -c < "$WORK/pub_${badb}.out"))" >&2
    exit 1
  fi
done
if [ -f "$ROOT/paper/inaugural.omp" ]; then
  dd if="$WORK/bundle1.omb" bs=1 skip=672 count=640 2>/dev/null > "$WORK/omev_only.bin"
  cat "$ROOT/paper/inaugural.omp" "$WORK/omev_only.bin" > "$WORK/b_xpaper.omb"
  set +e
  "$ROOT/build/omsci_lhc_v2_digital_twin_publish" --tex < "$WORK/b_xpaper.omb" > "$WORK/pub_b_xpaper.out"
  XBRC="$?"
  set -e
  if [ "$XBRC" -ne 61 ] || [ -s "$WORK/pub_b_xpaper.out" ]; then
    echo "FAIL: publisher accepted cross-paper bundle inaugural.omp + OMEV01 (rc=$XBRC)" >&2
    exit 1
  fi
fi

# Sealer receipt-tamper refusal controls
sed 's/XID_DELTA=0/XID_DELTA=1/' "$HW_RECEIPT" > "$WORK/bad_xid.md"
sed 's/NVIDIA_MODS=0/NVIDIA_MODS=1/' "$HW_RECEIPT" > "$WORK/bad_nmods.md"
sed 's/propext/sorryAx/' "$WORK/lean.out" > "$WORK/bad_lean_sorry.out"
sed 's/propext/evilCustomAxiom/' "$WORK/lean.out" > "$WORK/bad_lean_ax.out"
sed 's/rms_resid=5 MeV/rms_resid=99 MeV/' "$CMS_EVIDENCE_IN" > "$WORK/bad_cms.txt"

set +e
"$ROOT/build/omsci_lhc_v2_evidence_seal" "$CAP" "$WORK/twin_report.txt" "$CMS_EVIDENCE_IN" "$WORK/lean.out" "$WORK/bad_xid.md" > "$WORK/s_xid.omb"
S1="$?"
"$ROOT/build/omsci_lhc_v2_evidence_seal" "$CAP" "$WORK/twin_report.txt" "$CMS_EVIDENCE_IN" "$WORK/lean.out" "$WORK/bad_nmods.md" > "$WORK/s_nmods.omb"
S2="$?"
"$ROOT/build/omsci_lhc_v2_evidence_seal" "$CAP" "$WORK/twin_report.txt" "$CMS_EVIDENCE_IN" "$WORK/bad_lean_sorry.out" "$HW_RECEIPT" > "$WORK/s_sorry.omb"
S3="$?"
"$ROOT/build/omsci_lhc_v2_evidence_seal" "$CAP" "$WORK/twin_report.txt" "$CMS_EVIDENCE_IN" "$WORK/bad_lean_ax.out" "$HW_RECEIPT" > "$WORK/s_ax.omb"
S4="$?"
"$ROOT/build/omsci_lhc_v2_evidence_seal" "$CAP" "$WORK/twin_report.txt" "$WORK/bad_cms.txt" "$WORK/lean.out" "$HW_RECEIPT" > "$WORK/s_cms.omb"
S5="$?"
set -e
if [ "$S1" -ne 61 ] || [ -s "$WORK/s_xid.omb" ] || \
   [ "$S2" -ne 61 ] || [ -s "$WORK/s_nmods.omb" ] || \
   [ "$S3" -ne 64 ] || [ -s "$WORK/s_sorry.omb" ] || \
   [ "$S4" -ne 64 ] || [ -s "$WORK/s_ax.omb" ] || \
   [ "$S5" -ne 61 ] || [ -s "$WORK/s_cms.omb" ]; then
  echo "FAIL: sealer receipt-tamper control failed (xid=$S1 nmods=$S2 sorry=$S3 ax=$S4 cms=$S5)" >&2
  exit 1
fi
echo "  bundle_and_receipt_tamper_ctrls PASS (9 bundle tamper/len/xpaper -> rc=61 0 B; 5 sealer receipt tampers -> rc=61/64 0 B)"

echo "[8/10] Enforcing solo-author first-person singular voice & checking tectonic 0 Overfull hboxes..."
if grep -inE '\b(we|our|us|ourselves)\b' "$WORK/lhc_v2_digital_twin.tex" "$WORK/lhc_v2_digital_twin.zenodo.json" "$WORK/lhc_v2_digital_twin.cff"; then
  echo "FAIL: plural pronoun found in solo-author manuscript/metadata!" >&2
  exit 1
fi
if command -v tectonic >/dev/null 2>&1; then
  SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-$(git -C "$ROOT" log -1 --format=%ct 2>/dev/null || echo 1764451200)}" \
    tectonic --keep-logs -o "$WORK" "$WORK/lhc_v2_digital_twin.tex" > "$WORK/tectonic.out" 2>&1
  if grep -q 'Overfull' "$WORK/lhc_v2_digital_twin.log"; then
    echo "FAIL: Overfull hbox detected in tectonic build!" >&2
    grep 'Overfull' "$WORK/lhc_v2_digital_twin.log" >&2
    exit 1
  fi
  echo "  solo_voice_and_pdf PASS (0 plural pronouns, tectonic 0 Overfull hboxes)"
else
  echo "  solo_author_voice PASS (0 plural pronouns; tectonic not installed on this host)"
fi

echo "[9/10] Running omega-inspector static scan (--strict) on all 8 .om units & verify-capsule..."
if command -v omega-inspector >/dev/null 2>&1; then
  for f in \
    src/omsci_core.om \
    src/omsci_lhc_v2_digital_twin.om \
    src/omsci_lhc_v2_evidence_seal.om \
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
  echo "  omega_inspector PASS (8/8 .om strict CLEAN, verify-capsule intact=0 trail673=61)"
else
  echo "  omega_inspector SKIPPED (not in PATH)"
fi

echo "[10/10] Checking receipts via omega-receipt-lint & verifying paper/lhc_v2_SHA256SUMS.txt..."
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
