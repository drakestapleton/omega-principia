#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# gate_su3_beta6_bipartite_peeling.sh -- Fail-closed cross-platform verification gate for
#   Paper #580: 4D SU(3) beta=6.0 Universal 2-Phase Bipartite Checkerboard Peeling Law,
#   Zero-Seam Periodic Torus Geometry, and Complete-Phase Dual-TI 3-Way Closure (560 Spark CPU Runs, Lean 4 21/21)
# Portable across Apple Silicon macOS (Darwin/arm64), DGX Spark / Pi 5 (Linux/aarch64), and Linux x86_64.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/gate-su3-bipartite.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

check_sums() {
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$1" && sha256sum -c "$2" >/dev/null)
  else
    (cd "$1" && shasum -a 256 -c "$2" >/dev/null)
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

echo "[1/7] Compiling pure seeded OM-2 binaries ($OS/$ARCH, omc=$OMC_BIN)..."
compile_om "$ROOT/src/omsci_literal_audit_gate.om"                                    "$WORK/omsci_literal_audit_gate"
compile_om "$ROOT/src/omsci_su3_beta6_bipartite_peeling.om"                           "$WORK/omsci_su3_beta6_bipartite_peeling"
compile_om "$ROOT/src/omsci_su3_beta6_bipartite_peeling_publish.om"                   "$WORK/omsci_su3_beta6_bipartite_peeling_publish"

echo "[2/7] Running static literal-capsule audit gate & omega-inspector..."
"$WORK/omsci_literal_audit_gate" "$ROOT/src/omsci_su3_beta6_bipartite_peeling.om"
if command -v omega-inspector >/dev/null 2>&1; then
  omega-inspector scan "$ROOT/src/omsci_su3_beta6_bipartite_peeling.om" --strict --json >/dev/null
  omega-inspector scan "$ROOT/src/omsci_su3_beta6_bipartite_peeling_publish.om" --strict --json >/dev/null
  echo "  omega-inspector scan --strict: CLEAN (witness + publisher)"
fi

echo "[3/7] Running live-parse witness + 16 capsule guards + bit-exact .omp check..."
"$WORK/omsci_su3_beta6_bipartite_peeling" --in "$ROOT/experiments/ym_beta6_bipartite_peeling/raw_logs/su3_beta6_bipartite_peeling_live_bundle.txt" > "$WORK/witness.out"
diff -u "$ROOT/experiments/ym_beta6_bipartite_peeling/raw_logs/witness_mac.txt" "$WORK/witness.out"
"$WORK/omsci_su3_beta6_bipartite_peeling" --in "$ROOT/experiments/ym_beta6_bipartite_peeling/raw_logs/su3_beta6_bipartite_peeling_live_bundle.txt" "$WORK/fresh.omp"
cmp "$ROOT/paper/su3_beta6_bipartite_peeling.omp" "$WORK/fresh.omp"
(printf 'VERI'; cat "$WORK/fresh.omp") | "$WORK/omsci_su3_beta6_bipartite_peeling" >/dev/null
if command -v omega-inspector >/dev/null 2>&1; then
  omega-inspector verify-capsule "$WORK/fresh.omp" --json >/dev/null
fi
echo "  capsule bit-exact: $(hash_file "$WORK/fresh.omp")"

echo "[4/7] Verifying 1-bit tamper fails closed (rc=61) in witness & publisher..."
cp "$WORK/fresh.omp" "$WORK/tampered.omp"
printf '\377' | dd bs=1 count=1 seek=64 conv=notrunc of="$WORK/tampered.omp" 2>/dev/null
set +e
(printf 'VERI'; cat "$WORK/tampered.omp") | "$WORK/omsci_su3_beta6_bipartite_peeling" >/dev/null 2>&1
VRC=$?
(printf 'TEX1'; cat "$WORK/tampered.omp") | "$WORK/omsci_su3_beta6_bipartite_peeling_publish" > "$WORK/bad.tex" 2>/dev/null
PRC=$?
set -e
[ "$VRC" -eq 61 ] || { echo "FAIL: witness tamper rc=$VRC (expected 61)" >&2; exit 1; }
[ "$PRC" -eq 61 ] || { echo "FAIL: publisher tamper rc=$PRC (expected 61)" >&2; exit 1; }
[ ! -s "$WORK/bad.tex" ] || { echo "FAIL: publisher emitted bytes on tampered capsule" >&2; exit 1; }
echo "  1-bit tamper controls: witness rc=$VRC, publisher rc=$PRC PASS"

echo "[5/7] Re-emitting S9 PUBLISH TeX / Zenodo JSON / CFF and verifying bit-exact match..."
(printf 'TEX1'; cat "$WORK/fresh.omp") | "$WORK/omsci_su3_beta6_bipartite_peeling_publish" > "$WORK/out.tex"
(printf 'ZEN1'; cat "$WORK/fresh.omp") | "$WORK/omsci_su3_beta6_bipartite_peeling_publish" > "$WORK/out.zenodo.json"
(printf 'CFF1'; cat "$WORK/fresh.omp") | "$WORK/omsci_su3_beta6_bipartite_peeling_publish" > "$WORK/out.cff"
cmp "$ROOT/paper/su3_beta6_bipartite_peeling.tex" "$WORK/out.tex"
cmp "$ROOT/paper/su3_beta6_bipartite_peeling.zenodo.json" "$WORK/out.zenodo.json"
cmp "$ROOT/paper/su3_beta6_bipartite_peeling.cff" "$WORK/out.cff"
echo "  S9 PUBLISH outputs match committed paper/ files byte-for-byte"

echo "[6/7] Checking Lean 4 proof (21 decls, 8 NC) & solo-author voice hygiene..."
if command -v lean >/dev/null 2>&1; then
  lean -DwarningAsError=true "$ROOT/proofs/Su3Beta6BipartitePeelingLaw.lean" > "$WORK/lean.out"
  if [ "$OS" = "Darwin" ]; then
    diff -u "$ROOT/experiments/ym_beta6_bipartite_peeling/raw_logs/lean_mac.txt" "$WORK/lean.out"
  else
    diff -u "$ROOT/experiments/ym_beta6_bipartite_peeling/raw_logs/lean_spark.txt" "$WORK/lean.out"
  fi
  echo "  Lean 4 suite verified bit-exact (0 errors, 0 warnings, 0 sorry, 0 native_decide)"
fi
if grep -Eiw '\b(we|our|us|ourselves)\b' "$ROOT/paper/su3_beta6_bipartite_peeling.tex" "$ROOT/paper/su3_beta6_bipartite_peeling.zenodo.json" "$ROOT/paper/su3_beta6_bipartite_peeling.cff" >/dev/null 2>&1; then
  echo "FAIL: plural pronoun detected in solo-author manuscript/metadata" >&2
  exit 1
fi
echo "  solo-author first-person singular voice: PASS (0 plural pronouns)"

echo "[7/7] Verifying ym_beta6_bipartite_peeling manifests & 3-node parity log..."
test -s "$ROOT/experiments/ym_beta6_bipartite_peeling/raw_logs/three_node_parity.txt"
check_sums "$ROOT/experiments/ym_beta6_bipartite_peeling/bipartite_ti" SHA256SUMS.txt
check_sums "$ROOT/experiments/ym_beta6_bipartite_peeling/bipartite_ti/raw_logs" SHA256SUMS.txt
check_sums "$ROOT/experiments/ym_beta6_bipartite_peeling/cond_probes" SHA256SUMS.txt
check_sums "$ROOT/experiments/ym_beta6_bipartite_peeling/cond_probes/raw_logs" SHA256SUMS.txt
check_sums "$ROOT/experiments/ym_beta6_bipartite_peeling/raw_logs" SHA256SUMS.txt
echo "GATE_SU3_BETA6_BIPARTITE_PEELING: PASS"
