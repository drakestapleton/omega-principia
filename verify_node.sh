#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# verify_node.sh -- 1-command cross-platform OMSC01 (.omp) independent witness node verifier
# Supports: macOS Apple Silicon (arm64), Linux AArch64 (Spark / Pi 5), Linux x86_64 (native & WSL 2)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/omp-node-verify.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

find_or_fetch_omc() {
  if [ -n "${OMC:-}" ] && [ -x "$OMC" ]; then
    printf '%s\n' "$OMC"
    return 0
  fi
  for cand in "$HOME/.local/bin/omc" "$HOME/canon/omega-mv/seed/out/omc" "/usr/local/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
    if [ -n "$cand" ] && [ -x "$cand" ]; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  BASE="https://interplane.io/omega/downloads"
  if [ "$OS" = "Linux" ] && { [ "$ARCH" = "x86_64" ] || [ "$ARCH" = "amd64" ]; }; then
    TAR="omega-compiler-bb1f6ccb-linux-x86_64.tar.gz"
    SUM="omega-bb1f6ccb-linux-x86_64.sha256"
  elif [ "$OS" = "Linux" ] && { [ "$ARCH" = "aarch64" ] || [ "$ARCH" = "arm64" ]; }; then
    TAR="omega-compiler-3086ed3ca106-linux-aarch64.tar.gz"
    SUM="omega-3086ed3ca106.sha256"
  elif [ "$OS" = "Darwin" ] && [ "$ARCH" = "arm64" ]; then
    TAR="omega-compiler-1ad353af8-macos-arm64.tar.gz"
    SUM="omega-1ad353af8-macos-arm64.sha256"
  else
    echo "FAIL: unsupported host $OS/$ARCH and no OMC set" >&2
    exit 2
  fi
  curl -fsSL "$BASE/$TAR" -o "$WORK/$TAR"
  curl -fsSL "$BASE/$SUM" -o "$WORK/$SUM"
  EXP="$(grep "$TAR" "$WORK/$SUM" | awk '{print $1}' | head -n 1)"
  GOT="$(hash_file "$WORK/$TAR")"
  if [ -z "$EXP" ] || [ "$EXP" != "$GOT" ]; then
    echo "FAIL: omc archive SHA-256 mismatch (expected=$EXP got=$GOT)" >&2
    exit 61
  fi
  tar -xzf "$WORK/$TAR" -C "$WORK"
  BIN="$(find "$WORK" -maxdepth 3 -name omc -type f | head -n 1)"
  if [ -z "$BIN" ]; then
    echo "FAIL: omc binary not found in $TAR" >&2
    exit 61
  fi
  chmod +x "$BIN"
  if [ "$OS" = "Darwin" ]; then
    codesign -s - -f "$BIN" >/dev/null 2>&1 || true
  fi
  printf '%s\n' "$BIN"
}

OMC_BIN="$(find_or_fetch_omc)"

compile_native() {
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

compile_native "$ROOT/src/omsci_core.om"        "$WORK/omsci_core"
compile_native "$ROOT/src/omega_pnp.om"         "$WORK/omega_pnp"
compile_native "$ROOT/src/omsci_omega_trace.om" "$WORK/omsci_omega_trace"

"$WORK/omsci_core" < /dev/null >/dev/null

CAPSULES="
$ROOT/paper/inaugural.omp
$ROOT/paper/vpvnp_audit.omp
$ROOT/paper/silicon_collider.omp
$ROOT/paper/pnp_witt_frontier.omp
$ROOT/paper/pnp_quadrillion_cumulant.omp
$ROOT/paper/omega_principia.omp
$ROOT/paper/continuation_collider.omp
$ROOT/paper/zero_c_edge_tls13.omp
$ROOT/paper/driverless_smmu_vfio_gb10.omp
$ROOT/paper/non_english_om2_droids.omp
$ROOT/paper/wave_particle_loop.omp
$ROOT/paper/bell_compression_collider.omp
$ROOT/paper/clockfree_layers.omp
$ROOT/paper/omega_trace_debugger.omp
$ROOT/paper/oz_mrmoe.omp
$ROOT/paper/omega_trace.omp
$ROOT/paper/clockfree_sorting_collider.omp
$ROOT/paper/omega_pnp_debugger.omp
$ROOT/paper/photon_pair_collider.omp
"

CNT=0
: > "$WORK/all_capsules.bin"
for c in $CAPSULES; do
  if [ ! -f "$c" ]; then
    echo "FAIL: missing capsule $c" >&2
    exit 61
  fi
  SZ="$(wc -c < "$c" | tr -d ' ')"
  if [ "$SZ" -ne 672 ]; then
    echo "FAIL: capsule $c size=$SZ (expected 672)" >&2
    exit 61
  fi
  { printf 'VERI'; cat "$c"; } | "$WORK/omsci_core" >/dev/null
  cat "$c" >> "$WORK/all_capsules.bin"
  CNT=$((CNT + 1))
done

# 1-bit tamper negative control on omega_pnp_debugger.omp -> must exit 61
cp "$ROOT/paper/omega_pnp_debugger.omp" "$WORK/tamper.omp"
dd if="$WORK/tamper.omp" bs=1 count=1 skip=600 2>/dev/null | od -An -tu1 | awk '{printf "%c", ($1 + 1) % 256}' | dd of="$WORK/tamper.omp" bs=1 count=1 seek=600 conv=notrunc 2>/dev/null
set +e
{ printf 'VERI'; cat "$WORK/tamper.omp"; } | "$WORK/omsci_core" >/dev/null 2>&1
TAMPER_RC="$?"
set -e
if [ "$TAMPER_RC" -lt 61 ] || [ "$TAMPER_RC" -gt 66 ]; then
  echo "FAIL: 1-bit tamper did not return fail-closed rc 61..66 (got $TAMPER_RC)" >&2
  exit 1
fi

# Live host-ISA regeneration bit-exact parity checks
printf 'CAPS' | "$WORK/omega_pnp" > "$WORK/regen_pnp.omp"
cmp -s "$ROOT/paper/omega_pnp_debugger.omp" "$WORK/regen_pnp.omp"
printf 'CAPS' | "$WORK/omsci_omega_trace" > "$WORK/regen_trace.omp"
cmp -s "$ROOT/paper/omega_trace.omp" "$WORK/regen_trace.omp"

AGG_SHA="$(hash_file "$WORK/all_capsules.bin")"
echo "OMP_NODE_WITNESS_PASS os=$OS arch=$ARCH capsules=$CNT regen_parity=2/2 tamper_rc=$TAMPER_RC agg_sha256=$AGG_SHA"
