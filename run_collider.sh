#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# run_collider.sh -- 1-command cross-platform Pure-OM-2 Open-Problem Collider
# Runs deterministic sharded simulations of:
#   1. YM_LATTICE  (SU(2) 4D lattice plaquette & rigorous mass-gap interval lower bound)
#   2. PNP_WITT    (3-SAT phase-transition DPLL conflict tree + Goldilocks F_p cumulant)
#   3. MRMOE_CLOCK (16B OM4 GB10 bandwidth jitter + negation/scope rotor error)
# Usage:
#   sh run_collider.sh                        # run full 3-problem sweep + all 3 negative controls
#   sh run_collider.sh --shard <p> <s> <n>    # run shard s of n for problem p (1..3)
#   sh run_collider.sh --attest               # also attest node to https://interplane.io/strands/witness
set -eu

SHARD_CMD=""
SU2_CMD=""
DO_ATTEST=0
while [ "$#" -gt 0 ]; do
  case "$1" in
    --shard)
      SHARD_CMD="SHARD $2 $3 $4"
      shift 4
      ;;
    --su2)
      SU2_CMD="SHARD $2 $3 $4"
      shift 4
      ;;
    --attest)
      DO_ATTEST=1
      shift
      ;;
    *)
      echo "usage: sh run_collider.sh [--shard <p:1..3> <s> <n>] [--su2 <L:4|6> <beta_m> <sweeps>] [--attest]" >&2
      exit 2
      ;;
  esac
done

ROOT="$(cd "$(dirname "$0")" && pwd)"
OS="$(uname -s)"
ARCH="$(uname -m)"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/omp-collider.XXXXXX")"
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
  for cand in "$HOME/.local/bin/omc" "$HOME/canon/omega-mv/seed/out/omc" "$HOME/omega-mv/seed/out/omc" "/usr/local/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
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
  chmod +x "$BIN"
  if [ "$OS" = "Darwin" ]; then
    codesign -s - -f "$BIN" >/dev/null 2>&1 || true
  fi
  printf '%s\n' "$BIN"
}

OMC_BIN="$(find_or_fetch_omc)"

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

echo "COLLIDER_HOST os=$OS arch=$ARCH"
if [ -n "$SU2_CMD" ]; then
  compile_om "$ROOT/src/omsci_su2_4d.om" "$WORK/omsci_su2_4d"
  printf '%s\n' "$SU2_CMD" | "$WORK/omsci_su2_4d"
elif [ -n "$SHARD_CMD" ]; then
  compile_om "$ROOT/src/omsci_open_collider.om" "$WORK/omsci_open_collider"
  printf '%s\n' "$SHARD_CMD" | "$WORK/omsci_open_collider"
else
  compile_om "$ROOT/src/omsci_open_collider.om" "$WORK/omsci_open_collider"
  "$WORK/omsci_open_collider" < /dev/null
  compile_om "$ROOT/src/omsci_su2_4d.om" "$WORK/omsci_su2_4d"
  "$WORK/omsci_su2_4d" < /dev/null
fi

if [ "$DO_ATTEST" -eq 1 ]; then
  OMC="$OMC_BIN" sh "$ROOT/verify_node.sh" --attest
fi
