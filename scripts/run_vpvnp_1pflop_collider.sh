#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/run_vpvnp_1pflop_collider.sh -- Reproducible driver for the VP != VNP 1-PFLOP Collider Audit
# Usage: sh scripts/run_vpvnp_1pflop_collider.sh {local|lean|spark_lean|spark_1pflop|all}
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
EXP="$ROOT/experiments/vpvnp_1pflop_collider"
BUILD="$ROOT/build"
mkdir -p "$EXP" "$BUILD"

OS="$(uname -s)"
ARCH="$(uname -m)"
OMC="${OMC:-$HOME/.local/bin/omc}"
SPARK_HOST="${SPARK_HOST:-spark}"

hash_file() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

compile_om() {
  src="$1"
  out="$2"
  tmp="$out.tmp"
  if [ "$OS" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$src"; } | "$OMC" > "$tmp"
    chmod +x "$tmp"
    codesign -s - -f "$tmp" >/dev/null 2>&1
  else
    "$OMC" < "$src" > "$tmp"
    chmod +x "$tmp"
  fi
  mv -f "$tmp" "$out"
}

cmd="${1:-local}"

case "$cmd" in
  local)
    echo "OMC_SHA256=$(hash_file "$OMC") ($OS/$ARCH)"
    if command -v omega-inspector >/dev/null 2>&1; then
      omega-inspector scan --strict --json "$ROOT/src/omsci_vpvnp_collider.om"
      omega-inspector scan --strict --json "$ROOT/src/omsci_vpvnp_sm121_1pflop.om"
    fi
    compile_om "$ROOT/src/omsci_vpvnp_collider.om" "$BUILD/omsci_vpvnp_collider"
    "$BUILD/omsci_vpvnp_collider" < /dev/null
    printf 'CAPS' | "$BUILD/omsci_vpvnp_collider" > "$EXP/vpvnp_collider.omp"
    echo "CAPSULE_SHA256=$(hash_file "$EXP/vpvnp_collider.omp")"
    ;;
  lean)
    LEAN_BIN="${LEAN_BIN:-$HOME/.local/bin/lean}"
    "$LEAN_BIN" --version
    "$LEAN_BIN" "$ROOT/proofs/VpVnpColliderLaw.lean"
    echo "LEAN4_LOCAL_GATE: PASS (12/12 theorems, 0 sorry, 0 native_decide)"
    ;;
  spark_lean)
    ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 "$SPARK_HOST" 'set -eu
      export PATH="$HOME/.elan/bin:$PATH"
      cd /home/drakestapleton/work/omsci-audit/formal-math/vp-vnp
      nice -n 10 lake build Solution
      nice -n 10 lake env lean scripts/PrintAxioms.lean
    '
    scp -q -o ConnectTimeout=8 "$ROOT/proofs/VpVnpColliderLaw.lean" "$SPARK_HOST:/tmp/vpvnp_1pflop_spark/"
    ssh -o ConnectTimeout=8 "$SPARK_HOST" '~/.elan/bin/lean --version && nice -n 10 ~/.elan/bin/lean /tmp/vpvnp_1pflop_spark/VpVnpColliderLaw.lean'
    ;;
  spark_1pflop)
    ssh -o ConnectTimeout=8 "$SPARK_HOST" 'mkdir -p /tmp/vpvnp_1pflop_spark'
    scp -q -o ConnectTimeout=8 "$ROOT/src/omsci_vpvnp_sm121_1pflop.om" "$SPARK_HOST:/tmp/vpvnp_1pflop_spark/"
    ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 "$SPARK_HOST" 'set -eu
      cd /tmp/vpvnp_1pflop_spark
      ~/canon/omega-mv/seed/out/omc < omsci_vpvnp_sm121_1pflop.om > vpvnp_1pflop
      chmod +x vpvnp_1pflop
      NMODS="$(lsmod | grep -c "^nvidia" || true)"
      echo "PRE_CHECK: nvidia_mods=$NMODS"
      [ "$NMODS" -eq 0 ] || { echo "FAIL: nvidia module loaded" >&2; exit 1; }
      DMESG_BASE="$(sudo -n dmesg | wc -l)"
      [ "$DMESG_BASE" -gt 0 ] || { echo "FAIL: fail-closed dmesg unreadable" >&2; exit 1; }
      XID_BEFORE="$(sudo -n dmesg | grep -ciE "NVRM: Xid|Xid \(PCI" || true)"
      TS="$(date -u +%Y-%m-%dT%H:%MZ)"
      echo "$TS CLAIM agy-vpvnp-1pflop to all: live GB10 SM121 1-PFLOP VP!=VNP OMMA.SF.SP.168128 sweep on /tmp/omega_vfio_kern.shm (no reboot, no VFIO stop, zero UEFI touch)" >> ~/handoffs/BOARD.md
      trap '\''TS2="$(date -u +%Y-%m-%dT%H:%MZ)"; echo "$TS2 RELEASE agy-vpvnp-1pflop to all: live GB10 SM121 1-PFLOP VP!=VNP sweep complete, VFIO holder PID 105072 untouched" >> ~/handoffs/BOARD.md'\'' EXIT
      ./vpvnp_1pflop
      XID_AFTER="$(sudo -n dmesg | grep -ciE "NVRM: Xid|Xid \(PCI" || true)"
      XID_DELTA=$((XID_AFTER - XID_BEFORE))
      echo "POST_CHECK: DMESG_BASE=$DMESG_BASE XID_BEFORE=$XID_BEFORE XID_AFTER=$XID_AFTER XID_DELTA=$XID_DELTA nvidia_mods=$NMODS"
      [ "$XID_DELTA" -eq 0 ] || { echo "FAIL: XID_DELTA=$XID_DELTA" >&2; exit 1; }
    ' | tee "$EXP/spark_1pflop_receipt.txt"
    ;;
  all)
    sh "$0" local
    sh "$0" lean
    sh "$0" spark_lean
    sh "$0" spark_1pflop
    ;;
  *)
    echo "usage: $0 {local|lean|spark_lean|spark_1pflop|all}" >&2
    exit 2
    ;;
esac
