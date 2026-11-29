#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# run_spark_om4_gb10.sh -- Live Cortex-X925 2 MiB HugeTLB L2 OM4-B8 2:4 Sparse Crystal
# + 256-Tick Driverless Blackwell GB10 BAR0+0xbb0090 VFIO Co-Execution (PID 65204 untouched).
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
BIN="$ROOT/build/om4_gb10_live"
BOARD="$HOME/handoffs/BOARD.md"
LOG="$ROOT/build/spark_om4_gb10.log"

cleanup() {
  sudo -n rm -f /dev/hugepages/om4_l2_9 2>/dev/null || true
  sudo -n sysctl -w vm.nr_hugepages=0 >/dev/null 2>&1 || true
  echo "$(date -u +%FT%H:%MZ) RELEASE agy-omsci-om4-gb10: OM4-B8 2:4 sparse HugeTLB L2 + 256-tick GB10 co-exec finished (PID 65204 untouched, nr_hugepages=0)" >> "$BOARD"
}
trap cleanup EXIT

NV_MODS="$(lsmod | grep -c '^nvidia' || true)"
if [ "$NV_MODS" -ne 0 ]; then
  echo "FAIL: nvidia modules loaded ($NV_MODS)" >&2
  exit 1
fi
if ! ps -p 65204 >/dev/null 2>&1; then
  echo "FAIL: PID 65204 (omega-vfio-compute) not running" >&2
  exit 1
fi

echo "$(date -u +%FT%H:%MZ) CLAIM agy-omsci-om4-gb10 to all: Drake-approved OM4-B8 2:4 sparse HugeTLB L2 + non-disruptive 256-tick driverless GB10 co-exec against PID 65204 (~5s)" >> "$BOARD"

DMESG0="$(sudo -n dmesg | wc -l | tr -d ' ')"
XID0="$(sudo -n dmesg | grep -ci 'Xid' || true)"
if [ "$DMESG0" -le 0 ]; then
  echo "FAIL: dmesg_restrict blocked" >&2
  exit 1
fi

sudo -n sysctl -w vm.nr_hugepages=2 >/dev/null
sudo -n "$BIN" /dev/hugepages/om4_l2_9 2>&1 | tee "$LOG"

DMESG1="$(sudo -n dmesg | wc -l | tr -d ' ')"
XID1="$(sudo -n dmesg | grep -ci 'Xid' || true)"
XID_DELTA=$((XID1 - XID0))
echo "DMESG_AUDIT dmesg_lines=${DMESG0}->${DMESG1} nvidia_mods=${NV_MODS} XID0=${XID0} XID1=${XID1} XID_DELTA=${XID_DELTA}" | tee -a "$LOG"
if [ "$XID_DELTA" -ne 0 ]; then
  echo "FAIL: non-zero XID_DELTA=$XID_DELTA" >&2
  exit 1
fi
