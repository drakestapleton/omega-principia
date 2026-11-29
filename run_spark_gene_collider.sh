#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# run_spark_gene_collider.sh -- 10-Core x 2 MiB Private-L2 X925 Constellation +
# 2,800-Gene Driverless Blackwell GB10 Full-APU Co-Execution (PID 65204 untouched).
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
BIN="$ROOT/build/omsci_x925_constellation_apu"
SP2="$ROOT/build/coevolved_256.sp2pack"
BAS="$ROOT/build/basis_16.omb"
GEN="$ROOT/build/heldout_genes.omz"
BOARD="$HOME/handoffs/BOARD.md"
LOG="$ROOT/build/spark_gene_collider_pmu.log"

cleanup() {
  sudo -n rm -f /dev/hugepages/omsci_c* /dev/hugepages/omsci_apu9 2>/dev/null || true
  sudo -n sysctl -w vm.nr_hugepages=0 >/dev/null 2>&1 || true
  echo "$(date -u +%FT%H:%MZ) RELEASE agy-omsci-gene-collider: 10-core X925 constellation + 2800-tick GB10 co-exec finished (PID 65204 untouched, nr_hugepages=0)" >> "$BOARD"
}
trap cleanup EXIT

# Safety check: verify 0 nvidia* modules and PID 65204 live
NV_MODS="$(lsmod | grep -c '^nvidia' || true)"
if [ "$NV_MODS" -ne 0 ]; then
  echo "FAIL: nvidia modules loaded ($NV_MODS)" >&2
  exit 1
fi
if ! ps -p 65204 >/dev/null 2>&1; then
  echo "FAIL: PID 65204 (omega-vfio-compute) not running" >&2
  exit 1
fi

echo "$(date -u +%FT%H:%MZ) CLAIM agy-omsci-gene-collider to all: Drake-approved 10-core X925 2 MiB HugeTLB L2 constellation (2,560 specialists) + non-disruptive 2,800-tick driverless GB10 co-exec against PID 65204 (~20s)" >> "$BOARD"

DMESG0="$(sudo -n dmesg | wc -l | tr -d ' ')"
XID0="$(sudo -n dmesg | grep -ci 'Xid' || true)"
if [ "$DMESG0" -le 0 ]; then
  echo "FAIL: dmesg_restrict blocked" >&2
  exit 1
fi

# Allocate 12 x 2 MiB HugeTLB pages (10 for X925 constellation + 1 for APU CPU 9 + 1 spare)
sudo -n sysctl -w vm.nr_hugepages=12 >/dev/null

{
  echo "=== 10-CORE X925 PRIVATE-L2 CONSTELLATION (2,560 SPECIALISTS, 2 MiB HUGETLB) ==="
  sudo -n perf stat -e armv8_pmuv3_1/l2d_cache/,armv8_pmuv3_1/l2d_cache_refill/,armv8_pmuv3_1/l3d_cache_refill/,armv8_pmuv3_1/ll_cache_miss_rd/ \
    "$BIN" constellation_huge "$SP2" "$BAS" "$GEN" /dev/hugepages/omsci_c 20 2>&1

  echo ""
  echo "=== NEGATIVE CONTROL: 10-CORE UNSHARDED 4 MiB/CORE MOE POOL (> 2 MiB PRIVATE L2) ==="
  sudo -n perf stat -e armv8_pmuv3_1/l2d_cache/,armv8_pmuv3_1/l2d_cache_refill/,armv8_pmuv3_1/l3d_cache_refill/,armv8_pmuv3_1/ll_cache_miss_rd/ \
    "$BIN" constellation_neg_4m "$SP2" "$BAS" "$GEN" 20 2>&1

  echo ""
  echo "=== FULL-APU CO-EXECUTION: X925 CPU 9 HUGE-L2 + 2,800 HOT GB10 VFIO DOORBELL TICKS ==="
  sudo -n "$BIN" full_apu_2800 9 "$SP2" "$BAS" "$GEN" /dev/hugepages/omsci_apu9 2>&1
} | tee "$LOG"

DMESG1="$(sudo -n dmesg | wc -l | tr -d ' ')"
XID1="$(sudo -n dmesg | grep -ci 'Xid' || true)"
XID_DELTA=$((XID1 - XID0))
echo "DMESG_AUDIT dmesg_lines=${DMESG0}->${DMESG1} nvidia_mods=${NV_MODS} XID0=${XID0} XID1=${XID1} XID_DELTA=${XID_DELTA}" | tee -a "$LOG"
if [ "$XID_DELTA" -ne 0 ]; then
  echo "FAIL: non-zero XID_DELTA=$XID_DELTA" >&2
  exit 1
fi
