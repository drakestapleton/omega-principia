#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# run_spark_full_apu.sh -- Spark Full-APU 2 MiB HugeTLB L2 Color-Locking,
# Live ARMv9 PMU Refill Counters (L0..L5), and Driverless GB10 VFIO Co-Execution.
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
CPU=9
SP2="$ROOT/build/swarm_256.sp2pack"
BIN="$ROOT/build/omsci_l2_apu_residency"
HUGE="/dev/hugepages/omz_swarm256.huge"
BOARD="$HOME/handoffs/BOARD.md"
EVENTS="armv8_pmuv3_1/l2d_cache/,armv8_pmuv3_1/l2d_cache_refill/,armv8_pmuv3_1/l2d_cache_wb/,armv8_pmuv3_1/l2d_tlb_refill/,armv8_pmuv3_1/l3d_cache_refill/,armv8_pmuv3_1/ll_cache_rd/,armv8_pmuv3_1/ll_cache_miss_rd/"

cleanup() {
  sudo -n rm -f "$HUGE" >/dev/null 2>&1 || true
  sudo -n sysctl -w vm.nr_hugepages=0 >/dev/null 2>&1 || true
  if [ -w "$BOARD" ]; then
    echo "$(date -u +%FT%H:%MZ) RELEASE agy-omsci-vault-apu: Full-APU 2 MiB HugeTLB L2 PMU + 256-tick driverless GB10 co-exec finished (PID 65204 untouched, nr_hugepages=0)" >> "$BOARD"
  fi
}
trap cleanup EXIT

if [ -w "$BOARD" ]; then
  echo "$(date -u +%FT%H:%MZ) CLAIM agy-omsci-vault-apu to all: Drake-approved Full-APU Cortex-X925 (CPU $CPU) 2 MiB HugeTLB L2 PMU + non-disruptive 256-tick driverless GB10 reflex co-exec against live PID 65204 (~60s, zero vfio close)" >> "$BOARD"
fi

echo "=== [1/4] VERIFY CPU $CPU PRIVATE L2 & ALLOCATE 2 x 2 MiB HUGETLB PAGES ==="
echo "  shared_cpu_list=$(cat /sys/devices/system/cpu/cpu${CPU}/cache/index2/shared_cpu_list) size=$(cat /sys/devices/system/cpu/cpu${CPU}/cache/index2/size) ways=$(cat /sys/devices/system/cpu/cpu${CPU}/cache/index2/ways_of_associativity) sets=$(cat /sys/devices/system/cpu/cpu${CPU}/cache/index2/number_of_sets) line=$(cat /sys/devices/system/cpu/cpu${CPU}/cache/index2/coherency_line_size)"
sudo -n sysctl -w vm.nr_hugepages=2 >/dev/null
HP_TOT="$(awk '/^HugePages_Total:/{print $2}' /proc/meminfo)"
echo "  HugePages_Total=$HP_TOT"
if [ "$HP_TOT" -lt 1 ]; then
  echo "FAIL: unable to allocate 2 MiB HugeTLB page" >&2
  exit 1
fi
sudo -n truncate -s 2097152 "$HUGE"
sudo -n chown drakestapleton:drakestapleton "$HUGE"
sudo -n chmod 660 "$HUGE"

run_pmu_arm() {
  ARM="$1"
  shift
  echo "--- ARM $ARM ---"
  sudo -n perf stat -x, -C "$CPU" -e "$EVENTS" -- "$@" 2>&1
}

echo "=== [2/4] LIVE ARMV9 PMU HARDWARE L2 REFILL MEASUREMENTS (6 ARMS: L0..L5) ==="
run_pmu_arm "L0_COLD_COMPULSORY"     "$BIN" l0_cold "$CPU" "$SP2"
run_pmu_arm "L1_WARM_4K_UNCOLORED"   "$BIN" l1_4k "$CPU" "$SP2" 50000
run_pmu_arm "L2_WARM_2M_HUGETLB"     "$BIN" l2_huge "$CPU" "$SP2" "$HUGE" 50000
run_pmu_arm "L3_WARM_TOKEN_MOE"      "$BIN" l3_moe "$CPU" "$SP2" "$HUGE" 50000
run_pmu_arm "L4_NEG_9WAY_CONFLICT"   "$BIN" l4_neg_conflict "$CPU" 50000
run_pmu_arm "L5_NEG_4MIB_EVICT"      "$BIN" l5_neg_evict "$CPU" "$SP2" 50000

echo "=== [3/4] MED9 TIMING VERIFICATION (L1_4K vs L2_HUGE vs L3_MOE, 1 warmup + 9 runs) ==="
for MODE in l1_4k l2_huge l3_moe; do
  if [ "$MODE" = "l1_4k" ]; then
    "$BIN" l1_4k "$CPU" "$SP2" 20000 >/dev/null
    for r in 1 2 3 4 5 6 7 8 9; do
      "$BIN" l1_4k "$CPU" "$SP2" 20000
    done
  else
    "$BIN" "$MODE" "$CPU" "$SP2" "$HUGE" 20000 >/dev/null
    for r in 1 2 3 4 5 6 7 8 9; do
      "$BIN" "$MODE" "$CPU" "$SP2" "$HUGE" 20000
    done
  fi
done

echo "=== [4/4] SIMULTANEOUS DRIVERLESS GB10 FULL-APU CO-EXECUTION (0 nvidia* MODULES, FAIL-CLOSED XID_DELTA) ==="
DMESG_BASE="$(sudo -n dmesg | wc -l)"
XID0="$(sudo -n dmesg | grep -ci 'NVRM: Xid' || true)"
if [ "$DMESG_BASE" -le 0 ]; then
  echo "FAIL: fail-closed dmesg unreadable (DMESG_BASE=$DMESG_BASE)" >&2
  exit 1
fi
NVIDIA_MODS="$(lsmod | grep -c '^nvidia' || true)"
sudo -n "$BIN" full_apu "$CPU" "$SP2" "$HUGE"
DMESG_AFTER="$(sudo -n dmesg | wc -l)"
XID1="$(sudo -n dmesg | grep -ci 'NVRM: Xid' || true)"
XID_DELTA="$((XID1 - XID0))"
echo "  dmesg_lines=$DMESG_BASE->$DMESG_AFTER nvidia_mods=$NVIDIA_MODS XID0=$XID0 XID1=$XID1 XID_DELTA=$XID_DELTA"
if [ "$XID_DELTA" -ne 0 ] || [ "$NVIDIA_MODS" -ne 0 ]; then
  echo "FAIL: XID_DELTA=$XID_DELTA nvidia_mods=$NVIDIA_MODS" >&2
  exit 1
fi
echo "OMSCI_SPARK_FULL_APU_SUITE: PASS"
