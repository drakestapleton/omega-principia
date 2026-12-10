#!/bin/sh
set -eu
BIN=/tmp/ym_bip_ti/su3_bipartite_ti
OUT=/tmp/ym_bip_ti/runs
JOBS=/tmp/ym_bip_ti/jobs.txt
rm -rf "$OUT" "$JOBS"
mkdir -p "$OUT"

LAM_GRID="0 2000 4000 7000 10000 14000 18000 25000 35000 50000 75000 120000 200000 350000 700000 1500000 3000000"
BETA_GRID="0 500 1000 1500 2000 2500 3000 3500 4000 4500 5000 5500 6000"

idx=1000

# 1. WALL_TI at beta=6.0 on L=8 (nTherm=80, nMeas=240, nSep=1, nHit=6)
for ph in 1 2 3; do
  for lam in $LAM_GRID; do
    for init in 0 1; do
      idx=$((idx + 1))
      printf "%s/wall_L8_p%s_l%s_i%s.log|%s wall %s 8 6000 %s 80 240 1 6 %s %s\n" \
        "$OUT" "$ph" "$lam" "$init" "$BIN" "$ph" "$lam" "$idx" "$init" >> "$JOBS"
    done
  done
done

# 2. WALL_TI at beta=6.0 on L=4 (nTherm=160, nMeas=800, nSep=2, nHit=6)
for ph in 1 2 3; do
  for lam in $LAM_GRID; do
    for init in 0 1; do
      idx=$((idx + 1))
      printf "%s/wall_L4_p%s_l%s_i%s.log|%s wall %s 4 6000 %s 160 800 2 6 %s %s\n" \
        "$OUT" "$ph" "$lam" "$init" "$BIN" "$ph" "$lam" "$idx" "$init" >> "$JOBS"
    done
  done
done

# 3. BETA_TI (0 -> 6.0) on L=8
for b in $BETA_GRID; do
  for init in 0 1; do
    idx=$((idx + 1))
    printf "%s/uncon_L8_b%s_i%s.log|%s uncon 8 %s 80 240 1 2 %s %s\n" \
      "$OUT" "$b" "$init" "$BIN" "$b" "$idx" "$init" >> "$JOBS"
  done
  for ph in 1 2; do
    for init in 0 1; do
      idx=$((idx + 1))
      printf "%s/con_L8_p%s_b%s_i%s.log|%s con %s 8 %s 80 240 1 6 %s %s\n" \
        "$OUT" "$ph" "$b" "$init" "$BIN" "$ph" "$b" "$idx" "$init" >> "$JOBS"
    done
  done
done

# 4. BETA_TI (0 -> 6.0) on L=4
for b in $BETA_GRID; do
  for init in 0 1; do
    idx=$((idx + 1))
    printf "%s/uncon_L4_b%s_i%s.log|%s uncon 4 %s 160 800 2 2 %s %s\n" \
      "$OUT" "$b" "$init" "$BIN" "$b" "$idx" "$init" >> "$JOBS"
  done
  for ph in 1 2; do
    for init in 0 1; do
      idx=$((idx + 1))
      printf "%s/con_L4_p%s_b%s_i%s.log|%s con %s 4 %s 160 800 2 6 %s %s\n" \
        "$OUT" "$ph" "$b" "$init" "$BIN" "$ph" "$b" "$idx" "$init" >> "$JOBS"
    done
  done
done

# 5. HAAR_MC at beta=0: L=4 (8 x 30,000 = 240,000 draws), L=8 (8 x 1,000 = 8,000 draws)
for s in 1 2 3 4 5 6 7 8; do
  idx=$((idx + 1))
  printf "%s/haar_L4_s%s.log|%s haar 4 30000 %s\n" "$OUT" "$s" "$BIN" "$idx" >> "$JOBS"
done
for s in 1 2 3 4 5 6 7 8; do
  idx=$((idx + 1))
  printf "%s/haar_L8_s%s.log|%s haar 8 1000 %s\n" "$OUT" "$s" "$BIN" "$idx" >> "$JOBS"
done

# 6. L=8 beta=0 WALL_TI anchor check (EVEN & ALL at lam=0, 10, 100)
for ph in 1 2; do
  for lam in 0 10000 100000; do
    for init in 0 1; do
      idx=$((idx + 1))
      printf "%s/wall0_L8_p%s_l%s_i%s.log|%s wall %s 8 0 %s 30 100 1 6 %s %s\n" \
        "$OUT" "$ph" "$lam" "$init" "$BIN" "$ph" "$lam" "$idx" "$init" >> "$JOBS"
    done
  done
done

TOTAL=$(wc -l < "$JOBS")
echo "LAUNCHING $TOTAL JOBS ON CORES 0-7 (NI=0, xargs -P 8) AT $(date -u +%FT%TZ)"
t0=$(date +%s)
taskset -c 0-7 xargs -P 8 -I {} sh -c '
  line="{}"
  out="${line%%|*}"
  cmd="${line#*|}"
  $cmd > "$out"
' < "$JOBS"
t1=$(date +%s)
echo "COMPLETED $TOTAL JOBS IN $((t1 - t0))s AT $(date -u +%FT%TZ)"

# Concatenate all MODE= summary lines deterministically
LC_ALL=C ls "$OUT"/*.log | sort | xargs grep "^MODE=" > /tmp/ym_bip_ti/all_runs_summary.txt
echo "SUMMARY_LINES=$(wc -l < /tmp/ym_bip_ti/all_runs_summary.txt)"
grep -c "BIPARTITE_RUN_DONE status=OK" "$OUT"/*.log | awk -F: "{if (\$2 != 1) print \"FAIL:\", \$0}" | head -n 20
