#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# run_spark_om4_overnight.sh -- Launch an 8-hour guarded OM4 (1-PFLOP OMMA.SF.SP.168128)
# pure-OM-2 Transformer training session on DGX Spark GB10 over Zero-NVIDIA VFIO.
set -eu

RUN_DIR="${RUN_DIR:-/home/drakestapleton/work/om4-pflop-overnight-20261129}"
TRAIN_TOK="${TRAIN_TOK:-/home/drakestapleton/work/omega-code-v3/data/train.tok}"
HELD_TOK="${HELD_TOK:-/home/drakestapleton/work/omega-code-v3/data/held.tok}"
DUR_SEC="${DUR_SEC:-28800}"
CKPT_SEC="${CKPT_SEC:-900}"
OMMA_ITERS="${OMMA_ITERS:-512}"
BOARD="${BOARD:-/home/drakestapleton/handoffs/BOARD.md}"
LANE="agy-om4-pflop-overnight"

mkdir -p "$RUN_DIR/bin" "$RUN_DIR/ckpt"
LOG="$RUN_DIR/train.log"
RECEIPT="$RUN_DIR/RECEIPT.md"
CKPT="$RUN_DIR/ckpt/om4_overnight_latest.om4ck"

cleanup() {
  rc=$?
  ts="$(date -u +%FT%H:%MZ)"
  echo "$ts RELEASE $LANE to all: 8h OM4 1-PFLOP overnight session finished rc=$rc log=$LOG ckpt=$CKPT" >> "$BOARD"
  {
    echo "# OM4 1-PFLOP Overnight Training Receipt"
    echo ""
    echo "- **Finished (UTC):** $ts"
    echo "- **Exit code:** $rc"
    echo "- **Binary:** \`$RUN_DIR/bin/om4_pflop_trainer\`"
    echo "- **Train corpus:** \`$TRAIN_TOK\`"
    echo "- **Held corpus:** \`$HELD_TOK\`"
    echo "- **Latest checkpoint:** \`$CKPT\`"
    echo "- **Config:** \`duration_sec=$DUR_SEC\`, \`ckpt_sec=$CKPT_SEC\`, \`omma_iters=$OMMA_ITERS\`"
    echo ""
    echo "## Tail of Telemetry Log"
    echo '```'
    tail -n 20 "$LOG" 2>/dev/null || true
    echo '```'
  } > "$RECEIPT"
}
trap cleanup EXIT

ts_start="$(date -u +%FT%H:%MZ)"
echo "$ts_start CLAIM $LANE to all: 8h pure-OM-2 OM4 (OMMA.SF.SP.168128 1-PFLOP) Transformer training on GB10 256 MiB persistent VFIO buffer (duration=${DUR_SEC}s, ckpt=${CKPT_SEC}s, log=$LOG)" >> "$BOARD"

"$RUN_DIR/bin/om4_pflop_trainer" \
  "$TRAIN_TOK" \
  "$HELD_TOK" \
  "$CKPT" \
  "$DUR_SEC" \
  "$CKPT_SEC" \
  "$OMMA_ITERS"
