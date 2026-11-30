#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# run_spark_om4_overnight.sh -- Launch an 8-hour guarded 16-core OMK01 + 48-SM GB10
# 1-PFLOP (OMMA.SF.SP.168128) pure-OM-2 Transformer training session over Zero-NVIDIA VFIO.
set -eu

RUN_DIR="${RUN_DIR:-/home/drakestapleton/work/om4-pflop-overnight-20261129}"
TRAIN_OMK="${TRAIN_OMK:-$RUN_DIR/data/train.omk}"
HELD_OMK="${HELD_OMK:-$RUN_DIR/data/held.omk}"
DUR_SEC="${DUR_SEC:-28800}"
CKPT_SEC="${CKPT_SEC:-900}"
OMMA_ITERS="${OMMA_ITERS:-4096}"
BOARD="${BOARD:-/home/drakestapleton/handoffs/BOARD.md}"
LANE="agy-om4-omk-pflop-overnight"

mkdir -p "$RUN_DIR/bin" "$RUN_DIR/ckpt" "$RUN_DIR/data"
LOG="$RUN_DIR/train_omk.log"
RECEIPT="$RUN_DIR/RECEIPT.md"
CKPT="$RUN_DIR/ckpt/om4_omk_overnight_latest.om4ck"

cleanup() {
  rc=$?
  ts="$(date -u +%FT%H:%MZ)"
  echo "$ts RELEASE $LANE to all: 8h 16-core OMK01 + 1-PFLOP OM4 overnight session finished rc=$rc log=$LOG ckpt=$CKPT" >> "$BOARD"
  {
    echo "# OM4 + OMK01 1-PFLOP Overnight Training Receipt"
    echo ""
    echo "- **Finished (UTC):** $ts"
    echo "- **Exit code:** $rc"
    echo "- **Binary:** \`$RUN_DIR/bin/om4_omk_pflop_trainer\` (16 Grace workers + 48-SM GB10 VFIO)"
    echo "- **Train corpus (OMK01):** \`$TRAIN_OMK\`"
    echo "- **Held corpus (OMK01):** \`$HELD_OMK\`"
    echo "- **Latest checkpoint (OM4OMK01):** \`$CKPT\`"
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
echo "$ts_start CLAIM $LANE to all: 8h 16-core Grace + 48-SM GB10 1-PFLOP OM4 (OMMA.SF.SP.168128) native OMK01 (.omk) training on 256 MiB persistent VFIO buffer (duration=${DUR_SEC}s, ckpt=${CKPT_SEC}s, log=$LOG)" >> "$BOARD"

"$RUN_DIR/bin/om4_omk_pflop_trainer" \
  "$TRAIN_OMK" \
  "$HELD_OMK" \
  "$CKPT" \
  "$DUR_SEC" \
  "$CKPT_SEC" \
  "$OMMA_ITERS"
