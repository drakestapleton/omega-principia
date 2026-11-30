#!/bin/sh
set -eu
root=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd)
if [ "$#" != 2 ] || [ "$1" != protocol ] || ! cmp -s "$2" "$root/experiments/adaptive_collider/protocol.tsv"; then
    echo "usage: study_adaptive_collider.sh protocol experiments/adaptive_collider/protocol.tsv" >&2
    exit 2
fi
: "${OMC:?set the local pinned Linux compiler}" "${LEAN:?set the Lean 4 binary}"
exec python3 "$root/scripts/adaptive_collider/study.py" "${COLLIDER_OUT:-$root/build/adaptive-collider}"
