#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_zenodo.sh -- Hardened Pure-OM-2 gated Zenodo publisher for inaugural paper
# Delegates to publish_bundle.sh so per-record SHA256SUMS.txt (never repo-wide SHA256SUMS.txt),
# .om source discovery, metadata normalization, and actions/newversion are always enforced.
# Usage: sh publish_zenodo.sh [--sandbox | --prod] [--publish] [--dry-run]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
MODE="SBOX"
EXPL="0"
DRY_RUN="0"

for arg in "$@"; do
  case "$arg" in
    --sandbox) MODE="SBOX" ;;
    --prod)
      if [ "$MODE" != "LIVE" ]; then MODE="DRFT"; fi
      ;;
    --publish)
      MODE="LIVE"
      EXPL="1"
      ;;
    --dry-run) DRY_RUN="1" ;;
    *)
      echo "Usage: $0 [--sandbox | --prod] [--publish] [--dry-run]" >&2
      exit 2
      ;;
  esac
done

set -- \
  --zenodo-only \
  --pdf "$ROOT/paper/paper.pdf" \
  --tex "$ROOT/paper/paper.tex" \
  --capsule "$ROOT/paper/inaugural.omp" \
  --meta "$ROOT/paper/.zenodo.json" \
  --pub-record "$ROOT/paper/publication.json" \
  --attach "$ROOT/paper/CITATION.cff" \
  --attach "$ROOT/src/omsci_core.om" \
  --attach "$ROOT/src/omsci_publish.om" \
  --attach "$ROOT/src/omsci_zenodo.om"

if [ "$MODE" = "SBOX" ]; then
  set -- --sandbox "$@"
elif [ "$MODE" != "LIVE" ] || [ "$EXPL" != "1" ]; then
  set -- --draft "$@"
fi
if [ "$DRY_RUN" = "1" ]; then
  set -- --dry-run "$@"
fi

exec sh "$ROOT/publish_bundle.sh" "$@" inaugural OmsciSoundness.lean
