#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_cert_mtp_head.sh -- Hardened Pure-OM-2 gated publisher for oz_cert_mtp_head
# Delegates to publish_bundle.sh for 100% per-record SHA256SUMS.txt, .om source attachment,
# normalized metadata, and actions/newversion safety (never uploads partial cert_mtp_head_SHA256SUMS.txt).
# Usage: sh publish_cert_mtp_head.sh [--reuse-id <dep_id>] [--zenodo] [--alphaxiv] [--all] [--dry-run]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
DO_ZEN="0"
DO_AX="0"
DRY_RUN="0"
REUSE_ID=""
SLUG="oz_cert_mtp_head"
AX_SLUG="sub-gb-certified-vocab-heads-asymmetric-mtp"

while [ $# -gt 0 ]; do
  case "$1" in
    --reuse-id) REUSE_ID="${2:-}"; shift 2 ;;
    --zenodo)   DO_ZEN="1"; shift ;;
    --alphaxiv) DO_AX="1"; shift ;;
    --all)      DO_ZEN="1"; DO_AX="1"; shift ;;
    --dry-run)  DRY_RUN="1"; shift ;;
    *) echo "Usage: $0 [--reuse-id <dep_id>] [--zenodo] [--alphaxiv] [--all] [--dry-run]" >&2; exit 2 ;;
  esac
done

if [ "$DO_ZEN" = "0" ] && [ "$DO_AX" = "0" ]; then
  DO_ZEN="1"
  DO_AX="1"
fi

set -- \
  --attach "$ROOT/paper/${SLUG}.cff" \
  --attach "$ROOT/src/omsci_cert_mtp_witness.om" \
  --attach "$ROOT/src/omsci_cert_mtp_pub.om" \
  --attach "$ROOT/src/omsci_cert_mtp_spark_real.om"

if [ "$DO_ZEN" = "1" ] && [ "$DO_AX" = "0" ]; then
  set -- --zenodo-only "$@"
elif [ "$DO_ZEN" = "0" ] && [ "$DO_AX" = "1" ]; then
  set -- --alphaxiv-only "$@"
fi
if [ -n "$REUSE_ID" ]; then
  set -- --parent-id "$REUSE_ID" "$@"
fi
if [ "$DRY_RUN" = "1" ]; then
  set -- --dry-run "$@"
fi

exec sh "$ROOT/publish_bundle.sh" "$@" "$SLUG" CertifiedMtpHead.lean "$AX_SLUG"
