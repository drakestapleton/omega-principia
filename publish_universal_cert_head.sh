#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_universal_cert_head.sh -- Hardened Pure-OM-2 gated publisher for oz_universal_cert_head
# Delegates to publish_bundle.sh for 100% per-record SHA256SUMS.txt, .om source attachment,
# normalized metadata, and actions/newversion safety (never uploads partial universal_cert_head_SHA256SUMS.txt).
# Usage: sh publish_universal_cert_head.sh [--zenodo-only | --alphaxiv-only] [--dry-run]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
SLUG="oz_universal_cert_head"
AX_SLUG="universal-6bit-certified-vocab-heads-17-models"

EXTRA_FLAGS=""
for arg in "$@"; do
  case "$arg" in
    --zenodo-only|--alphaxiv-only|--dry-run) EXTRA_FLAGS="$EXTRA_FLAGS $arg" ;;
    *) echo "Usage: $0 [--zenodo-only | --alphaxiv-only] [--dry-run]" >&2; exit 2 ;;
  esac
done

# shellcheck disable=SC2086
exec sh "$ROOT/publish_bundle.sh" $EXTRA_FLAGS \
  --attach "$ROOT/paper/${SLUG}.cff" \
  --attach "$ROOT/src/omsci_universal_cert_head.om" \
  "$SLUG" UniversalCertHeadZoo.lean "$AX_SLUG"
