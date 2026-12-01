#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_oz_om4.sh -- Hardened Pure-OM-2 gated publisher for OM4 Exact 4-Bit Sub-Lattice
# Delegates to publish_bundle.sh for 100% per-record SHA256SUMS.txt, .om source attachment,
# normalized metadata, and actions/newversion safety (never uploads pre-existing oz_om4_SHA256SUMS.txt).
# Usage: sh publish_oz_om4.sh [--zenodo-only | --alphaxiv-only] [--dry-run]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
STEM="oz_om4_lattice"
SLUG="om4-exact-4-bit-signed-integer-sub-lattice-gb10"

EXTRA_FLAGS=""
for arg in "$@"; do
  case "$arg" in
    --zenodo-only|--alphaxiv-only|--dry-run) EXTRA_FLAGS="$EXTRA_FLAGS $arg" ;;
    *) echo "Usage: $0 [--zenodo-only | --alphaxiv-only] [--dry-run]" >&2; exit 2 ;;
  esac
done

# shellcheck disable=SC2086
exec sh "$ROOT/publish_bundle.sh" $EXTRA_FLAGS \
  --attach "$ROOT/paper/$STEM.cff" \
  --attach "$ROOT/specs/OM4_SUBEXTENSION_SPEC.md" \
  --attach "$ROOT/proofs/Om4PackProofs.lean" \
  --attach "$ROOT/receipts/wolfram_om4_lattice_checks.md" \
  --attach "$ROOT/src/om4_pack.om" \
  --attach "$ROOT/src/om4_gb10_live.om" \
  --attach "$ROOT/src/omsci_oz_om4_witness.om" \
  --attach "$ROOT/src/omsci_oz_om4_publish.om" \
  "$STEM" Om4LatticeProofs.lean "$SLUG"
