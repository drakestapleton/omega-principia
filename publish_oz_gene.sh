#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_oz_gene.sh -- Hardened Pure-OM-2 gated publisher for 24-Byte Executable Gene Collider
# Delegates to publish_bundle.sh for 100% per-record SHA256SUMS.txt, .om source attachment,
# normalized metadata, and actions/newversion safety (never uploads pre-existing oz_gene_SHA256SUMS.txt).
# Usage: sh publish_oz_gene.sh [--zenodo-only | --alphaxiv-only] [--dry-run]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
STEM="oz_gene_collider"
SLUG="sub-microsecond-24-byte-executable-gene-teleportation"

EXTRA_FLAGS=""
for arg in "$@"; do
  case "$arg" in
    --zenodo-only|--alphaxiv-only|--dry-run) EXTRA_FLAGS="$EXTRA_FLAGS $arg" ;;
    *) echo "Usage: $0 [--zenodo-only | --alphaxiv-only] [--dry-run]" >&2; exit 2 ;;
  esac
done

# shellcheck disable=SC2086
exec sh "$ROOT/publish_bundle.sh" $EXTRA_FLAGS \
  --pub-record "$ROOT/paper/monographs/03-wormhole-seed.publication.json" \
  --attach "$ROOT/paper/$STEM.cff" \
  --attach "$ROOT/receipts/wolfram_gene_collider_checks.md" \
  --attach "$ROOT/src/omsci_mdl_coevolve.om" \
  --attach "$ROOT/src/omsci_x925_constellation_apu.om" \
  --attach "$ROOT/src/omsci_gene_teleport.om" \
  --attach "$ROOT/src/omsci_gene_macos.om" \
  --attach "$ROOT/src/omsci_oz_gene_witness.om" \
  --attach "$ROOT/src/omsci_oz_gene_publish.om" \
  "$STEM" GeneColliderProofs.lean "$SLUG"
