#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_oz_vault.sh -- Hardened Pure-OM-2 gated publisher for Full-Vault Eigen-Swarm
# Delegates to publish_bundle.sh for 100% per-record SHA256SUMS.txt, .om source attachment,
# normalized metadata, and actions/newversion safety (never uploads pre-existing oz_vault_SHA256SUMS.txt).
# Usage: sh publish_oz_vault.sh [--zenodo-only | --alphaxiv-only] [--dry-run]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
STEM="oz_eigen_swarm_vault"
SLUG="eigen-swarm-full-vault-l2-residency"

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
  --attach "$ROOT/receipts/wolfram_vault_swarm_checks.md" \
  --attach "$ROOT/src/omsci_vault_sieve.om" \
  --attach "$ROOT/src/omsci_kmedoids_20core.om" \
  --attach "$ROOT/src/omsci_moe_vs_swarm.om" \
  --attach "$ROOT/src/omsci_l2_apu_residency.om" \
  --attach "$ROOT/src/omsci_oz_vault_witness.om" \
  --attach "$ROOT/src/omsci_oz_vault_publish.om" \
  "$STEM" EigenSwarmVaultProofs.lean "$SLUG"
