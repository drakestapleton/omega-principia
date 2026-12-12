#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_oz_series.sh -- Hardened Pure-OM-2 gated publisher for the 5-Paper Omega-Zero Series
# Delegates each paper to publish_bundle.sh for 100% per-record SHA256SUMS.txt (never multi-paper oz_SHA256SUMS.txt),
# .om source attachment, normalized metadata, and automatic actions/newversion.
# Usage: sh publish_oz_series.sh --paper <slug|all> [--sandbox | --prod] [--publish] [--dry-run]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
PAPER=""
MODE="SBOX"
EXPL="0"
DRY_RUN="0"

while [ $# -gt 0 ]; do
  case "$1" in
    --paper)   PAPER="${2:-}"; shift 2 ;;
    --sandbox) MODE="SBOX"; shift ;;
    --prod)
      if [ "$MODE" != "LIVE" ]; then MODE="DRFT"; fi
      shift
      ;;
    --publish) MODE="LIVE"; EXPL="1"; shift ;;
    --dry-run) DRY_RUN="1"; shift ;;
    *)
      echo "Usage: $0 --paper <mdl_crystal|gauge_annihilation|eigen_swarm|zero_file_ring|mdl_reactor|all> [--sandbox | --prod] [--publish] [--dry-run]" >&2
      exit 2
      ;;
  esac
done

if [ -z "$PAPER" ]; then
  echo "FAIL: --paper <slug|all> is required." >&2
  exit 2
fi

publish_one() {
  slug="$1"
  case "$slug" in
    mdl_crystal)        p_om="$ROOT/src/omsci_oz_p1.om"; p_rec="$ROOT/paper/monographs/01-mdl-crystal.publication.json" ;;
    gauge_annihilation) p_om="$ROOT/src/omsci_oz_p2.om"; p_rec="$ROOT/paper/monographs/02-gauge-annihilation.publication.json" ;;
    eigen_swarm)        p_om="$ROOT/src/omsci_oz_p3.om"; p_rec="$ROOT/paper/monographs/04-eigen-swarm.publication.json" ;;
    zero_file_ring)     p_om="$ROOT/src/omsci_oz_p4.om"; p_rec="$ROOT/paper/monographs/06-zero-file-ring.publication.json" ;;
    mdl_reactor)        p_om="$ROOT/src/omsci_oz_p5.om"; p_rec="$ROOT/paper/monographs/05-mdl-reactor.publication.json" ;;
    *) echo "FAIL: Unknown paper slug '$slug'." >&2; exit 2 ;;
  esac

  set -- \
    --zenodo-only \
    --pub-record "$p_rec" \
    --attach "$ROOT/paper/oz_${slug}.cff" \
    --attach "$ROOT/src/omsci_oz_witness.om" \
    --attach "$p_om"

  if [ "$MODE" = "SBOX" ]; then
    set -- --sandbox "$@"
  elif [ "$MODE" != "LIVE" ] || [ "$EXPL" != "1" ]; then
    set -- --draft "$@"
  fi
  if [ "$DRY_RUN" = "1" ]; then
    set -- --dry-run "$@"
  fi

  sh "$ROOT/publish_bundle.sh" "$@" "oz_${slug}" OmegaZeroSeriesProofs.lean
}

if [ "$PAPER" = "all" ]; then
  for s in mdl_crystal gauge_annihilation eigen_swarm zero_file_ring mdl_reactor; do
    publish_one "$s"
  done
else
  publish_one "$PAPER"
fi
