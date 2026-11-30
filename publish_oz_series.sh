#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_oz_series.sh -- Pure-OM-2 gated Zenodo REST API v1 publisher for the 5-Paper Omega-Zero Series
# Usage: sh publish_oz_series.sh --paper <slug|all> [--sandbox | --prod] [--publish] [--dry-run]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
PAPER=""
MODE="SBOX"
EXPL="0"
DRY_RUN="0"

while [ $# -gt 0 ]; do
  case "$1" in
    --paper)
      PAPER="${2:-}"
      shift 2
      ;;
    --sandbox)
      MODE="SBOX"
      shift
      ;;
    --prod)
      if [ "$MODE" != "LIVE" ]; then MODE="DRFT"; fi
      shift
      ;;
    --publish)
      MODE="LIVE"
      EXPL="1"
      shift
      ;;
    --dry-run)
      DRY_RUN="1"
      shift
      ;;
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

if [ ! -x "$ROOT/build/omsci_zenodo" ]; then
  echo "FAIL: build/omsci_zenodo not found. Run sh gate_oz_series.sh first." >&2
  exit 1
fi

get_token() {
  tok="${ZENODO_TOKEN:-}"
  keyfile="${HOME}/.config/zenodo/token"
  if [ -z "$tok" ] && [ -f "$keyfile" ]; then
    perm="$(stat -f '%Lp' "$keyfile" 2>/dev/null || stat -c '%a' "$keyfile" 2>/dev/null || echo '999')"
    if [ "$perm" != "600" ]; then
      echo "FAIL: $keyfile must have mode 0600 (found $perm)." >&2
      exit 68
    fi
    tok="$(tr -d ' \t\r\n' < "$keyfile")"
  fi
  if [ -z "$tok" ] && command -v atlas-vault >/dev/null 2>&1; then
    tok="$(atlas-vault get ZENODO_TOKEN 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
  if [ -z "$tok" ]; then
    tok="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark '~/.local/bin/atlas-vault get ZENODO_TOKEN' 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
  if [ -z "$tok" ]; then
    echo "BLOCKED: Set ZENODO_TOKEN, create ~/.config/zenodo/token (chmod 600), or store ZENODO_TOKEN in Atlas Vault." >&2
    exit 69
  fi
  printf '%s' "$tok"
}

publish_one() {
  slug="$1"
  capsule="$ROOT/paper/oz_${slug}.omp"
  meta_json="$ROOT/paper/oz_${slug}.zenodo.json"
  pub_json_file="$ROOT/paper/oz_${slug}.publication.json"

  if [ ! -f "$capsule" ] || [ ! -f "$meta_json" ]; then
    echo "FAIL: Missing $capsule or $meta_json. Run sh gate_oz_series.sh first." >&2
    exit 1
  fi

  auth_out="$({ printf '%s%s' "$MODE" "$EXPL"; cat "$capsule"; } | "$ROOT/build/omsci_zenodo")"
  echo "=== oz_${slug} ==="
  echo "$auth_out"

  endpoint="$(printf '%s\n' "$auth_out" | sed -n 's/^ENDPOINT=//p')"
  action="$(printf '%s\n' "$auth_out" | sed -n 's/^ACTION=//p')"

  if [ "$DRY_RUN" = "1" ]; then
    echo "DRY_RUN=1: Pure-OM-2 gatekeeper authorized $action -> $endpoint for oz_${slug}"
    return 0
  fi

  token="$(get_token)"
  dep_id=""
  pre_doi=""
  if [ "$action" = "MINT_LIVE_DOI" ] && [ -f "$pub_json_file" ]; then
    existing_status="$(sed -n 's/.*"status": *"\([^"]*\)".*/\1/p' "$pub_json_file" | head -n 1)"
    existing_id="$(sed -n 's/.*"deposition_id": *"\([^"]*\)".*/\1/p' "$pub_json_file" | head -n 1)"
    if [ "$existing_status" = "draft" ] && [ -n "$existing_id" ]; then
      dep_id="$existing_id"
      echo "Publishing existing verified draft id=$dep_id for oz_${slug} ..."
    fi
  fi

  if [ -z "$dep_id" ]; then
    echo "Creating Zenodo deposit for oz_${slug} at $endpoint ..."
    dep_json="$(curl -fsS -X POST "$endpoint" \
      -H "Authorization: Bearer $token" \
      -H "Content-Type: application/json" \
      -d @"$meta_json")"

    dep_id="$(printf '%s' "$dep_json" | sed -n 's/.*"id": *\([0-9][0-9]*\).*/\1/p' | head -n 1)"
    bucket="$(printf '%s' "$dep_json" | sed -n 's/.*"bucket": *"\([^"]*\)".*/\1/p' | head -n 1)"
    pre_doi="$(printf '%s' "$dep_json" | sed -n 's/.*"prereserve_doi": *{[^}]*"doi": *"\([^"]*\)".*/\1/p' | head -n 1)"

    if [ -z "$dep_id" ] || [ -z "$bucket" ]; then
      echo "FAIL: Could not parse deposition id or bucket URL for oz_${slug}." >&2
      exit 70
    fi

    echo "Created deposit id=$dep_id prereserve_doi=$pre_doi"
    for f in \
      "$ROOT/paper/oz_${slug}.pdf" \
      "$ROOT/paper/oz_${slug}.tex" \
      "$ROOT/paper/oz_${slug}.omp" \
      "$ROOT/paper/oz_${slug}.cff" \
      "$ROOT/proofs/OmegaZeroSeriesProofs.lean" \
      "$ROOT/paper/oz_SHA256SUMS.txt"; do
      if [ -f "$f" ]; then
        bn="$(basename "$f")"
        echo "  Uploading $bn ..."
        curl -fsS -X PUT "$bucket/$bn" \
          -H "Authorization: Bearer $token" \
          -H "Content-Type: application/octet-stream" \
          --data-binary @"$f" >/dev/null
      fi
    done
  fi

  if [ "$action" = "MINT_LIVE_DOI" ]; then
    echo "Publishing deposit $dep_id to mint live DOI for oz_${slug} ..."
    pub_resp="$(curl -fsS -X POST "$endpoint/$dep_id/actions/publish" \
      -H "Authorization: Bearer $token")"
    live_doi="$(printf '%s' "$pub_resp" | sed -n 's/.*"doi": *"\([^"]*\)".*/\1/p' | head -n 1)"
    printf '{\n  "paper": "oz_%s",\n  "deposition_id": "%s",\n  "doi": "%s",\n  "status": "published"\n}\n' "$slug" "$dep_id" "$live_doi" > "$pub_json_file"
    echo "PUBLISHED LIVE DOI (oz_${slug}): $live_doi"
  else
    printf '{\n  "paper": "oz_%s",\n  "deposition_id": "%s",\n  "prereserved_doi": "%s",\n  "status": "draft"\n}\n' "$slug" "$dep_id" "$pre_doi" > "$pub_json_file"
    echo "DRAFT VERIFIED (oz_${slug}): id=$dep_id prereserved_doi=$pre_doi"
  fi
}

if [ "$PAPER" = "all" ]; then
  for s in mdl_crystal gauge_annihilation eigen_swarm zero_file_ring mdl_reactor; do
    publish_one "$s"
  done
else
  case "$PAPER" in
    mdl_crystal|gauge_annihilation|eigen_swarm|zero_file_ring|mdl_reactor)
      publish_one "$PAPER"
      ;;
    *)
      echo "FAIL: Unknown paper slug '$PAPER'." >&2
      exit 2
      ;;
  esac
fi
