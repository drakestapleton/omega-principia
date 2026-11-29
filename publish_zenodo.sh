#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_zenodo.sh -- Pure-OM-2 gated Zenodo REST API v1 publisher (draft-first, explicit --publish)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
MODE="SBOX"
EXPL="0"
DRY_RUN="0"
CAPSULE="$ROOT/paper/inaugural.omp"
META_JSON="$ROOT/paper/.zenodo.json"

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

if [ ! -x "$ROOT/build/omsci_zenodo" ]; then
  echo "FAIL: build/omsci_zenodo not found. Run sh gate.sh first." >&2
  exit 1
fi
if [ ! -f "$CAPSULE" ] || [ ! -f "$META_JSON" ]; then
  echo "FAIL: paper/inaugural.omp or paper/.zenodo.json missing. Run sh gate.sh first." >&2
  exit 1
fi

AUTH_OUT="$({ printf '%s%s' "$MODE" "$EXPL"; cat "$CAPSULE"; } | "$ROOT/build/omsci_zenodo")"
echo "$AUTH_OUT"

ENDPOINT="$(printf '%s\n' "$AUTH_OUT" | sed -n 's/^ENDPOINT=//p')"
ACTION="$(printf '%s\n' "$AUTH_OUT" | sed -n 's/^ACTION=//p')"

if [ "$DRY_RUN" = "1" ]; then
  echo "DRY_RUN=1: Pure-OM-2 gatekeeper authorized $ACTION -> $ENDPOINT (no network request sent)."
  exit 0
fi

TOKEN="${ZENODO_TOKEN:-}"
KEYFILE="${HOME}/.config/zenodo/token"
if [ -z "$TOKEN" ] && [ -f "$KEYFILE" ]; then
  PERM="$(stat -f '%Lp' "$KEYFILE" 2>/dev/null || stat -c '%a' "$KEYFILE" 2>/dev/null || echo '999')"
  if [ "$PERM" != "600" ]; then
    echo "FAIL: $KEYFILE must have mode 0600 (found $PERM)." >&2
    exit 68
  fi
  TOKEN="$(tr -d ' \t\r\n' < "$KEYFILE")"
fi
if [ -z "$TOKEN" ] && command -v atlas-vault >/dev/null 2>&1; then
  TOKEN="$(atlas-vault get ZENODO_TOKEN 2>/dev/null | tr -d ' \t\r\n' || true)"
fi
if [ -z "$TOKEN" ]; then
  TOKEN="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark '~/.local/bin/atlas-vault get ZENODO_TOKEN' 2>/dev/null | tr -d ' \t\r\n' || true)"
fi

if [ -z "$TOKEN" ]; then
  echo "BLOCKED: Set ZENODO_TOKEN, create ~/.config/zenodo/token (chmod 600), or store ZENODO_TOKEN in Atlas Vault." >&2
  exit 69
fi

DEP_ID=""
if [ "$ACTION" = "MINT_LIVE_DOI" ] && [ -f "$ROOT/paper/publication.json" ]; then
  EXISTING_STATUS="$(sed -n 's/.*"status": *"\([^"]*\)".*/\1/p' "$ROOT/paper/publication.json" | head -n 1)"
  EXISTING_ID="$(sed -n 's/.*"deposition_id": *"\([^"]*\)".*/\1/p' "$ROOT/paper/publication.json" | head -n 1)"
  if [ "$EXISTING_STATUS" = "draft" ] && [ -n "$EXISTING_ID" ]; then
    DEP_ID="$EXISTING_ID"
    echo "Publishing existing verified draft id=$DEP_ID ..."
  fi
fi

if [ -z "$DEP_ID" ]; then
  echo "Creating Zenodo deposit at $ENDPOINT ..."
  DEP_JSON="$(curl -fsS -X POST "$ENDPOINT" \
    -H "Authorization: Bearer $TOKEN" \
    -H "Content-Type: application/json" \
    -d @"$META_JSON")"

  DEP_ID="$(printf '%s' "$DEP_JSON" | sed -n 's/.*"id": *\([0-9][0-9]*\).*/\1/p' | head -n 1)"
  BUCKET="$(printf '%s' "$DEP_JSON" | sed -n 's/.*"bucket": *"\([^"]*\)".*/\1/p' | head -n 1)"
  PRE_DOI="$(printf '%s' "$DEP_JSON" | sed -n 's/.*"prereserve_doi": *{[^}]*"doi": *"\([^"]*\)".*/\1/p' | head -n 1)"

  if [ -z "$DEP_ID" ] || [ -z "$BUCKET" ]; then
    echo "FAIL: Could not parse deposition id or bucket URL from Zenodo response." >&2
    exit 70
  fi

  echo "Created deposit id=$DEP_ID prereserve_doi=$PRE_DOI"
  for f in \
    "$ROOT/paper/paper.pdf" \
    "$ROOT/paper/paper.tex" \
    "$ROOT/paper/inaugural.omp" \
    "$ROOT/paper/CITATION.cff" \
    "$ROOT/proofs/OmsciSoundness.lean" \
    "$ROOT/SHA256SUMS.txt"; do
    if [ -f "$f" ]; then
      bn="$(basename "$f")"
      echo "Uploading $bn ..."
      curl -fsS -X PUT "$BUCKET/$bn" \
        -H "Authorization: Bearer $TOKEN" \
        -H "Content-Type: application/octet-stream" \
        --data-binary @"$f" >/dev/null
    fi
  done
fi

if [ "$ACTION" = "MINT_LIVE_DOI" ]; then
  echo "Publishing deposit $DEP_ID to mint live DOI..."
  PUB_JSON="$(curl -fsS -X POST "$ENDPOINT/$DEP_ID/actions/publish" \
    -H "Authorization: Bearer $TOKEN")"
  LIVE_DOI="$(printf '%s' "$PUB_JSON" | sed -n 's/.*"doi": *"\([^"]*\)".*/\1/p' | head -n 1)"
  printf '{\n  "deposition_id": "%s",\n  "doi": "%s",\n  "status": "published"\n}\n' "$DEP_ID" "$LIVE_DOI" > "$ROOT/paper/publication.json"
  echo "PUBLISHED LIVE DOI: $LIVE_DOI"
else
  printf '{\n  "deposition_id": "%s",\n  "prereserved_doi": "%s",\n  "status": "draft"\n}\n' "$DEP_ID" "$PRE_DOI" > "$ROOT/paper/publication.json"
  echo "DRAFT VERIFIED: id=$DEP_ID prereserved_doi=$PRE_DOI (re-run with --prod --publish to mint live DOI)."
fi
