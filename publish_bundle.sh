#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_bundle.sh -- Pure-OM-2 gated live dual-publisher for Zenodo (DOI) + alphaXiv (MCP v1)
# Usage: sh publish_bundle.sh <stem> <lean_file> <alphaxiv_slug>
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
STEM="${1:-}"
LEAN_FILE="${2:-}"
SLUG="${3:-}"

if [ -z "$STEM" ] || [ -z "$LEAN_FILE" ] || [ -z "$SLUG" ]; then
  echo "Usage: $0 <stem> <lean_file> <alphaxiv_slug>" >&2
  exit 2
fi

CAPSULE="$ROOT/paper/$STEM.omp"
META_JSON="$ROOT/paper/$STEM.zenodo.json"
PDF_FILE="$ROOT/paper/$STEM.pdf"
TEX_FILE="$ROOT/paper/$STEM.tex"
LEAN_PATH="$ROOT/proofs/$LEAN_FILE"
SUMS_FILE="$ROOT/SHA256SUMS.txt"

for f in "$CAPSULE" "$META_JSON" "$PDF_FILE" "$TEX_FILE" "$LEAN_PATH"; do
  if [ ! -f "$f" ]; then
    echo "FAIL: missing required artifact: $f" >&2
    exit 1
  fi
done

# 1. Fail-closed pure-OM-2 gatekeepers (Zenodo LIVE1 + alphaXiv PUBX1)
ZEN_AUTH="$({ printf 'LIVE1'; cat "$CAPSULE"; } | "$ROOT/build/omsci_zenodo")"
AX_AUTH="$({ printf 'PUBX1'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
ZEN_EP="$(printf '%s\n' "$ZEN_AUTH" | sed -n 's/^ENDPOINT=//p')"
AX_EP="$(printf '%s\n' "$AX_AUTH" | sed -n 's/^ENDPOINT=//p')"
AI_DISC="$(printf '%s\n' "$AX_AUTH" | sed -n 's/^AI_DISCLOSURE=//p')"

# 2. Fetch tokens from env or Atlas Vault on Spark (never echo tokens)
ZEN_TOKEN="${ZENODO_TOKEN:-}"
if [ -z "$ZEN_TOKEN" ]; then
  ZEN_TOKEN="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark '~/.local/bin/atlas-vault get ZENODO_TOKEN' 2>/dev/null | tr -d ' \t\r\n' || true)"
fi
AX_KEY="${ALPHAXIV_API_KEY:-}"
if [ -z "$AX_KEY" ]; then
  AX_KEY="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark '~/.local/bin/atlas-vault get ALPHAXIV_API_KEY' 2>/dev/null | tr -d ' \t\r\n' || true)"
fi
if [ -z "$ZEN_TOKEN" ] || [ -z "$AX_KEY" ]; then
  echo "FAIL: missing ZENODO_TOKEN or ALPHAXIV_API_KEY" >&2
  exit 69
fi

# 3. Zenodo: create deposit, upload artifacts, publish live DOI
echo "[$STEM] Creating Zenodo deposit at $ZEN_EP ..."
DEP_JSON="$(curl -fsS -X POST "$ZEN_EP" \
  -H "Authorization: Bearer $ZEN_TOKEN" \
  -H "Content-Type: application/json" \
  -d @"$META_JSON")"

DEP_ID="$(printf '%s' "$DEP_JSON" | grep -o '"id": *[0-9][0-9]*' | sed 's/.*"id": *//' | head -n 1)"
BUCKET="$(printf '%s' "$DEP_JSON" | grep -o '"bucket": *"[^"]*"' | sed 's/.*"bucket": *"\([^"]*\)"/\1/' | head -n 1)"
if [ -z "$DEP_ID" ] || [ -z "$BUCKET" ]; then
  echo "FAIL: could not parse Zenodo deposition id or bucket" >&2
  exit 70
fi
echo "[$STEM] Zenodo deposit id=$DEP_ID"

for f in "$PDF_FILE" "$TEX_FILE" "$CAPSULE" "$LEAN_PATH" "$SUMS_FILE"; do
  if [ -f "$f" ]; then
    bn="$(basename "$f")"
    echo "[$STEM] Uploading $bn to Zenodo..."
    curl -fsS -X PUT "$BUCKET/$bn" \
      -H "Authorization: Bearer $ZEN_TOKEN" \
      -H "Content-Type: application/octet-stream" \
      --data-binary @"$f" >/dev/null
  fi
done

echo "[$STEM] Publishing Zenodo deposit $DEP_ID ..."
PUB_JSON="$(curl -fsS -X POST "$ZEN_EP/$DEP_ID/actions/publish" \
  -H "Authorization: Bearer $ZEN_TOKEN")"
LIVE_DOI="$(printf '%s' "$PUB_JSON" | grep -o '"doi": *"10\.5281/zenodo\.[0-9]*"' | sed 's/.*"doi": *"\([^"]*\)"/\1/' | head -n 1)"
if [ -z "$LIVE_DOI" ]; then
  LIVE_DOI="10.5281/zenodo.$DEP_ID"
fi
ZEN_URL="https://zenodo.org/records/$DEP_ID"
curl -fsSI "$ZEN_URL" | head -n 1
printf '{\n  "deposition_id": "%s",\n  "doi": "%s",\n  "url": "%s",\n  "status": "published"\n}\n' "$DEP_ID" "$LIVE_DOI" "$ZEN_URL" > "$ROOT/paper/$STEM.publication.json"
echo "[$STEM] ZENODO PUBLISHED: $LIVE_DOI ($ZEN_URL)"

# 4. alphaXiv: upload PDF (NO Authorization header on pdf-uploads!), then publish_paper via MCP v1
echo "[$STEM] Uploading PDF to alphaXiv..."
UP_JSON="$(curl -fsS -X POST "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads" \
  -H "Content-Type: application/pdf" \
  --data-binary @"$PDF_FILE")"
PDF_ID="$(printf '%s' "$UP_JSON" | sed -n 's/.*"pdfId": *"\([^"]*\)".*/\1/p' | head -n 1)"
if [ -z "$PDF_ID" ]; then
  echo "FAIL: could not parse pdfId from alphaXiv upload: $UP_JSON" >&2
  exit 71
fi
echo "[$STEM] alphaXiv pdfId=$PDF_ID — publishing via MCP v1..."
PAYLOAD="$(printf '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","url_slug":"%s","authors":["M. Drake Stapleton"],"ai_disclosure":%s}}}' "$PDF_ID" "$SLUG" "$AI_DISC")"
AX_RESP="$(curl -fsS -X POST "$AX_EP" \
  -H "Authorization: Bearer $AX_KEY" \
  -H "Content-Type: application/json" \
  -H "Accept: application/json, text/event-stream" \
  -d "$PAYLOAD" | sed -n 's/^data: //p')"
printf '%s\n' "$AX_RESP" > "$ROOT/paper/$STEM.alphaxiv.json"
AX_URL="$(printf '%s' "$AX_RESP" | grep -o 'https://www\.alphaxiv\.org/abs/[^\\"]*' | head -n 1 || true)"
echo "[$STEM] ALPHAXIV PUBLISHED: $AX_URL"
if [ -n "$AX_URL" ]; then
  curl -fsSI "$AX_URL" | head -n 1
fi
