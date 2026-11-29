#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_oz_gene.sh -- Pure-OM-2 gated live dual-publisher for 24-Byte Executable Gene Collider (Zenodo DOI + alphaXiv MCP v1)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
STEM="oz_gene_collider"
SLUG="sub-microsecond-24-byte-executable-gene-teleportation"

CAPSULE="$ROOT/paper/$STEM.omp"
META_JSON="$ROOT/paper/$STEM.zenodo.json"
PDF_FILE="$ROOT/paper/$STEM.pdf"
TEX_FILE="$ROOT/paper/$STEM.tex"
CFF_FILE="$ROOT/paper/$STEM.cff"
LEAN_PATH="$ROOT/proofs/GeneColliderProofs.lean"
WOLFRAM_PATH="$ROOT/receipts/wolfram_gene_collider_checks.md"
SUMS_FILE="$ROOT/paper/oz_gene_SHA256SUMS.txt"

for f in "$CAPSULE" "$META_JSON" "$PDF_FILE" "$TEX_FILE" "$CFF_FILE" "$LEAN_PATH" "$WOLFRAM_PATH" "$SUMS_FILE"; do
  if [ ! -f "$f" ]; then
    echo "FAIL: missing required artifact: $f" >&2
    exit 1
  fi
done

# 1. Fail-closed pure-OM-2 gatekeepers (Zenodo LIVE1 + alphaXiv UPLD0 & PUBX1)
ZEN_AUTH="$({ printf 'LIVE1'; cat "$CAPSULE"; } | "$ROOT/build/omsci_zenodo")"
{ printf 'UPLD0'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
AX_AUTH="$({ printf 'PUBX1'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"

ZEN_EP="$(printf '%s\n' "$ZEN_AUTH" | sed -n 's/^ENDPOINT=//p')"
AX_EP="$(printf '%s\n' "$AX_AUTH" | sed -n 's/^ENDPOINT=//p')"
AI_DISC="$(printf '%s\n' "$AX_AUTH" | sed -n 's/^AI_DISCLOSURE=//p')"

# 2. Fetch tokens from env, ~/.config/zenodo/token, or Atlas Vault on Spark (never echo tokens)
ZEN_TOKEN="${ZENODO_TOKEN:-}"
if [ -z "$ZEN_TOKEN" ] && [ -f "$HOME/.config/zenodo/token" ]; then
  ZEN_TOKEN="$(tr -d ' \t\r\n' < "$HOME/.config/zenodo/token")"
fi
if [ -z "$ZEN_TOKEN" ] && command -v atlas-vault >/dev/null 2>&1; then
  ZEN_TOKEN="$(atlas-vault get ZENODO_TOKEN 2>/dev/null | tr -d ' \t\r\n' || true)"
fi
if [ -z "$ZEN_TOKEN" ]; then
  ZEN_TOKEN="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark '~/.local/bin/atlas-vault get ZENODO_TOKEN' 2>/dev/null | tr -d ' \t\r\n' || true)"
fi

AX_KEY="${ALPHAXIV_API_KEY:-}"
if [ -z "$AX_KEY" ] && command -v atlas-vault >/dev/null 2>&1; then
  AX_KEY="$(atlas-vault get ALPHAXIV_API_KEY 2>/dev/null | tr -d ' \t\r\n' || true)"
fi
if [ -z "$AX_KEY" ]; then
  AX_KEY="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark '~/.local/bin/atlas-vault get ALPHAXIV_API_KEY' 2>/dev/null | tr -d ' \t\r\n' || true)"
fi

if [ -z "$ZEN_TOKEN" ] || [ -z "$AX_KEY" ]; then
  echo "FAIL: missing ZENODO_TOKEN or ALPHAXIV_API_KEY" >&2
  exit 69
fi

# 3. Zenodo: create deposit, upload full verified artifact bundle, publish live permanent DOI
echo "[$STEM] Creating Zenodo deposit at $ZEN_EP ..."
DEP_JSON="$(curl -fsS -X POST "$ZEN_EP" \
  -H "Authorization: Bearer $ZEN_TOKEN" \
  -H "Content-Type: application/json" \
  -d @"$META_JSON")"

DEP_ID="$(printf '%s' "$DEP_JSON" | sed -n 's/.*"id": *\([0-9][0-9]*\).*/\1/p' | head -n 1)"
BUCKET="$(printf '%s' "$DEP_JSON" | sed -n 's/.*"bucket": *"\([^"]*\)".*/\1/p' | head -n 1)"
if [ -z "$DEP_ID" ] || [ -z "$BUCKET" ]; then
  echo "FAIL: could not parse Zenodo deposition id or bucket" >&2
  exit 70
fi
echo "[$STEM] Zenodo deposit id=$DEP_ID"

for f in \
  "$PDF_FILE" \
  "$TEX_FILE" \
  "$CAPSULE" \
  "$CFF_FILE" \
  "$LEAN_PATH" \
  "$WOLFRAM_PATH" \
  "$SUMS_FILE" \
  "$ROOT/src/omsci_mdl_coevolve.om" \
  "$ROOT/src/omsci_x925_constellation_apu.om" \
  "$ROOT/src/omsci_gene_teleport.om" \
  "$ROOT/src/omsci_gene_macos.om" \
  "$ROOT/src/omsci_oz_gene_witness.om" \
  "$ROOT/src/omsci_oz_gene_publish.om"; do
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
printf '{\n  "paper": "%s",\n  "deposition_id": "%s",\n  "doi": "%s",\n  "url": "%s",\n  "status": "published"\n}\n' \
  "$STEM" "$DEP_ID" "$LIVE_DOI" "$ZEN_URL" > "$ROOT/paper/$STEM.publication.json"
echo "[$STEM] ZENODO PUBLISHED: $LIVE_DOI ($ZEN_URL)"

# 4. alphaXiv: upload PDF (NO Authorization header on pdf-uploads!), then publish_paper via MCP v1
echo "[$STEM] Uploading PDF to alphaXiv..."
UP_JSON="$(curl -fsS -X POST "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads" \
  -H "Content-Type: application/pdf" \
  --data-binary @"$PDF_FILE")"
printf '%s\n' "$UP_JSON" > "$ROOT/paper/$STEM.alphaxiv_upload.json"
PDF_ID="$(printf '%s' "$UP_JSON" | sed -n 's/.*"pdfId" *: *"\([^"]*\)".*/\1/p' | head -n 1)"
if [ -z "$PDF_ID" ]; then
  echo "FAIL: could not parse pdfId from alphaXiv upload: $UP_JSON" >&2
  exit 71
fi
echo "[$STEM] alphaXiv pdfId=$PDF_ID — publishing via MCP v1 ($SLUG)..."
PAYLOAD="$(printf '{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","url_slug":"%s","ai_disclosure":%s}}}' "$PDF_ID" "$SLUG" "$AI_DISC")"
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
