#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_bundle.sh -- Pure-OM-2 gated live dual-publisher for Zenodo (DOI) + alphaXiv (MCP v1)
# Usage: sh publish_bundle.sh [--alphaxiv-only] <stem> <lean_file> <alphaxiv_slug>
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
ALPHAXIV_ONLY="0"
ZENODO_ONLY="0"
if [ "${1:-}" = "--alphaxiv-only" ]; then
  ALPHAXIV_ONLY="1"
  shift
elif [ "${1:-}" = "--zenodo-only" ]; then
  ZENODO_ONLY="1"
  shift
fi

STEM="${1:-}"
LEAN_FILE="${2:-}"
SLUG="${3:-unused}"

if [ -z "$STEM" ] || [ -z "$LEAN_FILE" ]; then
  echo "Usage: $0 [--zenodo-only | --alphaxiv-only] <stem> <lean_file> [alphaxiv_slug]" >&2
  exit 2
fi

# Strip accidental leading YYMM. prefix (alphaXiv prepends YYMM. automatically)
SLUG="${SLUG#2611.}"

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

# 1. Fail-closed pure-OM-2 gatekeepers (Zenodo LIVE1; alphaXiv only if not --zenodo-only)
ZEN_AUTH="$({ printf 'LIVE1'; cat "$CAPSULE"; } | "$ROOT/build/omsci_zenodo")"
ZEN_EP="$(printf '%s\n' "$ZEN_AUTH" | sed -n 's/^ENDPOINT=//p')"
if [ "$ZENODO_ONLY" = "0" ]; then
  AX_AUTH="$({ printf 'PUBX1'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
  DISC_AUTH="$({ printf 'DISC1'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
  AX_EP="$(printf '%s\n' "$AX_AUTH" | sed -n 's/^ENDPOINT=//p')"
  SUB_EP="$(printf '%s\n' "$DISC_AUTH" | sed -n 's/^ENDPOINT=//p')"
  AI_DISC="$(printf '%s\n' "$AX_AUTH" | sed -n 's/^AI_DISCLOSURE=//p')"
fi

# 2. Fetch tokens from env or Atlas Vault / config on Spark with LAN fallback (never echo tokens)
resolve_spark_host() {
  if ssh -o ControlPath=none -o ConnectTimeout=5 -o BatchMode=yes spark true >/dev/null 2>&1; then
    printf 'spark'
  elif ssh -o ControlPath=none -o ConnectTimeout=5 -o BatchMode=yes drakestapleton@192.168.1.108 true >/dev/null 2>&1; then
    printf 'drakestapleton@192.168.1.108'
  else
    printf ''
  fi
}
ZEN_TOKEN="${ZENODO_TOKEN:-}"
SPARK_HOST=""
if [ "$ALPHAXIV_ONLY" = "0" ] && [ -z "$ZEN_TOKEN" ]; then
  SPARK_HOST="$(resolve_spark_host)"
  if [ -n "$SPARK_HOST" ]; then
    ZEN_TOKEN="$(ssh -o ControlPath=none -o ConnectTimeout=8 -o BatchMode=yes "$SPARK_HOST" '~/.local/bin/atlas-vault get ZENODO_TOKEN 2>/dev/null || cat ~/.config/zenodo/token 2>/dev/null' 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
fi
AX_KEY="${ALPHAXIV_API_KEY:-}"
if [ "$ZENODO_ONLY" = "0" ] && [ -z "$AX_KEY" ]; then
  if [ -z "$SPARK_HOST" ]; then
    SPARK_HOST="$(resolve_spark_host)"
  fi
  if [ -n "$SPARK_HOST" ]; then
    AX_KEY="$(ssh -o ControlPath=none -o ConnectTimeout=8 -o BatchMode=yes "$SPARK_HOST" '~/.local/bin/atlas-vault get ALPHAXIV_API_KEY' 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
fi
if [ "$ALPHAXIV_ONLY" = "0" ] && [ -z "$ZEN_TOKEN" ]; then
  echo "FAIL: missing ZENODO_TOKEN" >&2
  exit 69
fi
if [ "$ZENODO_ONLY" = "0" ] && [ -z "$AX_KEY" ]; then
  echo "FAIL: missing ALPHAXIV_API_KEY" >&2
  exit 69
fi

# 3. Zenodo: create deposit, upload artifacts, publish live DOI (unless --alphaxiv-only)
if [ "$ALPHAXIV_ONLY" = "0" ]; then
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
fi

if [ "$ZENODO_ONLY" = "1" ]; then
  exit 0
fi

# Helper: auto-discard any stale/in-progress alphaXiv draft via pure-OM-2 DISC1 authorized endpoint
discard_stale_draft() {
  CUR_JSON="$(curl -fsS "$SUB_EP/current" -H "Authorization: Bearer $AX_KEY" 2>/dev/null || true)"
  STALE_ID="$(printf '%s' "$CUR_JSON" | grep -o '"id": *"[^"]*"' | head -n 1 | sed 's/.*"id": *"\([^"]*\)".*/\1/' || true)"
  if [ -n "$STALE_ID" ]; then
    DEL_TOKEN="${ALPHAXIV_OAUTH_TOKEN:-$AX_KEY}"
    TMP_DEL="$(mktemp)"
    HTTP_CODE="$(curl -sS -o "$TMP_DEL" -w '%{http_code}' -X DELETE "$SUB_EP/$STALE_ID" -H "Authorization: Bearer $DEL_TOKEN")"
    DEL_BODY="$(cat "$TMP_DEL")"
    rm -f "$TMP_DEL"
    if [ "$HTTP_CODE" = "200" ] || [ "$HTTP_CODE" = "204" ]; then
      echo "[$STEM] Stale draft $STALE_ID discarded."
      return 0
    fi
    if [ "$HTTP_CODE" = "403" ] && printf '%s' "$DEL_BODY" | grep -q "API keys cannot access this endpoint"; then
      echo "[$STEM] BLOCKED (HTTP 403): active alphaXiv draft $STALE_ID blocks publish_paper and alphaXiv restricts DELETE to OAuth/web sessions." >&2
      echo "[$STEM] Set ALPHAXIV_OAUTH_TOKEN or click Discard once at https://www.alphaxiv.org/submit, then re-run." >&2
      exit 68
    fi
    echo "[$STEM] WARN: DELETE $STALE_ID returned HTTP $HTTP_CODE ($DEL_BODY)" >&2
  fi
}

# 4. alphaXiv: auto-discard any stale draft, upload PDF, then publish_paper via MCP v1
discard_stale_draft

echo "[$STEM] Uploading PDF to alphaXiv..."
UP_JSON="$(curl -fsS -X POST "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads" \
  -H "Content-Type: application/pdf" \
  --data-binary @"$PDF_FILE")"
PDF_ID="$(printf '%s' "$UP_JSON" | sed -n 's/.*"pdfId": *"\([^"]*\)".*/\1/p' | head -n 1)"
if [ -z "$PDF_ID" ]; then
  echo "FAIL: could not parse pdfId from alphaXiv upload: $UP_JSON" >&2
  exit 71
fi
echo "[$STEM] alphaXiv pdfId=$PDF_ID — publishing via MCP v1 (slug=$SLUG)..."
PAYLOAD="$(printf '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","url_slug":"%s","authors":["M. Drake Stapleton"],"ai_disclosure":%s}}}' "$PDF_ID" "$SLUG" "$AI_DISC")"
AX_RESP="$(curl -fsS -X POST "$AX_EP" \
  -H "Authorization: Bearer $AX_KEY" \
  -H "Content-Type: application/json" \
  -H "Accept: application/json, text/event-stream" \
  -d "$PAYLOAD" | sed -n 's/^data: //p')"

# If a slug collision or race left a draft in progress, auto-discard and retry once with default title slug
if printf '%s' "$AX_RESP" | grep -q '"isError":true'; then
  echo "[$STEM] alphaXiv returned error: $AX_RESP — discarding draft and retrying with default slug..."
  discard_stale_draft
  PAYLOAD_RETRY="$(printf '{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","authors":["M. Drake Stapleton"],"ai_disclosure":%s}}}' "$PDF_ID" "$AI_DISC")"
  AX_RESP="$(curl -fsS -X POST "$AX_EP" \
    -H "Authorization: Bearer $AX_KEY" \
    -H "Content-Type: application/json" \
    -H "Accept: application/json, text/event-stream" \
    -d "$PAYLOAD_RETRY" | sed -n 's/^data: //p')"
fi

printf '%s\n' "$AX_RESP" > "$ROOT/paper/$STEM.alphaxiv.json"
AX_URL="$(printf '%s' "$AX_RESP" | grep -o 'https://www\.alphaxiv\.org/abs/[^\\"]*' | head -n 1 || true)"
echo "[$STEM] ALPHAXIV PUBLISHED: $AX_URL"
if [ -n "$AX_URL" ]; then
  curl -fsSI "$AX_URL" | head -n 1
fi

if [ -x "$ROOT/scripts/sync_library_sites.sh" ] && [ -d "$HOME/git/aienos.com.git" ]; then
  sh "$ROOT/scripts/sync_library_sites.sh" || true
elif command -v ssh >/dev/null 2>&1; then
  ssh -o BatchMode=yes -o ConnectTimeout=5 spark 'setsid -f "$HOME/.local/bin/omega-library-autosync" >> "$HOME/.local/state/bazinga-git/library-autosync.log" 2>&1 </dev/null' 2>/dev/null || true
fi
