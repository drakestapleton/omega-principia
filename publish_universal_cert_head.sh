#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_universal_cert_head.sh -- Pure-OM-2 gated live publisher (Zenodo + alphaXiv)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
SLUG="oz_universal_cert_head"
AX_SLUG="universal-6bit-certified-vocab-heads-17-models"

CAP="$ROOT/paper/${SLUG}.omp"
PDF="$ROOT/paper/${SLUG}.pdf"
META="$ROOT/paper/${SLUG}.zenodo.json"

get_secret() {
  name="$1"
  val=""
  if command -v atlas-vault >/dev/null 2>&1; then
    val="$(atlas-vault get "$name" 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
  if [ -z "$val" ]; then
    val="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark "~/.local/bin/atlas-vault get $name" 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
  if [ -z "$val" ]; then
    echo "BLOCKED: Missing secret $name in Atlas Vault." >&2
    exit 69
  fi
  printf '%s' "$val"
}

# 1. Zenodo Live Publish
auth_out="$({ printf 'LIVE1'; cat "$CAP"; } | "$ROOT/build/omsci_zenodo")"
echo "=== Zenodo Gatekeeper ($SLUG) ==="
echo "$auth_out"
endpoint="$(printf '%s\n' "$auth_out" | sed -n 's/^ENDPOINT=//p')"
token="${ZENODO_TOKEN:-$(get_secret ZENODO_TOKEN)}"

dep_json="$(curl -fsS -X POST "$endpoint" \
  -H "Authorization: Bearer $token" \
  -H "Content-Type: application/json" \
  -d @"$META")"
dep_id="$(printf '%s' "$dep_json" | sed -n 's/.*"id": *\([0-9][0-9]*\).*/\1/p' | head -n 1)"
bucket="$(printf '%s' "$dep_json" | sed -n 's/.*"bucket": *"\([^"]*\)".*/\1/p' | head -n 1)"
if [ -z "$dep_id" ] || [ -z "$bucket" ]; then
  echo "FAIL: Could not create Zenodo deposit." >&2
  exit 70
fi
echo "  Created deposit id=$dep_id ..."
for f in \
  "$ROOT/paper/${SLUG}.pdf" \
  "$ROOT/paper/${SLUG}.tex" \
  "$ROOT/paper/${SLUG}.omp" \
  "$ROOT/paper/${SLUG}.cff" \
  "$ROOT/proofs/UniversalCertHeadZoo.lean" \
  "$ROOT/paper/universal_cert_head_SHA256SUMS.txt"; do
  if [ -f "$f" ]; then
    bn="$(basename "$f")"
    echo "  Uploading $bn ..."
    curl -fsS -X PUT "${bucket}/${bn}" \
      -H "Authorization: Bearer $token" \
      -H "Content-Type: application/octet-stream" \
      --data-binary @"$f" >/dev/null
  fi
done
pub_resp="$(curl -fsS -X POST "${endpoint}/${dep_id}/actions/publish" \
  -H "Authorization: Bearer $token")"
live_doi="$(printf '%s' "$pub_resp" | sed -n 's/.*"doi": *"\([^"]*\)".*/\1/p' | head -n 1)"
printf '{\n  "paper": "%s",\n  "deposition_id": "%s",\n  "doi": "%s",\n  "status": "published"\n}\n' "$SLUG" "$dep_id" "$live_doi" > "$ROOT/paper/${SLUG}.publication.json"
echo "  PUBLISHED ZENODO: id=$dep_id doi=$live_doi url=https://zenodo.org/records/${dep_id}"

# 2. alphaXiv Live Publish
auth_ax="$({ printf 'PUBX1'; cat "$CAP"; } | "$ROOT/build/omsci_alphaxiv")"
echo "=== alphaXiv Gatekeeper ($SLUG -> $AX_SLUG) ==="
echo "$auth_ax"
{ printf 'UPLD0'; cat "$CAP"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
up_resp="$(curl -fsS -X POST "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads" \
  -H "Content-Type: application/pdf" \
  --data-binary @"$PDF")"
printf '%s\n' "$up_resp" > "$ROOT/paper/${SLUG}.alphaxiv_upload.json"
pdf_id="$(printf '%s' "$up_resp" | sed -n 's/.*"pdfId" *: *"\([^"]*\)".*/\1/p' | head -n 1)"
if [ -z "$pdf_id" ]; then
  echo "FAIL: alphaXiv upload failed: $up_resp" >&2
  exit 71
fi
ax_endpoint="$(printf '%s\n' "$auth_ax" | sed -n 's/^ENDPOINT=//p')"
disc="$(printf '%s\n' "$auth_ax" | sed -n 's/^AI_DISCLOSURE=//p')"
key="${ALPHAXIV_API_KEY:-$(get_secret ALPHAXIV_API_KEY)}"
payload="$(printf '{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","url_slug":"%s","ai_disclosure":%s}}}' "$pdf_id" "$AX_SLUG" "$disc")"
ax_resp="$(curl -fsS -X POST "$ax_endpoint" \
  -H "Authorization: Bearer $key" \
  -H "Content-Type: application/json" \
  -H "Accept: application/json, text/event-stream" \
  -d "$payload" | sed -n 's/^data: //p')"
printf '%s\n' "$ax_resp" > "$ROOT/paper/${SLUG}.alphaxiv.json"
echo "  PUBLISHED ALPHAXIV: $ax_resp"
