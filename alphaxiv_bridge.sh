#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# alphaxiv_bridge.sh -- Pure-OM-2 gated alphaXiv MCP v1 bridge (S1 RESEARCH & S9 PUBLISH)
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
CAPSULE="$ROOT/paper/inaugural.omp"
CMD="${1:-}"
shift || true

if [ ! -x "$ROOT/build/omsci_alphaxiv" ]; then
  echo "FAIL: build/omsci_alphaxiv not found. Run sh gate.sh first." >&2
  exit 1
fi
if [ ! -f "$CAPSULE" ]; then
  echo "FAIL: paper/inaugural.omp missing. Run sh gate.sh first." >&2
  exit 1
fi

get_alphaxiv_key() {
  k="${ALPHAXIV_API_KEY:-}"
  if [ -z "$k" ] && command -v atlas-vault >/dev/null 2>&1; then
    k="$(atlas-vault get ALPHAXIV_API_KEY 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
  if [ -z "$k" ]; then
    k="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark '~/.local/bin/atlas-vault get ALPHAXIV_API_KEY' 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
  if [ -z "$k" ]; then
    echo "BLOCKED: Set ALPHAXIV_API_KEY or store it in Atlas Vault." >&2
    exit 69
  fi
  printf '%s' "$k"
}

mcp_call() {
  endpoint="$1"
  token="$2"
  payload="$3"
  curl -fsS -X POST "$endpoint" \
    -H "Authorization: Bearer $token" \
    -H "Content-Type: application/json" \
    -H "Accept: application/json, text/event-stream" \
    -d "$payload" | sed -n 's/^data: //p'
}

case "$CMD" in
  research)
    QUESTION="${1:-proof-carrying code and Lean 4 formal verification of scientific workflows}"
    KW="${2:-proof-carrying code}"
    AUTH_OUT="$({ printf 'RSCH0'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
    ENDPOINT="$(printf '%s\n' "$AUTH_OUT" | sed -n 's/^ENDPOINT=//p')"
    KEY="$(get_alphaxiv_key)"
    PAYLOAD="$(printf '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"discover_papers","arguments":{"keywords":["%s"],"question":"%s","difficulty":3}}}' "$KW" "$QUESTION")"
    RESP="$(mcp_call "$ENDPOINT" "$KEY" "$PAYLOAD")"
    printf '%s\n' "$RESP" > "$ROOT/paper/alphaxiv_prior_art.json"
    echo "ALPHAXIV_RESEARCH PASS -> paper/alphaxiv_prior_art.json ($(wc -c < "$ROOT/paper/alphaxiv_prior_art.json" | tr -d ' ') bytes)"
    ;;

  query)
    PAPER_ID="${1:-}"
    QUESTION="${2:-What are the main theorems and limitations?}"
    if [ -z "$PAPER_ID" ]; then
      echo "Usage: $0 query <arxiv_id_or_url> [question]" >&2
      exit 2
    fi
    AUTH_OUT="$({ printf 'RSCH0'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
    ENDPOINT="$(printf '%s\n' "$AUTH_OUT" | sed -n 's/^ENDPOINT=//p')"
    KEY="$(get_alphaxiv_key)"
    PAYLOAD="$(printf '{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"answer_pdf_queries","arguments":{"paper":"%s","queries":["%s"]}}}' "$PAPER_ID" "$QUESTION")"
    mcp_call "$ENDPOINT" "$KEY" "$PAYLOAD"
    ;;

  upload-info)
    AUTH_OUT="$({ printf 'UPLD0'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
    ENDPOINT="$(printf '%s\n' "$AUTH_OUT" | sed -n 's/^ENDPOINT=//p')"
    KEY="$(get_alphaxiv_key)"
    PAYLOAD='{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"get_upload_instructions","arguments":{}}}'
    mcp_call "$ENDPOINT" "$KEY" "$PAYLOAD"
    ;;

  upload-pdf)
    AUTH_OUT="$({ printf 'UPLD0'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
    KEY="$(get_alphaxiv_key)"
    if [ ! -f "$ROOT/paper/paper.pdf" ]; then
      echo "FAIL: paper/paper.pdf missing. Run sh gate.sh first." >&2
      exit 1
    fi
    RESP="$(curl -fsS -X POST "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads" \
      -H "Authorization: Bearer $KEY" \
      -H "Content-Type: application/pdf" \
      --data-binary @"$ROOT/paper/paper.pdf")"
    printf '%s\n' "$RESP" > "$ROOT/paper/alphaxiv_upload.json"
    echo "ALPHAXIV_UPLOAD_PDF PASS -> paper/alphaxiv_upload.json: $RESP"
    ;;

  publish)
    PDF_ID=""
    EXPL="0"
    DRY_RUN="0"
    while [ $# -gt 0 ]; do
      case "$1" in
        --pdf-id) PDF_ID="${2:-}"; shift 2 ;;
        --publish) EXPL="1"; shift ;;
        --dry-run) DRY_RUN="1"; shift ;;
        *) echo "Unknown arg: $1" >&2; exit 2 ;;
      esac
    done
    AUTH_OUT="$({ printf 'PUBX%s' "$EXPL"; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
    echo "$AUTH_OUT"
    if [ "$DRY_RUN" = "1" ]; then
      echo "DRY_RUN=1: Pure-OM-2 gatekeeper authorized PUBLISH_ALPHAXIV (no network request sent)."
      exit 0
    fi
    if [ -z "$PDF_ID" ]; then
      echo "FAIL: --pdf-id <uuid> required (run '$0 upload-info' first)." >&2
      exit 2
    fi
    ENDPOINT="$(printf '%s\n' "$AUTH_OUT" | sed -n 's/^ENDPOINT=//p')"
    DISC="$(printf '%s\n' "$AUTH_OUT" | sed -n 's/^AI_DISCLOSURE=//p')"
    KEY="$(get_alphaxiv_key)"
    PAYLOAD="$(printf '{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","url_slug":"omsc01-proof-carrying-scientific-language","ai_disclosure":%s}}}' "$PDF_ID" "$DISC")"
    mcp_call "$ENDPOINT" "$KEY" "$PAYLOAD"
    ;;

  *)
    echo "Usage: $0 {research <question> <keyword> | query <paper_id> <question> | upload-info | publish --pdf-id <uuid> --publish [--dry-run]}" >&2
    exit 2
    ;;
esac
