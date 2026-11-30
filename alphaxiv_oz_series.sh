#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# alphaxiv_oz_series.sh -- Pure-OM-2 gated alphaXiv MCP v1 publisher for the 5-Paper Omega-Zero Series
# Usage: sh alphaxiv_oz_series.sh --paper <slug|all> --publish [--dry-run]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
PAPER=""
EXPL="0"
DRY_RUN="0"

while [ $# -gt 0 ]; do
  case "$1" in
    --paper) PAPER="${2:-}"; shift 2 ;;
    --publish) EXPL="1"; shift ;;
    --dry-run) DRY_RUN="1"; shift ;;
    *)
      echo "Usage: $0 --paper <mdl_crystal|gauge_annihilation|eigen_swarm|zero_file_ring|mdl_reactor|all> --publish [--dry-run]" >&2
      exit 2
      ;;
  esac
done

if [ -z "$PAPER" ]; then
  echo "FAIL: --paper <slug|all> required." >&2
  exit 2
fi
if [ ! -x "$ROOT/build/omsci_alphaxiv" ]; then
  echo "FAIL: build/omsci_alphaxiv not found. Run sh gate_oz_series.sh first." >&2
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

url_slug_for() {
  case "$1" in
    mdl_crystal)        printf 'mdl-crystal-resource-weighted-two-part-mdl' ;;
    gauge_annihilation) printf 'syntactic-gauge-annihilation-fp8-fingerprint' ;;
    eigen_swarm)        printf 'eigen-swarm-proposed-l2-specialist-swarm' ;;
    zero_file_ring)     printf 'killing-the-file-wx-stencil-ring' ;;
    mdl_reactor)        printf 'self-collapsing-mdl-reactor' ;;
    *) echo "FAIL: unknown slug $1" >&2; exit 2 ;;
  esac
}

publish_one() {
  slug="$1"
  cap="$ROOT/paper/oz_${slug}.omp"
  pdf="$ROOT/paper/oz_${slug}.pdf"
  uslug="$(url_slug_for "$slug")"

  if [ ! -f "$cap" ] || [ ! -f "$pdf" ]; then
    echo "FAIL: missing $cap or $pdf" >&2
    exit 1
  fi

  auth_out="$({ printf 'PUBX%s' "$EXPL"; cat "$cap"; } | "$ROOT/build/omsci_alphaxiv")"
  echo "=== alphaXiv oz_${slug} ($uslug) ==="
  echo "$auth_out"

  if [ "$DRY_RUN" = "1" ]; then
    echo "DRY_RUN=1: Pure-OM-2 gatekeeper authorized PUBLISH_ALPHAXIV for oz_${slug}"
    return 0
  fi

  # Gate upload phase too
  { printf 'UPLD0'; cat "$cap"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null

  up_resp="$(curl -fsS -X POST "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads" \
    -H "Content-Type: application/pdf" \
    --data-binary @"$pdf")"
  printf '%s\n' "$up_resp" > "$ROOT/paper/oz_${slug}.alphaxiv_upload.json"

  pdf_id="$(printf '%s' "$up_resp" | sed -n 's/.*"pdfId" *: *"\([^"]*\)".*/\1/p' | head -n 1)"
  if [ -z "$pdf_id" ]; then
    echo "FAIL: could not extract pdfId from upload response: $up_resp" >&2
    exit 70
  fi
  echo "  Uploaded PDF -> pdfId=$pdf_id"

  endpoint="$(printf '%s\n' "$auth_out" | sed -n 's/^ENDPOINT=//p')"
  disc="$(printf '%s\n' "$auth_out" | sed -n 's/^AI_DISCLOSURE=//p')"
  key="$(get_alphaxiv_key)"

  payload="$(printf '{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","url_slug":"%s","ai_disclosure":%s}}}' "$pdf_id" "$uslug" "$disc")"
  pub_resp="$(curl -fsS -X POST "$endpoint" \
    -H "Authorization: Bearer $key" \
    -H "Content-Type: application/json" \
    -H "Accept: application/json, text/event-stream" \
    -d "$payload" | sed -n 's/^data: //p')"

  printf '%s\n' "$pub_resp" > "$ROOT/paper/oz_${slug}.alphaxiv.json"
  echo "  PUBLISHED ALPHAXIV (oz_${slug}): $pub_resp"
}

if [ "$PAPER" = "all" ]; then
  for s in mdl_crystal gauge_annihilation eigen_swarm zero_file_ring mdl_reactor; do
    publish_one "$s"
  done
else
  publish_one "$PAPER"
fi
