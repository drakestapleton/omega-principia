#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_oz_monographs.sh -- Pure-OM-2 gated v2 Monograph publisher (Zenodo actions/newversion + alphaXiv new_version_of)
# Usage: sh publish_oz_monographs.sh --paper <01|02|03|04|05|06|all> [--dry-run | --publish]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
PAPER=""
EXPL="0"
DRY_RUN="0"
DO_ZEN="1"
DO_AX="1"

while [ $# -gt 0 ]; do
  case "$1" in
    --paper) PAPER="${2:-}"; shift 2 ;;
    --publish) EXPL="1"; shift ;;
    --dry-run) DRY_RUN="1"; shift ;;
    --zenodo-only) DO_ZEN="1"; DO_AX="0"; shift ;;
    --alphaxiv-only) DO_ZEN="0"; DO_AX="1"; shift ;;
    *)
      echo "Usage: $0 --paper <01|02|03|04|05|06|all> [--zenodo-only | --alphaxiv-only] [--dry-run | --publish]" >&2
      exit 2
      ;;
  esac
done

if [ -z "$PAPER" ]; then
  echo "FAIL: --paper <01..06|all> required." >&2
  exit 2
fi

if [ ! -x "$ROOT/build/omsci_zenodo" ] || [ ! -x "$ROOT/build/omsci_alphaxiv" ]; then
  echo "FAIL: build/omsci_zenodo or build/omsci_alphaxiv missing. Run sh gate_oz_monographs.sh first." >&2
  exit 1
fi

get_token() {
  name="$1"
  val=""
  if [ "$name" = "ZENODO_TOKEN" ]; then
    val="${ZENODO_TOKEN:-}"
  elif [ "$name" = "ALPHAXIV_API_KEY" ]; then
    val="${ALPHAXIV_API_KEY:-}"
  fi
  if [ -z "$val" ] && command -v atlas-vault >/dev/null 2>&1; then
    val="$(atlas-vault get "$name" 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
  if [ -z "$val" ]; then
    val="$(ssh -o ConnectTimeout=8 -o BatchMode=yes spark "~/.local/bin/atlas-vault get $name" 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
  if [ -z "$val" ]; then
    echo "BLOCKED: missing $name" >&2
    exit 69
  fi
  printf '%s' "$val"
}

publish_one() {
  slug="$1"
  parent_id="$2"
  ax_prev="$3"
  cap_a="$ROOT/paper/$4"
  cap_b="$ROOT/paper/$5"
  lean_extra="$ROOT/proofs/$6"

  pdf="$ROOT/paper/monographs/${slug}.pdf"
  tex="$ROOT/paper/monographs/${slug}.tex"
  meta="$ROOT/paper/monographs/${slug}.zenodo.json"
  sums="$ROOT/paper/monographs/SHA256SUMS.txt"
  pub_out="$ROOT/paper/monographs/${slug}.publication.json"
  ax_out="$ROOT/paper/monographs/${slug}.alphaxiv.json"

  for f in "$cap_a" "$cap_b" "$lean_extra" "$pdf" "$tex" "$meta" "$sums"; do
    if [ ! -f "$f" ]; then
      echo "FAIL: missing required artifact $f" >&2
      exit 1
    fi
  done

  echo "=== Publishing Monograph v2.1.0: $slug (parent=$parent_id) ==="
  # Fail-closed pure-OM-2 authorization on BOTH primary and companion capsules
  zen_auth_a="$({ printf 'LIVE%s' "$EXPL"; cat "$cap_a"; } | "$ROOT/build/omsci_zenodo")"
  zen_auth_b="$({ printf 'LIVE%s' "$EXPL"; cat "$cap_b"; } | "$ROOT/build/omsci_zenodo")"
  ax_auth_a="$({ printf 'PUBX%s' "$EXPL"; cat "$cap_a"; } | "$ROOT/build/omsci_alphaxiv")"
  ax_auth_b="$({ printf 'PUBX%s' "$EXPL"; cat "$cap_b"; } | "$ROOT/build/omsci_alphaxiv")"

  zen_ep="$(printf '%s\n' "$zen_auth_a" | sed -n 's/^ENDPOINT=//p')"
  ax_ep="$(printf '%s\n' "$ax_auth_a" | sed -n 's/^ENDPOINT=//p')"
  ai_disc="$(printf '%s\n' "$ax_auth_a" | sed -n 's/^AI_DISCLOSURE=//p')"

  if [ "$DRY_RUN" = "1" ]; then
    echo "DRY_RUN=1: Pure-OM-2 authorized Zenodo newversion ($parent_id -> $zen_ep) & alphaXiv new_version_of ($ax_prev)"
    return 0
  fi

  if [ "$DO_ZEN" = "1" ]; then
    zen_tok="$(get_token ZENODO_TOKEN)"
  fi
  if [ "$DO_AX" = "1" ]; then
    ax_key="$(get_token ALPHAXIV_API_KEY)"
  fi

  if [ "$DO_ZEN" != "1" ]; then
    echo "[$slug] Skipping Zenodo (--alphaxiv-only)"
  elif [ -f "$pub_out" ] && grep -q '"status": "published"' "$pub_out"; then
    echo "[$slug] Zenodo v2 already published (skipping): $(grep '"doi"' "$pub_out" | head -n 1)"
  else
    # 1. Zenodo newversion: POST .../actions/newversion returns parent resource; extract links.latest_draft
    echo "[$slug] Requesting Zenodo newversion for parent=$parent_id ..."
    nv_resp="$(curl -fsS -X POST "$zen_ep/$parent_id/actions/newversion" \
      -H "Authorization: Bearer $zen_tok")"
    latest_draft="$(printf '%s' "$nv_resp" | python3 -c 'import sys,json; d=json.load(sys.stdin); print(d["links"]["latest_draft"])')"
    if [ -z "$latest_draft" ]; then
      echo "FAIL: could not extract links.latest_draft for $slug" >&2
      exit 70
    fi

    # 2. Fetch draft details: new_id, bucket, inherited .pdf file IDs
    draft_json="$(curl -fsS "$latest_draft" -H "Authorization: Bearer $zen_tok")"
    new_id="$(printf '%s' "$draft_json" | python3 -c 'import sys,json; print(json.load(sys.stdin)["id"])')"
    bucket="$(printf '%s' "$draft_json" | python3 -c 'import sys,json; print(json.load(sys.stdin)["links"]["bucket"])')"
    old_pdfs="$(printf '%s' "$draft_json" | python3 -c 'import sys,json; d=json.load(sys.stdin); print("\n".join(f["id"] for f in d.get("files",[]) if f["filename"].endswith(".pdf")))')"
    echo "[$slug] New draft id=$new_id"

    # 3. Remove inherited v1 short .pdf so full-length monograph .pdf is the sole preview PDF
    for fid in $old_pdfs; do
      if [ -n "$fid" ]; then
        echo "[$slug] Removing inherited v1 PDF file_id=$fid from v2 draft..."
        curl -fsS -X DELETE "$zen_ep/$new_id/files/$fid" \
          -H "Authorization: Bearer $zen_tok" >/dev/null
      fi
    done

    # 4. Update metadata on new draft
    echo "[$slug] Updating v2.1.0 metadata on draft $new_id..."
    curl -fsS -X PUT "$zen_ep/$new_id" \
      -H "Authorization: Bearer $zen_tok" \
      -H "Content-Type: application/json" \
      -d @"$meta" >/dev/null

    # 5. Upload full-length monograph PDF, TeX, companion capsule/Lean proof, and monographs_SHA256SUMS.txt
    for f in "$pdf" "$tex" "$cap_b" "$lean_extra"; do
      bn="$(basename "$f")"
      echo "[$slug] Uploading $bn ..."
      curl -fsS -X PUT "$bucket/$bn" \
        -H "Authorization: Bearer $zen_tok" \
        -H "Content-Type: application/octet-stream" \
        --data-binary @"$f" >/dev/null
    done
    echo "[$slug] Uploading monographs_SHA256SUMS.txt ..."
    curl -fsS -X PUT "$bucket/monographs_SHA256SUMS.txt" \
      -H "Authorization: Bearer $zen_tok" \
      -H "Content-Type: application/octet-stream" \
      --data-binary @"$sums" >/dev/null

    # 6. Publish v2 Zenodo record
    echo "[$slug] Publishing Zenodo v2 draft $new_id ..."
    pub_resp="$(curl -fsS -X POST "$zen_ep/$new_id/actions/publish" \
      -H "Authorization: Bearer $zen_tok")"
    live_doi="$(printf '%s' "$pub_resp" | python3 -c 'import sys,json; d=json.load(sys.stdin); print(d.get("doi",""))')"
    concept_doi="$(printf '%s' "$pub_resp" | python3 -c 'import sys,json; d=json.load(sys.stdin); print(d.get("conceptdoi",""))')"
    zen_url="https://zenodo.org/records/$new_id"
    http_zen="$(curl -fsSI -L -o /dev/null -w '%{http_code}' "$zen_url")"
    if [ "$http_zen" != "200" ]; then
      echo "FAIL: Zenodo URL $zen_url returned HTTP $http_zen" >&2
      exit 71
    fi
    printf '{\n  "paper": "%s",\n  "parent_id": "%s",\n  "deposition_id": "%s",\n  "doi": "%s",\n  "conceptdoi": "%s",\n  "url": "%s",\n  "status": "published"\n}\n' \
      "$slug" "$parent_id" "$new_id" "$live_doi" "$concept_doi" "$zen_url" > "$pub_out"
    echo "[$slug] ZENODO V2 PUBLISHED: $live_doi ($zen_url, HTTP $http_zen)"
  fi

  if [ "$DO_AX" != "1" ]; then
    echo "[$slug] Skipping alphaXiv (--zenodo-only)"
  elif [ -f "$ax_out" ] && grep -q '"published"' "$ax_out"; then
    echo "[$slug] alphaXiv v2 already published (skipping): $ax_prev"
  else
    # 7. alphaXiv: upload PDF (NO Authorization header on pdf-uploads!), then publish_paper with new_version_of
    echo "[$slug] Uploading full-length PDF to alphaXiv..."
    up_resp="$(curl -fsS -X POST "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads" \
      -H "Content-Type: application/pdf" \
      --data-binary @"$pdf")"
    pdf_id="$(printf '%s' "$up_resp" | sed -n 's/.*"pdfId" *: *"\([^"]*\)".*/\1/p' | head -n 1)"
    if [ -z "$pdf_id" ]; then
      echo "FAIL: could not extract pdfId for $slug: $up_resp" >&2
      exit 72
    fi
    echo "[$slug] alphaXiv pdfId=$pdf_id -> publish_paper(new_version_of=$ax_prev)..."
    payload="$(printf '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","new_version_of":"%s","authors":["M. Drake Stapleton"],"ai_disclosure":%s}}}' "$pdf_id" "$ax_prev" "$ai_disc")"
    ax_resp="$(curl -fsS -X POST "$ax_ep" \
      -H "Authorization: Bearer $ax_key" \
      -H "Content-Type: application/json" \
      -H "Accept: application/json, text/event-stream" \
      -d "$payload" | sed -n 's/^data: //p')"
    printf '%s\n' "$ax_resp" > "$ax_out"
    if ! printf '%s' "$ax_resp" | grep -q '"published"'; then
      echo "FAIL: alphaXiv did not return published status for $slug: $ax_resp" >&2
      exit 73
    fi
    http_ax="$(curl -fsSI -L -o /dev/null -w '%{http_code}' "$ax_prev")"
    if [ "$http_ax" != "200" ]; then
      echo "FAIL: alphaXiv URL $ax_prev returned HTTP $http_ax" >&2
      exit 74
    fi
    echo "[$slug] ALPHAXIV V2 PUBLISHED: $ax_prev (HTTP $http_ax)"
  fi
}

dispatch() {
  case "$1" in
    01|01-mdl-crystal)
      publish_one 01-mdl-crystal 24658916 https://www.alphaxiv.org/abs/2611.mdl-crystal-resource-weighted-two-part-mdl oz_mdl_crystal.omp oz_gene_collider.omp GeneColliderProofs.lean ;;
    02|02-gauge-annihilation)
      publish_one 02-gauge-annihilation 24658920 https://www.alphaxiv.org/abs/2611.syntactic-gauge-annihilation-fp8-fingerprint oz_gauge_annihilation.omp oz_eigen_swarm_vault.omp EigenSwarmVaultProofs.lean ;;
    03|03-wormhole-seed)
      publish_one 03-wormhole-seed 24662151 https://www.alphaxiv.org/abs/2611.sub-microsecond-24-byte-executable-gene-teleportation oz_gene_collider.omp oz_eigen_swarm_vault.omp EigenSwarmVaultProofs.lean ;;
    04|04-eigen-swarm)
      publish_one 04-eigen-swarm 24658930 https://www.alphaxiv.org/abs/2611.eigen-swarm-proposed-l2-specialist-swarm oz_eigen_swarm.omp oz_eigen_swarm_vault.omp EigenSwarmVaultProofs.lean ;;
    05|05-mdl-reactor)
      publish_one 05-mdl-reactor 24658940 https://www.alphaxiv.org/abs/2611.self-collapsing-mdl-reactor oz_mdl_reactor.omp oz_om4_lattice.omp Om4LatticeProofs.lean ;;
    06|06-zero-file-ring)
      publish_one 06-zero-file-ring 24658936 https://www.alphaxiv.org/abs/2611.killing-the-file-wx-stencil-ring oz_zero_file_ring.omp oz_gene_collider.omp GeneColliderProofs.lean ;;
    *)
      echo "FAIL: unknown paper '$1'" >&2
      exit 2 ;;
  esac
}

if [ "$PAPER" = "all" ]; then
  for p in 01 02 03 04 05 06; do
    dispatch "$p"
  done
else
  dispatch "$PAPER"
fi
