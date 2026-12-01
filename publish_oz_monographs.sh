#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_oz_monographs.sh -- Hardened Pure-OM-2 gated v2 Monograph publisher
# Delegates Zenodo newversion publishing to publish_bundle.sh so EVERY monograph uploads
# a 100% per-record SHA256SUMS.txt (never multi-paper monographs_SHA256SUMS.txt),
# all cited + gatekeeper .om source files, normalized metadata, and Concept ID verification.
# Usage: sh publish_oz_monographs.sh --paper <01|02|03|04|05|06|all> [--zenodo-only | --alphaxiv-only] [--dry-run | --publish]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
PAPER=""
EXPL="0"
DRY_RUN="0"
DO_ZEN="1"
DO_AX="1"

while [ $# -gt 0 ]; do
  case "$1" in
    --paper)         PAPER="${2:-}"; shift 2 ;;
    --publish)       EXPL="1"; shift ;;
    --dry-run)       DRY_RUN="1"; shift ;;
    --zenodo-only)   DO_ZEN="1"; DO_AX="0"; shift ;;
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
  if [ "$name" = "ALPHAXIV_API_KEY" ]; then
    val="${ALPHAXIV_API_KEY:-}"
  fi
  if [ -z "$val" ] && command -v atlas-vault >/dev/null 2>&1; then
    val="$(atlas-vault get "$name" 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
  if [ -z "$val" ]; then
    val="$(ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes spark "~/.local/bin/atlas-vault get $name" 2>/dev/null | tr -d ' \t\r\n' || true)"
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
  pub_out="$ROOT/paper/monographs/${slug}.publication.json"
  ax_out="$ROOT/paper/monographs/${slug}.alphaxiv.json"

  for f in "$cap_a" "$cap_b" "$lean_extra" "$pdf" "$tex" "$meta"; do
    if [ ! -f "$f" ]; then
      echo "FAIL: missing required artifact $f" >&2
      exit 1
    fi
  done

  echo "=== Publishing Monograph v2: $slug (parent=$parent_id) ==="
  # Fail-closed pure-OM-2 authorization on BOTH primary and companion capsules
  if [ "$DO_ZEN" = "1" ]; then
    if [ "$DRY_RUN" = "1" ] && [ "$EXPL" = "0" ]; then
      zen_cmd="DRFT0"
    else
      zen_cmd="LIVE${EXPL}"
    fi
    { printf '%s' "$zen_cmd"; cat "$cap_a"; } | "$ROOT/build/omsci_zenodo" >/dev/null
    { printf '%s' "$zen_cmd"; cat "$cap_b"; } | "$ROOT/build/omsci_zenodo" >/dev/null
  fi
  ax_ep=""
  ai_disc=""
  if [ "$DO_AX" = "1" ]; then
    ax_auth_a="$({ printf 'PUBX%s' "$EXPL"; cat "$cap_a"; } | "$ROOT/build/omsci_alphaxiv")"
    { printf 'PUBX%s' "$EXPL"; cat "$cap_b"; } | "$ROOT/build/omsci_alphaxiv" >/dev/null
    ax_ep="$(printf '%s\n' "$ax_auth_a" | sed -n 's/^ENDPOINT=//p')"
    ai_disc="$(printf '%s\n' "$ax_auth_a" | sed -n 's/^AI_DISCLOSURE=//p')"
  fi

  # Resolve Zenodo parent: prefer already-published v2 deposition_id if present; fail closed on draft status
  zen_parent="$parent_id"
  if [ -f "$pub_out" ]; then
    prev_status="$(jq -r '.status // ""' "$pub_out" 2>/dev/null | tr -d ' \t\r\n' || true)"
    prev_dep="$(jq -r '.deposition_id // ""' "$pub_out" 2>/dev/null | tr -d ' \t\r\n' || true)"
    if [ "$prev_status" = "draft" ]; then
      echo "FAIL: $pub_out has status='draft' (id=$prev_dep); finish or discard draft before creating a new version." >&2
      exit 70
    fi
    if [ -n "$prev_dep" ] && [ "$prev_status" = "published" ]; then
      zen_parent="$prev_dep"
    fi
  fi

  if [ "$DO_ZEN" = "1" ]; then
    set -- \
      --zenodo-only \
      --parent-id "$zen_parent" \
      --pdf "$pdf" \
      --tex "$tex" \
      --capsule "$cap_a" \
      --meta "$meta" \
      --pub-record "$pub_out" \
      --attach "$cap_b" \
      --attach "$ROOT/src/omsci_oz_monograph_gate.om"
    if [ "$DRY_RUN" = "1" ]; then
      set -- --dry-run "$@"
    elif [ "$EXPL" != "1" ]; then
      set -- --draft "$@"
    fi
    sh "$ROOT/publish_bundle.sh" "$@" "$slug" "$lean_extra"
  fi

  if [ "$DRY_RUN" = "1" ]; then
    echo "DRY_RUN=1: Monograph $slug verified (parent=$zen_parent, alphaXiv=$ax_prev)"
    return 0
  fi

  if [ "$DO_AX" != "1" ]; then
    echo "[$slug] Skipping alphaXiv (--zenodo-only)"
  elif [ -f "$ax_out" ] && grep -q '"published"' "$ax_out"; then
    echo "[$slug] alphaXiv v2 already published (skipping): $ax_prev"
  else
    ax_key="$(get_token ALPHAXIV_API_KEY)"
    tmp_ax="$(mktemp -d)"
    ax_cfg="$tmp_ax/ax.cfg"
    (umask 077; printf 'header = "Authorization: Bearer %s"\n' "$ax_key" > "$ax_cfg")
    echo "[$slug] Uploading full-length PDF to alphaXiv..."
    up_resp="$(curl -fsS -X POST "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads" \
      -H "Content-Type: application/pdf" \
      --data-binary @"$pdf")"
    pdf_id="$(printf '%s' "$up_resp" | sed -n 's/.*"pdfId" *: *"\([^"]*\)".*/\1/p' | head -n 1)"
    if [ -z "$pdf_id" ]; then
      rm -rf "$tmp_ax"
      echo "FAIL: could not extract pdfId for $slug: $up_resp" >&2
      exit 72
    fi
    echo "[$slug] alphaXiv pdfId=$pdf_id -> publish_paper(new_version_of=$ax_prev)..."
    payload="$(printf '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","new_version_of":"%s","authors":["M. Drake Stapleton"],"ai_disclosure":%s}}}' "$pdf_id" "$ax_prev" "$ai_disc")"
    ax_resp="$(curl -fsS -K "$ax_cfg" -X POST "$ax_ep" \
      -H "Content-Type: application/json" \
      -H "Accept: application/json, text/event-stream" \
      -d "$payload" | sed -n 's/^data: //p')"
    rm -rf "$tmp_ax"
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
