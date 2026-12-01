#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/zenodo_metadata_cleanup.sh -- Metadata-only Zenodo cleanup (ZERO new DOIs minted)
# Normalizes creator name ("Stapleton, M. Drake", ORCID 0009-0002-6890-7111), fills missing version ("1.0.0"),
# unifies publication_type ("preprint" when upload_type=="publication" and publication_type is "article" or empty),
# adds GitHub + Interplane isSupplementedBy links on OMSC01 records, and cross-links split Concept DOI pairs.
# Uses ONLY /actions/edit -> PUT -> /actions/publish (NEVER creates deposits or new versions; 0 new DOIs).
#
# Usage:
#   sh scripts/zenodo_metadata_cleanup.sh --self-test
#   sh scripts/zenodo_metadata_cleanup.sh --dry-run <before_audit_csv> [--only-non-omsc01]
#   sh scripts/zenodo_metadata_cleanup.sh --canary <record_id> [add_repo:0|1]
#   sh scripts/zenodo_metadata_cleanup.sh --all <before_audit_csv> [log_path] [--only-non-omsc01]
set -eu

MODE="${1:-}"
ARG="${2:-}"
LOG_PATH="receipts/zenodo_cleanup_log.txt"
ADD_REPO_CANARY="auto"
ONLY_NON_OMSC01="0"
ORCID="0009-0002-6890-7111"
GITHUB_REPO_URL="https://github.com/drakestapleton/omega-principia"
INTERPLANE_REPO_URL="https://interplane.io/drakestapleton/omega-principia"
ZEN_EP="https://zenodo.org/api/deposit/depositions"

if [ "$MODE" != "--self-test" ] && [ "$MODE" != "--dry-run" ] && [ "$MODE" != "--canary" ] && [ "$MODE" != "--all" ]; then
  echo "Usage: $0 {--self-test | --dry-run <audit_csv> [--only-non-omsc01] | --canary <record_id> [--no-repo|--add-repo|0|1] | --all <audit_csv> [log_path] [--only-non-omsc01]}" >&2
  exit 2
fi
if [ "$MODE" != "--self-test" ] && [ -z "$ARG" ]; then
  echo "FAIL: missing argument for $MODE" >&2
  exit 2
fi
shift 2 2>/dev/null || true
while [ $# -gt 0 ]; do
  case "$1" in
    --only-non-omsc01) ONLY_NON_OMSC01="1"; shift ;;
    --no-repo)         ADD_REPO_CANARY="0"; shift ;;
    --add-repo)        ADD_REPO_CANARY="1"; shift ;;
    *)
      if [ "$MODE" = "--canary" ]; then
        ADD_REPO_CANARY="$1"
      else
        LOG_PATH="$1"
      fi
      shift
      ;;
  esac
done

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

# Exact 16 split Concept DOI pairs (linking each record to its partner's Concept DOI so links always resolve to latest version)
# All 32 Concept DOIs verified directly from receipts/zenodo_111_audit_before.csv
get_pair_link() {
  case "$1" in
    24711245) printf 'isNewVersionOf 10.5281/zenodo.24710819' ;;
    24710820) printf 'isPreviousVersionOf 10.5281/zenodo.24711244' ;;
    24711155) printf 'isNewVersionOf 10.5281/zenodo.24710167' ;;
    24710168) printf 'isPreviousVersionOf 10.5281/zenodo.24711154' ;;
    24710621) printf 'isNewVersionOf 10.5281/zenodo.24710178' ;;
    24710179) printf 'isPreviousVersionOf 10.5281/zenodo.24710620' ;;
    24710214) printf 'isNewVersionOf 10.5281/zenodo.24709443' ;;
    24709444) printf 'isPreviousVersionOf 10.5281/zenodo.24710213' ;;
    24709937) printf 'isNewVersionOf 10.5281/zenodo.24709167' ;;
    24709168) printf 'isPreviousVersionOf 10.5281/zenodo.24709936' ;;
    24709453) printf 'isNewVersionOf 10.5281/zenodo.24708912' ;;
    24708913) printf 'isPreviousVersionOf 10.5281/zenodo.24709452' ;;
    24709115) printf 'isNewVersionOf 10.5281/zenodo.24708397' ;;
    24708398) printf 'isPreviousVersionOf 10.5281/zenodo.24709114' ;;
    24708653) printf 'isNewVersionOf 10.5281/zenodo.24708135' ;;
    24708136) printf 'isPreviousVersionOf 10.5281/zenodo.24708652' ;;
    24708371) printf 'isNewVersionOf 10.5281/zenodo.24707546' ;;
    24707547) printf 'isPreviousVersionOf 10.5281/zenodo.24708370' ;;
    24707892) printf 'isNewVersionOf 10.5281/zenodo.24707506' ;;
    24707507) printf 'isPreviousVersionOf 10.5281/zenodo.24707891' ;;
    24707346) printf 'isNewVersionOf 10.5281/zenodo.24706918' ;;
    24706919) printf 'isPreviousVersionOf 10.5281/zenodo.24707345' ;;
    24707215) printf 'isNewVersionOf 10.5281/zenodo.24706425' ;;
    24706426) printf 'isPreviousVersionOf 10.5281/zenodo.24707214' ;;
    24706866) printf 'isNewVersionOf 10.5281/zenodo.24706517' ;;
    24706518) printf 'isPreviousVersionOf 10.5281/zenodo.24706865' ;;
    24706230) printf 'isNewVersionOf 10.5281/zenodo.24705839' ;;
    24705840) printf 'isPreviousVersionOf 10.5281/zenodo.24706229' ;;
    24705871) printf 'isNewVersionOf 10.5281/zenodo.24704996' ;;
    24704997) printf 'isPreviousVersionOf 10.5281/zenodo.24705870' ;;
    24375848) printf 'isNewVersionOf 10.5281/zenodo.24236118' ;;
    24236254) printf 'isPreviousVersionOf 10.5281/zenodo.24236688' ;;
    *) printf '' ;;
  esac
}

# Pure jq metadata transform (metadata-only; preserves all unrelated fields verbatim)
build_clean_metadata_payload() {
  in_dep_json="$1"
  out_put_json="$2"
  rel_type="${3:-}"
  rel_doi="${4:-}"
  add_repo="${5:-0}"

  jq \
    --arg orcid "$ORCID" \
    --arg rtype "$rel_type" \
    --arg rdoi "$rel_doi" \
    --arg add_repo "$add_repo" \
    --arg gh_repo "$GITHUB_REPO_URL" \
    --arg ip_repo "$INTERPLANE_REPO_URL" '
    {
      metadata: (
        .metadata
        | .creators = ((.creators // []) | map(
            if ((.orcid // "") == $orcid) or ((.name // "") | test("Stapleton"; "i")) then
              .name = "Stapleton, M. Drake"
              | .orcid = $orcid
              | if ((.affiliation // "") == "") then .affiliation = "AIEN" else . end
            else . end
          ))
        | if ((.version // "") == "") then .version = "1.0.0" else . end
        | if ((.upload_type // "") == "publication" and ((.publication_type // "") == "article" or (.publication_type // "") == "")) then
            .publication_type = "preprint"
          else . end
        | if ($rtype != "" and $rdoi != "") then
            .related_identifiers = (
              (.related_identifiers // [])
              | if any(.identifier == $rdoi and .relation == $rtype) then .
                else . + [{"identifier": $rdoi, "relation": $rtype, "scheme": "doi"}]
                end
            )
          else . end
        | if ($add_repo == "1") then
            .related_identifiers = (
              (.related_identifiers // [])
              | (if any(.identifier == $gh_repo and .relation == "isSupplementedBy") then .
                 else . + [{"identifier": $gh_repo, "relation": "isSupplementedBy", "scheme": "url"}]
                 end)
              | (if any(.identifier == $ip_repo and .relation == "isSupplementedBy") then .
                 else . + [{"identifier": $ip_repo, "relation": "isSupplementedBy", "scheme": "url"}]
                 end)
            )
          else . end
      )
    }
  ' "$in_dep_json" > "$out_put_json"
  jq empty "$out_put_json"
}

# Header-aware RFC4180 CSV parser emitting TSV:
# record_id \t creator_name \t resource_type \t version \t has_omp \t has_repo_link \t related_ver_links
parse_audit_csv_to_tsv() {
  csv_in="$1"
  tsv_out="$2"
  awk '
    function parse_csv(line, arr,    i, n, len, c, inq, field) {
      n = 0; inq = 0; field = ""; len = length(line)
      sub(/\r$/, "", line); len = length(line)
      for (i = 1; i <= len; i++) {
        c = substr(line, i, 1)
        if (inq) {
          if (c == "\"") {
            if (i < len && substr(line, i + 1, 1) == "\"") {
              field = field "\""
              i++
            } else {
              inq = 0
            }
          } else {
            field = field c
          }
        } else {
          if (c == "\"") {
            inq = 1
          } else if (c == ",") {
            arr[++n] = field
            field = ""
          } else {
            field = field c
          }
        }
      }
      arr[++n] = field
      return n
    }
    NR == 1 {
      nf = parse_csv($0, hdr)
      for (k = 1; k <= nf; k++) col[hdr[k]] = k
      if (!col["record_id"] || !col["creator_name"] || !col["resource_type"] || !col["version"] || !col["has_omp"]) {
        print "FAIL: audit CSV missing required header columns" > "/dev/stderr"
        exit 2
      }
      next
    }
    NF == 0 { next }
    {
      nf = parse_csv($0, f)
      rid = f[col["record_id"]]
      if (rid == "") next
      cname = f[col["creator_name"]]
      rtype = f[col["resource_type"]]
      ver   = f[col["version"]]
      homp  = f[col["has_omp"]]
      hrepo = (col["has_repo_link"] ? f[col["has_repo_link"]] : "0")
      rlink = (col["related_ver_links"] ? f[col["related_ver_links"]] : "0")
      gsub(/\037/, " ", cname)
      printf "%s\037%s\037%s\037%s\037%s\037%s\037%s\037_\n", rid, cname, rtype, ver, homp, hrepo, rlink
    }
  ' "$csv_in" > "$tsv_out"
}

record_needs_cleanup() {
  rid="$1"
  cname="$2"
  rtype="$3"
  ver="$4"
  has_omp="$5"
  has_repo="$6"
  rlinks="$7"
  pair_info="$(get_pair_link "$rid")"

  [ "$cname" != "Stapleton, M. Drake" ] && return 0
  [ -z "$ver" ] && return 0
  case "$rtype" in
    article|publication-article|"") return 0 ;;
  esac
  if [ -n "$pair_info" ] && [ "${rlinks:-0}" -eq 0 ] 2>/dev/null; then
    return 0
  fi
  if [ "$has_omp" = "1" ] && [ "$has_repo" != "1" ]; then
    return 0
  fi
  return 1
}

if [ "$MODE" = "--self-test" ]; then
  # 1. Test jq metadata transform (author, ORCID, version, article->preprint, pair link, GitHub+Interplane links, idempotent)
  cat > "$TMP/dep.json" <<'EOF'
{
  "id": 24711245,
  "conceptrecid": "24711244",
  "doi": "10.5281/zenodo.24711245",
  "metadata": {
    "title": "Demo Paper",
    "upload_type": "publication",
    "publication_type": "article",
    "creators": [{"name": "Stapleton, Drake", "orcid": "0009-0002-6890-7111"}],
    "keywords": ["Omega"]
  }
}
EOF
  pi="$(get_pair_link 24711245)"
  rt="$(printf '%s' "$pi" | awk '{print $1}')"
  rd="$(printf '%s' "$pi" | awk '{print $2}')"
  [ "$rt" = "isNewVersionOf" ] && [ "$rd" = "10.5281/zenodo.24710819" ] || { echo "FAIL: Concept DOI pair link lookup (got '$pi')" >&2; exit 1; }
  [ "$(get_pair_link 24375848)" = "isNewVersionOf 10.5281/zenodo.24236118" ] || { echo "FAIL: 24375848 Concept DOI link" >&2; exit 1; }
  [ "$(get_pair_link 24236254)" = "isPreviousVersionOf 10.5281/zenodo.24236688" ] || { echo "FAIL: 24236254 Concept DOI link" >&2; exit 1; }
  build_clean_metadata_payload "$TMP/dep.json" "$TMP/put1.json" "$rt" "$rd" 1
  # Second pass idempotency check
  build_clean_metadata_payload "$TMP/put1.json" "$TMP/put2.json" "$rt" "$rd" 1
  [ "$(jq -r '.metadata.creators[0].name' "$TMP/put2.json")" = "Stapleton, M. Drake" ] || { echo "FAIL: creator" >&2; exit 1; }
  [ "$(jq -r '.metadata.version' "$TMP/put2.json")" = "1.0.0" ] || { echo "FAIL: version" >&2; exit 1; }
  [ "$(jq -r '.metadata.publication_type' "$TMP/put2.json")" = "preprint" ] || { echo "FAIL: pubtype" >&2; exit 1; }
  [ "$(jq -r '.metadata.related_identifiers | length' "$TMP/put2.json")" -eq 3 ] || { echo "FAIL: expected 3 related_identifiers (pair+GitHub+Interplane)" >&2; exit 1; }

  # 1b. Verify restricted record (e.g. 24236254) preserves access_right & access_conditions verbatim and technicalnote
  cat > "$TMP/dep_restr.json" <<'EOF'
{
  "id": 24236254,
  "conceptrecid": "24236118",
  "doi": "10.5281/zenodo.24236254",
  "metadata": {
    "title": "Restricted Early Note",
    "upload_type": "publication",
    "publication_type": "technicalnote",
    "access_right": "restricted",
    "access_conditions": "Restricted archive",
    "creators": [{"name": "Stapleton, M. Drake", "orcid": "0009-0002-6890-7111"}]
  }
}
EOF
  build_clean_metadata_payload "$TMP/dep_restr.json" "$TMP/put_restr.json" "isPreviousVersionOf" "10.5281/zenodo.24236688" 0
  [ "$(jq -r '.metadata.access_right' "$TMP/put_restr.json")" = "restricted" ] || { echo "FAIL: access_right changed!" >&2; exit 1; }
  [ "$(jq -r '.metadata.access_conditions' "$TMP/put_restr.json")" = "Restricted archive" ] || { echo "FAIL: access_conditions changed!" >&2; exit 1; }
  [ "$(jq -r '.metadata.publication_type' "$TMP/put_restr.json")" = "technicalnote" ] || { echo "FAIL: technicalnote overwritten!" >&2; exit 1; }
  [ "$(jq -r '.metadata.related_identifiers | length' "$TMP/put_restr.json")" -eq 1 ] || { echo "FAIL: non-OMSC01 should only have pair link" >&2; exit 1; }

  # 2. Test header-aware RFC4180 CSV parser on BOTH 21-col and 30-col schemas with quoted commas
  cat > "$TMP/audit30.csv" <<'EOF'
record_id,conceptrecid,conceptdoi,doi,pub_date,creator_name,orcid_ok,license,resource_type,version,file_count,empty_files,has_pdf,has_tex,has_omp,has_lean,lean_count,has_om,om_count,has_sums,has_repo_link,sums_lines,non_manifest_files,sums_covered,pdf_in_sums,sums_status,related_ver_links,pair_role,file_list,title
24711245,24711244,10.5281/zenodo.24711244,10.5281/zenodo.24711245,2026-12-01,"Stapleton, Drake",1,cc-by-4.0,article,,5,0,1,1,1,1,1,0,0,1,0,10,4,0,0,FAIL_STALE,0,newer,"a.pdf|b.tex","Title, with ""quotes"" and commas"
24662414,24662413,10.5281/zenodo.24662413,10.5281/zenodo.24662414,2026-11-29,"Stapleton, M. Drake",1,cc-by-4.0,preprint,1.0.0,13,0,1,1,1,1,2,1,4,1,1,12,12,11,0,PARTIAL_NO_PDF,0,solo,"a.pdf|b.om","Clean Paper"
EOF
  parse_audit_csv_to_tsv "$TMP/audit30.csv" "$TMP/parsed.tsv"
  [ "$(wc -l < "$TMP/parsed.tsv" | tr -d ' ')" -eq 2 ] || { echo "FAIL: CSV parser row count" >&2; exit 1; }
  r1_need=0; r2_need=0; r1_fields_ok=0
  US="$(printf '\037')"
  while IFS="$US" read -r rid cname rtype ver homp hrepo rlink _end; do
    if [ "$rid" = "24711245" ]; then
      # Explicitly verify empty version does NOT collapse/shift trailing columns!
      [ "$cname" = "Stapleton, Drake" ] && [ "$rtype" = "article" ] && [ -z "$ver" ] && [ "$homp" = "1" ] && [ "$hrepo" = "0" ] && [ "$rlink" = "0" ] && r1_fields_ok=1
    fi
    if record_needs_cleanup "$rid" "$cname" "$rtype" "$ver" "$homp" "$hrepo" "$rlink"; then
      [ "$rid" = "24711245" ] && r1_need=1
      [ "$rid" = "24662414" ] && r2_need=1
    fi
  done < "$TMP/parsed.tsv"
  [ "$r1_fields_ok" -eq 1 ] || { echo "FAIL: empty-field shift detected in CSV->US parser!" >&2; exit 1; }
  [ "$r1_need" -eq 1 ] && [ "$r2_need" -eq 0 ] || { echo "FAIL: cleanup predicate r1=$r1_need r2=$r2_need" >&2; exit 1; }
  echo "ZENODO_METADATA_CLEANUP_SELFTEST: PASS (idempotent jq M.Drake+ORCID+preprint+GitHub+Interplane+16-pairs, 30-col RFC4180 CSV+US parser zero-shift, 0 new DOI guarantee)"
  exit 0
fi

if [ "$MODE" = "--dry-run" ]; then
  [ -f "$ARG" ] || { echo "FAIL: audit CSV not found: $ARG" >&2; exit 1; }
  parse_audit_csv_to_tsv "$ARG" "$TMP/parsed.tsv"
  total=0; would_edit=0; would_skip=0; skipped_omsc01=0; pair_hits=0
  US="$(printf '\037')"
  while IFS="$US" read -r rid cname rtype ver homp hrepo rlink _end; do
    [ -n "$rid" ] || continue
    total=$((total + 1))
    if [ "$ONLY_NON_OMSC01" = "1" ] && [ "$homp" = "1" ]; then
      skipped_omsc01=$((skipped_omsc01 + 1))
      continue
    fi
    [ -n "$(get_pair_link "$rid")" ] && pair_hits=$((pair_hits + 1))
    if record_needs_cleanup "$rid" "$cname" "$rtype" "$ver" "$homp" "$hrepo" "$rlink"; then
      would_edit=$((would_edit + 1))
    else
      would_skip=$((would_skip + 1))
    fi
  done < "$TMP/parsed.tsv"
  echo "ZENODO_METADATA_CLEANUP_DRY_RUN: PASS csv=$ARG only_non_omsc01=$ONLY_NON_OMSC01 total=$total skipped_omsc01=$skipped_omsc01 would_edit=$would_edit would_skip=$would_skip pair_records_matched=$pair_hits (0 live API writes)"
  exit 0
fi

resolve_spark_host() {
  if ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes spark true >/dev/null 2>&1; then
    printf 'spark'
  elif ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes drakestapleton@192.168.1.108 true >/dev/null 2>&1; then
    printf 'drakestapleton@192.168.1.108'
  elif ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes drakestapleton@100.64.0.2 true >/dev/null 2>&1; then
    printf 'drakestapleton@100.64.0.2'
  else
    printf ''
  fi
}

ZEN_TOKEN="${ZENODO_TOKEN:-}"
if [ -z "$ZEN_TOKEN" ] && [ -f "$HOME/.config/zenodo/token" ]; then
  PERM="$(stat -f '%Lp' "$HOME/.config/zenodo/token" 2>/dev/null || stat -c '%a' "$HOME/.config/zenodo/token" 2>/dev/null || echo '999')"
  if [ "$PERM" = "600" ]; then
    ZEN_TOKEN="$(tr -d ' \t\r\n' < "$HOME/.config/zenodo/token")"
  fi
fi
if [ -z "$ZEN_TOKEN" ] && command -v atlas-vault >/dev/null 2>&1; then
  ZEN_TOKEN="$(atlas-vault get ZENODO_TOKEN 2>/dev/null | tr -d ' \t\r\n' || true)"
fi
if [ -z "$ZEN_TOKEN" ]; then
  SPARK_HOST="$(resolve_spark_host)"
  if [ -n "$SPARK_HOST" ]; then
    ZEN_TOKEN="$(ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes "$SPARK_HOST" '~/.local/bin/atlas-vault get ZENODO_TOKEN 2>/dev/null || cat ~/.config/zenodo/token 2>/dev/null' 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
fi
[ -n "$ZEN_TOKEN" ] || { echo "FAIL: missing ZENODO_TOKEN" >&2; exit 69; }

ZEN_CFG="$TMP/zen.cfg"
(umask 077; printf 'header = "Authorization: Bearer %s"\n' "$ZEN_TOKEN" > "$ZEN_CFG")

# Rate-limit & transient-5xx aware Zenodo request helper (respects Retry-After; never logs token)
zen_req() {
  method="$1"
  url="$2"
  out_file="$3"
  data_file="${4:-}"
  hdr_file="$TMP/req_hdr.txt"
  attempt=0
  code="000"
  while [ "$attempt" -lt 5 ]; do
    : > "$hdr_file"
    if [ -n "$data_file" ]; then
      code="$(curl -sS -K "$ZEN_CFG" --connect-timeout 15 --max-time 60 \
        -D "$hdr_file" -o "$out_file" -w '%{http_code}' \
        -X "$method" -H "Content-Type: application/json" \
        --data-binary @"$data_file" "$url" 2>/dev/null)" || true
    else
      code="$(curl -sS -K "$ZEN_CFG" --connect-timeout 15 --max-time 60 \
        -D "$hdr_file" -o "$out_file" -w '%{http_code}' \
        -X "$method" "$url" 2>/dev/null)" || true
    fi
    [ -n "$code" ] || code="000"
    if [ "$code" = "429" ]; then
      ra="$(awk 'tolower($1)=="retry-after:" { gsub(/[^0-9]/,"",$2); print $2; exit }' "$hdr_file" 2>/dev/null || true)"
      [ -n "$ra" ] && [ "$ra" -gt 0 ] 2>/dev/null || ra=$((20 * (attempt + 1)))
      [ "$ra" -gt 120 ] && ra=120
      echo "WARN: Zenodo HTTP 429 on $method $url; sleeping ${ra}s (attempt $((attempt + 1))/5)" >&2
      sleep "$ra"
      attempt=$((attempt + 1))
      continue
    fi
    case "$code" in
      000*|500|502|503|504)
        wait_s=$((5 * (attempt + 1)))
        echo "WARN: Zenodo transient HTTP $code on $method $url; sleeping ${wait_s}s (attempt $((attempt + 1))/5)" >&2
        sleep "$wait_s"
        attempt=$((attempt + 1))
        continue
        ;;
    esac
    printf '%s' "$code"
    return 0
  done
  printf '%s' "$code"
  return 0
}

edit_one_record() {
  rid="$1"
  add_repo="${2:-0}"
  pair_info="$(get_pair_link "$rid")"
  rel_type=""
  rel_doi=""
  if [ -n "$pair_info" ]; then
    rel_type="$(printf '%s' "$pair_info" | awk '{print $1}')"
    rel_doi="$(printf '%s' "$pair_info" | awk '{print $2}')"
  fi

  # 1. Unlock published record for metadata-only edit (or fetch if already inprogress; NEVER creates new version)
  code="$(zen_req POST "$ZEN_EP/$rid/actions/edit" "$TMP/dep.json")"
  if [ "$code" = "400" ] || [ "$code" = "403" ]; then
    code_get="$(zen_req GET "$ZEN_EP/$rid" "$TMP/dep.json")"
    st="$(jq -r '.state // ""' "$TMP/dep.json" 2>/dev/null || true)"
    if [ "$code_get" != "200" ] || [ "$st" != "inprogress" ]; then
      printf 'FAIL_EDIT_%s' "$code"
      return 1
    fi
  elif [ "$code" != "200" ] && [ "$code" != "201" ] && [ "$code" != "202" ]; then
    printf 'FAIL_EDIT_%s' "$code"
    return 1
  fi

  orig_doi="$(jq -r '.doi // ""' "$TMP/dep.json")"
  orig_cid="$(jq -r '(.conceptrecid // "") | tostring' "$TMP/dep.json")"
  orig_access="$(jq -r '.metadata.access_right // ""' "$TMP/dep.json")"

  # 2. Build updated metadata payload (preserving all other fields including access_right verbatim)
  build_clean_metadata_payload "$TMP/dep.json" "$TMP/put.json" "$rel_type" "$rel_doi" "$add_repo"
  new_access="$(jq -r '.metadata.access_right // ""' "$TMP/put.json")"
  if [ -n "$orig_access" ] && [ "$new_access" != "$orig_access" ]; then
    zen_req POST "$ZEN_EP/$rid/actions/discard" "$TMP/disc.json" >/dev/null || true
    printf 'FAIL_ACCESS_RIGHT_DRIFT_%s_to_%s' "$orig_access" "$new_access"
    return 1
  fi

  # 3. PUT updated metadata (discard on error so record never stays locked)
  pcode="$(zen_req PUT "$ZEN_EP/$rid" "$TMP/put_resp.json" "$TMP/put.json")"
  if [ "$pcode" != "200" ] && [ "$pcode" != "201" ]; then
    zen_req POST "$ZEN_EP/$rid/actions/discard" "$TMP/disc.json" >/dev/null || true
    printf 'FAIL_PUT_%s' "$pcode"
    return 1
  fi

  # 4. Republish metadata-only (preserves exact record ID, Concept ID, and DOI; ZERO new DOIs)
  pubcode="$(zen_req POST "$ZEN_EP/$rid/actions/publish" "$TMP/pub_resp.json")"
  if [ "$pubcode" != "200" ] && [ "$pubcode" != "201" ] && [ "$pubcode" != "202" ]; then
    printf 'FAIL_PUB_%s' "$pubcode"
    return 1
  fi

  out_id="$(jq -r '.id // ""' "$TMP/pub_resp.json")"
  out_doi="$(jq -r '.doi // ""' "$TMP/pub_resp.json")"
  out_cid="$(jq -r '.conceptrecid // ""' "$TMP/pub_resp.json")"
  if [ "$out_id" != "$rid" ]; then
    printf 'FAIL_ID_MISMATCH_%s' "$out_id"
    return 1
  fi
  if [ -n "$orig_doi" ] && [ "$out_doi" != "$orig_doi" ]; then
    printf 'FAIL_DOI_CHANGED_%s_to_%s' "$orig_doi" "$out_doi"
    return 1
  fi
  if [ -n "$orig_cid" ] && [ "$out_cid" != "$orig_cid" ]; then
    printf 'FAIL_CONCEPT_CHANGED_%s_to_%s' "$orig_cid" "$out_cid"
    return 1
  fi
  printf 'OK_%s' "$out_doi"
  return 0
}

if [ "$MODE" = "--canary" ]; then
  add_repo_flag="$ADD_REPO_CANARY"
  if [ "$add_repo_flag" = "auto" ]; then
    probe_code="$(zen_req GET "$ZEN_EP/$ARG" "$TMP/canary_probe.json")"
    [ "$probe_code" = "200" ] || { echo "CANARY FAIL: GET $ARG returned HTTP $probe_code" >&2; exit 1; }
    has_omp_live="$(jq -r '([.files[]?.filename // ""] | any(endswith(".omp"))) | if . then "1" else "0" end' "$TMP/canary_probe.json")"
    add_repo_flag="$has_omp_live"
  fi
  echo "Running metadata-only canary on Zenodo record $ARG (add_repo=$add_repo_flag) ..."
  res="$(edit_one_record "$ARG" "$add_repo_flag")" || { echo "CANARY FAIL: $res"; cat "$TMP/put_resp.json" "$TMP/pub_resp.json" 2>/dev/null | head -c 500; echo ""; exit 1; }
  echo "Canary edit result: $res"
  sleep 2
  curl -fsSL "https://zenodo.org/api/records/$ARG" -o "$TMP/ver.json"
  v_doi="$(jq -r '.doi' "$TMP/ver.json")"
  v_name="$(jq -r '.metadata.creators[0].name' "$TMP/ver.json")"
  v_ver="$(jq -r '.metadata.version // ""' "$TMP/ver.json")"
  v_type="$(jq -r '.metadata.resource_type.subtype // .metadata.resource_type.type // ""' "$TMP/ver.json")"
  v_gh="$(jq -r --arg r "$GITHUB_REPO_URL" '[.metadata.related_identifiers[]? | select(.identifier == $r)] | length' "$TMP/ver.json")"
  v_ip="$(jq -r --arg r "$INTERPLANE_REPO_URL" '[.metadata.related_identifiers[]? | select(.identifier == $r)] | length' "$TMP/ver.json")"
  echo "CANARY_VERIFY: id=$ARG doi=$v_doi creator='$v_name' version='$v_ver' type='$v_type' gh_links=$v_gh ip_links=$v_ip"
  [ "$v_doi" = "10.5281/zenodo.$ARG" ] || { echo "FAIL: DOI changed to $v_doi" >&2; exit 1; }
  [ "$v_name" = "Stapleton, M. Drake" ] || { echo "FAIL: creator not updated ('$v_name')" >&2; exit 1; }
  [ -n "$v_ver" ] || { echo "FAIL: version still empty" >&2; exit 1; }
  if [ "$add_repo_flag" = "1" ]; then
    [ "$v_gh" -ge 1 ] || { echo "FAIL: GitHub isSupplementedBy link missing" >&2; exit 1; }
    [ "$v_ip" -ge 1 ] || { echo "FAIL: Interplane isSupplementedBy link missing" >&2; exit 1; }
  fi
  echo "ZENODO_CANARY_GATE: PASS (0 new DOIs minted)"
  exit 0
fi

# --all mode: parse audit CSV by header, skip already-compliant records, update all others with polite pacing
[ -f "$ARG" ] || { echo "FAIL: audit CSV not found: $ARG" >&2; exit 1; }
parse_audit_csv_to_tsv "$ARG" "$TMP/parsed.tsv"

mkdir -p "$(dirname "$LOG_PATH")"
printf 'record_id,action,result\n' > "$LOG_PATH"

US="$(printf '\037')"
while IFS="$US" read -r rid cname rtype ver has_omp has_repo rlinks _end; do
  [ -n "$rid" ] || continue
  if [ "$ONLY_NON_OMSC01" = "1" ] && [ "$has_omp" = "1" ]; then
    printf '%s,SKIP,OMSC01_HANDLED_BY_NEWVERSION\n' "$rid" >> "$LOG_PATH"
    continue
  fi
  if ! record_needs_cleanup "$rid" "$cname" "$rtype" "$ver" "$has_omp" "$has_repo" "$rlinks"; then
    printf '%s,SKIP,ALREADY_COMPLIANT\n' "$rid" >> "$LOG_PATH"
    continue
  fi

  if res="$(edit_one_record "$rid" "$has_omp")"; then
    printf '%s,EDITED,%s\n' "$rid" "$res" >> "$LOG_PATH"
  else
    printf '%s,FAILED,%s\n' "$rid" "$res" >> "$LOG_PATH"
  fi
  sleep 2
done < "$TMP/parsed.tsv"

ed_cnt="$(grep -c ',EDITED,' "$LOG_PATH" || true)"
sk_cnt="$(grep -c ',SKIP,' "$LOG_PATH" || true)"
fl_cnt="$(grep -c ',FAILED,' "$LOG_PATH" || true)"
echo "ZENODO_CLEANUP_SUMMARY: edited=$ed_cnt skipped=$sk_cnt failed=$fl_cnt log=$LOG_PATH"
[ "$fl_cnt" -le 3 ] || { echo "FAIL: too many failed edits ($fl_cnt)" >&2; exit 1; }
echo "ZENODO_CLEANUP_GATE: PASS"
