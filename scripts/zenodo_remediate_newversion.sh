#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/zenodo_remediate_newversion.sh -- Idempotent, resumable, fail-closed Zenodo actions/newversion remediation engine
#
# Remediates Zenodo records listed in receipts/zenodo_om_source_map.tsv by:
#   - Creating or reusing a Zenodo actions/newversion draft (NEVER creating a new Concept DOI!)
#   - Preserving ALL existing non-SHA256SUMS.txt files (.pdf, .tex, .omp, .lean, etc.) byte-for-byte
#   - Resolving & uploading missing .om source files (local:<rel>, git:<sha>:<rel>, ext:<abs>)
#   - Deleting stale/partial SHA256SUMS.txt and uploading a freshly verified 100% self-covering SHA256SUMS.txt
#   - Normalizing metadata via jq (Stapleton, M. Drake; ORCID; bumped semver; preprint; GitHub+Interplane links; pair links)
#   - Publishing, verifying identical Concept ID + HTTP 200 + 100% live SHA256SUMS.txt coverage, and logging to ledger CSV
#
# Usage:
#   sh scripts/zenodo_remediate_newversion.sh --self-test
#   sh scripts/zenodo_remediate_newversion.sh --dry-run <manifest_tsv> [--limit N] [--skip-older-pairs] [--audit-csv <csv>]
#   sh scripts/zenodo_remediate_newversion.sh --canary <record_id> <manifest_tsv> [--ledger <csv>]
#   sh scripts/zenodo_remediate_newversion.sh --batch <manifest_tsv> [--limit N] [--skip-older-pairs] [--ledger <csv>]
set -eu

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ORCID="0009-0002-6890-7111"
GITHUB_REPO_URL="https://github.com/drakestapleton/omega-principia"
INTERPLANE_REPO_URL="https://interplane.io/drakestapleton/omega-principia"
ZEN_EP="https://zenodo.org/api/deposit/depositions"
LEDGER_PATH="$ROOT/receipts/zenodo_remediation_ledger.csv"
AUDIT_CSV_DEFAULT="$ROOT/receipts/zenodo_111_audit_before.csv"
REPRODUCE_TEMPLATE="$ROOT/scripts/REPRODUCE_TEMPLATE.md"

MODE=""
MANIFEST_TSV=""
CANARY_ID=""
LIMIT="0"
SKIP_OLDER_PAIRS="0"
AUDIT_CSV="$AUDIT_CSV_DEFAULT"

while [ $# -gt 0 ]; do
  case "$1" in
    --self-test)           MODE="self-test"; shift ;;
    --dry-run)             MODE="dry-run"; MANIFEST_TSV="${2:-}"; shift 2 ;;
    --canary)              MODE="canary"; CANARY_ID="${2:-}"; MANIFEST_TSV="${3:-}"; shift 3 ;;
    --batch)               MODE="batch"; MANIFEST_TSV="${2:-}"; shift 2 ;;
    --limit)               LIMIT="${2:-0}"; shift 2 ;;
    --skip-older-pairs)    SKIP_OLDER_PAIRS="1"; shift ;;
    --ledger)              LEDGER_PATH="${2:-}"; shift 2 ;;
    --audit-csv)           AUDIT_CSV="${2:-}"; shift 2 ;;
    --reproduce-template)  REPRODUCE_TEMPLATE="${2:-}"; shift 2 ;;
    *)
      echo "Usage: $0 {--self-test | --dry-run <manifest_tsv> [--limit N] [--skip-older-pairs] | --canary <record_id> <manifest_tsv> | --batch <manifest_tsv> [--limit N] [--skip-older-pairs]} [--ledger <path>]" >&2
      exit 2
      ;;
  esac
done

if [ -z "$MODE" ]; then
  echo "Usage: $0 {--self-test | --dry-run <manifest_tsv> | --canary <record_id> <manifest_tsv> | --batch <manifest_tsv>}" >&2
  exit 2
fi
if [ "$MODE" != "self-test" ] && [ -z "$MANIFEST_TSV" ]; then
  echo "FAIL: manifest TSV path required for --$MODE" >&2
  exit 2
fi
if [ "$MODE" = "canary" ] && [ -z "$CANARY_ID" ]; then
  echo "FAIL: record_id required for --canary" >&2
  exit 2
fi

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

hash_sha256() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

hash_md5() {
  if command -v md5sum >/dev/null 2>&1; then
    md5sum "$1" | awk '{print $1}'
  else
    md5 -q "$1"
  fi
}

bump_patch_version() {
  v="$1"
  if [ -z "$v" ]; then
    printf '1.0.1\n'
    return 0
  fi
  major="$(printf '%s' "$v" | awk -F. '{print ($1 == "" ? "1" : $1)}' | sed 's/[^0-9].*$//')"
  minor="$(printf '%s' "$v" | awk -F. '{print ($2 == "" ? "0" : $2)}' | sed 's/[^0-9].*$//')"
  patch="$(printf '%s' "$v" | awk -F. '{print ($3 == "" ? "0" : $3)}' | sed 's/[^0-9].*$//')"
  [ -n "$major" ] || major=1
  [ -n "$minor" ] || minor=0
  [ -n "$patch" ] || patch=0
  printf '%s.%s.%d\n' "$major" "$minor" $((patch + 1))
}

# Built-in verified Concept DOI mapping for all 16 split Concept DOI pairs
# (every partner Concept DOI verified directly from receipts/zenodo_111_audit_before.csv)
get_fallback_pair_link() {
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

# Look up partner's Concept DOI (10.5281/zenodo.<partner_conceptrecid>) from parsed manifest or audit CSV
lookup_partner_concept_doi() {
  partner_rid="$1"
  manifest_parsed="${2:-}"
  if [ -n "$manifest_parsed" ] && [ -f "$manifest_parsed" ]; then
    pcid="$(awk -F "$(printf '\037')" -v p="$partner_rid" '$1 == p && $2 != "" { print $2; exit }' "$manifest_parsed")"
    if [ -n "$pcid" ]; then
      printf '10.5281/zenodo.%s' "$pcid"
      return 0
    fi
  fi
  if [ -f "$AUDIT_CSV" ]; then
    pcdoi="$(awk -F',' -v p="$partner_rid" 'NR>1 && $1 == p { if ($3 != "") print $3; else if ($2 != "") print "10.5281/zenodo." $2; exit }' "$AUDIT_CSV")"
    if [ -n "$pcdoi" ]; then
      printf '%s' "$pcdoi"
      return 0
    fi
  fi
  return 1
}

resolve_pair_relation() {
  rid="$1"
  partner="$2"
  role="$3"
  manifest_parsed="${4:-}"
  case "$partner" in
    ""|"-"|"none"|"NONE"|"null") partner="" ;;
  esac
  if [ -n "$partner" ]; then
    rel_kind=""
    case "$role" in
      newer|NEWER|canonical|CANONICAL|PAIR_NEWER*) rel_kind="isNewVersionOf" ;;
      older|OLDER|superseded|SUPERSEDED|PAIR_OLDER*) rel_kind="isPreviousVersionOf" ;;
    esac
    if [ -n "$rel_kind" ]; then
      p_cdoi="$(lookup_partner_concept_doi "$partner" "$manifest_parsed" 2>/dev/null || true)"
      if [ -n "$p_cdoi" ]; then
        printf '%s %s' "$rel_kind" "$p_cdoi"
        return 0
      fi
    fi
  fi
  get_fallback_pair_link "$rid"
}

# Resolve pinned source git commit for REPRODUCE.md (ancestral git:<sha>: locator if present, else HEAD)
resolve_source_rev() {
  oms="$1"
  git_sha="$(printf '%s\n' "$oms" | tr '|' '\n' | sed -nE 's/^git:([0-9a-fA-F]+):.*$/\1/p' | head -n 1 || true)"
  if [ -n "$git_sha" ]; then
    printf '%s' "$git_sha"
  else
    git -C "$ROOT" rev-parse --short=12 HEAD 2>/dev/null || printf 'HEAD'
  fi
}

# Render per-record REPRODUCE.md safely via exact literal-substring awk replacement (zero sed/regex hazards)
render_reproduce_md() {
  tpl="$1"
  out_md="$2"
  rec_id="$3"
  title="$4"
  source_rev="$5"
  stage_dir="$6"
  tex_hint="${7:-}"

  if [ ! -s "$tpl" ]; then
    echo "FAIL: REPRODUCE_TEMPLATE.md not found or empty: $tpl" >&2
    return 73
  fi

  lean_files="$(for f in "$stage_dir"/*.lean; do [ -f "$f" ] && basename "$f"; done | LC_ALL=C sort | paste -sd ' ' -)"
  omp_files="$(for f in "$stage_dir"/*.omp; do [ -f "$f" ] && basename "$f"; done | LC_ALL=C sort | paste -sd ' ' -)"
  om_files="$(for f in "$stage_dir"/*.om; do [ -f "$f" ] && basename "$f"; done | LC_ALL=C sort | paste -sd ' ' -)"
  [ -n "$lean_files" ] || lean_files="none"
  [ -n "$omp_files" ] || omp_files="none"
  [ -n "$om_files" ] || om_files="none"

  primary_omp=""
  if [ -n "$tex_hint" ] && [ "$tex_hint" != "-" ]; then
    tex_stem="$(basename "$tex_hint" .tex)"
    if [ -f "$stage_dir/${tex_stem}.omp" ]; then
      primary_omp="${tex_stem}.omp"
    fi
  fi
  if [ -z "$primary_omp" ]; then
    primary_omp="$(for f in "$stage_dir"/*.omp; do [ -f "$f" ] && basename "$f"; done | LC_ALL=C sort | head -n 1)"
  fi
  [ -n "$primary_omp" ] || primary_omp="capsule.omp"

  clean_title="$(printf '%s' "$title" | tr '\r\n\t' '   ')"
  [ -n "$clean_title" ] || clean_title="Zenodo Record $rec_id"

  R_REC_ID="$rec_id" \
  R_TITLE="$clean_title" \
  R_SOURCE_REV="$source_rev" \
  R_LEAN_FILES="$lean_files" \
  R_OMP_FILES="$omp_files" \
  R_OM_FILES="$om_files" \
  R_PRIMARY_OMP="$primary_omp" \
  awk '
    function rep(s, pat, val,   pos, plen, out) {
      out = ""; plen = length(pat)
      while ((pos = index(s, pat)) > 0) {
        out = out substr(s, 1, pos - 1) val
        s = substr(s, pos + plen)
      }
      return out s
    }
    {
      line = $0
      line = rep(line, "{{RECORD_ID}}",   ENVIRON["R_REC_ID"])
      line = rep(line, "{{TITLE}}",       ENVIRON["R_TITLE"])
      line = rep(line, "{{SOURCE_REV}}",  ENVIRON["R_SOURCE_REV"])
      line = rep(line, "{{LEAN_FILES}}",  ENVIRON["R_LEAN_FILES"])
      line = rep(line, "{{OMP_FILES}}",   ENVIRON["R_OMP_FILES"])
      line = rep(line, "{{OM_FILES}}",    ENVIRON["R_OM_FILES"])
      line = rep(line, "{{PRIMARY_OMP}}", ENVIRON["R_PRIMARY_OMP"])
      print line
    }
  ' "$tpl" > "$out_md"

  if [ ! -s "$out_md" ]; then
    echo "FAIL: rendered REPRODUCE.md is empty" >&2
    return 72
  fi
  if grep -Eq '\{\{[A-Z0-9_]+\}\}' "$out_md"; then
    echo "FAIL: unreplaced template placeholder remains in rendered REPRODUCE.md!" >&2
    grep -oE '\{\{[A-Z0-9_]+\}\}' "$out_md" >&2 || true
    return 72
  fi
  return 0
}

uri_encode() {
  jq -rn --arg s "$1" '$s|@uri'
}

is_manifest_filename() {
  case "$1" in
    SHA256SUMS.txt|*_SHA256SUMS.txt) return 0 ;;
    *) return 1 ;;
  esac
}

# Return candidate latest_draft URL ONLY if non-empty and NOT self-pointing to parent_id
# (Zenodo InvenioRDM sets links.latest_draft to the published record itself when no draft exists!)
extract_non_self_draft_url() {
  dep_json="$1"
  pid="$2"
  url="$(jq -r '.links.latest_draft // ""' "$dep_json" 2>/dev/null || true)"
  [ -n "$url" ] || return 0
  cand_id="$(printf '%s' "$url" | sed -nE 's#.*/([0-9]+)/?$#\1#p')"
  if [ -n "$cand_id" ] && [ "$cand_id" = "$pid" ]; then
    return 0
  fi
  printf '%s' "$url"
}

# Verify a fetched deposition JSON is genuinely an unsubmitted newversion draft under the same concept
is_unsubmitted_newversion_draft() {
  djson="$1"
  pid="$2"
  cid="$3"
  jq -e --arg pid "$pid" --arg cid "$cid" '
    (.submitted == false)
    and ((.state // "") == "unsubmitted" or (.state // "") == "inprogress")
    and (((.id // "") | tostring) != "")
    and (((.id // "") | tostring) != $pid)
    and ($cid == "" or (((.conceptrecid // "") | tostring) == $cid))
    and ((.links.bucket // "") != "")
  ' "$djson" >/dev/null 2>&1
}

# Header-driven TSV normalizer -> canonical 10-column ASCII Unit Separator (\037) stream with trailing sentinel:
# record_id \037 conceptrecid \037 category \037 pair_partner_id \037 pair_role \037 remediation_action \037 tex_file \037 cited_om_specs \037 missing_om_list \037 omc_verify_status \037 _
parse_manifest_tsv() {
  in_tsv="$1"
  out_tsv="$2"
  awk -F'\t' '
    NR == 1 {
      sub(/\r$/, "", $0)
      for (i = 1; i <= NF; i++) col[$i] = i
      if (!col["record_id"] || !col["remediation_action"] || !col["cited_om_specs"]) {
        print "FAIL: manifest TSV missing required header columns (need record_id, remediation_action, cited_om_specs)" > "/dev/stderr"
        exit 2
      }
      next
    }
    /^[[:space:]]*$/ || /^#/ { next }
    {
      sub(/\r$/, "", $0)
      rid  = $(col["record_id"])
      cid  = (col["conceptrecid"] ? $(col["conceptrecid"]) : "")
      cat  = (col["category"] ? $(col["category"]) : "")
      pp   = (col["pair_partner_id"] ? $(col["pair_partner_id"]) : "")
      pr   = (col["pair_role"] ? $(col["pair_role"]) : "")
      act  = $(col["remediation_action"])
      tex  = (col["tex_file"] ? $(col["tex_file"]) : "")
      oms  = $(col["cited_om_specs"])
      moms = (col["missing_om_list"] ? $(col["missing_om_list"]) : "")
      omcs = (col["omc_verify_status"] ? $(col["omc_verify_status"]) : "")
      if (rid == "") next
      printf "%s\037%s\037%s\037%s\037%s\037%s\037%s\037%s\037%s\037%s\037_\n", rid, cid, cat, pp, pr, act, tex, oms, moms, omcs
    }
  ' "$in_tsv" > "$out_tsv"
}

# Extract all mapped .om locators (local:<rel>, git:<sha>:<rel>, ext:<abs>) into out_dir.
# Fail closed on unknown scheme, missing file, 0-byte file, or conflicting basename collision.
stage_om_specs() {
  specs="$1"
  out_dir="$2"
  rm -rf "$out_dir"
  mkdir -p "$out_dir"

  case "$specs" in
    ""|"-"|"none"|"NONE"|"null")
      return 0
      ;;
  esac

  spec_list="$TMP/specs_split.$$"
  printf '%s\n' "$specs" | tr '|' '\n' | awk 'NF' > "$spec_list"
  while IFS= read -r spec; do
    [ -n "$spec" ] || continue
    case "$spec" in
      "-"|"none"|"NONE"|"null") continue ;;
    esac
    tmp_f="$TMP/om_extract.$$"
    rm -f "$tmp_f"
    bn=""
    case "$spec" in
      local:*)
        rel="${spec#local:}"
        bn="$(basename "$rel")"
        if [ -f "$ROOT/$rel" ]; then
          cp "$ROOT/$rel" "$tmp_f"
        elif [ -f "$rel" ]; then
          cp "$rel" "$tmp_f"
        else
          echo "FAIL: local .om locator not found: $spec" >&2
          rm -f "$spec_list" "$tmp_f"
          return 73
        fi
        ;;
      git:*:*)
        rest="${spec#git:}"
        sha="${rest%%:*}"
        rel="${rest#*:}"
        bn="$(basename "$rel")"
        if [ -z "$sha" ] || [ -z "$rel" ]; then
          echo "FAIL: malformed git locator: $spec" >&2
          rm -f "$spec_list" "$tmp_f"
          return 73
        fi
        if ! git -C "$ROOT" show "${sha}:${rel}" > "$tmp_f" 2>/dev/null; then
          echo "FAIL: git .om locator failed extraction: $spec" >&2
          rm -f "$spec_list" "$tmp_f"
          return 73
        fi
        ;;
      ext:*)
        abspath="${spec#ext:}"
        case "$abspath" in
          "~/"*) abspath="$HOME/${abspath#"~/"}" ;;
        esac
        bn="$(basename "$abspath")"
        if [ ! -f "$abspath" ]; then
          echo "FAIL: ext .om locator not found: $spec (resolved: $abspath)" >&2
          rm -f "$spec_list" "$tmp_f"
          return 73
        fi
        cp "$abspath" "$tmp_f"
        ;;
      *)
        echo "FAIL: unsupported .om locator scheme (expected local:/git:/ext:): $spec" >&2
        rm -f "$spec_list" "$tmp_f"
        return 73
        ;;
    esac

    if [ ! -s "$tmp_f" ]; then
      echo "FAIL: extracted .om file is 0 bytes: $spec" >&2
      rm -f "$spec_list" "$tmp_f"
      return 76
    fi
    if is_manifest_filename "$bn"; then
      echo "FAIL: refusing mapped manifest file '$bn' ($spec)" >&2
      rm -f "$spec_list" "$tmp_f"
      return 72
    fi

    if [ -f "$out_dir/$bn" ]; then
      if ! cmp -s "$out_dir/$bn" "$tmp_f"; then
        echo "FAIL: .om basename collision with different bytes for '$bn' (locator: $spec)" >&2
        rm -f "$spec_list" "$tmp_f"
        return 75
      fi
      rm -f "$tmp_f"
    else
      mv -f "$tmp_f" "$out_dir/$bn"
    fi
  done < "$spec_list"
  rm -f "$spec_list"
  return 0
}

# Build & fail-closed verify 100% self-covering SHA256SUMS.txt over EVERY file in stage_dir
build_and_verify_stage_sums() {
  stage_dir="$1"
  out_sums="$2"
  require_om="${3:-0}"

  rm -f "$out_sums"
  : > "$out_sums"

  f_cnt=0
  has_pdf=0
  om_cnt=0
  for f in "$stage_dir"/*; do
    [ -f "$f" ] || continue
    bn="$(basename "$f")"
    if is_manifest_filename "$bn"; then
      echo "FAIL: manifest file '$bn' must not be inside non-manifest stage_dir" >&2
      return 72
    fi
    if [ ! -s "$f" ]; then
      echo "FAIL: 0-byte staged file '$bn'" >&2
      return 76
    fi
    h="$(hash_sha256 "$f")"
    printf '%s  %s\n' "$h" "$bn" >> "$out_sums"
    f_cnt=$((f_cnt + 1))
    case "$bn" in
      *.pdf) has_pdf=1 ;;
      *.om)  om_cnt=$((om_cnt + 1)) ;;
    esac
  done

  if [ "$f_cnt" -eq 0 ]; then
    echo "FAIL: zero non-manifest files in stage_dir" >&2
    return 72
  fi
  if [ "$require_om" = "1" ] && [ "$om_cnt" -eq 0 ]; then
    echo "FAIL: NEWVERSION_OM_AND_SUMS requires >= 1 .om file in stage_dir (got 0)" >&2
    return 74
  fi

  LC_ALL=C sort -k2,2 "$out_sums" > "$out_sums.sorted"
  mv -f "$out_sums.sorted" "$out_sums"

  # 1. Exact line count check
  got_lines="$(wc -l < "$out_sums" | tr -d ' ')"
  if [ "$got_lines" -ne "$f_cnt" ]; then
    echo "FAIL: SHA256SUMS.txt line count ($got_lines) != staged file count ($f_cnt)" >&2
    return 72
  fi
  # 2. If record has a PDF, verify PDF is hashed
  if [ "$has_pdf" -eq 1 ]; then
    if ! grep -Eq '\.pdf$' "$out_sums"; then
      echo "FAIL: .pdf missing from generated SHA256SUMS.txt" >&2
      return 72
    fi
  fi
  # 3. Verify via shasum -a 256 -c / sha256sum -c directly inside stage_dir
  if command -v sha256sum >/dev/null 2>&1; then
    (cd "$stage_dir" && sha256sum -c "$out_sums" >/dev/null 2>&1) || {
      echo "FAIL: sha256sum -c failed on $out_sums" >&2
      return 72
    }
  else
    (cd "$stage_dir" && shasum -a 256 -c "$out_sums" >/dev/null 2>&1) || {
      echo "FAIL: shasum -a 256 -c failed on $out_sums" >&2
      return 72
    }
  fi
  return 0
}

# Pure jq metadata normalization for actions/newversion draft
# Strips stale prereserve_doi and copied version doi so Zenodo assigns the new version DOI under the same Concept DOI.
build_newversion_metadata() {
  in_dep_json="$1"
  out_put_json="$2"
  new_version="$3"
  add_repo="$4"
  rel_type="${5:-}"
  rel_doi="${6:-}"
  today_utc="$(date -u +%Y-%m-%d)"

  jq \
    --arg orcid "$ORCID" \
    --arg new_ver "$new_version" \
    --arg add_repo "$add_repo" \
    --arg gh_repo "$GITHUB_REPO_URL" \
    --arg ip_repo "$INTERPLANE_REPO_URL" \
    --arg rtype "$rel_type" \
    --arg rdoi "$rel_doi" \
    --arg today "$today_utc" '
    {
      metadata: (
        .metadata
        | del(.prereserve_doi, .doi)
        | .creators = ((.creators // []) | map(
            if ((.orcid // "") == $orcid) or ((.name // "") | test("Stapleton"; "i")) then
              .name = "Stapleton, M. Drake"
              | .orcid = $orcid
              | if ((.affiliation // "") == "") then .affiliation = "AIEN" else . end
            else . end
          ))
        | if ((.creators | length) == 0) then
            .creators = [{"name": "Stapleton, M. Drake", "orcid": $orcid, "affiliation": "AIEN"}]
          else . end
        | .version = $new_ver
        | if ((.publication_date // "") == "") then .publication_date = $today else . end
        | if ((.upload_type // "publication") == "publication") then
            .upload_type = "publication"
            | if ((.publication_type // "") == "article" or (.publication_type // "") == "") then
                .publication_type = "preprint"
              else . end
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
        | if ($rtype != "" and $rdoi != "") then
            .related_identifiers = (
              (.related_identifiers // [])
              | if any(.identifier == $rdoi and .relation == $rtype) then .
                else . + [{"identifier": $rdoi, "relation": $rtype, "scheme": "doi"}]
                end
            )
          else . end
      )
    }
  ' "$in_dep_json" > "$out_put_json"
  jq empty "$out_put_json"
}

ledger_has_completed() {
  cid="$1"
  rid="$2"
  [ -f "$LEDGER_PATH" ] || return 1
  awk -F',' -v cid="$cid" -v rid="$rid" '
    NR > 1 && $13 == "PUBLISHED_VERIFIED" && ((cid != "" && $3 == cid) || (rid != "" && $2 == rid)) {
      found = 1; exit 0
    }
    END { exit (found ? 0 : 1) }
  ' "$LEDGER_PATH"
}

ensure_ledger_header() {
  mkdir -p "$(dirname "$LEDGER_PATH")"
  if [ ! -f "$LEDGER_PATH" ]; then
    printf 'timestamp_utc,orig_record_id,conceptrecid,new_record_id,new_doi,conceptdoi,category,remediation_action,existing_files,om_added,total_non_manifest,sums_verified,status,notes\n' > "$LEDGER_PATH"
  fi
}

append_ledger_row() {
  ensure_ledger_header
  ts="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
  notes_clean="$(printf '%s' "${13}" | tr '\r\n,' '   ')"
  printf '%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s,%s\n' \
    "$ts" "$1" "$2" "$3" "$4" "$5" "$6" "$7" "$8" "$9" "${10}" "${11}" "${12}" "$notes_clean" >> "$LEDGER_PATH"
}

# Look up a named column offline from receipts/zenodo_111_audit_before.csv (if present)
lookup_audit_col() {
  rid="$1"
  col_name="$2"
  [ -f "$AUDIT_CSV" ] || return 0
  awk -v target="$rid" -v cname="$col_name" '
    function parse_csv(line, arr,    i, n, len, c, inq, field) {
      n = 0; inq = 0; field = ""
      sub(/\r$/, "", line); len = length(line)
      for (i = 1; i <= len; i++) {
        c = substr(line, i, 1)
        if (inq) {
          if (c == "\"") {
            if (i < len && substr(line, i + 1, 1) == "\"") { field = field "\""; i++ } else { inq = 0 }
          } else { field = field c }
        } else {
          if (c == "\"") { inq = 1 }
          else if (c == ",") { arr[++n] = field; field = "" }
          else { field = field c }
        }
      }
      arr[++n] = field
      return n
    }
    NR == 1 {
      nf = parse_csv($0, h)
      for (k = 1; k <= nf; k++) col[h[k]] = k
      next
    }
    {
      nf = parse_csv($0, f)
      if (f[col["record_id"]] == target) {
        if (col[cname]) print f[col[cname]]
        exit 0
      }
    }
  ' "$AUDIT_CSV"
}

lookup_audit_file_list() {
  lookup_audit_col "$1" "file_list"
}

lookup_audit_title() {
  lookup_audit_col "$1" "title"
}

# ==============================================================================
# MODE 1: --self-test (100% offline unit & negative-control test suite)
# ==============================================================================
if [ "$MODE" = "self-test" ]; then
  ST="$TMP/selftest"
  mkdir -p "$ST/ext"
  printf 'om2\nnote external om test\n' > "$ST/ext/ext_demo.om"
  HEAD_SHA="$(git -C "$ROOT" rev-parse HEAD)"

  # 1. Test TSV parsing (including empty middle/trailing columns with ZERO field shift!) + all 3 locator schemes
  cat > "$ST/manifest.tsv" <<EOF
record_id	conceptrecid	category	pair_partner_id	pair_role	remediation_action	tex_file	cited_om_specs	missing_om_list	omc_verify_status	notes
24711245	24711244	OMSC01_CANONICAL	24710820	newer	NEWVERSION_OM_AND_SUMS	paper/abc_frey_szpiro_bsd_collider.tex	local:src/omsci_core.om|git:${HEAD_SHA}:src/omsci_publish.om|ext:${ST}/ext/ext_demo.om	omsci_core.om|omsci_publish.om|ext_demo.om	PASS	synthetic test
24662414	24662413	OMSC01_CANONICAL			NEWVERSION_SUMS_ONLY		-		PASS	empty pair cols test
24375848	24375847	NON_OMSC01_EARLIER	24236254	newer	METADATA_ONLY	-	-	-	N/A	metadata only
99999999	99999998	NON_OMSC01_EARLIER		solo	SKIP_COMPLIANT	-	-	-		
EOF
  parse_manifest_tsv "$ST/manifest.tsv" "$ST/parsed.tsv"
  [ "$(wc -l < "$ST/parsed.tsv" | tr -d ' ')" -eq 4 ] || { echo "FAIL: TSV parse row count" >&2; exit 1; }
  US="$(printf '\037')"
  empty_col_ok=0
  while IFS="$US" read -r rid cid cat pp pr act tex oms moms omcs _end; do
    if [ "$rid" = "24662414" ]; then
      [ -z "$pp" ] && [ -z "$pr" ] && [ "$act" = "NEWVERSION_SUMS_ONLY" ] && [ -z "$tex" ] && [ "$oms" = "-" ] && [ -z "$moms" ] && [ "$omcs" = "PASS" ] && empty_col_ok=1
    fi
  done < "$ST/parsed.tsv"
  [ "$empty_col_ok" -eq 1 ] || { echo "FAIL: empty TSV columns shifted fields!" >&2; exit 1; }

  # 1b. Verify prefixed *_SHA256SUMS.txt manifests are recognized & rejected from non-manifest stage_dir
  is_manifest_filename "SHA256SUMS.txt" || { echo "FAIL: SHA256SUMS.txt not detected" >&2; exit 1; }
  is_manifest_filename "oz_om4_SHA256SUMS.txt" || { echo "FAIL: oz_om4_SHA256SUMS.txt not detected" >&2; exit 1; }
  ! is_manifest_filename "demo.pdf" || { echo "FAIL: demo.pdf falsely detected as manifest" >&2; exit 1; }
  mkdir -p "$ST/bad_prefixed_stage"
  printf 'PDF\n' > "$ST/bad_prefixed_stage/demo.pdf"
  printf 'STALE\n' > "$ST/bad_prefixed_stage/oz_om4_SHA256SUMS.txt"
  if build_and_verify_stage_sums "$ST/bad_prefixed_stage" "$ST/bad_prefixed_sums.txt" 0 2>/dev/null; then
    echo "FAIL: prefixed oz_om4_SHA256SUMS.txt was accepted in non-manifest stage_dir!" >&2; exit 1
  fi

  stage_om_specs "local:src/omsci_core.om|git:${HEAD_SHA}:src/omsci_publish.om|ext:${ST}/ext/ext_demo.om" "$ST/om_out"
  [ -s "$ST/om_out/omsci_core.om" ] && [ -s "$ST/om_out/omsci_publish.om" ] && [ -s "$ST/om_out/ext_demo.om" ] || {
    echo "FAIL: 3-scheme .om staging failed" >&2; exit 1
  }

  # 2. Negative control: unresolvable locator MUST fail closed
  if stage_om_specs "local:src/does_not_exist_xyz.om" "$ST/om_bad1" 2>/dev/null; then
    echo "FAIL: unresolvable local locator was accepted!" >&2; exit 1
  fi
  if stage_om_specs "git:${HEAD_SHA}:src/does_not_exist_xyz.om" "$ST/om_bad2" 2>/dev/null; then
    echo "FAIL: unresolvable git locator was accepted!" >&2; exit 1
  fi

  # 3. Negative control: basename collision with different bytes MUST fail closed
  printf 'om2\nnote conflicting bytes\n' > "$ST/ext/omsci_core.om"
  if stage_om_specs "local:src/omsci_core.om|ext:${ST}/ext/omsci_core.om" "$ST/om_bad3" 2>/dev/null; then
    echo "FAIL: conflicting basename collision was accepted!" >&2; exit 1
  fi

  # 4. Stage full per-record files & verify 100% SHA256SUMS.txt
  mkdir -p "$ST/rec_stage"
  printf 'PDFBYTES\n' > "$ST/rec_stage/demo.pdf"
  printf 'TEXBYTES\n' > "$ST/rec_stage/demo.tex"
  printf 'OMPBYTES\n' > "$ST/rec_stage/demo.omp"
  printf 'LEANBYTES\n' > "$ST/rec_stage/Demo.lean"
  cp "$ST/om_out"/*.om "$ST/rec_stage/"
  build_and_verify_stage_sums "$ST/rec_stage" "$ST/SHA256SUMS.txt" 1
  [ "$(wc -l < "$ST/SHA256SUMS.txt" | tr -d ' ')" -eq 7 ] || { echo "FAIL: expected 7 lines in SHA256SUMS.txt" >&2; exit 1; }
  grep -q 'demo\.pdf$' "$ST/SHA256SUMS.txt" || { echo "FAIL: PDF missing from SHA256SUMS.txt" >&2; exit 1; }

  # 5. Negative control: NEWVERSION_OM_AND_SUMS with 0 .om files MUST fail closed
  mkdir -p "$ST/no_om_stage"
  printf 'PDFBYTES\n' > "$ST/no_om_stage/demo.pdf"
  if build_and_verify_stage_sums "$ST/no_om_stage" "$ST/no_om_sums.txt" 1 2>/dev/null; then
    echo "FAIL: 0-.om stage was accepted with require_om=1!" >&2; exit 1
  fi

  # 6. Metadata transform test (M. Drake, ORCID, bumped semver, preprint, GitHub+Interplane, pair link, stripped prereserve_doi+doi)
  cat > "$ST/dep.json" <<'EOF'
{
  "id": 24711245,
  "conceptrecid": "24711244",
  "metadata": {
    "title": "Synthetic Test Paper",
    "upload_type": "publication",
    "publication_type": "article",
    "version": "1.0.0",
    "doi": "10.5281/zenodo.24711245",
    "prereserve_doi": {"doi": "10.5281/zenodo.99999999", "recid": 99999999},
    "creators": [{"name": "Stapleton, Drake", "orcid": "0009-0002-6890-7111"}]
  }
}
EOF
  rel="$(resolve_pair_relation 24711245 24710820 newer "$ST/parsed.tsv")"
  rt="$(printf '%s' "$rel" | awk '{print $1}')"
  rd="$(printf '%s' "$rel" | awk '{print $2}')"
  [ "$rt" = "isNewVersionOf" ] && [ "$rd" = "10.5281/zenodo.24710819" ] || { echo "FAIL: Concept DOI pair relation got '$rel'" >&2; exit 1; }
  [ "$(resolve_pair_relation 24375848 24236254 newer)" = "isNewVersionOf 10.5281/zenodo.24236118" ] || { echo "FAIL: 24375848 Concept DOI link" >&2; exit 1; }
  [ "$(resolve_pair_relation 24236254 24375848 older)" = "isPreviousVersionOf 10.5281/zenodo.24236688" ] || { echo "FAIL: 24236254 Concept DOI link" >&2; exit 1; }
  bv="$(bump_patch_version "1.0.0")"
  [ "$bv" = "1.0.1" ] || { echo "FAIL: version bump 1.0.0 -> $bv" >&2; exit 1; }
  [ "$(bump_patch_version "")" = "1.0.1" ] || { echo "FAIL: empty version bump" >&2; exit 1; }
  build_newversion_metadata "$ST/dep.json" "$ST/put.json" "$bv" 1 "$rt" "$rd"
  [ "$(jq -r '.metadata.creators[0].name' "$ST/put.json")" = "Stapleton, M. Drake" ] || { echo "FAIL: creator" >&2; exit 1; }
  [ "$(jq -r '.metadata.version' "$ST/put.json")" = "1.0.1" ] || { echo "FAIL: version" >&2; exit 1; }
  [ "$(jq -r '.metadata.publication_type' "$ST/put.json")" = "preprint" ] || { echo "FAIL: pubtype" >&2; exit 1; }
  [ "$(jq -r '.metadata | has("prereserve_doi")' "$ST/put.json")" = "false" ] || { echo "FAIL: prereserve_doi not stripped" >&2; exit 1; }
  [ "$(jq -r '.metadata | has("doi")' "$ST/put.json")" = "false" ] || { echo "FAIL: stale doi not stripped" >&2; exit 1; }
  [ "$(jq -r '.metadata.related_identifiers | length' "$ST/put.json")" -eq 3 ] || { echo "FAIL: expected 3 related_identifiers" >&2; exit 1; }

  # 6b. Per-record REPRODUCE.md rendering with special characters (&, $, \, /, |) + inclusion in SHA256SUMS.txt
  render_reproduce_md "$REPRODUCE_TEMPLATE" "$ST/rec_stage/REPRODUCE.md" "24711245" 'Title & $A/B$ \test | 100%' "deadbeef1234" "$ST/rec_stage" "paper/demo.tex"
  grep -Fq 'Title & $A/B$ \test | 100%' "$ST/rec_stage/REPRODUCE.md" || { echo "FAIL: REPRODUCE.md corrupted literal title chars!" >&2; exit 1; }
  grep -Fq 'deadbeef1234' "$ST/rec_stage/REPRODUCE.md" || { echo "FAIL: REPRODUCE.md missing SOURCE_REV" >&2; exit 1; }
  grep -Fq 'Demo.lean' "$ST/rec_stage/REPRODUCE.md" || { echo "FAIL: REPRODUCE.md missing LEAN_FILES" >&2; exit 1; }
  grep -Fq 'demo.omp' "$ST/rec_stage/REPRODUCE.md" || { echo "FAIL: REPRODUCE.md missing PRIMARY_OMP" >&2; exit 1; }
  build_and_verify_stage_sums "$ST/rec_stage" "$ST/SHA256SUMS_with_repro.txt" 1
  grep -Fq '  REPRODUCE.md' "$ST/SHA256SUMS_with_repro.txt" || { echo "FAIL: REPRODUCE.md missing from SHA256SUMS.txt" >&2; exit 1; }
  [ "$(wc -l < "$ST/SHA256SUMS_with_repro.txt" | tr -d ' ')" -eq 8 ] || { echo "FAIL: expected 8 lines with REPRODUCE.md" >&2; exit 1; }

  # 7. Ledger idempotency test
  LEDGER_PATH="$ST/test_ledger.csv"
  ! ledger_has_completed "24711244" "24711245" || { echo "FAIL: empty ledger matched" >&2; exit 1; }
  append_ledger_row "24711245" "24711244" "24999999" "10.5281/zenodo.24999999" "10.5281/zenodo.24711244" "OMSC01_CANONICAL" "NEWVERSION_OM_AND_SUMS" 4 3 7 1 "PUBLISHED_VERIFIED" "ok"
  ledger_has_completed "24711244" "24711245" || { echo "FAIL: completed conceptrecid not detected in ledger" >&2; exit 1; }

  # 8. End-to-end offline --dry-run CLI invocation
  dry_out="$(sh "$0" --dry-run "$ST/manifest.tsv" --audit-csv "$ST/no_audit.csv")"
  printf '%s\n' "$dry_out" | grep -q 'total=4 newversion_om_and_sums=1 newversion_sums_only=1 metadata_only=1 skip_compliant=1.*checked_newversions=2 om_files_staged=3 reproduce_md_verified=2 failures=0' || {
    echo "FAIL: --dry-run CLI output unexpected: $dry_out" >&2
    exit 1
  }

  # 9. Zenodo InvenioRDM live-schema fixtures (self-pointing links.latest_draft & .../versions/latest)
  cat > "$ST/invenio_pub.json" <<'EOF'
{"id":24658916,"conceptrecid":"24658915","state":"done","submitted":true,"links":{"bucket":"https://zenodo.org/api/files/b1","latest":"https://zenodo.org/api/records/24658916/versions/latest","latest_draft":"https://zenodo.org/api/deposit/depositions/24658916"}}
EOF
  self_cand="$(extract_non_self_draft_url "$ST/invenio_pub.json" "24658916")"
  [ -z "$self_cand" ] || { echo "FAIL: InvenioRDM self-pointing latest_draft was treated as reusable draft ($self_cand)!" >&2; exit 1; }
  if is_unsubmitted_newversion_draft "$ST/invenio_pub.json" "24658916" "24658915"; then
    echo "FAIL: submitted published record passed is_unsubmitted_newversion_draft!" >&2; exit 1
  fi
  cat > "$ST/invenio_draft.json" <<'EOF'
{"id":24999999,"conceptrecid":"24658915","state":"unsubmitted","submitted":false,"links":{"bucket":"https://zenodo.org/api/files/b2"}}
EOF
  is_unsubmitted_newversion_draft "$ST/invenio_draft.json" "24658916" "24658915" || {
    echo "FAIL: valid unsubmitted draft failed is_unsubmitted_newversion_draft!" >&2; exit 1
  }
  if is_unsubmitted_newversion_draft "$ST/invenio_draft.json" "24658916" "99999999"; then
    echo "FAIL: wrong-concept draft passed is_unsubmitted_newversion_draft!" >&2; exit 1
  fi
  cat > "$ST/invenio_latest_redirect.json" <<'EOF'
{"id":24663040,"conceptrecid":"24658915"}
EOF
  [ "$(jq -r '(.id // "") | tostring' "$ST/invenio_latest_redirect.json")" = "24663040" ] || { echo "FAIL: latest redirect .id parse" >&2; exit 1; }

  echo "ZENODO_REMEDIATE_SELFTEST: PASS (local+git+ext .om staging, empty-col zero-shift, *_SHA256SUMS + collision + missing + 0-om + InvenioRDM negative controls, 7/7 SHA256SUMS, jq metadata+version bump, idempotent ledger, --dry-run CLI)"
  exit 0
fi

# ==============================================================================
# MODE 2: --dry-run <manifest_tsv> (ZERO Zenodo write calls; 100% offline verification)
# ==============================================================================
if [ "$MODE" = "dry-run" ]; then
  [ -f "$MANIFEST_TSV" ] || { echo "FAIL: manifest TSV not found: $MANIFEST_TSV" >&2; exit 1; }
  parse_manifest_tsv "$MANIFEST_TSV" "$TMP/manifest_parsed.tsv"

  total=0; act_om_sums=0; act_sums_only=0; act_meta_only=0; act_skip=0; skipped_older=0
  checked_nv=0; total_om_staged=0; repro_ok=0; failures=0

  US="$(printf '\037')"
  while IFS="$US" read -r rid cid cat pp pr act tex oms moms omcs _end; do
    [ -n "$rid" ] || continue
    total=$((total + 1))
    case "$act" in
      NEWVERSION_OM_AND_SUMS) act_om_sums=$((act_om_sums + 1)) ;;
      NEWVERSION_SUMS_ONLY)   act_sums_only=$((act_sums_only + 1)) ;;
      METADATA_ONLY)          act_meta_only=$((act_meta_only + 1)); continue ;;
      SKIP_COMPLIANT)         act_skip=$((act_skip + 1)); continue ;;
      *)
        echo "FAIL: unknown remediation_action '$act' for record_id=$rid" >&2
        failures=$((failures + 1))
        continue
        ;;
    esac

    if [ "$SKIP_OLDER_PAIRS" = "1" ] && [ "$cat" = "OMSC01_OLDER_PAIR" ]; then
      skipped_older=$((skipped_older + 1))
      continue
    fi
    if [ "$LIMIT" -gt 0 ] 2>/dev/null && [ "$checked_nv" -ge "$LIMIT" ]; then
      continue
    fi

    checked_nv=$((checked_nv + 1))
    om_dir="$TMP/dry_om_${rid}"
    st_dir="$TMP/dry_stage_${rid}"
    rm -rf "$om_dir" "$st_dir"
    mkdir -p "$st_dir"

    # 1. Resolve all mapped .om locators offline
    if ! stage_om_specs "$oms" "$om_dir"; then
      echo "DRY_RUN FAIL [record=$rid]: .om resolution failed" >&2
      failures=$((failures + 1))
      continue
    fi
    om_n="$(find "$om_dir" -maxdepth 1 -type f | wc -l | tr -d ' ')"
    total_om_staged=$((total_om_staged + om_n))

    # 2. Populate offline staged existing non-manifest files from audit CSV (if available) or synthetic core files
    flist="$(lookup_audit_file_list "$rid" || true)"
    if [ -n "$flist" ]; then
      printf '%s\n' "$flist" | tr '|' '\n' | while IFS= read -r fk; do
        [ -n "$fk" ] || continue
        is_manifest_filename "$fk" && continue
        # If the live record already carries an .om file that is also in om_dir, copy the real bytes so cmp matches
        if [ -f "$om_dir/$fk" ]; then
          cp "$om_dir/$fk" "$st_dir/$fk"
        else
          printf 'OFFLINE_PLACEHOLDER_%s_%s\n' "$rid" "$fk" > "$st_dir/$fk"
        fi
      done
    else
      printf 'PDF_%s\n' "$rid" > "$st_dir/${rid}.pdf"
      printf 'TEX_%s\n' "$rid" > "$st_dir/${rid}.tex"
      printf 'OMP_%s\n' "$rid" > "$st_dir/${rid}.omp"
      printf 'LEAN_%s\n' "$rid" > "$st_dir/${rid}.lean"
    fi

    # 3. Merge mapped .om files into st_dir (detecting any non-identical basename collision against existing files!)
    merge_err=0
    for omf in "$om_dir"/*; do
      [ -f "$omf" ] || continue
      bn="$(basename "$omf")"
      if [ -f "$st_dir/$bn" ]; then
        if ! cmp -s "$st_dir/$bn" "$omf"; then
          echo "DRY_RUN FAIL [record=$rid]: mapped .om collides with non-.om existing file '$bn'" >&2
          merge_err=1
        fi
      else
        cp "$omf" "$st_dir/$bn"
      fi
    done
    if [ "$merge_err" -ne 0 ]; then
      failures=$((failures + 1))
      continue
    fi

    # 3b. Render per-record REPRODUCE.md for OMSC01 records and include in st_dir before SHA256SUMS.txt
    add_repo=0
    case "$cat" in OMSC01*) add_repo=1 ;; esac
    if [ "$add_repo" -eq 1 ]; then
      dry_title="$(lookup_audit_title "$rid" || true)"
      [ -n "$dry_title" ] || dry_title="DryRun Record $rid"
      src_rev="$(resolve_source_rev "$oms")"
      if ! render_reproduce_md "$REPRODUCE_TEMPLATE" "$st_dir/REPRODUCE.md" "$rid" "$dry_title" "$src_rev" "$st_dir" "$tex"; then
        echo "DRY_RUN FAIL [record=$rid]: REPRODUCE.md render failed" >&2
        failures=$((failures + 1))
        continue
      fi
      repro_ok=$((repro_ok + 1))
    fi

    # 4. Build & verify 100% self-covering SHA256SUMS.txt (including REPRODUCE.md, .pdf, and all .om files!)
    req_om=0
    [ "$act" = "NEWVERSION_OM_AND_SUMS" ] && req_om=1
    if ! build_and_verify_stage_sums "$st_dir" "$TMP/dry_sums_${rid}.txt" "$req_om"; then
      echo "DRY_RUN FAIL [record=$rid]: SHA256SUMS.txt verification failed" >&2
      failures=$((failures + 1))
      continue
    fi
    if [ "$add_repo" -eq 1 ] && ! grep -Fq '  REPRODUCE.md' "$TMP/dry_sums_${rid}.txt"; then
      echo "DRY_RUN FAIL [record=$rid]: REPRODUCE.md missing from SHA256SUMS.txt" >&2
      failures=$((failures + 1))
      continue
    fi

    # 5. Exercise jq metadata transform offline (linking partner Concept DOIs!)
    rel="$(resolve_pair_relation "$rid" "$pp" "$pr" "$TMP/manifest_parsed.tsv")"
    rt="$(printf '%s' "$rel" | awk '{print $1}')"
    rd="$(printf '%s' "$rel" | awk '{print $2}')"
    cat > "$TMP/dry_dep_${rid}.json" <<EOF
{"id":$rid,"conceptrecid":"$cid","metadata":{"title":"DryRun $rid","upload_type":"publication","publication_type":"article","version":"1.0.0","doi":"10.5281/zenodo.$rid","prereserve_doi":true,"creators":[{"name":"Stapleton, Drake","orcid":"$ORCID"}]}}
EOF
    if ! build_newversion_metadata "$TMP/dry_dep_${rid}.json" "$TMP/dry_put_${rid}.json" "$(bump_patch_version "1.0.0")" "$add_repo" "$rt" "$rd"; then
      echo "DRY_RUN FAIL [record=$rid]: jq metadata transform failed" >&2
      failures=$((failures + 1))
      continue
    fi

    rm -rf "$om_dir" "$st_dir" "$TMP/dry_sums_${rid}.txt" "$TMP/dry_dep_${rid}.json" "$TMP/dry_put_${rid}.json"
  done < "$TMP/manifest_parsed.tsv"

  echo "ZENODO_REMEDIATE_DRY_RUN: total=$total newversion_om_and_sums=$act_om_sums newversion_sums_only=$act_sums_only metadata_only=$act_meta_only skip_compliant=$act_skip skipped_older_pairs=$skipped_older checked_newversions=$checked_nv om_files_staged=$total_om_staged reproduce_md_verified=$repro_ok failures=$failures (0 live API writes)"
  [ "$failures" -eq 0 ] || exit 1
  echo "ZENODO_REMEDIATE_DRY_RUN_GATE: PASS"
  exit 0
fi

# ==============================================================================
# LIVE MODES (--canary / --batch): Authenticate & prepare rate-limit aware Zenodo client
# ==============================================================================
[ -f "$MANIFEST_TSV" ] || { echo "FAIL: manifest TSV not found: $MANIFEST_TSV" >&2; exit 1; }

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

# Rate-limit & 5xx retry helper (never prints or leaks ZENODO_TOKEN)
zen_api_req() {
  method="$1"
  url="$2"
  out_body="$3"
  data_file="${4:-}"
  content_type="${5:-application/json}"
  hdr_file="$TMP/zen_hdr.$$"
  attempt=0
  code="000"
  while [ "$attempt" -lt 6 ]; do
    : > "$hdr_file"
    if [ -n "$data_file" ]; then
      code="$(curl -sS -K "$ZEN_CFG" --connect-timeout 20 --max-time 60 \
        -D "$hdr_file" -o "$out_body" -w '%{http_code}' \
        -X "$method" -H "Content-Type: $content_type" \
        --data-binary @"$data_file" "$url" 2>/dev/null)" || true
    elif [ "$method" = "GET" ]; then
      code="$(curl -sSL -K "$ZEN_CFG" --connect-timeout 20 --max-time 60 \
        -D "$hdr_file" -o "$out_body" -w '%{http_code}' \
        -X GET "$url" 2>/dev/null)" || true
    else
      code="$(curl -sS -K "$ZEN_CFG" --connect-timeout 20 --max-time 60 \
        -D "$hdr_file" -o "$out_body" -w '%{http_code}' \
        -X "$method" "$url" 2>/dev/null)" || true
    fi
    [ -n "$code" ] || code="000"
    if [ "$code" = "429" ]; then
      ra="$(awk 'tolower($1)=="retry-after:" { gsub(/[^0-9]/,"",$2); print $2; exit }' "$hdr_file" 2>/dev/null || true)"
      [ -n "$ra" ] && [ "$ra" -gt 0 ] 2>/dev/null || ra=$((20 * (attempt + 1)))
      [ "$ra" -gt 120 ] && ra=120
      echo "WARN: Zenodo HTTP 429 on $method $url; sleeping ${ra}s (attempt $((attempt + 1))/6)" >&2
      sleep "$ra"
      attempt=$((attempt + 1))
      continue
    fi
    case "$code" in
      000*|500|502|503|504)
        wait_s=$((5 * (1 << attempt)))
        [ "$wait_s" -gt 90 ] && wait_s=90
        echo "WARN: Zenodo transient HTTP $code on $method $url; sleeping ${wait_s}s (attempt $((attempt + 1))/6)" >&2
        sleep "$wait_s"
        attempt=$((attempt + 1))
        continue
        ;;
    esac
    rm -f "$hdr_file"
    printf '%s' "$code"
    return 0
  done
  rm -f "$hdr_file"
  printf '%s' "$code"
  return 0
}

remediate_one_record() {
  orig_id="$1"
  manifest_cid="$2"
  cat="$3"
  pp="$4"
  pr="$5"
  act="$6"
  oms="$7"
  tex_hint="${8:-}"

  if ledger_has_completed "$manifest_cid" "$orig_id"; then
    echo "[$orig_id] SKIP: concept=$manifest_cid already PUBLISHED_VERIFIED in $LEDGER_PATH"
    return 0
  fi

  rec_tmp="$TMP/rec_${orig_id}"
  om_dir="$rec_tmp/om_stage"
  stage_dir="$rec_tmp/file_stage"
  rm -rf "$rec_tmp"
  mkdir -p "$rec_tmp" "$stage_dir"

  # Pre-stage all mapped .om files BEFORE touching Zenodo (fail closed offline first!)
  if ! stage_om_specs "$oms" "$om_dir"; then
    append_ledger_row "$orig_id" "$manifest_cid" "" "" "" "$cat" "$act" 0 0 0 0 "FAILED_OM_STAGE" "om locator resolution failed"
    return 1
  fi

  # (a) Fetch live parent record metadata & file list
  echo "[$orig_id] Fetching live Zenodo deposition (concept=$manifest_cid, action=$act) ..."
  pcode="$(zen_api_req GET "$ZEN_EP/$orig_id" "$rec_tmp/parent_dep.json")"
  if [ "$pcode" != "200" ]; then
    append_ledger_row "$orig_id" "$manifest_cid" "" "" "" "$cat" "$act" 0 0 0 0 "FAILED_GET_PARENT_$pcode" "GET parent deposition failed"
    return 1
  fi
  live_cid="$(jq -r '(.conceptrecid // "") | tostring' "$rec_tmp/parent_dep.json")"
  if [ -n "$manifest_cid" ] && [ "$live_cid" != "$manifest_cid" ]; then
    echo "FAIL [$orig_id]: manifest conceptrecid=$manifest_cid != live conceptrecid=$live_cid" >&2
    append_ledger_row "$orig_id" "$live_cid" "" "" "" "$cat" "$act" 0 0 0 0 "FAILED_CONCEPT_MISMATCH" "manifest=$manifest_cid live=$live_cid"
    return 1
  fi
  # Re-check ledger with live_cid in case manifest_cid was blank
  if [ -z "$manifest_cid" ] && ledger_has_completed "$live_cid" "$orig_id"; then
    echo "[$orig_id] SKIP: live concept=$live_cid already PUBLISHED_VERIFIED in $LEDGER_PATH"
    return 0
  fi
  # Resolve latest published version via GET -L links.latest (InvenioRDM uses .../versions/latest redirect)
  parent_id="$orig_id"
  latest_url="$(jq -r '.links.latest // ""' "$rec_tmp/parent_dep.json")"
  if [ -n "$latest_url" ]; then
    lcode="$(zen_api_req GET "$latest_url" "$rec_tmp/latest_rec.json")"
    if [ "$lcode" = "200" ]; then
      latest_id="$(jq -r '(.id // "") | tostring' "$rec_tmp/latest_rec.json")"
      if [ -n "$latest_id" ] && [ "$latest_id" != "$orig_id" ]; then
        echo "[$orig_id] Advancing stale parent id=$orig_id -> latest concept version id=$latest_id"
        parent_id="$latest_id"
        p2code="$(zen_api_req GET "$ZEN_EP/$parent_id" "$rec_tmp/parent_dep.json")"
        if [ "$p2code" != "200" ]; then
          append_ledger_row "$orig_id" "$live_cid" "" "" "" "$cat" "$act" 0 0 0 0 "FAILED_GET_LATEST_$p2code" "GET latest parent $parent_id failed"
          return 1
        fi
      fi
    fi
  fi
  parent_ver="$(jq -r '.metadata.version // ""' "$rec_tmp/parent_dep.json")"

  pfcode="$(zen_api_req GET "$ZEN_EP/$parent_id/files" "$rec_tmp/parent_files.json")"
  if [ "$pfcode" != "200" ]; then
    append_ledger_row "$orig_id" "$live_cid" "" "" "" "$cat" "$act" 0 0 0 0 "FAILED_GET_PARENT_FILES_$pfcode" "GET parent files failed"
    return 1
  fi

  # (b) Create or reuse a genuine unsubmitted actions/newversion draft (NEVER fooled by self-pointing InvenioRDM links.latest_draft; NEVER create a new Concept DOI!)
  reused_draft=0
  cand_draft_url="$(extract_non_self_draft_url "$rec_tmp/parent_dep.json" "$parent_id")"
  if [ -n "$cand_draft_url" ]; then
    cdcode="$(zen_api_req GET "$cand_draft_url" "$rec_tmp/draft.json")"
    if [ "$cdcode" = "200" ] && is_unsubmitted_newversion_draft "$rec_tmp/draft.json" "$parent_id" "$live_cid"; then
      reused_draft=1
      echo "[$orig_id] Reusing existing unsubmitted latest_draft (interrupted run recovery) ..."
    fi
  fi

  if [ "$reused_draft" -eq 0 ]; then
    nvcode="$(zen_api_req POST "$ZEN_EP/$parent_id/actions/newversion" "$rec_tmp/nv.json")"
    if [ "$nvcode" = "200" ] || [ "$nvcode" = "201" ] || [ "$nvcode" = "202" ]; then
      draft_url="$(extract_non_self_draft_url "$rec_tmp/nv.json" "$parent_id")"
      if [ -z "$draft_url" ]; then
        append_ledger_row "$orig_id" "$live_cid" "" "" "" "$cat" "$act" 0 0 0 0 "FAILED_NO_DRAFT_URL" "actions/newversion missing non-self links.latest_draft"
        return 1
      fi
      dcode="$(zen_api_req GET "$draft_url" "$rec_tmp/draft.json")"
      if [ "$dcode" != "200" ]; then
        append_ledger_row "$orig_id" "$live_cid" "" "" "" "$cat" "$act" 0 0 0 0 "FAILED_GET_DRAFT_$dcode" "GET latest_draft failed"
        return 1
      fi
    else
      # Fallback: recover an interrupted unsubmitted draft for this concept from draft depositions list
      dlcode="$(zen_api_req GET "${ZEN_EP}?status=draft&size=50" "$rec_tmp/drafts_list.json")"
      rec_draft_url=""
      if [ "$dlcode" = "200" ]; then
        rec_draft_url="$(jq -r --arg cid "$live_cid" --arg pid "$parent_id" \
          '[.[] | select(((.conceptrecid // "") | tostring) == $cid and (.submitted == false) and (((.id // "") | tostring) != $pid))] | .[0].links.self // ""' \
          "$rec_tmp/drafts_list.json" 2>/dev/null || true)"
      fi
      if [ -n "$rec_draft_url" ]; then
        dcode="$(zen_api_req GET "$rec_draft_url" "$rec_tmp/draft.json")"
        if [ "$dcode" != "200" ]; then
          append_ledger_row "$orig_id" "$live_cid" "" "" "" "$cat" "$act" 0 0 0 0 "FAILED_GET_REC_DRAFT_$dcode" "GET recovered draft failed"
          return 1
        fi
        echo "[$orig_id] Recovered existing unsubmitted draft from drafts list for concept=$live_cid"
      else
        append_ledger_row "$orig_id" "$live_cid" "" "" "" "$cat" "$act" 0 0 0 0 "FAILED_NEWVERSION_$nvcode" "POST actions/newversion failed and no draft found"
        return 1
      fi
    fi
  fi

  # HARD PRE-MUTATION ASSERTION: target MUST be an unsubmitted newversion draft under identical concept
  if ! is_unsubmitted_newversion_draft "$rec_tmp/draft.json" "$parent_id" "$live_cid"; then
    bad_id="$(jq -r '(.id // "") | tostring' "$rec_tmp/draft.json" 2>/dev/null || true)"
    bad_sub="$(jq -r '(.submitted // "") | tostring' "$rec_tmp/draft.json" 2>/dev/null || true)"
    echo "FAIL [$orig_id]: target is NOT an unsubmitted newversion draft (id=$bad_id submitted=$bad_sub live_cid=$live_cid)" >&2
    append_ledger_row "$orig_id" "$live_cid" "$bad_id" "" "" "$cat" "$act" 0 0 0 0 "FAILED_DRAFT_ASSERT" "submitted=$bad_sub or concept/id mismatch"
    return 1
  fi
  draft_id="$(jq -r '(.id // "") | tostring' "$rec_tmp/draft.json")"
  draft_cid="$(jq -r '(.conceptrecid // "") | tostring' "$rec_tmp/draft.json")"
  bucket="$(jq -r '.links.bucket // ""' "$rec_tmp/draft.json")"
  echo "[$orig_id] Draft id=$draft_id concept=$draft_cid (parent_id=$parent_id parent_ver=${parent_ver:-empty})"

  dfcode="$(zen_api_req GET "$ZEN_EP/$draft_id/files" "$rec_tmp/draft_files.json")"
  if [ "$dfcode" != "200" ]; then
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" 0 0 0 0 "FAILED_GET_DRAFT_FILES_$dfcode" "GET draft files failed"
    return 1
  fi

  # (c) Download ALL existing non-manifest files (excluding SHA256SUMS.txt, *_SHA256SUMS.txt, and interrupted-draft REPRODUCE.md if parent had none)
  parent_has_repro="$(jq '[.[] | select(.filename == "REPRODUCE.md")] | length' "$rec_tmp/parent_files.json")"
  if [ "$parent_has_repro" -eq 0 ]; then
    jq -r '.[] | select((((.filename // "") | test("(^|_)SHA256SUMS\\.txt$")) or (.filename == "REPRODUCE.md")) | not) | [((.id // "") | tostring), (.filename // ""), ((.checksum // "") | sub("^md5:"; "")), (.links.download // ""), "_"] | join("\u001f")' \
      "$rec_tmp/draft_files.json" > "$rec_tmp/existing_files.usv"
  else
    jq -r '.[] | select(((.filename // "") | test("(^|_)SHA256SUMS\\.txt$")) | not) | [((.id // "") | tostring), (.filename // ""), ((.checksum // "") | sub("^md5:"; "")), (.links.download // ""), "_"] | join("\u001f")' \
      "$rec_tmp/draft_files.json" > "$rec_tmp/existing_files.usv"
  fi
  existing_cnt=0
  dl_err=0
  US="$(printf '\037')"
  while IFS="$US" read -r fid fname exp_md5 dl_url _end; do
    [ -n "$fname" ] || continue
    enc_fname="$(uri_encode "$fname")"
    [ -n "$dl_url" ] || dl_url="$bucket/$enc_fname"
    dl_code="$(zen_api_req GET "$dl_url" "$stage_dir/$fname")"
    if [ "$dl_code" != "200" ] || [ ! -s "$stage_dir/$fname" ]; then
      if [ "$dl_url" != "$bucket/$enc_fname" ]; then
        dl_code="$(zen_api_req GET "$bucket/$enc_fname" "$stage_dir/$fname")"
      fi
    fi
    if [ "$dl_code" != "200" ] || [ ! -s "$stage_dir/$fname" ]; then
      echo "FAIL [$orig_id]: download failed for existing file '$fname' (HTTP $dl_code)" >&2
      dl_err=1
      break
    fi
    got_md5="$(hash_md5 "$stage_dir/$fname")"
    if [ -n "$exp_md5" ] && [ "$got_md5" != "$exp_md5" ]; then
      echo "FAIL [$orig_id]: MD5 mismatch downloading '$fname' (remote=$exp_md5 local=$got_md5)" >&2
      dl_err=1
      break
    fi
    existing_cnt=$((existing_cnt + 1))
  done < "$rec_tmp/existing_files.usv"
  if [ "$dl_err" -ne 0 ]; then
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" 0 0 0 "FAILED_DOWNLOAD_EXISTING" "existing file download or md5 failed"
    return 1
  fi

  # Cross-check against parent_files.json: ZERO existing non-manifest files may be missing or altered!
  jq -r '.[] | select(((.filename // "") | test("(^|_)SHA256SUMS\\.txt$")) | not) | [(.filename // ""), ((.checksum // "") | sub("^md5:"; "")), "_"] | join("\u001f")' \
    "$rec_tmp/parent_files.json" > "$rec_tmp/parent_non_manifest.usv"
  preserve_err=0
  while IFS="$US" read -r pfname pmd5 _end; do
    [ -n "$pfname" ] || continue
    if [ ! -f "$stage_dir/$pfname" ]; then
      echo "FAIL [$orig_id]: parent file '$pfname' missing from newversion draft!" >&2
      preserve_err=1
      break
    fi
    if [ -n "$pmd5" ] && [ "$(hash_md5 "$stage_dir/$pfname")" != "$pmd5" ]; then
      echo "FAIL [$orig_id]: parent file '$pfname' MD5 drifted in draft!" >&2
      preserve_err=1
      break
    fi
  done < "$rec_tmp/parent_non_manifest.usv"
  if [ "$preserve_err" -ne 0 ]; then
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" 0 0 0 "FAILED_PRESERVE_CHECK" "parent file missing or altered in draft"
    return 1
  fi

  # (d) Upload missing .om files (skipping any already present with identical bytes; fail closed on collision)
  om_added=0
  up_err=0
  for omf in "$om_dir"/*; do
    [ -f "$omf" ] || continue
    bn="$(basename "$omf")"
    if [ -f "$stage_dir/$bn" ]; then
      if cmp -s "$stage_dir/$bn" "$omf"; then
        echo "[$orig_id] Skipping $bn (already present in draft with matching bytes)"
        continue
      else
        echo "FAIL [$orig_id]: filename collision with differing bytes for '$bn'" >&2
        up_err=1
        break
      fi
    fi
    enc_bn="$(uri_encode "$bn")"
    echo "[$orig_id] Uploading missing .om file: $bn ..."
    ucode="$(zen_api_req PUT "$bucket/$enc_bn" "$rec_tmp/up_om.json" "$omf" "application/octet-stream")"
    if [ "$ucode" != "200" ] && [ "$ucode" != "201" ]; then
      echo "FAIL [$orig_id]: upload of $bn returned HTTP $ucode" >&2
      up_err=1
      break
    fi
    rem_md5="$(jq -r '(.checksum // "") | sub("^md5:"; "")' "$rec_tmp/up_om.json" 2>/dev/null || true)"
    loc_md5="$(hash_md5 "$omf")"
    if [ -n "$rem_md5" ] && [ "$rem_md5" != "$loc_md5" ]; then
      echo "FAIL [$orig_id]: uploaded MD5 mismatch for $bn (remote=$rem_md5 local=$loc_md5)" >&2
      up_err=1
      break
    fi
    cp "$omf" "$stage_dir/$bn"
    om_added=$((om_added + 1))
  done
  if [ "$up_err" -ne 0 ]; then
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_OM_UPLOAD" "upload or collision failure"
    return 1
  fi

  # (d2) Generate & upload honest per-record REPRODUCE.md for OMSC01 records (included in SHA256SUMS.txt!)
  want_repro=0
  case "$cat" in OMSC01*) want_repro=1 ;; esac
  if [ "$want_repro" -eq 1 ] && [ "$parent_has_repro" -eq 0 ]; then
    # Delete any interrupted-run REPRODUCE.md copy on draft before uploading fresh rendered version
    old_repro_id="$(jq -r '.[] | select(.filename == "REPRODUCE.md") | (.id // "") | tostring' "$rec_tmp/draft_files.json" | head -n 1)"
    if [ -n "$old_repro_id" ]; then
      del_rc="$(zen_api_req DELETE "$ZEN_EP/$draft_id/files/$old_repro_id" "$rec_tmp/del_repro.json")"
      if [ "$del_rc" != "200" ] && [ "$del_rc" != "204" ]; then
        append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_DEL_REPRO_$del_rc" "DELETE interrupted REPRODUCE.md failed"
        return 1
      fi
    fi
    live_title="$(jq -r '.metadata.title // ""' "$rec_tmp/draft.json")"
    src_rev="$(resolve_source_rev "$oms")"
    if ! render_reproduce_md "$REPRODUCE_TEMPLATE" "$rec_tmp/REPRODUCE.md" "$draft_id" "$live_title" "$src_rev" "$stage_dir" "$tex_hint"; then
      append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_RENDER_REPRO" "REPRODUCE.md render failed"
      return 1
    fi
    echo "[$orig_id] Uploading per-record REPRODUCE.md (rev=$src_rev) ..."
    urcode="$(zen_api_req PUT "$bucket/REPRODUCE.md" "$rec_tmp/up_repro.json" "$rec_tmp/REPRODUCE.md" "application/octet-stream")"
    if [ "$urcode" != "200" ] && [ "$urcode" != "201" ]; then
      append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_UPLOAD_REPRO_$urcode" "PUT REPRODUCE.md failed"
      return 1
    fi
    rem_rmd5="$(jq -r '(.checksum // "") | sub("^md5:"; "")' "$rec_tmp/up_repro.json" 2>/dev/null || true)"
    loc_rmd5="$(hash_md5 "$rec_tmp/REPRODUCE.md")"
    if [ -n "$rem_rmd5" ] && [ "$rem_rmd5" != "$loc_rmd5" ]; then
      append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_REPRO_MD5" "REPRODUCE.md MD5 mismatch"
      return 1
    fi
    cp "$rec_tmp/REPRODUCE.md" "$stage_dir/REPRODUCE.md"
  fi

  # (e) Delete ALL stale/partial SHA256SUMS.txt and *_SHA256SUMS.txt manifests from draft
  jq -r '.[] | select((.filename // "") | test("(^|_)SHA256SUMS\\.txt$")) | [((.id // "") | tostring), (.filename // ""), "_"] | join("\u001f")' \
    "$rec_tmp/draft_files.json" > "$rec_tmp/stale_manifests.usv"
  del_err=0
  while IFS="$US" read -r stale_fid stale_fname _end; do
    [ -n "$stale_fid" ] || continue
    echo "[$orig_id] Deleting stale manifest '$stale_fname' (file_id=$stale_fid) from draft $draft_id ..."
    delcode="$(zen_api_req DELETE "$ZEN_EP/$draft_id/files/$stale_fid" "$rec_tmp/del_sums.json")"
    if [ "$delcode" != "200" ] && [ "$delcode" != "204" ]; then
      echo "FAIL [$orig_id]: DELETE stale manifest '$stale_fname' ($stale_fid) returned HTTP $delcode" >&2
      del_err=1
      break
    fi
  done < "$rec_tmp/stale_manifests.usv"
  if [ "$del_err" -ne 0 ]; then
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_DEL_SUMS" "DELETE stale manifest failed"
    return 1
  fi

  # (f) Cross-check Zenodo draft files == stage_dir (with zero remaining stale manifests), build/verify SHA256SUMS.txt & upload
  pf2code="$(zen_api_req GET "$ZEN_EP/$draft_id/files" "$rec_tmp/draft_files_pre_sums.json")"
  if [ "$pf2code" != "200" ]; then
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_LIST_PRE_SUMS_$pf2code" "GET draft files pre-sums failed"
    return 1
  fi
  leftover_manifests="$(jq '[.[] | select((.filename // "") | test("(^|_)SHA256SUMS\\.txt$"))] | length' "$rec_tmp/draft_files_pre_sums.json")"
  if [ "$leftover_manifests" -ne 0 ]; then
    echo "FAIL [$orig_id]: $leftover_manifests stale manifest file(s) still present in draft $draft_id!" >&2
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_STALE_MANIFEST_REMAINS" "leftover_manifests=$leftover_manifests"
    return 1
  fi
  jq -r '.[].filename' "$rec_tmp/draft_files_pre_sums.json" | LC_ALL=C sort > "$rec_tmp/remote_non_manifest.txt"
  (cd "$stage_dir" && ls -1) | LC_ALL=C sort > "$rec_tmp/local_non_manifest.txt"
  if ! cmp -s "$rec_tmp/remote_non_manifest.txt" "$rec_tmp/local_non_manifest.txt"; then
    echo "FAIL [$orig_id]: draft non-manifest file list != local stage_dir!" >&2
    diff -u "$rec_tmp/local_non_manifest.txt" "$rec_tmp/remote_non_manifest.txt" >&2 || true
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_FILELIST_MISMATCH" "draft vs stage_dir mismatch"
    return 1
  fi

  req_om=0
  [ "$act" = "NEWVERSION_OM_AND_SUMS" ] && req_om=1
  if ! build_and_verify_stage_sums "$stage_dir" "$rec_tmp/SHA256SUMS.txt" "$req_om"; then
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" 0 0 "FAILED_SUMS_VERIFY" "local SHA256SUMS.txt self-check failed"
    return 1
  fi
  total_non_manifest="$(wc -l < "$rec_tmp/SHA256SUMS.txt" | tr -d ' ')"

  echo "[$orig_id] Uploading verified per-record SHA256SUMS.txt ($total_non_manifest files) ..."
  uscode="$(zen_api_req PUT "$bucket/SHA256SUMS.txt" "$rec_tmp/up_sums.json" "$rec_tmp/SHA256SUMS.txt" "application/octet-stream")"
  if [ "$uscode" != "200" ] && [ "$uscode" != "201" ]; then
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "FAILED_UPLOAD_SUMS_$uscode" "PUT SHA256SUMS.txt failed"
    return 1
  fi

  # Final pre-publish check on draft files
  ffcode="$(zen_api_req GET "$ZEN_EP/$draft_id/files" "$rec_tmp/draft_files_final.json")"
  if [ "$ffcode" != "200" ]; then
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "FAILED_FINAL_LIST_$ffcode" "GET final draft files failed"
    return 1
  fi
  final_cnt="$(jq 'length' "$rec_tmp/draft_files_final.json")"
  if [ "$final_cnt" -ne $((total_non_manifest + 1)) ]; then
    echo "FAIL [$orig_id]: expected $((total_non_manifest + 1)) files in draft, got $final_cnt" >&2
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "FAILED_FINAL_COUNT" "expected=$((total_non_manifest + 1)) got=$final_cnt"
    return 1
  fi

  # (g) Normalize metadata via jq & PUT to draft
  new_ver="$(bump_patch_version "$parent_ver")"
  add_repo=0
  case "$cat" in OMSC01*) add_repo=1 ;; esac
  if [ "$add_repo" -eq 0 ] && grep -Eq '\.omp$' "$rec_tmp/SHA256SUMS.txt"; then
    add_repo=1
  fi
  rel="$(resolve_pair_relation "$orig_id" "$pp" "$pr" "$TMP/manifest_parsed.tsv")"
  rel_type="$(printf '%s' "$rel" | awk '{print $1}')"
  rel_doi="$(printf '%s' "$rel" | awk '{print $2}')"

  build_newversion_metadata "$rec_tmp/draft.json" "$rec_tmp/put_meta.json" "$new_ver" "$add_repo" "$rel_type" "$rel_doi"
  putcode="$(zen_api_req PUT "$ZEN_EP/$draft_id" "$rec_tmp/put_resp.json" "$rec_tmp/put_meta.json" "application/json")"
  if [ "$putcode" != "200" ] && [ "$putcode" != "201" ]; then
    echo "FAIL [$orig_id]: PUT metadata returned HTTP $putcode: $(head -c 300 "$rec_tmp/put_resp.json")" >&2
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "FAILED_PUT_META_$putcode" "PUT normalized metadata failed"
    return 1
  fi

  # (h) Publish new version, verify Concept ID unchanged, live HTTP 200 + 100% live SHA256SUMS.txt check (with CDN retry)
  echo "[$orig_id] Publishing new version draft id=$draft_id (version=$new_ver) ..."
  pubcode="$(zen_api_req POST "$ZEN_EP/$draft_id/actions/publish" "$rec_tmp/pub_resp.json")"
  if [ "$pubcode" != "200" ] && [ "$pubcode" != "201" ] && [ "$pubcode" != "202" ]; then
    echo "FAIL [$orig_id]: actions/publish returned HTTP $pubcode: $(head -c 300 "$rec_tmp/pub_resp.json")" >&2
    append_ledger_row "$orig_id" "$live_cid" "$draft_id" "" "" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "FAILED_PUBLISH_$pubcode" "POST actions/publish failed"
    return 1
  fi

  new_id="$(jq -r '.id // ""' "$rec_tmp/pub_resp.json")"
  new_doi="$(jq -r '.doi // ""' "$rec_tmp/pub_resp.json")"
  new_cid="$(jq -r '.conceptrecid // ""' "$rec_tmp/pub_resp.json")"
  new_cdoi="$(jq -r '.conceptdoi // ""' "$rec_tmp/pub_resp.json")"
  if [ "$new_cid" != "$live_cid" ]; then
    echo "FAIL [$orig_id]: CRITICAL Concept ID mismatch! before=$live_cid after=$new_cid" >&2
    append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "FAILED_CONCEPT_SPLIT" "before=$live_cid after=$new_cid"
    return 1
  fi

  # Live post-publish verification with retry across public API, web URL, and SHA256SUMS.txt content
  sleep 2
  v_ok=0
  v_attempt=0
  v_code="000"; web_code="000"; s_code="000"
  while [ "$v_attempt" -lt 6 ]; do
    v_code="$(curl -sSL --connect-timeout 15 --max-time 60 -o "$rec_tmp/live_rec.json" -w '%{http_code}' "https://zenodo.org/api/records/$new_id" 2>/dev/null)" || true
    web_code="$(curl -sSIL --connect-timeout 15 --max-time 30 -o /dev/null -w '%{http_code}' "https://zenodo.org/records/$new_id" 2>/dev/null)" || true
    s_code="$(curl -sSL --connect-timeout 15 --max-time 60 -o "$rec_tmp/live_sums.txt" -w '%{http_code}' "https://zenodo.org/api/records/$new_id/files/SHA256SUMS.txt/content" 2>/dev/null)" || true
    [ -n "$v_code" ] || v_code="000"
    [ -n "$web_code" ] || web_code="000"
    [ -n "$s_code" ] || s_code="000"
    if [ "$v_code" = "200" ] && [ "$web_code" = "200" ] && [ "$s_code" = "200" ]; then
      v_ok=1
      break
    fi
    sleep $((3 * (v_attempt + 1)))
    v_attempt=$((v_attempt + 1))
  done
  if [ "$v_ok" -ne 1 ]; then
    append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "PUBLISHED_VERIFY_RETRY" "api=$v_code web=$web_code sums=$s_code"
    return 1
  fi

  live_rec_cid="$(jq -r '.conceptrecid // ""' "$rec_tmp/live_rec.json")"
  if [ "$live_rec_cid" != "$live_cid" ]; then
    append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "PUBLISHED_CONCEPT_MISMATCH" "live_rec_cid=$live_rec_cid expected=$live_cid"
    return 1
  fi

  if ! cmp -s "$rec_tmp/SHA256SUMS.txt" "$rec_tmp/live_sums.txt"; then
    append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "PUBLISHED_SUMS_DIFF" "live SHA256SUMS.txt bytes differ from uploaded"
    return 1
  fi

  # Verify live API .files[] non-manifest keys match live_sums.txt 100% (with 0 stale *_SHA256SUMS.txt, PDF + OM covered)
  jq -r '.files[]?.key | select(. != "SHA256SUMS.txt")' "$rec_tmp/live_rec.json" | LC_ALL=C sort > "$rec_tmp/live_keys.txt"
  sed -E 's/^[0-9a-f]{64}  //' "$rec_tmp/live_sums.txt" | LC_ALL=C sort > "$rec_tmp/live_sums_keys.txt"
  if ! cmp -s "$rec_tmp/live_keys.txt" "$rec_tmp/live_sums_keys.txt"; then
    append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "PUBLISHED_SUMS_MISMATCH" "live files vs live SHA256SUMS mismatch"
    return 1
  fi
  if grep -Eq '(^|_)SHA256SUMS\.txt$' "$rec_tmp/live_keys.txt"; then
    append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "PUBLISHED_STALE_MANIFEST" "prefixed *_SHA256SUMS.txt remained live"
    return 1
  fi
  if grep -Eq '\.pdf$' "$rec_tmp/live_keys.txt" && ! grep -Eq '\.pdf$' "$rec_tmp/live_sums_keys.txt"; then
    append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "PUBLISHED_PDF_UNHASHED" "live PDF missing from SHA256SUMS.txt"
    return 1
  fi
  if [ "$act" = "NEWVERSION_OM_AND_SUMS" ] && ! grep -Eq '\.om$' "$rec_tmp/live_sums_keys.txt"; then
    append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "PUBLISHED_NO_OM" "live record missing .om in SHA256SUMS.txt"
    return 1
  fi
  if [ "$want_repro" -eq 1 ] && ! grep -Fxq 'REPRODUCE.md' "$rec_tmp/live_sums_keys.txt"; then
    append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 0 "PUBLISHED_NO_REPRODUCE" "live record missing REPRODUCE.md in SHA256SUMS.txt"
    return 1
  fi

  append_ledger_row "$orig_id" "$live_cid" "$new_id" "$new_doi" "$new_cdoi" "$cat" "$act" "$existing_cnt" "$om_added" "$total_non_manifest" 1 "PUBLISHED_VERIFIED" "ver=$new_ver web=200"
  echo "[$orig_id] PUBLISHED_VERIFIED: new_id=$new_id doi=$new_doi concept=$new_cid files=$total_non_manifest om_added=$om_added ver=$new_ver"
  rm -rf "$rec_tmp"
  return 0
}

parse_manifest_tsv "$MANIFEST_TSV" "$TMP/manifest_parsed.tsv"

if [ "$MODE" = "canary" ]; then
  matched=0
  US="$(printf '\037')"
  while IFS="$US" read -r rid cid cat pp pr act tex oms moms omcs _end; do
    [ "$rid" = "$CANARY_ID" ] || continue
    matched=1
    case "$act" in
      NEWVERSION_OM_AND_SUMS|NEWVERSION_SUMS_ONLY)
        remediate_one_record "$rid" "$cid" "$cat" "$pp" "$pr" "$act" "$oms" "$tex"
        echo "ZENODO_REMEDIATE_CANARY_GATE: PASS record=$rid ledger=$LEDGER_PATH"
        exit 0
        ;;
      *)
        echo "FAIL: canary record $CANARY_ID has remediation_action='$act' (not a newversion target)" >&2
        exit 2
        ;;
    esac
  done < "$TMP/manifest_parsed.tsv"
  [ "$matched" -eq 1 ] || { echo "FAIL: canary record_id $CANARY_ID not found in $MANIFEST_TSV" >&2; exit 2; }
fi

# --batch mode
processed=0
ok_cnt=0
fail_cnt=0
skip_cnt=0
US="$(printf '\037')"
while IFS="$US" read -r rid cid cat pp pr act tex oms moms omcs _end; do
  [ -n "$rid" ] || continue
  case "$act" in
    NEWVERSION_OM_AND_SUMS|NEWVERSION_SUMS_ONLY) ;;
    *) skip_cnt=$((skip_cnt + 1)); continue ;;
  esac
  if [ "$SKIP_OLDER_PAIRS" = "1" ] && [ "$cat" = "OMSC01_OLDER_PAIR" ]; then
    skip_cnt=$((skip_cnt + 1))
    continue
  fi
  if ledger_has_completed "$cid" "$rid"; then
    skip_cnt=$((skip_cnt + 1))
    continue
  fi
  if [ "$LIMIT" -gt 0 ] 2>/dev/null && [ "$processed" -ge "$LIMIT" ]; then
    break
  fi
  processed=$((processed + 1))
  if remediate_one_record "$rid" "$cid" "$cat" "$pp" "$pr" "$act" "$oms" "$tex"; then
    ok_cnt=$((ok_cnt + 1))
  else
    fail_cnt=$((fail_cnt + 1))
  fi
  sleep 3
done < "$TMP/manifest_parsed.tsv"

echo "ZENODO_REMEDIATE_BATCH_SUMMARY: processed=$processed ok=$ok_cnt failed=$fail_cnt skipped=$skip_cnt ledger=$LEDGER_PATH"
[ "$fail_cnt" -eq 0 ] || exit 1
echo "ZENODO_REMEDIATE_BATCH_GATE: PASS"
