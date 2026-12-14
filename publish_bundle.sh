#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# publish_bundle.sh -- Pure-OM-2 gated live publisher for Zenodo (DOI) + optional alphaXiv (MCP v1)
# Features:
#   - Auto-discovers all .om files referenced in paper/<stem>.tex (LaTeX-unescaped),
#     matching producer/publisher src/omsci_<stem>*.om / OMSC01 capsule x0+root publishers,
#     and recursive local .om includes/imports (including src/lib/omsci_prelude.om).
#   - Fails closed if an OMSC01 paper has 0 .om files unless --allow-no-om is explicitly passed.
#   - Generates & fail-closed verifies a 100% per-record SHA256SUMS.txt covering EVERY
#     uploaded non-manifest file (.pdf, .tex, .omp, .lean, all .om, and --attach files),
#     forbidding repo-wide/pre-existing SHA256SUMS.txt, basename collisions, and 0-byte files.
#   - Normalizes metadata via jq: canonical "Stapleton, M. Drake", ORCID 0009-0002-6890-7111,
#     publication_type "preprint" (for articles), semantic version, and both GitHub + Interplane
#     isSupplementedBy repository links.
#   - Automatically uses Zenodo actions/newversion when a prior publication receipt exists
#     (or --parent-id is passed), reusing any existing draft and verifying Concept ID preservation.
#   - Rate-limit aware Zenodo API client (HTTP 429 Retry-After + 5xx backoff) with zero token leaks.
#
# Usage:
#   sh publish_bundle.sh --self-test
#   sh publish_bundle.sh [--dry-run] [--zenodo-only | --alphaxiv-only] [--sandbox | --draft]
#                        [--new-concept] [--parent-id <id>] [--resume-first-draft <id>] [--allow-no-om] [--allow-stack-litany]
#                        [--attach <file>]... [--pdf <p>] [--tex <t>] [--capsule <c>]
#                        [--meta <m>] [--pub-record <r>]
#                        <stem> <lean_file> [alphaxiv_slug]
#   sh publish_bundle.sh --helper-build-sums <out_sums> <file1> [file2 ...]
#   sh publish_bundle.sh --helper-verify-sums <sums_file> <file1> [file2 ...]
#   sh publish_bundle.sh --helper-normalize-meta <in_json> <out_json> [strip_prereserve]
#   sh publish_bundle.sh --helper-discover-om <tex_file> <stem> [capsule_file]
set -eu

ROOT="$(cd "$(dirname "$0")" && pwd)"
GITHUB_REPO_URL="https://github.com/drakestapleton/omega-principia"
INTERPLANE_REPO_URL="https://interplane.io/drakestapleton/omega-principia"
ORCID="0009-0002-6890-7111"

ALPHAXIV_ONLY="0"
ZENODO_ONLY="0"
NEW_CONCEPT="0"
SELF_TEST="0"
DRY_RUN="0"
ALLOW_NO_OM="0"
ALLOW_STACK_LITANY="0"
SANDBOX_MODE="0"
DRAFT_ONLY="0"
PARENT_ID_OVERRIDE=""
RESUME_FIRST=""
PDF_OVERRIDE=""
TEX_OVERRIDE=""
CAPSULE_OVERRIDE=""
META_OVERRIDE=""
PUB_RECORD_OVERRIDE=""
HELPER_MODE=""

TMP_ARGS="$(mktemp -d)"
EXTRA_ATTACH_FILE="$TMP_ARGS/extra_attach.txt"
: > "$EXTRA_ATTACH_FILE"
cleanup_all() {
  rm -rf "$TMP_ARGS" "${TMP_PUB:-}" "${TMP_ST:-}" 2>/dev/null || true
}
trap cleanup_all EXIT

hash_file_sha256() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

# The deposit API reports an MD5 transport checksum. Keep the independent
# SHA-256 manifest and also compare the bytes Zenodo received before minting.
verify_zenodo_transfers() (
  listing="$1"
  uploads="$2"
  while IFS= read -r file; do
    [ -n "$file" ] || continue
    name="$(basename "$file")"
    size="$(wc -c < "$file" | tr -d ' ')"
    if command -v md5sum >/dev/null 2>&1; then
      digest="$(md5sum < "$file" | awk '{print $1}')"
    elif command -v md5 >/dev/null 2>&1; then
      digest="$(md5 -q "$file")"
    else
      echo "FAIL: md5sum or md5 is required for the Zenodo transfer check" >&2
      exit 72
    fi
    if ! jq -e --arg name "$name" --argjson size "$size" --arg digest "$digest" '
      [.[] | select(.filename == $name)] |
      length == 1 and .[0].filesize == $size and
      ($digest | test("^[0-9a-f]{32}$")) and
      ((.[0].checksum // "" | ascii_downcase | sub("^md5:"; "")) == $digest)
    ' "$listing" >/dev/null; then
      echo "FAIL: Zenodo byte count or transfer checksum mismatch for $name" >&2
      exit 72
    fi
  done < "$uploads"
)

# Check for disallowed manifest filenames, missing/0-byte files, and basename collisions
validate_upload_list() {
  list_file="$1"
  seen_file="$TMP_ARGS/seen_bns.$$"
  : > "$seen_file"
  count=0
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    if [ ! -f "$f" ]; then
      echo "FAIL: upload file does not exist: $f" >&2
      rm -f "$seen_file"
      return 73
    fi
    if [ ! -s "$f" ]; then
      echo "FAIL: refusing to upload 0-byte file: $f" >&2
      rm -f "$seen_file"
      return 76
    fi
    bn="$(basename "$f")"
    case "$bn" in
      SHA256SUMS.txt|*_SHA256SUMS.txt)
        echo "FAIL: refusing to attach pre-existing/repo-wide manifest '$bn'; per-record SHA256SUMS.txt is generated automatically." >&2
        rm -f "$seen_file"
        return 72
        ;;
    esac
    if grep -Fxq "$bn" "$seen_file" 2>/dev/null; then
      echo "FAIL: filename collision on Zenodo bucket key '$bn' (path: $f)" >&2
      rm -f "$seen_file"
      return 75
    fi
    printf '%s\n' "$bn" >> "$seen_file"
    count=$((count + 1))
  done < "$list_file"
  rm -f "$seen_file"
  if [ "$count" -eq 0 ]; then
    echo "FAIL: empty upload file list" >&2
    return 72
  fi
  return 0
}

# Fail-closed verification that sums_file is an exact 1-to-1 SHA-256 manifest of list_file
verify_sums_manifest() {
  sums_file="$1"
  list_file="$2"
  require_pdf="${3:-1}"

  if [ ! -s "$sums_file" ]; then
    echo "FAIL: SHA256SUMS.txt is missing or empty: $sums_file" >&2
    return 72
  fi

  # 1. Validate format of every line, forbid duplicates & self-reference
  if ! awk '
    {
      if (NF != 2) { exit 1 }
      if ($1 !~ /^[0-9a-f]{64}$/) { exit 2 }
      if ($2 == "SHA256SUMS.txt") { exit 3 }
      if (seen[$2]++) { exit 4 }
    }
    END { if (NR == 0) exit 5 }
  ' "$sums_file"; then
    echo "FAIL: malformed, duplicate, or self-referencing entry in $sums_file" >&2
    return 72
  fi

  # 2. Check exact line count == expected non-manifest file count (blocks repo-wide / partial manifests)
  exp_cnt="$(awk 'NF' "$list_file" | wc -l | tr -d ' ')"
  got_cnt="$(wc -l < "$sums_file" | tr -d ' ')"
  if [ "$got_cnt" -ne "$exp_cnt" ]; then
    echo "FAIL: SHA256SUMS.txt count mismatch (manifest=$got_cnt, expected=$exp_cnt)" >&2
    return 72
  fi

  # 3. Verify every uploaded file is covered with exact SHA-256 + check PDF requirement + shasum -c
  vdir="$TMP_ARGS/verify_stage.$$"
  rm -rf "$vdir"
  mkdir -p "$vdir"
  has_pdf_in_list=0
  has_pdf_in_sums=0

  while IFS= read -r f; do
    [ -n "$f" ] || continue
    if [ ! -f "$f" ]; then
      echo "FAIL: missing file during SHA256SUMS verification: $f" >&2
      rm -rf "$vdir"
      return 72
    fi
    bn="$(basename "$f")"
    case "$bn" in *.pdf) has_pdf_in_list=1 ;; esac
    exp_h="$(hash_file_sha256 "$f")"
    got_h="$(awk -v name="$bn" '$2 == name { print $1 }' "$sums_file" | head -n 1)"
    if [ -z "$got_h" ]; then
      echo "FAIL: file '$bn' missing from SHA256SUMS.txt" >&2
      rm -rf "$vdir"
      return 72
    fi
    if [ "$got_h" != "$exp_h" ]; then
      echo "FAIL: SHA-256 mismatch for '$bn' (manifest=$got_h actual=$exp_h)" >&2
      rm -rf "$vdir"
      return 72
    fi
    case "$bn" in *.pdf) has_pdf_in_sums=1 ;; esac
    # Symlink absolute path into vdir for shasum -c cross-check
    abs_f="$f"
    case "$abs_f" in
      /*) ;;
      *) abs_f="$(cd "$(dirname "$f")" && pwd)/$(basename "$f")" ;;
    esac
    ln -s "$abs_f" "$vdir/$bn"
  done < "$list_file"

  if [ "$require_pdf" = "1" ] && [ "$has_pdf_in_sums" -eq 0 ]; then
    echo "FAIL: SHA256SUMS.txt does not hash any .pdf file (has_pdf_in_list=$has_pdf_in_list)" >&2
    rm -rf "$vdir"
    return 72
  fi

  cp "$sums_file" "$vdir/SHA256SUMS.txt"
  if command -v sha256sum >/dev/null 2>&1; then
    if ! (cd "$vdir" && sha256sum -c SHA256SUMS.txt >/dev/null 2>&1); then
      echo "FAIL: sha256sum -c check failed on generated SHA256SUMS.txt" >&2
      rm -rf "$vdir"
      return 72
    fi
  else
    if ! (cd "$vdir" && shasum -a 256 -c SHA256SUMS.txt >/dev/null 2>&1); then
      echo "FAIL: shasum -a 256 -c check failed on generated SHA256SUMS.txt" >&2
      rm -rf "$vdir"
      return 72
    fi
  fi

  rm -rf "$vdir"
  return 0
}

build_and_verify_sums_from_list() {
  out_sums="$1"
  list_file="$2"
  require_pdf="${3:-1}"

  validate_upload_list "$list_file" || return $?
  : > "$out_sums"
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    bn="$(basename "$f")"
    h="$(hash_file_sha256 "$f")"
    printf '%s  %s\n' "$h" "$bn" >> "$out_sums"
  done < "$list_file"
  LC_ALL=C sort -k2,2 "$out_sums" > "$out_sums.sorted"
  mv -f "$out_sums.sorted" "$out_sums"

  verify_sums_manifest "$out_sums" "$list_file" "$require_pdf"
}

build_and_verify_sums() {
  out_sums="$1"
  shift
  tmp_l="$TMP_ARGS/build_list.$$"
  : > "$tmp_l"
  for f in "$@"; do
    printf '%s\n' "$f" >> "$tmp_l"
  done
  rc=0
  build_and_verify_sums_from_list "$out_sums" "$tmp_l" 1 || rc=$?
  rm -f "$tmp_l"
  return "$rc"
}

normalize_meta_json() {
  in_json="$1"
  out_json="$2"
  strip_prereserve="${3:-0}"
  jq \
    --arg strip "$strip_prereserve" \
    --arg orcid "$ORCID" \
    --arg gh_repo "$GITHUB_REPO_URL" \
    --arg ip_repo "$INTERPLANE_REPO_URL" '
    .metadata |= (
      .creators = ((.creators // []) | map(
        if ((.orcid // "") == $orcid) or ((.name // "") | test("Stapleton"; "i")) then
          .name = "Stapleton, M. Drake"
          | .orcid = $orcid
          | if ((.affiliation // "") == "") then .affiliation = "AIEN" else . end
        else . end
      ))
      | if ((.creators | length) == 0) then
          .creators = [{"name": "Stapleton, M. Drake", "orcid": $orcid, "affiliation": "AIEN"}]
        else . end
      | if ((.upload_type // "publication") == "publication") then
          .upload_type = "publication"
          | if ((.publication_type // "") == "article" or (.publication_type // "") == "") then
              .publication_type = "preprint"
            else . end
        else . end
      | if ((.version // "") == "") then
          .version = "1.0.0"
        else . end
      | .related_identifiers = (
          (.related_identifiers // [])
          | (if any(.identifier == $gh_repo and .relation == "isSupplementedBy") then .
             else . + [{"identifier": $gh_repo, "relation": "isSupplementedBy", "scheme": "url"}]
             end)
          | (if any(.identifier == $ip_repo and .relation == "isSupplementedBy") then .
             else . + [{"identifier": $ip_repo, "relation": "isSupplementedBy", "scheme": "url"}]
             end)
        )
      | if ($strip == "1") then del(.prereserve_doi) else . end
    )
  ' "$in_json" > "$out_json"
  jq empty "$out_json"
}

# Extract little-endian 64-bit hex x0 and root from a 672-byte OMSC01 capsule
extract_capsule_x0_root() {
  cap_path="$1"
  [ -f "$cap_path" ] || return 0
  sz="$(wc -c < "$cap_path" | tr -d ' ')"
  [ "$sz" -eq 672 ] || return 0
  magic="$(dd if="$cap_path" bs=1 count=6 2>/dev/null | tr -cd 'A-Za-z0-9')"
  [ "$magic" = "OMSC01" ] || return 0
  od -An -tx1 -j 16 -N 16 "$cap_path" 2>/dev/null | awk '
    {
      for (i = 1; i <= NF; i++) b[++n] = $i
    }
    END {
      if (n == 16) {
        x0 = ""; rt = ""
        for (i = 8; i >= 1; i--) x0 = x0 b[i]
        for (i = 16; i >= 9; i--) rt = rt b[i]
        printf "0x%s 0x%s\n", tolower(x0), tolower(rt)
      }
    }
  '
}

# Auto-discover all .om files:
#   1. Referenced in paper/<stem>.tex (LaTeX-unescaped: \allowbreak, \-, \_, strict .om not .omp)
#   2. Matching producer/publisher src/omsci_<stem>*.om, src/<stem>*.om, and <cited_base>_publish.om
#   3. Exact OMSC01 capsule EXPECTED_X0 + EXPECTED_ROOT match in src/*.om
#   4. Recursive local .om includes/imports (note @prelude omsci, @import/@include/include/use)
discover_om_files() {
  tex_path="$1"
  base_root="$2"
  stem="${3:-}"
  cap_path="${4:-}"

  found_file="$TMP_ARGS/om_found.$$"
  next_file="$TMP_ARGS/om_next.$$"
  : > "$found_file"

  # 1. Parse .tex with LaTeX unescaping (do NOT match .omp or .om2)
  if [ -n "$tex_path" ] && [ -f "$tex_path" ]; then
    sed -E 's/\\allowbreak[[:space:]]*//g; s/\\_/_/g; s/\\-//g' "$tex_path" \
      | grep -oE '(src/)?[A-Za-z0-9_./-]+\.om([^A-Za-z0-9_]|$)' 2>/dev/null \
      | sed -E 's/\.om.*$/.om/' \
      | sort -u | while IFS= read -r rel; do
          [ -n "$rel" ] || continue
          if [ -f "$base_root/$rel" ]; then
            printf '%s\n' "$base_root/$rel" >> "$found_file"
          elif [ -f "$base_root/src/$(basename "$rel")" ]; then
            printf '%s\n' "$base_root/src/$(basename "$rel")" >> "$found_file"
          fi
        done
  fi

  # 2. Match producer/publisher src/omsci_<stem>*.om and src/<stem>*.om
  if [ -n "$stem" ]; then
    for cand in "$base_root/src/omsci_${stem}"*.om "$base_root/src/${stem}"*.om; do
      [ -f "$cand" ] && printf '%s\n' "$cand" >> "$found_file"
    done
    # Also handle stems ending in _collider -> src/omsci_<prefix>_publish.om
    stem_nocol="${stem%_collider}"
    if [ "$stem_nocol" != "$stem" ]; then
      for cand in "$base_root/src/omsci_${stem_nocol}"*.om; do
        [ -f "$cand" ] && printf '%s\n' "$cand" >> "$found_file"
      done
    fi
  fi

  # 2b. For each cited src/<base>.om, also check sibling _publish.om / _pub.om
  if [ -s "$found_file" ]; then
    cp "$found_file" "$next_file"
    while IFS= read -r omf; do
      [ -n "$omf" ] || continue
      ombase="${omf%.om}"
      for suf in _publish.om _pub.om; do
        [ -f "${ombase}${suf}" ] && printf '%s\n' "${ombase}${suf}" >> "$next_file"
      done
    done < "$found_file"
    mv -f "$next_file" "$found_file"
  fi

  # 3. Exact OMSC01 capsule EXPECTED_X0 + EXPECTED_ROOT match in src/*.om
  if [ -n "$cap_path" ] && [ -f "$cap_path" ] && [ -d "$base_root/src" ]; then
    x0_rt="$(extract_capsule_x0_root "$cap_path" || true)"
    if [ -n "$x0_rt" ]; then
      cap_x0="$(printf '%s' "$x0_rt" | awk '{print $1}')"
      cap_rt="$(printf '%s' "$x0_rt" | awk '{print $2}')"
      if [ -n "$cap_x0" ] && [ -n "$cap_rt" ]; then
        for cand in "$base_root/src/"*.om; do
          [ -f "$cand" ] || continue
          if grep -iq "EXPECTED_X0.*$cap_x0" "$cand" 2>/dev/null \
             && grep -iq "EXPECTED_ROOT.*$cap_rt" "$cand" 2>/dev/null; then
            printf '%s\n' "$cand" >> "$found_file"
          fi
        done
      fi
    fi
  fi

  LC_ALL=C sort -u "$found_file" > "$next_file"
  mv -f "$next_file" "$found_file"

  # 4. Recursive local .om includes/imports (fixpoint, max 8 hops)
  hop=0
  while [ "$hop" -lt 8 ]; do
    before_cnt="$(wc -l < "$found_file" | tr -d ' ')"
    cp "$found_file" "$next_file"
    while IFS= read -r omf; do
      [ -f "$omf" ] || continue
      omdir="$(dirname "$omf")"
      # Omega Principia prelude directive: `note @prelude omsci`
      if grep -q '^note @prelude omsci$' "$omf" 2>/dev/null; then
        [ -f "$base_root/src/lib/omsci_prelude.om" ] && printf '%s\n' "$base_root/src/lib/omsci_prelude.om" >> "$next_file"
      fi
      # Explicit @import / @include / include / use directives referencing local .om files
      sed -nE 's/^[[:space:]]*(@?include|@?import|use)[[:space:]]+["'\'']?([A-Za-z0-9_./-]+\.om)["'\'']?.*$/\2/p' "$omf" 2>/dev/null \
        | while IFS= read -r inc; do
            [ -n "$inc" ] || continue
            if [ -f "$omdir/$inc" ]; then
              printf '%s\n' "$omdir/$inc" >> "$next_file"
            elif [ -f "$base_root/$inc" ]; then
              printf '%s\n' "$base_root/$inc" >> "$next_file"
            elif [ -f "$base_root/src/$inc" ]; then
              printf '%s\n' "$base_root/src/$inc" >> "$next_file"
            fi
          done
    done < "$found_file"
    LC_ALL=C sort -u "$next_file" > "$found_file"
    after_cnt="$(wc -l < "$found_file" | tr -d ' ')"
    [ "$after_cnt" -eq "$before_cnt" ] && break
    hop=$((hop + 1))
  done

  cat "$found_file"
  rm -f "$found_file" "$next_file"
}

uri_encode() {
  jq -rn --arg s "$1" '$s|@uri'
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

# Returns 0 if semver $1 <= $2, 1 if $1 > $2
semver_le() {
  a="$1"
  b="$2"
  awk -v a="$a" -v b="$b" '
    function norm(s, arr,   n, i) {
      n = split(s, arr, ".")
      for (i = 1; i <= 3; i++) {
        gsub(/[^0-9].*$/, "", arr[i])
        arr[i] = (arr[i] == "" ? 0 : arr[i] + 0)
      }
    }
    BEGIN {
      norm(a, A); norm(b, B)
      for (i = 1; i <= 3; i++) {
        if (A[i] < B[i]) exit 0
        if (A[i] > B[i]) exit 1
      }
      exit 0
    }
  '
}

# Compute next newversion semver strictly greater than prev_ver (never downgrading live version)
resolve_next_version() {
  cur_v="$1"
  prev_v="$2"
  if [ -z "$prev_v" ]; then
    if [ -z "$cur_v" ] || [ "$cur_v" = "1.0.0" ]; then
      printf '1.0.1\n'
    else
      printf '%s\n' "$cur_v"
    fi
  elif semver_le "$cur_v" "$prev_v"; then
    bump_patch_version "$prev_v"
  else
    printf '%s\n' "$cur_v"
  fi
}

# Render per-record REPRODUCE.md from scripts/REPRODUCE_TEMPLATE.md (safe literal awk replacement)
render_reproduce_md_from_list() {
  tpl="$1"
  out_md="$2"
  rec_label="$3"
  title="$4"
  source_rev="$5"
  list_file="$6"
  primary_omp_hint="${7:-}"

  if [ ! -s "$tpl" ]; then
    echo "FAIL: REPRODUCE_TEMPLATE.md missing or empty: $tpl" >&2
    return 73
  fi

  lean_files="$(while IFS= read -r f; do [ -n "$f" ] && basename "$f"; done < "$list_file" | grep '\.lean$' | LC_ALL=C sort | paste -sd ' ' - || true)"
  omp_files="$(while IFS= read -r f; do [ -n "$f" ] && basename "$f"; done < "$list_file" | grep '\.omp$' | LC_ALL=C sort | paste -sd ' ' - || true)"
  om_files="$(while IFS= read -r f; do [ -n "$f" ] && basename "$f"; done < "$list_file" | grep '\.om$' | LC_ALL=C sort | paste -sd ' ' - || true)"
  [ -n "$lean_files" ] || lean_files="none"
  [ -n "$omp_files" ] || omp_files="none"
  [ -n "$om_files" ] || om_files="none"

  # Build dependency-ordered Lean commands (extracting any .tar.gz archives first and using -o .olean + LEAN_PATH=. when sibling imports exist)
  lean_build_cmds="$(awk '
    function bname(p,   n, a) { n = split(p, a, "/"); return a[n] }
    {
      if ($0 == "") next
      b = bname($0)
      if (b ~ /\.tar\.gz$/) {
        tars[++nt] = b
      } else if (b ~ /\.lean$/) {
        m = b; sub(/\.lean$/, "", m)
        mods[++nm] = m
        mpath[m] = $0
        mbase[m] = b
        inset[m] = 1
      }
    }
    END {
      if (nm == 0) {
        print "# No .lean files attached in this deposit"
        exit 0
      }
      has_dep = 0
      for (i = 1; i <= nm; i++) {
        m = mods[i]; p = mpath[m]
        while ((getline line < p) > 0) {
          if (line ~ /^import[ \t]+[A-Za-z0-9_]+/) {
            sub(/^import[ \t]+/, "", line)
            sub(/[ \t\r\n].*$/, "", line)
            if (inset[line] && line != m) {
              if (!seen[m, line]) {
                seen[m, line] = 1
                indeg[m]++
                dep_of[line] = dep_of[line] " " m
                needed_olean[line] = 1
                has_dep = 1
              }
            }
          }
        }
        close(p)
      }
      for (i = 1; i <= nt; i++) {
        printf "tar -xzf %s\n", tars[i]
      }
      if (!has_dep && nt == 0) {
        for (i = 1; i <= nm; i++) {
          printf "lean %s\n", mbase[mods[i]]
        }
        exit 0
      }
      # Deterministic Kahn topological sort
      done_n = 0
      while (done_n < nm) {
        pick = ""
        for (i = 1; i <= nm; i++) {
          m = mods[i]
          if (!emitted[m] && indeg[m] + 0 == 0) {
            if (pick == "" || m < pick) pick = m
          }
        }
        if (pick == "") {
          for (i = 1; i <= nm; i++) {
            m = mods[i]
            if (!emitted[m]) { pick = m; break }
          }
        }
        emitted[pick] = 1
        order[++done_n] = pick
        nch = split(dep_of[pick], ch, " ")
        for (j = 1; j <= nch; j++) {
          if (ch[j] != "") indeg[ch[j]]--
        }
      }
      for (i = 1; i <= done_n; i++) {
        m = order[i]
        pfx = (has_dep || nt > 0) ? "LEAN_PATH=. " : ""
        if (needed_olean[m]) {
          printf "%slean -o %s.olean %s\n", pfx, m, mbase[m]
        } else {
          printf "%slean %s\n", pfx, mbase[m]
        }
      }
    }
  ' "$list_file")"

  primary_omp=""
  if [ -n "$primary_omp_hint" ]; then
    primary_omp="$(basename "$primary_omp_hint")"
  fi
  if [ -z "$primary_omp" ]; then
    primary_omp="$(printf '%s\n' "$omp_files" | awk '{print $1}')"
  fi
  [ -n "$primary_omp" ] || primary_omp="capsule.omp"

  clean_title="$(printf '%s' "$title" | tr '\r\n\t' '   ')"
  [ -n "$clean_title" ] || clean_title="$rec_label"

  R_REC_ID="$rec_label" \
  R_TITLE="$clean_title" \
  R_SOURCE_REV="$source_rev" \
  R_LEAN_FILES="$lean_files" \
  R_LEAN_BUILD_CMDS="$lean_build_cmds" \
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
      line = rep(line, "{{RECORD_ID}}",       ENVIRON["R_REC_ID"])
      line = rep(line, "{{TITLE}}",           ENVIRON["R_TITLE"])
      line = rep(line, "{{SOURCE_REV}}",      ENVIRON["R_SOURCE_REV"])
      line = rep(line, "{{LEAN_FILES}}",      ENVIRON["R_LEAN_FILES"])
      line = rep(line, "{{LEAN_BUILD_CMDS}}", ENVIRON["R_LEAN_BUILD_CMDS"])
      line = rep(line, "{{OMP_FILES}}",       ENVIRON["R_OMP_FILES"])
      line = rep(line, "{{OM_FILES}}",        ENVIRON["R_OM_FILES"])
      line = rep(line, "{{PRIMARY_OMP}}",     ENVIRON["R_PRIMARY_OMP"])
      print line
    }
  ' "$tpl" > "$out_md"

  if [ ! -s "$out_md" ] || grep -Eq '\{\{[A-Z0-9_]+\}\}' "$out_md"; then
    echo "FAIL: rendered REPRODUCE.md is empty or contains unreplaced placeholders!" >&2
    return 72
  fi
  return 0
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

# Explicit recovery only. The first upload can end before a receipt exists.
# Match the exact unpublished draft, its reserved DOI and local article.
check_first_draft() (
  jq -e --arg id "$2" --slurpfile meta "$3" '
    def identity: {title,description,creators,version,license,upload_type,
      publication_type,access_right,keywords,publication_date};
    .submitted == false and .state == "unsubmitted" and
    (.id|tostring) == $id and (.metadata.prereserve_doi.recid|tostring) == $id and
    .metadata.prereserve_doi.doi == ("10.5281/zenodo."+$id) and
    (.links.bucket|test("^https://zenodo[.]org/api/files/[a-fA-F0-9-]+$")) and
    (.metadata|identity) == ($meta[0].metadata|identity)
  ' "$1" >/dev/null
)

# Search the publishing account as well as local receipts. A first attempt
# can leave a draft even if the connection dropped before we learned its ID.
check_first_title() (
  jq -er --slurpfile meta "$2" '
    def normalized: ascii_downcase | gsub("[[:space:]]+"; " ") | sub("^ "; "") | sub(" $"; "");
    ($meta[0].metadata.title | normalized) as $title |
    if type != "array" or ($title | length) == 0 then error("invalid deposition search")
    else [ .[] | select(((.metadata.title // .title // "") | normalized) == $title) | .id ] end |
    if length == 0 then "clear" else "match" end
  ' "$1"
)

# Rate-limit aware Zenodo API request helper (never leaks token; respects HTTP 429 Retry-After & 5xx backoff)
zen_api_req() {
  cfg="$1"
  method="$2"
  url="$3"
  out_body="$4"
  data_file="${5:-}"
  content_type="${6:-application/json}"
  hdr_file="$TMP_ARGS/zen_hdr.$$"
  attempt=0
  code="000"
  while [ "$attempt" -lt 5 ]; do
    : > "$hdr_file"
    if [ -n "$data_file" ]; then
      # A large replica can take more than a minute after 100 Continue.
      limit=60
      [ "$content_type" != application/octet-stream ] || limit=900
      code="$(curl -sS -K "$cfg" --connect-timeout 15 --max-time "$limit" \
        -D "$hdr_file" -o "$out_body" -w '%{http_code}' \
        -X "$method" -H "Expect:" -H "Content-Type: $content_type" \
        --data-binary @"$data_file" "$url" 2>/dev/null)" || code=000
    elif [ "$method" = "GET" ]; then
      code="$(curl -sSL -K "$cfg" --connect-timeout 15 --max-time 60 \
        -D "$hdr_file" -o "$out_body" -w '%{http_code}' \
        -X GET "$url" 2>/dev/null)" || true
    else
      code="$(curl -sS -K "$cfg" --connect-timeout 15 --max-time 60 \
        -D "$hdr_file" -o "$out_body" -w '%{http_code}' \
        -X "$method" "$url" 2>/dev/null)" || true
    fi
    [ -n "$code" ] || code="000"
    if [ "$code" = "429" ]; then
      ra="$(awk 'tolower($1)=="retry-after:" { gsub(/[^0-9]/,"",$2); print $2; exit }' "$hdr_file" 2>/dev/null || true)"
      [ -n "$ra" ] && [ "$ra" -gt 0 ] 2>/dev/null || ra=$((15 * (attempt + 1)))
      [ "$ra" -gt 120 ] && ra=120
      echo "WARN: Zenodo HTTP 429 on $method $url; sleeping ${ra}s (attempt $((attempt + 1))/5)" >&2
      sleep "$ra"
      attempt=$((attempt + 1))
      continue
    fi
    case "$code" in
      000*|500|502|503|504)
        # A dropped reply can follow a successful create or publish.
        # Check the account before issuing another non-idempotent request.
        if [ "$method" = POST ]; then
          echo "WARN: Zenodo POST result uncertain (HTTP $code). Check existing records before retrying." >&2
          break
        fi
        wait_s=$((5 * (attempt + 1)))
        echo "WARN: Zenodo transient HTTP $code on $method $url; sleeping ${wait_s}s (attempt $((attempt + 1))/5)" >&2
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

# Auto-compile pure-OM-2 gatekeeper binary if missing or older than its .om source
ensure_gatekeeper_bin() {
  gk_name="$1"
  gk_src="$ROOT/src/${gk_name}.om"
  gk_bin="$ROOT/build/${gk_name}"
  if [ -x "$gk_bin" ] && [ ! "$gk_src" -nt "$gk_bin" ]; then
    return 0
  fi
  [ -f "$gk_src" ] || { echo "FAIL: missing gatekeeper source $gk_src" >&2; exit 73; }
  mkdir -p "$ROOT/build"
  gk_omc="${OMC:-}"
  if [ -z "$gk_omc" ] || [ ! -x "$gk_omc" ]; then
    for cand in "$HOME/.local/bin/omc" "$HOME/canon/omega-mv/seed/out/omc" "$HOME/omega-mv/seed/out/omc" "/usr/local/bin/omc" "$(command -v omc 2>/dev/null || true)"; do
      if [ -n "$cand" ] && [ -x "$cand" ]; then
        gk_omc="$cand"
        break
      fi
    done
  fi
  [ -n "$gk_omc" ] && [ -x "$gk_omc" ] || { echo "FAIL: omc compiler not found to build $gk_bin" >&2; exit 73; }
  gk_os="$(uname -s)"
  gk_arch="$(uname -m)"
  gk_tmp="$gk_bin.tmp.$$"
  if [ "$gk_os" = "Darwin" ]; then
    { printf 'target a64macos\n'; cat "$gk_src"; } | "$gk_omc" > "$gk_tmp"
    chmod +x "$gk_tmp"
    codesign -s - -f "$gk_tmp" >/dev/null 2>&1
  elif [ "$gk_arch" = "x86_64" ] || [ "$gk_arch" = "amd64" ]; then
    { printf 'target x86linux\n'; cat "$gk_src"; } | "$gk_omc" > "$gk_tmp"
    chmod +x "$gk_tmp"
  else
    "$gk_omc" < "$gk_src" > "$gk_tmp"
    chmod +x "$gk_tmp"
  fi
  mv -f "$gk_tmp" "$gk_bin"
}

# Parse CLI flags
while [ $# -gt 0 ]; do
  case "$1" in
    --alphaxiv-only)        ALPHAXIV_ONLY="1"; shift ;;
    --zenodo-only)          ZENODO_ONLY="1"; shift ;;
    --new-concept)          NEW_CONCEPT="1"; shift ;;
    --self-test)            SELF_TEST="1"; shift ;;
    --dry-run)              DRY_RUN="1"; shift ;;
    --allow-no-om)          ALLOW_NO_OM="1"; shift ;;
    --allow-stack-litany)   ALLOW_STACK_LITANY="1"; shift ;;
    --sandbox)              SANDBOX_MODE="1"; DRAFT_ONLY="1"; shift ;;
    --draft)                DRAFT_ONLY="1"; shift ;;
    --resume-first-draft)
      case "${2:-}" in ''|*[!0-9]*) echo "FAIL: --resume-first-draft requires a numeric id" >&2; exit 64 ;; esac
      RESUME_FIRST="$2"; shift 2 ;;
    --parent-id)            PARENT_ID_OVERRIDE="${2:-}"; shift 2 ;;
    --pdf)                  PDF_OVERRIDE="${2:-}"; shift 2 ;;
    --tex)                  TEX_OVERRIDE="${2:-}"; shift 2 ;;
    --capsule)              CAPSULE_OVERRIDE="${2:-}"; shift 2 ;;
    --meta)                 META_OVERRIDE="${2:-}"; shift 2 ;;
    --pub-record)           PUB_RECORD_OVERRIDE="${2:-}"; shift 2 ;;
    --attach)               printf '%s\n' "${2:-}" >> "$EXTRA_ATTACH_FILE"; shift 2 ;;
    --helper-build-sums)    HELPER_MODE="build-sums"; shift; break ;;
    --helper-verify-sums)   HELPER_MODE="verify-sums"; shift; break ;;
    --helper-normalize-meta) HELPER_MODE="normalize-meta"; shift; break ;;
    --helper-discover-om)   HELPER_MODE="discover-om"; shift; break ;;
    *)                      break ;;
  esac
done

# Helper subcommands for reuse by other scripts / tests
if [ -n "$HELPER_MODE" ]; then
  case "$HELPER_MODE" in
    build-sums)
      [ $# -ge 2 ] || { echo "Usage: $0 --helper-build-sums <out_sums> <file1> [file2 ...]" >&2; exit 2; }
      build_and_verify_sums "$@"
      exit $?
      ;;
    verify-sums)
      [ $# -ge 2 ] || { echo "Usage: $0 --helper-verify-sums <sums_file> <file1> [file2 ...]" >&2; exit 2; }
      sfile="$1"; shift
      tlist="$TMP_ARGS/hv_list.txt"
      : > "$tlist"
      for f in "$@"; do printf '%s\n' "$f" >> "$tlist"; done
      verify_sums_manifest "$sfile" "$tlist" 1
      exit $?
      ;;
    normalize-meta)
      [ $# -ge 2 ] || { echo "Usage: $0 --helper-normalize-meta <in_json> <out_json> [strip_prereserve]" >&2; exit 2; }
      normalize_meta_json "$1" "$2" "${3:-0}"
      exit $?
      ;;
    discover-om)
      [ $# -ge 2 ] || { echo "Usage: $0 --helper-discover-om <tex_file> <stem> [capsule_file]" >&2; exit 2; }
      discover_om_files "$1" "$ROOT" "$2" "${3:-}"
      exit $?
      ;;
  esac
fi

# Offline --self-test (comprehensive positive + negative controls; ZERO network access)
if [ "$SELF_TEST" = "1" ]; then
  TMP_ST="$(mktemp -d)"
  mkdir -p "$TMP_ST/src/lib" "$TMP_ST/paper" "$TMP_ST/proofs"

  # Build a synthetic 672-byte OMSC01 capsule with x0=0x0102030405060708, root=0x1112131415161718
  printf 'OMSC01\001\000\000\000\000\000\000\000\000\000\010\007\006\005\004\003\002\001\030\027\026\025\024\023\022\021' > "$TMP_ST/paper/demo_collider.omp"
  dd if=/dev/zero bs=1 count=640 >> "$TMP_ST/paper/demo_collider.omp" 2>/dev/null

  printf 'PDFDATA_DEMO_PAPER\n' > "$TMP_ST/paper/demo_collider.pdf"
  cat > "$TMP_ST/paper/demo_collider.tex" <<'EOF'
See \texttt{src/omsci\_demo\_\allowbreak witness.om} and bare \texttt{omsci\_helper.om}.
Capsule is \texttt{paper/demo\_collider.omp} (must NOT be matched as .om!).
EOF
  printf 'theorem demo_ok : 1 + 1 = 2 := rfl\n' > "$TMP_ST/proofs/DemoLaw.lean"
  printf 'om2\nnote @prelude omsci\n@include "src/local_inc.om"\nfn main to int\n  ret 0\nend\n' > "$TMP_ST/src/omsci_demo_witness.om"
  printf 'om2\nnote helper\n' > "$TMP_ST/src/omsci_helper.om"
  printf 'om2\nnote prelude\n' > "$TMP_ST/src/lib/omsci_prelude.om"
  printf 'om2\nnote local include\n' > "$TMP_ST/src/local_inc.om"
  printf 'om2\nnote stem producer\n' > "$TMP_ST/src/omsci_demo_collider_20core.om"
  cat > "$TMP_ST/src/omsci_short_pub.om" <<'EOF'
om2
const EXPECTED_X0   ulong 0x0102030405060708
const EXPECTED_ROOT ulong 0x1112131415161718
EOF

  # Test 1: .om discovery (LaTeX-unescaped, bare, stem glob, capsule x0+root, prelude, @include, NO .omp false match)
  DISC_LIST="$TMP_ST/disc.txt"
  discover_om_files "$TMP_ST/paper/demo_collider.tex" "$TMP_ST" "demo_collider" "$TMP_ST/paper/demo_collider.omp" > "$DISC_LIST"
  for exp in \
    "$TMP_ST/src/omsci_demo_witness.om" \
    "$TMP_ST/src/omsci_helper.om" \
    "$TMP_ST/src/lib/omsci_prelude.om" \
    "$TMP_ST/src/local_inc.om" \
    "$TMP_ST/src/omsci_demo_collider_20core.om" \
    "$TMP_ST/src/omsci_short_pub.om"; do
    grep -Fxq "$exp" "$DISC_LIST" || { echo "FAIL: .om discovery missed $exp (got: $(cat "$DISC_LIST"))" >&2; exit 1; }
  done
  if grep -q 'demo_collider\.om$' "$DISC_LIST"; then
    echo "FAIL: .om discovery falsely matched .omp as .om!" >&2
    exit 1
  fi
  disc_cnt="$(wc -l < "$DISC_LIST" | tr -d ' ')"
  [ "$disc_cnt" -eq 6 ] || { echo "FAIL: expected 6 discovered .om files, got $disc_cnt" >&2; exit 1; }

  # Test 2: Positive control — build & verify 100% per-record SHA256SUMS.txt (4 core + 6 .om = 10 files)
  FULL_LIST="$TMP_ST/full_list.txt"
  printf '%s\n%s\n%s\n%s\n' \
    "$TMP_ST/paper/demo_collider.pdf" \
    "$TMP_ST/paper/demo_collider.tex" \
    "$TMP_ST/paper/demo_collider.omp" \
    "$TMP_ST/proofs/DemoLaw.lean" > "$FULL_LIST"
  cat "$DISC_LIST" >> "$FULL_LIST"
  build_and_verify_sums_from_list "$TMP_ST/SHA256SUMS.txt" "$FULL_LIST" 1
  lines="$(wc -l < "$TMP_ST/SHA256SUMS.txt" | tr -d ' ')"
  [ "$lines" -eq 10 ] || { echo "FAIL: expected 10 lines in SHA256SUMS.txt, got $lines" >&2; exit 1; }

  # A correct filename alone must not admit the wrong bytes.
  printf abc > "$TMP_ST/transport.txt"
  printf '%s\n' "$TMP_ST/transport.txt" > "$TMP_ST/transport-list"
  printf '%s\n' '[{"filename":"transport.txt","filesize":3,"checksum":"900150983cd24fb0d6963f7d28e17f72"}]' > "$TMP_ST/transport.json"
  verify_zenodo_transfers "$TMP_ST/transport.json" "$TMP_ST/transport-list"
  for changed in abd abcd; do
    printf '%s' "$changed" > "$TMP_ST/transport.txt"
    rc=0
    verify_zenodo_transfers "$TMP_ST/transport.json" "$TMP_ST/transport-list" 2>/dev/null || rc=$?
    [ "$rc" = 72 ] || { echo "FAIL: corrupt upload passed the transport check" >&2; exit 1; }
  done
  echo "ZENODO_TRANSFER_SELFTEST: PASS (correct bytes, same size corruption, changed size)"

  printf '%s\n' '{"id":421,"submitted":false,"state":"unsubmitted","links":{"bucket":"https://zenodo.org/api/files/abe-01"},"metadata":{"title":"Draft A","prereserve_doi":{"recid":421,"doi":"10.5281/zenodo.421"}}}' > "$TMP_ST/resume.json"
  check_first_draft "$TMP_ST/resume.json" 421 "$TMP_ST/resume.json"
  for change in '.id=422' '.submitted=true' '.state="done"' '.metadata.title="Draft B"' '.metadata.prereserve_doi.recid=422' '.links.bucket="https://example.org"'; do
    jq "$change" "$TMP_ST/resume.json" > "$TMP_ST/other.json"
    if check_first_draft "$TMP_ST/other.json" 421 "$TMP_ST/resume.json"; then
      echo "FAIL: mismatched recovery draft passed" >&2; exit 1
    fi
  done
  echo "ZENODO_RESUME_SELFTEST: PASS (same unpublished article and six refusals)"
  jq -s . "$TMP_ST/resume.json" > "$TMP_ST/matches.json"
  test "$(check_first_title "$TMP_ST/matches.json" "$TMP_ST/resume.json")" = match
  jq '.[0].metadata.title = "  DRAFT  a  " | .[0].submitted = true' "$TMP_ST/matches.json" > "$TMP_ST/published.json"
  test "$(check_first_title "$TMP_ST/published.json" "$TMP_ST/resume.json")" = match
  jq '.[0].metadata.title = "Article B"' "$TMP_ST/matches.json" > "$TMP_ST/unrelated.json"
  test "$(check_first_title "$TMP_ST/unrelated.json" "$TMP_ST/resume.json")" = clear
  if check_first_title "$TMP_ST/resume.json" "$TMP_ST/resume.json" >/dev/null 2>&1; then
    echo "FAIL: malformed deposition search passed" >&2; exit 1
  fi
  echo "ZENODO_FIRST_TITLE_SELFTEST: PASS (draft, published, unrelated and malformed)"

  # Test 3: Negative control A — partial SHA256SUMS.txt (missing one .om file) MUST fail closed
  grep -v 'omsci_helper\.om' "$TMP_ST/SHA256SUMS.txt" > "$TMP_ST/sums_partial.txt"
  if verify_sums_manifest "$TMP_ST/sums_partial.txt" "$FULL_LIST" 1 2>/dev/null; then
    echo "FAIL: negative control A failed — partial SHA256SUMS.txt was accepted!" >&2
    exit 1
  fi

  # Test 4: Negative control B — missing-PDF SHA256SUMS.txt MUST fail closed (even if file list also omitted PDF!)
  grep -v 'demo_collider\.pdf' "$TMP_ST/SHA256SUMS.txt" > "$TMP_ST/sums_nopdf.txt"
  grep -v 'demo_collider\.pdf' "$FULL_LIST" > "$TMP_ST/list_nopdf.txt"
  if verify_sums_manifest "$TMP_ST/sums_nopdf.txt" "$FULL_LIST" 1 2>/dev/null; then
    echo "FAIL: negative control B1 failed — missing-PDF SHA256SUMS.txt was accepted!" >&2
    exit 1
  fi
  if verify_sums_manifest "$TMP_ST/sums_nopdf.txt" "$TMP_ST/list_nopdf.txt" 1 2>/dev/null; then
    echo "FAIL: negative control B2 failed — PDF-less manifest was accepted when require_pdf=1!" >&2
    exit 1
  fi

  # Test 5: Negative control C — repo-wide / extra stale entry in SHA256SUMS.txt MUST fail closed
  cp "$TMP_ST/SHA256SUMS.txt" "$TMP_ST/sums_extra.txt"
  printf '0000000000000000000000000000000000000000000000000000000000000000  unrelated_repo_file.txt\n' >> "$TMP_ST/sums_extra.txt"
  if verify_sums_manifest "$TMP_ST/sums_extra.txt" "$FULL_LIST" 1 2>/dev/null; then
    echo "FAIL: negative control C failed — repo-wide/extra-entry SHA256SUMS.txt was accepted!" >&2
    exit 1
  fi

  # Test 6: Negative control D — corrupted hash MUST fail closed
  sed '1s/^[0-9a-f]/f/; 1s/^ff/00/' "$TMP_ST/SHA256SUMS.txt" > "$TMP_ST/sums_badhash.txt"
  if verify_sums_manifest "$TMP_ST/sums_badhash.txt" "$FULL_LIST" 1 2>/dev/null; then
    echo "FAIL: negative control D failed — corrupted-hash SHA256SUMS.txt was accepted!" >&2
    exit 1
  fi

  # Test 7: Negative control E — basename collision & pre-existing SHA256SUMS.txt attachment MUST fail closed
  mkdir -p "$TMP_ST/dup"
  printf 'DUP\n' > "$TMP_ST/dup/omsci_helper.om"
  cp "$FULL_LIST" "$TMP_ST/list_dup.txt"
  printf '%s\n' "$TMP_ST/dup/omsci_helper.om" >> "$TMP_ST/list_dup.txt"
  if validate_upload_list "$TMP_ST/list_dup.txt" 2>/dev/null; then
    echo "FAIL: negative control E1 failed — basename collision was accepted!" >&2
    exit 1
  fi
  cp "$FULL_LIST" "$TMP_ST/list_sums_attach.txt"
  printf '%s\n' "$TMP_ST/SHA256SUMS.txt" >> "$TMP_ST/list_sums_attach.txt"
  if validate_upload_list "$TMP_ST/list_sums_attach.txt" 2>/dev/null; then
    echo "FAIL: negative control E2 failed — attaching SHA256SUMS.txt was accepted!" >&2
    exit 1
  fi

  # Test 8: Negative control F — OMSC01 paper with 0 .om files MUST fail closed unless --allow-no-om
  printf 'No om files cited here.\n' > "$TMP_ST/paper/no_om_paper.tex"
  printf 'PDF\n' > "$TMP_ST/paper/no_om_paper.pdf"
  if [ -f "$ROOT/paper/inaugural.omp" ]; then
    cp "$ROOT/paper/inaugural.omp" "$TMP_ST/paper/no_om_paper.omp"
  else
    cp "$TMP_ST/paper/demo_collider.omp" "$TMP_ST/paper/no_om_paper.omp"
  fi
  cat > "$TMP_ST/paper/no_om_paper.zenodo.json" <<'EOF'
{"metadata":{"upload_type":"publication","publication_type":"article","title":"No OM Test","creators":[{"name":"Stapleton, Drake","orcid":"0009-0002-6890-7111"}]}}
EOF
  set +e
  sh "$0" --dry-run --zenodo-only \
    --pdf "$TMP_ST/paper/no_om_paper.pdf" \
    --tex "$TMP_ST/paper/no_om_paper.tex" \
    --capsule "$TMP_ST/paper/no_om_paper.omp" \
    --meta "$TMP_ST/paper/no_om_paper.zenodo.json" \
    no_om_paper_unique_stem_xyz "$TMP_ST/proofs/DemoLaw.lean" >/dev/null 2>&1
  no_om_rc=$?
  set -e
  [ "$no_om_rc" -eq 74 ] || { echo "FAIL: negative control F1 expected rc=74 for 0-.om OMSC01 paper, got $no_om_rc" >&2; exit 1; }
  sh "$0" --dry-run --zenodo-only --allow-no-om \
    --pdf "$TMP_ST/paper/no_om_paper.pdf" \
    --tex "$TMP_ST/paper/no_om_paper.tex" \
    --capsule "$TMP_ST/paper/no_om_paper.omp" \
    --meta "$TMP_ST/paper/no_om_paper.zenodo.json" \
    no_om_paper_unique_stem_xyz "$TMP_ST/proofs/DemoLaw.lean" >/dev/null

  # Test 9: Metadata normalization + idempotency (M. Drake, ORCID, preprint, version, GitHub + Interplane links, prereserve_doi)
  cat > "$TMP_ST/in.json" <<'EOF'
{"metadata":{"upload_type":"publication","publication_type":"article","title":"Test","creators":[{"name":"Stapleton, Drake","orcid":"0009-0002-6890-7111"}],"prereserve_doi":true}}
EOF
  normalize_meta_json "$TMP_ST/in.json" "$TMP_ST/out.json" 1
  normalize_meta_json "$TMP_ST/out.json" "$TMP_ST/out2.json" 1
  nm="$(jq -r '.metadata.creators[0].name' "$TMP_ST/out2.json")"
  oc="$(jq -r '.metadata.creators[0].orcid' "$TMP_ST/out2.json")"
  pt="$(jq -r '.metadata.publication_type' "$TMP_ST/out2.json")"
  vr="$(jq -r '.metadata.version' "$TMP_ST/out2.json")"
  pr="$(jq -r '.metadata | has("prereserve_doi")' "$TMP_ST/out2.json")"
  gh_rl="$(jq -r --arg r "$GITHUB_REPO_URL" '[.metadata.related_identifiers[]? | select(.identifier == $r and .relation == "isSupplementedBy")] | length' "$TMP_ST/out2.json")"
  ip_rl="$(jq -r --arg r "$INTERPLANE_REPO_URL" '[.metadata.related_identifiers[]? | select(.identifier == $r and .relation == "isSupplementedBy")] | length' "$TMP_ST/out2.json")"
  [ "$nm" = "Stapleton, M. Drake" ] || { echo "FAIL: bad creator name '$nm'" >&2; exit 1; }
  [ "$oc" = "$ORCID" ] || { echo "FAIL: bad orcid '$oc'" >&2; exit 1; }
  [ "$pt" = "preprint" ] || { echo "FAIL: bad publication_type '$pt'" >&2; exit 1; }
  [ "$vr" = "1.0.0" ] || { echo "FAIL: bad default version '$vr'" >&2; exit 1; }
  [ "$pr" = "false" ] || { echo "FAIL: prereserve_doi not stripped" >&2; exit 1; }
  [ "$gh_rl" -eq 1 ] || { echo "FAIL: GitHub isSupplementedBy count=$gh_rl (expected 1)" >&2; exit 1; }
  [ "$ip_rl" -eq 1 ] || { echo "FAIL: Interplane isSupplementedBy count=$ip_rl (expected 1)" >&2; exit 1; }

  # Test 10: Version bumping, downgrade prevention & draft-status fail-closed negative control
  [ "$(bump_patch_version "1.0.0")" = "1.0.1" ] || { echo "FAIL: bump 1.0.0" >&2; exit 1; }
  [ "$(bump_patch_version "1.1.0")" = "1.1.1" ] || { echo "FAIL: bump 1.1.0" >&2; exit 1; }
  [ "$(bump_patch_version "")" = "1.0.1" ] || { echo "FAIL: bump empty" >&2; exit 1; }
  [ "$(resolve_next_version "1.0.0" "1.0.1")" = "1.0.2" ] || { echo "FAIL: downgrade prevention 1.0.0 vs 1.0.1" >&2; exit 1; }
  [ "$(resolve_next_version "1.0.1" "1.0.1")" = "1.0.2" ] || { echo "FAIL: equal version bump 1.0.1 vs 1.0.1" >&2; exit 1; }
  [ "$(resolve_next_version "1.1.0" "1.0.9")" = "1.1.0" ] || { echo "FAIL: higher version preserve 1.1.0 vs 1.0.9" >&2; exit 1; }
  [ "$(resolve_next_version "1.0.0" "")" = "1.0.1" ] || { echo "FAIL: empty prev version bump" >&2; exit 1; }
  printf '{"deposition_id":"123456","doi":"10.5281/zenodo.123456","status":"published"}\n' > "$TMP_ST/pub.json"
  pid="$(jq -r '.deposition_id // ""' "$TMP_ST/pub.json")"
  [ "$pid" = "123456" ] || { echo "FAIL: bad prev deposition_id '$pid'" >&2; exit 1; }

  # Negative control G: publication.json with status=="draft" MUST fail closed unless --new-concept
  printf '{"deposition_id":"999999","status":"draft"}\n' > "$TMP_ST/draft_pub.json"
  set +e
  sh "$0" --dry-run --zenodo-only --allow-no-om \
    --pdf "$TMP_ST/paper/no_om_paper.pdf" \
    --tex "$TMP_ST/paper/no_om_paper.tex" \
    --capsule "$TMP_ST/paper/no_om_paper.omp" \
    --meta "$TMP_ST/paper/no_om_paper.zenodo.json" \
    --pub-record "$TMP_ST/draft_pub.json" \
    no_om_paper_unique_stem_xyz "$TMP_ST/proofs/DemoLaw.lean" >/dev/null 2>&1
  draft_rc=$?
  set -e
  [ "$draft_rc" -eq 70 ] || { echo "FAIL: negative control G expected rc=70 for status=draft pub record, got $draft_rc" >&2; exit 1; }

  # Negative control H: Zenodo InvenioRDM self-pointing links.latest_draft & links.latest .../versions/latest
  cat > "$TMP_ST/invenio_pub.json" <<'EOF'
{"id":24658916,"conceptrecid":"24658915","state":"done","submitted":true,"links":{"bucket":"https://zenodo.org/api/files/b1","latest":"https://zenodo.org/api/records/24658916/versions/latest","latest_draft":"https://zenodo.org/api/deposit/depositions/24658916"}}
EOF
  self_cand="$(extract_non_self_draft_url "$TMP_ST/invenio_pub.json" "24658916")"
  [ -z "$self_cand" ] || { echo "FAIL: self-pointing InvenioRDM latest_draft was treated as reusable draft ($self_cand)!" >&2; exit 1; }
  if is_unsubmitted_newversion_draft "$TMP_ST/invenio_pub.json" "24658916" "24658915"; then
    echo "FAIL: submitted published record passed is_unsubmitted_newversion_draft!" >&2; exit 1
  fi
  cat > "$TMP_ST/invenio_draft.json" <<'EOF'
{"id":24999999,"conceptrecid":"24658915","state":"unsubmitted","submitted":false,"links":{"bucket":"https://zenodo.org/api/files/b2"}}
EOF
  is_unsubmitted_newversion_draft "$TMP_ST/invenio_draft.json" "24658916" "24658915" || {
    echo "FAIL: valid unsubmitted draft failed is_unsubmitted_newversion_draft!" >&2; exit 1
  }
  if is_unsubmitted_newversion_draft "$TMP_ST/invenio_draft.json" "24658916" "99999999"; then
    echo "FAIL: wrong-concept draft passed is_unsubmitted_newversion_draft!" >&2; exit 1
  fi
  cat > "$TMP_ST/invenio_latest_redirect.json" <<'EOF'
{"id":24663040,"conceptrecid":"24658915"}
EOF
  [ "$(jq -r '.id // ""' "$TMP_ST/invenio_latest_redirect.json")" = "24663040" ] || { echo "FAIL: latest redirect .id parse" >&2; exit 1; }

  # Test 11: Automatic REPRODUCE.md rendering with tricky title chars & SHA256SUMS inclusion
  if [ -f "$ROOT/scripts/REPRODUCE_TEMPLATE.md" ]; then
    render_reproduce_md_from_list "$ROOT/scripts/REPRODUCE_TEMPLATE.md" "$TMP_ST/REPRODUCE.md" "demo_collider" 'Demo & $A/B$ \path | 100%' "abcdef012345" "$FULL_LIST" "$TMP_ST/paper/demo_collider.omp"
    grep -Fq 'Demo & $A/B$ \path | 100%' "$TMP_ST/REPRODUCE.md" || { echo "FAIL: REPRODUCE.md literal title corrupted" >&2; exit 1; }
    grep -Fq 'demo_collider.omp' "$TMP_ST/REPRODUCE.md" || { echo "FAIL: REPRODUCE.md missing primary omp" >&2; exit 1; }
    cp "$FULL_LIST" "$TMP_ST/full_with_repro.txt"
    printf '%s\n' "$TMP_ST/REPRODUCE.md" >> "$TMP_ST/full_with_repro.txt"
    build_and_verify_sums_from_list "$TMP_ST/SHA256SUMS_repro.txt" "$TMP_ST/full_with_repro.txt" 1
    grep -Fq '  REPRODUCE.md' "$TMP_ST/SHA256SUMS_repro.txt" || { echo "FAIL: REPRODUCE.md not in SHA256SUMS.txt" >&2; exit 1; }
  fi

  # Test 12: Pure-OM-2 paper prose hygiene gate (stack-exclusion litany rc=77 + AI dashes rc=78)
  ensure_gatekeeper_bin omsci_paper_lint
  printf '0Exact theorem with zero crossings, zero cycles, zero root multiplicity, $a - b = 0$, \\texttt{--strict}, and 0 sorry.\n' > "$TMP_ST/paper/clean_math.in"
  "$ROOT/build/omsci_paper_lint" < "$TMP_ST/paper/clean_math.in" >/dev/null || { echo "FAIL: clean math paper rejected by omsci_paper_lint" >&2; exit 1; }
  printf '0Zero-CUDA Discrete Blackwell SM120 GDDR7 VIDMEM Engine.\n' > "$TMP_ST/paper/single_cuda.in"
  "$ROOT/build/omsci_paper_lint" < "$TMP_ST/paper/single_cuda.in" >/dev/null || { echo "FAIL: single Zero-CUDA paper rejected by omsci_paper_lint" >&2; exit 1; }
  printf 'Pure Seeded Omega (OM-2, zero CUDA, zero C, zero libc, zero PyTorch, zero Wolfram).\n' > "$TMP_ST/paper/litany_paper.tex"
  set +e
  { printf '0'; cat "$TMP_ST/paper/litany_paper.tex"; } | "$ROOT/build/omsci_paper_lint" >/dev/null 2>&1
  lit_rc=$?
  set -e
  [ "$lit_rc" -eq 77 ] || { echo "FAIL: negative control I1 expected rc=77 for stack litany, got $lit_rc" >&2; exit 1; }
  printf '0Verified with zero Wolfram dependencies.\n' > "$TMP_ST/paper/wolfram_paper.in"
  set +e
  "$ROOT/build/omsci_paper_lint" < "$TMP_ST/paper/wolfram_paper.in" >/dev/null 2>&1
  wolf_rc=$?
  set -e
  [ "$wolf_rc" -eq 77 ] || { echo "FAIL: negative control I2 expected rc=77 for zero Wolfram, got $wolf_rc" >&2; exit 1; }
  set +e
  sh "$0" --dry-run --zenodo-only --allow-no-om \
    --pdf "$TMP_ST/paper/no_om_paper.pdf" \
    --tex "$TMP_ST/paper/litany_paper.tex" \
    --capsule "$TMP_ST/paper/no_om_paper.omp" \
    --meta "$TMP_ST/paper/no_om_paper.zenodo.json" \
    no_om_paper_unique_stem_xyz "$TMP_ST/proofs/DemoLaw.lean" >/dev/null 2>&1
  lit_pub_rc=$?
  set -e
  [ "$lit_pub_rc" -eq 77 ] || { echo "FAIL: negative control I3 expected rc=77 in publish_bundle dry-run for stack litany, got $lit_pub_rc" >&2; exit 1; }
  sh "$0" --dry-run --zenodo-only --allow-no-om --allow-stack-litany \
    --pdf "$TMP_ST/paper/no_om_paper.pdf" \
    --tex "$TMP_ST/paper/litany_paper.tex" \
    --capsule "$TMP_ST/paper/no_om_paper.omp" \
    --meta "$TMP_ST/paper/no_om_paper.zenodo.json" \
    no_om_paper_unique_stem_xyz "$TMP_ST/proofs/DemoLaw.lean" >/dev/null

  # Negative controls J1..J5: AI-slop dashes (UTF-8 em/en dash, LaTeX ---, LaTeX --, spaced prose hyphen) MUST fail closed with rc=78
  for bad_dash in \
    '0Eliminates forgetting---saving 0.27 bpb.\n' \
    '0Eliminates forgetting — saving 0.27 bpb.\n' \
    '0Range 1–5 and 10–20.\n' \
    '0Papers 1--5 and Held--Karp.\n' \
    '0Sloppy prose - like this.\n'; do
    set +e
    printf "$bad_dash" | "$ROOT/build/omsci_paper_lint" >/dev/null 2>&1
    d_rc=$?
    set -e
    [ "$d_rc" -eq 78 ] || { echo "FAIL: negative control J expected rc=78 for '$bad_dash', got $d_rc" >&2; exit 1; }
  done
  printf 'Eliminates forgetting---saving 0.27 bpb.\n' > "$TMP_ST/paper/dash_paper.tex"
  set +e
  sh "$0" --dry-run --zenodo-only --allow-no-om --allow-stack-litany \
    --pdf "$TMP_ST/paper/no_om_paper.pdf" \
    --tex "$TMP_ST/paper/dash_paper.tex" \
    --capsule "$TMP_ST/paper/no_om_paper.omp" \
    --meta "$TMP_ST/paper/no_om_paper.zenodo.json" \
    no_om_paper_unique_stem_xyz "$TMP_ST/proofs/DemoLaw.lean" >/dev/null 2>&1
  d_pub_rc=$?
  set -e
  [ "$d_pub_rc" -eq 78 ] || { echo "FAIL: negative control J6 expected rc=78 in publish_bundle dry-run for AI dash even with --allow-stack-litany, got $d_pub_rc" >&2; exit 1; }

  echo "PUBLISH_BUNDLE_SELFTEST: PASS (6/6 .om discovery incl LaTeX/prelude/capsule, 10/10+REPRODUCE.md per-record SHA256SUMS, 17/17 negative controls incl InvenioRDM latest_draft/latest + omsci_paper_lint stack-litany rc=77 & AI-dash rc=78, M.Drake+ORCID+preprint+GitHub+Interplane, semver no-downgrade, draft fail-closed)"
  exit 0
fi

STEM="${1:-}"
LEAN_FILE="${2:-}"
SLUG="${3:-unused}"

if [ -z "$STEM" ] || [ -z "$LEAN_FILE" ]; then
  echo "Usage: $0 [--self-test] [--dry-run] [--zenodo-only | --alphaxiv-only] [--sandbox | --draft] [--new-concept] [--parent-id <id>] [--resume-first-draft <id>] [--allow-no-om] [--attach <f>]... <stem> <lean_file> [alphaxiv_slug]" >&2
  exit 2
fi

# Strip accidental leading YYMM. prefix (alphaXiv prepends YYMM. automatically)
SLUG="${SLUG#2611.}"

CAPSULE="${CAPSULE_OVERRIDE:-$ROOT/paper/$STEM.omp}"
META_JSON="${META_OVERRIDE:-$ROOT/paper/$STEM.zenodo.json}"
PDF_FILE="${PDF_OVERRIDE:-$ROOT/paper/$STEM.pdf}"
TEX_FILE="${TEX_OVERRIDE:-$ROOT/paper/$STEM.tex}"
PUB_RECORD="${PUB_RECORD_OVERRIDE:-$ROOT/paper/$STEM.publication.json}"

if [ -f "$LEAN_FILE" ]; then
  LEAN_PATH="$LEAN_FILE"
else
  LEAN_PATH="$ROOT/proofs/$LEAN_FILE"
fi

for f in "$CAPSULE" "$META_JSON" "$PDF_FILE" "$TEX_FILE" "$LEAN_PATH"; do
  if [ ! -f "$f" ]; then
    echo "FAIL: missing required artifact: $f" >&2
    exit 1
  fi
done

# Fail-closed pure-OM-2 prose hygiene gate:
#   rc=77: unrelated stack-exclusion litany (bypassable via --allow-stack-litany ONLY for papers about Omega/dependency removal)
#   rc=78: AI-slop dashes (UTF-8 em/en dashes, LaTeX ---/--, spaced prose hyphens; always enforced)
ensure_gatekeeper_bin omsci_paper_lint
LINT_MODE="0"
[ "$ALLOW_STACK_LITANY" = "1" ] && LINT_MODE="1"
set +e
LINT_OUT="$({ printf '%s' "$LINT_MODE"; cat "$TEX_FILE"; printf '\n'; cat "$META_JSON"; } | "$ROOT/build/omsci_paper_lint" 2>&1)"
LINT_RC=$?
set -e
if [ "$LINT_RC" -ne 0 ]; then
  echo "FAIL: $LINT_OUT" >&2
  if [ "$LINT_RC" -eq 77 ]; then
    echo "FAIL: paper prose/metadata contains unrelated tool-exclusion boilerplate (not relevant to math/science). Remove it, or pass --allow-stack-litany ONLY if this paper is literally about Omega itself or removing those dependencies." >&2
  elif [ "$LINT_RC" -eq 78 ]; then
    echo "FAIL: paper prose/metadata contains AI-slop dashes (em-dash, en-dash, or spaced prose hyphen). Rewrite using commas, colons, parentheses, or short sentences." >&2
  fi
  exit "$LINT_RC"
fi

TMP_PUB="$(mktemp -d)"
SUMS_FILE="$TMP_PUB/SHA256SUMS.txt"
ATTACH_LIST="$TMP_PUB/attach_files.txt"
OM_DISCOVERED="$TMP_PUB/om_discovered.txt"
: > "$ATTACH_LIST"

for f in "$PDF_FILE" "$TEX_FILE" "$CAPSULE" "$LEAN_PATH"; do
  printf '%s\n' "$f" >> "$ATTACH_LIST"
done

# Auto-discover all .om files (LaTeX-cited + producer/publisher + OMSC01 capsule match + local includes)
discover_om_files "$TEX_FILE" "$ROOT" "$STEM" "$CAPSULE" > "$OM_DISCOVERED"
cat "$OM_DISCOVERED" >> "$ATTACH_LIST"

while IFS= read -r ef; do
  [ -n "$ef" ] || continue
  if [ -f "$ef" ]; then
    printf '%s\n' "$ef" >> "$ATTACH_LIST"
  elif [ -f "$ROOT/$ef" ]; then
    printf '%s\n' "$ROOT/$ef" >> "$ATTACH_LIST"
  else
    echo "FAIL: --attach file not found: $ef" >&2
    exit 73
  fi
done < "$EXTRA_ATTACH_FILE"

LC_ALL=C sort -u "$ATTACH_LIST" > "$ATTACH_LIST.u"
mv -f "$ATTACH_LIST.u" "$ATTACH_LIST"

# Fail closed if an OMSC01 paper has 0 .om files unless --allow-no-om is explicitly passed
OM_COUNT="$(grep -c '\.om$' "$ATTACH_LIST" 2>/dev/null || true)"
IS_OMSC01="0"
if grep -q '\.omp$' "$ATTACH_LIST" 2>/dev/null; then
  IS_OMSC01="1"
fi
if [ "$IS_OMSC01" = "1" ] && [ "$OM_COUNT" -eq 0 ] && [ "$ALLOW_NO_OM" != "1" ]; then
  echo "FAIL: OMSC01 paper '$STEM' has 0 discovered/attached .om source files (pass --attach <file.om> or explicit --allow-no-om)" >&2
  exit 74
fi

# Auto-generate per-record REPRODUCE.md for OMSC01 uploads (unless caller explicitly attached one)
REPRO_TPL="$ROOT/scripts/REPRODUCE_TEMPLATE.md"
if [ "$IS_OMSC01" = "1" ] && [ -f "$REPRO_TPL" ] && ! grep -Eq '(^|/)REPRODUCE\.md$' "$ATTACH_LIST" 2>/dev/null; then
  REPRO_TITLE="$(jq -r '.metadata.title // ""' "$META_JSON" 2>/dev/null || true)"
  REPRO_REV="$(git -C "$ROOT" rev-parse --short=12 HEAD 2>/dev/null || printf 'HEAD')"
  REPRO_LABEL="$STEM"
  if [ -f "$PUB_RECORD" ]; then
    prev_lbl="$(jq -r '.deposition_id // ""' "$PUB_RECORD" 2>/dev/null | tr -d ' \t\r\n' || true)"
    [ -n "$prev_lbl" ] && REPRO_LABEL="$STEM (concept/parent $prev_lbl)"
  fi
  render_reproduce_md_from_list "$REPRO_TPL" "$TMP_PUB/REPRODUCE.md" "$REPRO_LABEL" "$REPRO_TITLE" "$REPRO_REV" "$ATTACH_LIST" "$CAPSULE"
  printf '%s\n' "$TMP_PUB/REPRODUCE.md" >> "$ATTACH_LIST"
  LC_ALL=C sort -u "$ATTACH_LIST" > "$ATTACH_LIST.u"
  mv -f "$ATTACH_LIST.u" "$ATTACH_LIST"
fi

# Build & fail-closed verify 100% per-record SHA256SUMS.txt (covering REPRODUCE.md, .pdf, .tex, .omp, .lean, all .om, --attach)
build_and_verify_sums_from_list "$SUMS_FILE" "$ATTACH_LIST" 1

# Determine prior Zenodo deposition ID for automatic actions/newversion
PREV_ID=""
if [ "$NEW_CONCEPT" = "0" ]; then
  if [ -n "$PARENT_ID_OVERRIDE" ]; then
    PREV_ID="$PARENT_ID_OVERRIDE"
  elif [ -f "$PUB_RECORD" ]; then
    PREV_STATUS="$(jq -r '.status // ""' "$PUB_RECORD" 2>/dev/null | tr -d ' \t\r\n' || true)"
    PREV_CAND="$(jq -r '.deposition_id // ""' "$PUB_RECORD" 2>/dev/null | tr -d ' \t\r\n' || true)"
    if [ "$PREV_STATUS" = "draft" ] && [ "$SANDBOX_MODE" = "0" ] && [ "$DRAFT_ONLY" = "0" ]; then
      echo "FAIL: $PUB_RECORD has status='draft' (id=$PREV_CAND); refusing to silently mint a duplicate Concept DOI (finish/discard draft or pass --new-concept explicitly)." >&2
      exit 70
    fi
    if [ -n "$PREV_CAND" ] && [ "$PREV_STATUS" != "draft" ]; then
      PREV_ID="$PREV_CAND"
    fi
  fi
fi

if [ -n "$RESUME_FIRST" ]; then
  if [ "$ZENODO_ONLY" != 1 ] || [ "$DRAFT_ONLY" != 0 ] || [ "$NEW_CONCEPT" != 0 ] ||
      [ -n "$PREV_ID" ] || [ -e "$PUB_RECORD" ]; then
    echo "FAIL: resume requires --zenodo-only, an interrupted first deposition and no local receipt" >&2
    exit 64
  fi
fi

# Dry-run exits cleanly after verifying all local artifacts, .om files, SHA256SUMS.txt, metadata, and OM-2 gatekeeper
if [ "$DRY_RUN" = "1" ]; then
  strip_flag=0
  [ -n "$PREV_ID" ] && strip_flag=1
  normalize_meta_json "$META_JSON" "$TMP_PUB/meta_norm.json" "$strip_flag"
  file_cnt="$(wc -l < "$ATTACH_LIST" | tr -d ' ')"
  ensure_gatekeeper_bin omsci_zenodo
  if [ -x "$ROOT/build/omsci_zenodo" ]; then
    if [ "$SANDBOX_MODE" = "1" ]; then
      gk_mode="SBOX0"
    elif [ "$DRAFT_ONLY" = "1" ]; then
      gk_mode="DRFT0"
    else
      gk_mode="LIVE1"
    fi
    ZEN_AUTH="$({ printf '%s' "$gk_mode"; cat "$CAPSULE"; } | "$ROOT/build/omsci_zenodo")"
    echo "$ZEN_AUTH"
  fi
  echo "PUBLISH_BUNDLE_DRY_RUN: PASS stem=$STEM files=$file_cnt om_files=$OM_COUNT sums_verified=1 newversion_parent=${PREV_ID:-none} sandbox=$SANDBOX_MODE draft=$DRAFT_ONLY"
  exit 0
fi

# 1. Fail-closed pure-OM-2 gatekeepers (auto-compile if missing/stale)
ensure_gatekeeper_bin omsci_zenodo
if [ "$SANDBOX_MODE" = "1" ]; then
  ZEN_GK_CMD="SBOX0"
elif [ "$DRAFT_ONLY" = "1" ]; then
  ZEN_GK_CMD="DRFT0"
else
  ZEN_GK_CMD="LIVE1"
fi
ZEN_AUTH="$({ printf '%s' "$ZEN_GK_CMD"; cat "$CAPSULE"; } | "$ROOT/build/omsci_zenodo")"
ZEN_EP="$(printf '%s\n' "$ZEN_AUTH" | sed -n 's/^ENDPOINT=//p')"
ZEN_ACTION="$(printf '%s\n' "$ZEN_AUTH" | sed -n 's/^ACTION=//p')"

if [ "$ZENODO_ONLY" = "0" ]; then
  ensure_gatekeeper_bin omsci_alphaxiv
  AX_AUTH="$({ printf 'PUBX1'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
  DISC_AUTH="$({ printf 'DISC1'; cat "$CAPSULE"; } | "$ROOT/build/omsci_alphaxiv")"
  AX_EP="$(printf '%s\n' "$AX_AUTH" | sed -n 's/^ENDPOINT=//p')"
  SUB_EP="$(printf '%s\n' "$DISC_AUTH" | sed -n 's/^ENDPOINT=//p')"
  AI_DISC="$(printf '%s\n' "$AX_AUTH" | sed -n 's/^AI_DISCLOSURE=//p')"
fi

# 2. Fetch tokens from env, ~/.config/zenodo/token (0600), local atlas-vault, or Spark Atlas Vault (never echo tokens)
ZEN_TOKEN="${ZENODO_TOKEN:-}"
if [ "$ALPHAXIV_ONLY" = "0" ] && [ -z "$ZEN_TOKEN" ] && [ -f "$HOME/.config/zenodo/token" ]; then
  PERM="$(stat -f '%Lp' "$HOME/.config/zenodo/token" 2>/dev/null || stat -c '%a' "$HOME/.config/zenodo/token" 2>/dev/null || echo '999')"
  if [ "$PERM" = "600" ]; then
    ZEN_TOKEN="$(tr -d ' \t\r\n' < "$HOME/.config/zenodo/token")"
  fi
fi
if [ "$ALPHAXIV_ONLY" = "0" ] && [ -z "$ZEN_TOKEN" ] && command -v atlas-vault >/dev/null 2>&1; then
  ZEN_TOKEN="$(atlas-vault get ZENODO_TOKEN 2>/dev/null | tr -d ' \t\r\n' || true)"
fi
SPARK_HOST=""
if [ "$ALPHAXIV_ONLY" = "0" ] && [ -z "$ZEN_TOKEN" ]; then
  SPARK_HOST="$(resolve_spark_host)"
  if [ -n "$SPARK_HOST" ]; then
    ZEN_TOKEN="$(ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes "$SPARK_HOST" '~/.local/bin/atlas-vault get ZENODO_TOKEN 2>/dev/null || cat ~/.config/zenodo/token 2>/dev/null' 2>/dev/null | tr -d ' \t\r\n' || true)"
  fi
fi

AX_KEY="${ALPHAXIV_API_KEY:-}"
if [ "$ZENODO_ONLY" = "0" ] && [ -z "$AX_KEY" ] && command -v atlas-vault >/dev/null 2>&1; then
  AX_KEY="$(atlas-vault get ALPHAXIV_API_KEY 2>/dev/null | tr -d ' \t\r\n' || true)"
fi
if [ "$ZENODO_ONLY" = "0" ] && [ -z "$AX_KEY" ]; then
  if [ -z "$SPARK_HOST" ]; then
    SPARK_HOST="$(resolve_spark_host)"
  fi
  if [ -n "$SPARK_HOST" ]; then
    AX_KEY="$(ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes "$SPARK_HOST" '~/.local/bin/atlas-vault get ALPHAXIV_API_KEY' 2>/dev/null | tr -d ' \t\r\n' || true)"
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

# 3. Zenodo: create newversion (when prior receipt/parent exists) or new deposit, upload per-record files, verify, publish
if [ "$ALPHAXIV_ONLY" = "0" ]; then
  ZEN_CFG="$TMP_PUB/zen_curl.cfg"
  (umask 077; printf 'header = "Authorization: Bearer %s"\n' "$ZEN_TOKEN" > "$ZEN_CFG")

  PREV_CONCEPT_ID=""
  if [ -n "$RESUME_FIRST" ]; then
    DEP_ID="$RESUME_FIRST"
    normalize_meta_json "$META_JSON" "$TMP_PUB/meta_norm.json" 0
    d_code="$(zen_api_req "$ZEN_CFG" GET "$ZEN_EP/$DEP_ID" "$TMP_PUB/dep.json")"
    if [ "$d_code" != 200 ] || ! check_first_draft "$TMP_PUB/dep.json" "$DEP_ID" "$TMP_PUB/meta_norm.json"; then
      echo "FAIL: resume id, state, reserved DOI, bucket or article mismatch" >&2
      exit 70
    fi
    BUCKET="$(jq -r '.links.bucket' "$TMP_PUB/dep.json")"
    jq -e '.files | select(type=="array")' "$TMP_PUB/dep.json" > "$TMP_PUB/existing.json"
    echo "[$STEM] Resuming verified Zenodo draft id=$DEP_ID"
  elif [ -n "$PREV_ID" ] && [ "$SANDBOX_MODE" = "0" ]; then
    # Probe parent first: resolve latest published version via GET -L links.latest, and only reuse a genuine unsubmitted draft
    echo "[$STEM] Probing previous Zenodo deposition id=$PREV_ID ..."
    probe_code="$(zen_api_req "$ZEN_CFG" GET "$ZEN_EP/$PREV_ID" "$TMP_PUB/prev_probe.json")"
    [ "$probe_code" = "200" ] || { echo "FAIL: GET previous deposition $PREV_ID returned HTTP $probe_code" >&2; exit 70; }
    PREV_CONCEPT_ID="$(jq -r '(.conceptrecid // "") | tostring' "$TMP_PUB/prev_probe.json")"
    LATEST_URL="$(jq -r '.links.latest // ""' "$TMP_PUB/prev_probe.json")"
    if [ -n "$LATEST_URL" ]; then
      l_code="$(zen_api_req "$ZEN_CFG" GET "$LATEST_URL" "$TMP_PUB/latest_rec.json")"
      if [ "$l_code" = "200" ]; then
        LATEST_ID="$(jq -r '(.id // "") | tostring' "$TMP_PUB/latest_rec.json")"
        if [ -n "$LATEST_ID" ] && [ "$LATEST_ID" != "$PREV_ID" ]; then
          echo "[$STEM] Advancing stale parent id=$PREV_ID -> latest version id=$LATEST_ID (concept=$PREV_CONCEPT_ID)"
          PREV_ID="$LATEST_ID"
          probe2_code="$(zen_api_req "$ZEN_CFG" GET "$ZEN_EP/$PREV_ID" "$TMP_PUB/prev_probe.json")"
          [ "$probe2_code" = "200" ] || { echo "FAIL: GET latest parent $PREV_ID returned HTTP $probe2_code" >&2; exit 70; }
        fi
      fi
    fi
    PREV_VER="$(jq -r '.metadata.version // ""' "$TMP_PUB/prev_probe.json")"

    # Only reuse existing draft if non-self AND genuinely unsubmitted (.submitted == false)
    REUSED_DRAFT="0"
    CAND_DRAFT_URL="$(extract_non_self_draft_url "$TMP_PUB/prev_probe.json" "$PREV_ID")"
    if [ -n "$CAND_DRAFT_URL" ]; then
      cd_code="$(zen_api_req "$ZEN_CFG" GET "$CAND_DRAFT_URL" "$TMP_PUB/dep.json")"
      if [ "$cd_code" = "200" ] && is_unsubmitted_newversion_draft "$TMP_PUB/dep.json" "$PREV_ID" "$PREV_CONCEPT_ID"; then
        REUSED_DRAFT="1"
        echo "[$STEM] Reusing existing unsubmitted Zenodo draft for concept=$PREV_CONCEPT_ID ..."
      fi
    fi

    if [ "$REUSED_DRAFT" = "0" ]; then
      echo "[$STEM] Creating Zenodo new version from latest deposition id=$PREV_ID ..."
      nv_code="$(zen_api_req "$ZEN_CFG" POST "$ZEN_EP/$PREV_ID/actions/newversion" "$TMP_PUB/nv.json")"
      if [ "$nv_code" = "200" ] || [ "$nv_code" = "201" ] || [ "$nv_code" = "202" ]; then
        DRAFT_URL="$(extract_non_self_draft_url "$TMP_PUB/nv.json" "$PREV_ID")"
        [ -n "$PREV_CONCEPT_ID" ] || PREV_CONCEPT_ID="$(jq -r '(.conceptrecid // "") | tostring' "$TMP_PUB/nv.json")"
        if [ -z "$DRAFT_URL" ]; then
          echo "FAIL: actions/newversion did not return a non-self latest_draft URL" >&2
          exit 70
        fi
        d_code="$(zen_api_req "$ZEN_CFG" GET "$DRAFT_URL" "$TMP_PUB/dep.json")"
        [ "$d_code" = "200" ] || { echo "FAIL: GET latest_draft returned HTTP $d_code" >&2; exit 70; }
      else
        # Fallback: recover an interrupted unsubmitted draft for this concept from draft depositions list
        dl_code="$(zen_api_req "$ZEN_CFG" GET "${ZEN_EP}?status=draft&size=50" "$TMP_PUB/drafts_list.json")"
        REC_DRAFT_URL=""
        if [ "$dl_code" = "200" ]; then
          REC_DRAFT_URL="$(jq -r --arg cid "$PREV_CONCEPT_ID" --arg pid "$PREV_ID" \
            '[.[] | select(((.conceptrecid // "") | tostring) == $cid and (.submitted == false) and (((.id // "") | tostring) != $pid))] | .[0].links.self // ""' \
            "$TMP_PUB/drafts_list.json" 2>/dev/null || true)"
        fi
        if [ -n "$REC_DRAFT_URL" ]; then
          d_code="$(zen_api_req "$ZEN_CFG" GET "$REC_DRAFT_URL" "$TMP_PUB/dep.json")"
          [ "$d_code" = "200" ] || { echo "FAIL: GET recovered draft returned HTTP $d_code" >&2; exit 70; }
          echo "[$STEM] Recovered existing unsubmitted draft from drafts list for concept=$PREV_CONCEPT_ID"
        else
          echo "FAIL: actions/newversion on $PREV_ID returned HTTP $nv_code and no unsubmitted draft found for concept=$PREV_CONCEPT_ID" >&2
          exit 70
        fi
      fi
    fi

    # HARD PRE-MUTATION SAFETY ASSERTION: refuse to touch anything unless .submitted == false & same concept & id != parent
    if ! is_unsubmitted_newversion_draft "$TMP_PUB/dep.json" "$PREV_ID" "$PREV_CONCEPT_ID"; then
      echo "FAIL: target deposition is NOT an unsubmitted newversion draft (refusing to mutate published record!)" >&2
      exit 70
    fi
    DEP_ID="$(jq -r '(.id // "") | tostring' "$TMP_PUB/dep.json")"
    BUCKET="$(jq -r '.links.bucket // ""' "$TMP_PUB/dep.json")"
    [ -n "$PREV_VER" ] || PREV_VER="$(jq -r '.metadata.version // ""' "$TMP_PUB/dep.json")"
    [ -n "$PREV_CONCEPT_ID" ] || PREV_CONCEPT_ID="$(jq -r '(.conceptrecid // "") | tostring' "$TMP_PUB/dep.json")"
    echo "[$STEM] Zenodo newversion draft id=$DEP_ID concept=$PREV_CONCEPT_ID (prev_version=$PREV_VER)"

    # Delete stale copied files from the newversion draft before uploading the clean verified set
    f_code="$(zen_api_req "$ZEN_CFG" GET "$ZEN_EP/$DEP_ID/files" "$TMP_PUB/draft_files.json")"
    [ "$f_code" = "200" ] || { echo "FAIL: GET draft files returned HTTP $f_code" >&2; exit 70; }
    for fid in $(jq -r '.[].id // empty' "$TMP_PUB/draft_files.json"); do
      del_code="$(zen_api_req "$ZEN_CFG" DELETE "$ZEN_EP/$DEP_ID/files/$fid" "$TMP_PUB/del.json")"
      if [ "$del_code" != "200" ] && [ "$del_code" != "204" ]; then
        echo "FAIL: DELETE draft file $fid returned HTTP $del_code" >&2
        exit 70
      fi
    done

    normalize_meta_json "$META_JSON" "$TMP_PUB/meta_norm.json" 1
    CUR_VER="$(jq -r '.metadata.version // "1.0.0"' "$TMP_PUB/meta_norm.json")"
    NEW_VER="$(resolve_next_version "$CUR_VER" "$PREV_VER")"
    if [ "$NEW_VER" != "$CUR_VER" ]; then
      jq --arg v "$NEW_VER" '.metadata.version = $v' "$TMP_PUB/meta_norm.json" > "$TMP_PUB/meta_bumped.json"
      mv -f "$TMP_PUB/meta_bumped.json" "$TMP_PUB/meta_norm.json"
      echo "[$STEM] Auto-bumped version: prev=${PREV_VER:-none} local=$CUR_VER -> $NEW_VER"
    fi
    put_code="$(zen_api_req "$ZEN_CFG" PUT "$ZEN_EP/$DEP_ID" "$TMP_PUB/put.json" "$TMP_PUB/meta_norm.json" "application/json")"
    if [ "$put_code" != "200" ] && [ "$put_code" != "201" ]; then
      echo "FAIL: PUT normalized metadata on draft $DEP_ID returned HTTP $put_code" >&2
      exit 70
    fi
  else
    normalize_meta_json "$META_JSON" "$TMP_PUB/meta_norm.json" 0
    if [ "$NEW_CONCEPT" = 0 ] && [ "$SANDBOX_MODE" = 0 ] && [ "$DRAFT_ONLY" = 0 ]; then
      phrase="$(jq -er '.metadata.title | @json' "$TMP_PUB/meta_norm.json")"
      query="$(uri_encode "title:$phrase")"
      search_code="$(zen_api_req "$ZEN_CFG" GET "$ZEN_EP?q=$query&size=100" "$TMP_PUB/first_search.json")"
      if [ "$search_code" != 200 ] || [ "$(check_first_title "$TMP_PUB/first_search.json" "$TMP_PUB/meta_norm.json")" != clear ]; then
        echo "FAIL: first publication title is in use or account search failed (HTTP $search_code). Check the existing draft or record before retrying." >&2
        exit 70
      fi
      echo "[$STEM] No matching title in the publishing account."
    fi
    echo "[$STEM] Creating new Zenodo deposit at $ZEN_EP ..."
    c_code="$(zen_api_req "$ZEN_CFG" POST "$ZEN_EP" "$TMP_PUB/dep.json" "$TMP_PUB/meta_norm.json" "application/json")"
    if [ "$c_code" != "200" ] && [ "$c_code" != "201" ]; then
      echo "FAIL: POST new Zenodo deposit returned HTTP $c_code" >&2
      exit 70
    fi
    DEP_ID="$(jq -r '.id // ""' "$TMP_PUB/dep.json")"
    BUCKET="$(jq -r '.links.bucket // ""' "$TMP_PUB/dep.json")"
    if [ -z "$DEP_ID" ] || [ -z "$BUCKET" ]; then
      echo "FAIL: could not parse Zenodo deposition id or bucket" >&2
      exit 70
    fi
    echo "[$STEM] Zenodo deposit id=$DEP_ID"
  fi

  # Upload every verified non-manifest file + per-record SHA256SUMS.txt
  UPLOAD_ALL="$TMP_PUB/upload_all.txt"
  cat "$ATTACH_LIST" > "$UPLOAD_ALL"
  printf '%s\n' "$SUMS_FILE" >> "$UPLOAD_ALL"
  if [ -n "$RESUME_FIRST" ]; then
    : > "$TMP_PUB/present"
    while IFS= read -r f; do
      if jq -e --arg name "$(basename "$f")" 'any(.filename==$name)' "$TMP_PUB/existing.json" >/dev/null; then
        printf '%s\n' "$f" >> "$TMP_PUB/present"
      fi
    done < "$UPLOAD_ALL"
    if [ "$(wc -l < "$TMP_PUB/present")" -ne "$(jq length "$TMP_PUB/existing.json")" ]; then
      echo "FAIL: unexpected or duplicate file in recovery draft" >&2; exit 72
    fi
    verify_zenodo_transfers "$TMP_PUB/existing.json" "$TMP_PUB/present"
  fi
  while IFS= read -r f; do
    [ -n "$f" ] || continue
    if [ -n "$RESUME_FIRST" ] && grep -Fxq -- "$f" "$TMP_PUB/present"; then continue; fi
    bn="$(basename "$f")"
    enc_bn="$(uri_encode "$bn")"
    echo "[$STEM] Uploading $bn to Zenodo..."
    u_code="$(zen_api_req "$ZEN_CFG" PUT "$BUCKET/$enc_bn" "$TMP_PUB/up.json" "$f" "application/octet-stream")"
    if [ "$u_code" != "200" ] && [ "$u_code" != "201" ]; then
      echo "FAIL: upload of $bn returned HTTP $u_code" >&2
      exit 70
    fi
  done < "$UPLOAD_ALL"

  # Fail-closed pre-publish check: verify live draft file list matches expected filenames 100%
  vf_code="$(zen_api_req "$ZEN_CFG" GET "$ZEN_EP/$DEP_ID/files" "$TMP_PUB/verify_files.json")"
  [ "$vf_code" = "200" ] || { echo "FAIL: pre-publish GET draft files returned HTTP $vf_code" >&2; exit 70; }
  jq -r '.[].filename // empty' "$TMP_PUB/verify_files.json" | LC_ALL=C sort > "$TMP_PUB/remote_bns.txt"
  while IFS= read -r f; do
    [ -n "$f" ] && basename "$f"
  done < "$UPLOAD_ALL" | LC_ALL=C sort > "$TMP_PUB/local_bns.txt"
  if ! cmp -s "$TMP_PUB/remote_bns.txt" "$TMP_PUB/local_bns.txt"; then
    echo "FAIL: pre-publish Zenodo draft file list mismatch!" >&2
    diff -u "$TMP_PUB/local_bns.txt" "$TMP_PUB/remote_bns.txt" >&2 || true
    exit 72
  fi

  verify_zenodo_transfers "$TMP_PUB/verify_files.json" "$UPLOAD_ALL"
  (verify_sums_manifest "$SUMS_FILE" "$ATTACH_LIST" 1)
  echo "[$STEM] Zenodo draft file sizes, transport checksums and local SHA-256 manifest verified"

  if [ "$DRAFT_ONLY" = "1" ] || [ "$ZEN_ACTION" != "MINT_LIVE_DOI" ]; then
    PRE_DOI="$(jq -r '.metadata.prereserve_doi.doi // ""' "$TMP_PUB/dep.json")"
    printf '{\n  "deposition_id": "%s",\n  "prereserved_doi": "%s",\n  "status": "draft"\n}\n' "$DEP_ID" "$PRE_DOI" > "$PUB_RECORD"
    echo "[$STEM] ZENODO DRAFT VERIFIED: id=$DEP_ID prereserved_doi=$PRE_DOI"
    exit 0
  fi

  echo "[$STEM] Publishing Zenodo deposit $DEP_ID ..."
  p_code="$(zen_api_req "$ZEN_CFG" POST "$ZEN_EP/$DEP_ID/actions/publish" "$TMP_PUB/pub.json")"
  if [ "$p_code" != "200" ] && [ "$p_code" != "201" ] && [ "$p_code" != "202" ]; then
    echo "FAIL: Zenodo publish returned HTTP $p_code" >&2
    exit 70
  fi
  LIVE_DOI="$(jq -r '.doi // ""' "$TMP_PUB/pub.json")"
  NEW_CONCEPT_ID="$(jq -r '.conceptrecid // ""' "$TMP_PUB/pub.json")"
  NEW_CONCEPT_DOI="$(jq -r '.conceptdoi // ""' "$TMP_PUB/pub.json")"
  if [ -n "$PREV_CONCEPT_ID" ] && [ -n "$NEW_CONCEPT_ID" ] && [ "$NEW_CONCEPT_ID" != "$PREV_CONCEPT_ID" ]; then
    echo "FAIL: Concept ID split detected! prev=$PREV_CONCEPT_ID new=$NEW_CONCEPT_ID" >&2
    exit 70
  fi
  if [ -z "$LIVE_DOI" ]; then
    LIVE_DOI="10.5281/zenodo.$DEP_ID"
  fi
  ZEN_URL="https://zenodo.org/records/$DEP_ID"
  # Write publication receipt atomically BEFORE live HTTP 200 propagation check so a transient
  # Zenodo CDN/502 hiccup can never lose the minted deposition_id and cause a duplicate Concept DOI.
  printf '{\n  "deposition_id": "%s",\n  "conceptrecid": "%s",\n  "conceptdoi": "%s",\n  "doi": "%s",\n  "url": "%s",\n  "status": "published"\n}\n' \
    "$DEP_ID" "$NEW_CONCEPT_ID" "$NEW_CONCEPT_DOI" "$LIVE_DOI" "$ZEN_URL" > "$PUB_RECORD.tmp.$$"
  mv -f "$PUB_RECORD.tmp.$$" "$PUB_RECORD"
  # Verify HTTP 200 on the live Zenodo record with retry backoff (handles CDN propagation lag)
  zen_ok=0
  zen_try=0
  zen_http="000"
  while [ "$zen_try" -lt 6 ]; do
    zen_http="$(curl -sSL -o /dev/null -w '%{http_code}' --connect-timeout 15 --max-time 30 "$ZEN_URL" 2>/dev/null || echo 000)"
    if [ "$zen_http" = "200" ]; then
      zen_ok=1
      break
    fi
    zen_try=$((zen_try + 1))
    echo "WARN: $ZEN_URL returned HTTP $zen_http (attempt $zen_try/6); waiting $((zen_try * 2))s..." >&2
    sleep $((zen_try * 2))
  done
  if [ "$zen_ok" -ne 1 ]; then
    echo "FAIL: Zenodo record $ZEN_URL did not return HTTP 200 after retries (last=$zen_http; receipt already persisted to $PUB_RECORD)" >&2
    exit 70
  fi
  echo "HTTP/2 200 ($ZEN_URL)"
  echo "[$STEM] ZENODO PUBLISHED: $LIVE_DOI (concept=$NEW_CONCEPT_ID, $ZEN_URL)"
fi

if [ "$ZENODO_ONLY" = "1" ]; then
  exit 0
fi

# Helper: auto-discard any stale/in-progress alphaXiv draft via pure-OM-2 DISC1 authorized endpoint
discard_stale_draft() {
  AX_CFG="$TMP_PUB/ax_curl.cfg"
  (umask 077; printf 'header = "Authorization: Bearer %s"\n' "$AX_KEY" > "$AX_CFG")
  CUR_JSON="$(curl -fsS -K "$AX_CFG" "$SUB_EP/current" 2>/dev/null || true)"
  STALE_ID="$(printf '%s' "$CUR_JSON" | grep -o '"id": *"[^"]*"' | head -n 1 | sed 's/.*"id": *"\([^"]*\)".*/\1/' || true)"
  if [ -n "$STALE_ID" ]; then
    DEL_TOKEN="${ALPHAXIV_OAUTH_TOKEN:-$AX_KEY}"
    AX_DEL_CFG="$TMP_PUB/ax_del_curl.cfg"
    (umask 077; printf 'header = "Authorization: Bearer %s"\n' "$DEL_TOKEN" > "$AX_DEL_CFG")
    TMP_DEL="$(mktemp)"
    HTTP_CODE="$(curl -sS -K "$AX_DEL_CFG" -o "$TMP_DEL" -w '%{http_code}' -X DELETE "$SUB_EP/$STALE_ID")"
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

AX_CFG="$TMP_PUB/ax_curl.cfg"
(umask 077; printf 'header = "Authorization: Bearer %s"\n' "$AX_KEY" > "$AX_CFG")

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
AX_RESP="$(curl -fsS -K "$AX_CFG" -X POST "$AX_EP" \
  -H "Content-Type: application/json" \
  -H "Accept: application/json, text/event-stream" \
  -d "$PAYLOAD" | sed -n 's/^data: //p')"

# If a slug collision or race left a draft in progress, auto-discard and retry once with default title slug
if printf '%s' "$AX_RESP" | grep -q '"isError":true'; then
  echo "[$STEM] alphaXiv returned error: $AX_RESP — discarding draft and retrying with default slug..."
  discard_stale_draft
  PAYLOAD_RETRY="$(printf '{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"publish_paper","arguments":{"pdf_id":"%s","authors":["M. Drake Stapleton"],"ai_disclosure":%s}}}' "$PDF_ID" "$AI_DISC")"
  AX_RESP="$(curl -fsS -K "$AX_CFG" -X POST "$AX_EP" \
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
