#!/bin/sh
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# scripts/zenodo_audit.sh -- Authenticated read-only audit of all live Zenodo records under ORCID 0009-0002-6890-7111
# Usage: sh scripts/zenodo_audit.sh [output_csv_path]
# Strictly READ-ONLY against Zenodo (HTTP GET only). Never prints or logs ZENODO_TOKEN.
set -eu

OUT_CSV="${1:-receipts/zenodo_111_audit.csv}"
ORCID="0009-0002-6890-7111"
CLEANUP_SCRIPT="scripts/zenodo_metadata_cleanup.sh"
mkdir -p "$(dirname "$OUT_CSV")"

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

fetch_token_from_spark() {
  _cmd='~/.local/bin/atlas-vault get ZENODO_TOKEN 2>/dev/null || cat ~/.config/zenodo/token 2>/dev/null'
  _t=""
  # 1. Preferred: reuse existing ControlMaster socket for `spark` (inherits User + IdentityFile)
  _t="$(ssh -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes \
    spark "$_cmd" 2>/dev/null | tr -d ' \t\r\n' || true)"
  if [ -n "$_t" ]; then
    printf '%s' "$_t"
    return 0
  fi
  # 2. Fallback: explicit LAN IP inheriting `spark` IdentityFile/User
  _t="$(ssh -o ControlPath=none -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes \
    -o HostName=192.168.1.108 spark "$_cmd" 2>/dev/null | tr -d ' \t\r\n' || true)"
  if [ -n "$_t" ]; then
    printf '%s' "$_t"
    return 0
  fi
  # 3. Fallback: explicit Tailscale IP inheriting `spark` IdentityFile/User
  _t="$(ssh -o ControlPath=none -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes \
    -o HostName=100.64.0.2 spark "$_cmd" 2>/dev/null | tr -d ' \t\r\n' || true)"
  if [ -n "$_t" ]; then
    printf '%s' "$_t"
    return 0
  fi
  # 4. Raw host fallbacks
  for _h in drakestapleton@192.168.1.108 drakestapleton@100.64.0.2; do
    _t="$(ssh -o ControlPath=none -o ConnectTimeout=8 -o ServerAliveInterval=15 -o ServerAliveCountMax=3 -o BatchMode=yes \
      "$_h" "$_cmd" 2>/dev/null | tr -d ' \t\r\n' || true)"
    if [ -n "$_t" ]; then
      printf '%s' "$_t"
      return 0
    fi
  done
  return 0
}

ZEN_TOK_FILE="$TMP/zen.tok"
if [ -n "${ZENODO_TOKEN:-}" ]; then
  (umask 077; printf '%s' "$ZENODO_TOKEN" | tr -d ' \t\r\n' > "$ZEN_TOK_FILE")
else
  _tok="$(fetch_token_from_spark)"
  if [ -n "$_tok" ]; then
    (umask 077; printf '%s' "$_tok" > "$ZEN_TOK_FILE")
  else
    (umask 077; : > "$ZEN_TOK_FILE")
  fi
  unset _tok
fi

python3 - "$OUT_CSV" "$ORCID" "$ZEN_TOK_FILE" "$CLEANUP_SCRIPT" "$TMP" <<'PY'
import csv
import json
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed

out_csv, orcid, tok_file, cleanup_script, tmp_dir = sys.argv[1:6]
cache_dir = os.environ.get("ZENODO_AUDIT_CACHE_DIR", "").strip()

with open(tok_file, "r", encoding="utf-8") as fp:
    token = fp.read().strip()

AUTH_MODE = "authenticated" if token else "unauthenticated"
REPO_URLS = {
    "https://github.com/drakestapleton/omega-principia",
    "https://interplane.io/drakestapleton/omega-principia",
}

rl_lock = threading.Lock()
pause_until = [0.0]


def rate_wait():
    while True:
        with rl_lock:
            wait = pause_until[0] - time.time()
        if wait <= 0:
            return
        time.sleep(min(wait, 5.0))


def note_pause(seconds):
    with rl_lock:
        pause_until[0] = max(pause_until[0], time.time() + seconds)


def http_get(url, timeout=45, retries=6):
    last_err = ""
    for attempt in range(retries):
        rate_wait()
        req = urllib.request.Request(
            url,
            headers={
                "User-Agent": "omega-principia-zenodo-audit/2.0",
                "Accept": "application/json, text/plain, */*",
            },
        )
        if token:
            req.add_header("Authorization", f"Bearer {token}")
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                data = resp.read()
                rem = resp.headers.get("X-RateLimit-Remaining")
                rst = resp.headers.get("X-RateLimit-Reset")
                if rem is not None and rem.isdigit() and int(rem) <= 6 and rst:
                    try:
                        delay = max(2.0, float(rst) - time.time() + 1.0)
                        note_pause(min(delay, 65.0))
                    except ValueError:
                        note_pause(5.0)
                return 200, data, ""
        except urllib.error.HTTPError as e:
            last_err = f"HTTP_{e.code}"
            if e.code == 429:
                ra = e.headers.get("Retry-After")
                rst = e.headers.get("X-RateLimit-Reset")
                delay = 20.0
                if ra and ra.isdigit():
                    delay = float(ra) + 1.0
                elif rst:
                    try:
                        delay = max(5.0, float(rst) - time.time() + 2.0)
                    except ValueError:
                        delay = 20.0
                delay = min(max(delay, 5.0), 90.0)
                note_pause(delay)
                time.sleep(delay)
            elif e.code >= 500:
                time.sleep(min(3.0 * (attempt + 1), 20.0))
            else:
                return e.code, b"", last_err
        except Exception as e:
            last_err = type(e).__name__
            time.sleep(min(3.0 * (attempt + 1), 20.0))
    return 0, b"", last_err or "TIMEOUT"


def fetch_paginated(extra_qs):
    size = 100 if token else 25
    all_hits = []
    reported_total = None
    page = 1
    while page <= 50:
        url = (
            f"https://zenodo.org/api/records?q=creators.orcid:{urllib.parse.quote(orcid)}"
            f"&size={size}&page={page}&sort=mostrecent{extra_qs}"
        )
        code, raw, err = http_get(url, timeout=50, retries=6)
        if code != 200:
            raise RuntimeError(f"Zenodo search API failed (qs={extra_qs!r}, page={page}): {err}")
        payload = json.loads(raw.decode("utf-8"))
        hits_obj = payload.get("hits", {})
        hits = hits_obj.get("hits", [])
        tot = hits_obj.get("total")
        if isinstance(tot, dict):
            tot = tot.get("value")
        reported_total = tot
        if not hits:
            break
        all_hits.extend(hits)
        if len(hits) < size or (isinstance(reported_total, int) and len(all_hits) >= reported_total):
            break
        page += 1
        time.sleep(0.5)
    by_id = {int(h["id"]): h for h in all_hits}
    records = [by_id[k] for k in sorted(by_id.keys(), reverse=True)]
    if isinstance(reported_total, int) and len(records) != reported_total:
        raise RuntimeError(
            f"Pagination count mismatch (qs={extra_qs!r}): got {len(records)}, Zenodo reported total={reported_total}"
        )
    return reported_total, records


# 1. Fetch latest-only and all-versions inventories
latest_total, latest_records = fetch_paginated("")
allv_total, allv_records = fetch_paginated("&all_versions=true")

by_concept_allv = defaultdict(list)
for r in allv_records:
    by_concept_allv[str(r.get("conceptrecid") or "")].append(r)
multi_version_concepts = {c: rs for c, rs in by_concept_allv.items() if len(rs) > 1}
older_version_records = sum(len(rs) - 1 for rs in multi_version_concepts.values())

# 2. Load known 16 split Concept DOI pairs from scripts/zenodo_metadata_cleanup.sh
# Map both historical record_ids and conceptrecids to immutable conceptrecids so pair tracking
# survives actions/newversion record_id bumps identically between BEFORE and AFTER audits.
recid_to_cid = {}
for r in allv_records:
    recid_to_cid[str(r["id"])] = str(r.get("conceptrecid") or "")
cid_to_latest_rid = {}
for r in latest_records:
    cid_s = str(r.get("conceptrecid") or "")
    recid_to_cid[str(r["id"])] = cid_s
    if cid_s:
        cid_to_latest_rid[cid_s] = str(r["id"])

cleanup_concept_pairs = {}  # cid -> (rel, partner_cid)
if os.path.exists(cleanup_script):
    with open(cleanup_script, "r", encoding="utf-8") as fp:
        cl_text = fp.read()
    for m in re.finditer(
        r"(\d+)\)\s+printf\s+'(isNewVersionOf|isPreviousVersionOf)\s+10\.5281/zenodo\.(\d+)'",
        cl_text,
    ):
        lhs_raw, rel_kind, rhs_raw = m.group(1), m.group(2), m.group(3)
        lhs_cid = lhs_raw if lhs_raw in cid_to_latest_rid else recid_to_cid.get(lhs_raw, lhs_raw)
        rhs_cid = rhs_raw if rhs_raw in cid_to_latest_rid else recid_to_cid.get(rhs_raw, rhs_raw)
        cleanup_concept_pairs[lhs_cid] = (rel_kind, rhs_cid)


def norm_title(title):
    return re.sub(r"[^a-z0-9]+", " ", (title or "").lower()).strip()


def title_tokens(title):
    stops = {
        "the", "a", "an", "of", "in", "and", "for", "to", "on",
        "with", "via", "by", "from", "at", "as", "is", "are", "be", "over", "into",
    }
    return {w for w in norm_title(title).split() if len(w) > 2 and w not in stops}


# Detect any additional unlinked duplicate or near-duplicate titles (Jaccard >= 0.70 or exact normalized match)
extra_pairs = {}  # rid -> (role, partner_id)
extra_pair_list = []
for i in range(len(latest_records)):
    for j in range(i + 1, len(latest_records)):
        r1, r2 = latest_records[i], latest_records[j]
        id1, id2 = str(r1["id"]), str(r2["id"])
        cid1, cid2 = str(r1.get("conceptrecid", "")), str(r2.get("conceptrecid", ""))
        if cid1 == cid2:
            continue
        if cleanup_concept_pairs.get(cid1, (None, None))[1] == cid2:
            continue
        t1 = r1.get("metadata", {}).get("title", "")
        t2 = r2.get("metadata", {}).get("title", "")
        nt1, nt2 = norm_title(t1), norm_title(t2)
        s1, s2 = title_tokens(t1), title_tokens(t2)
        jac = len(s1 & s2) / max(1, len(s1 | s2))
        if (nt1 and nt1 == nt2) or jac >= 0.70:
            newer, older = (id1, id2) if int(id1) > int(id2) else (id2, id1)
            extra_pair_list.append((older, newer, round(jac, 3), t1[:80]))
            extra_pairs[newer] = ("EXTRA_PAIR_NEWER", older)
            extra_pairs[older] = ("EXTRA_PAIR_OLDER", newer)

# Verify cleanup_concept_pairs integrity against live latest records
cleanup_pairs_matched = 0
cleanup_pairs_missing = []
seen_cl = set()
for cid_k, (rel, partner_cid) in cleanup_concept_pairs.items():
    key = tuple(sorted((cid_k, partner_cid)))
    if key in seen_cl:
        continue
    seen_cl.add(key)
    if cid_k in cid_to_latest_rid and partner_cid in cid_to_latest_rid:
        cleanup_pairs_matched += 1
    else:
        cleanup_pairs_missing.append((cid_k, partner_cid))


def is_manifest_key(key):
    return key == "SHA256SUMS.txt" or key.endswith("_SHA256SUMS.txt")


# 3. Fetch all *SHA256SUMS.txt manifests with bounded concurrency + rate-limit awareness
manifest_tasks = []
for r in latest_records:
    rid = str(r["id"])
    for f in r.get("files", []):
        k = f.get("key", "")
        if is_manifest_key(k):
            manifest_tasks.append((rid, k))

manifest_dir = cache_dir if cache_dir else os.path.join(tmp_dir, "manifests")
os.makedirs(manifest_dir, exist_ok=True)
manifest_content = {}  # (rid, key) -> (ok_bool, text)


def fetch_manifest(rid, key):
    cpath = os.path.join(manifest_dir, f"{rid}__{key}")
    if cache_dir and os.path.exists(cpath) and os.path.getsize(cpath) > 0:
        with open(cpath, "rb") as fp:
            return rid, key, True, fp.read().decode("utf-8", errors="replace")
    url = f"https://zenodo.org/api/records/{rid}/files/{urllib.parse.quote(key)}/content"
    code, raw, err = http_get(url, timeout=35, retries=6)
    if code == 200:
        with open(cpath, "wb") as fp:
            fp.write(raw)
        return rid, key, True, raw.decode("utf-8", errors="replace")
    return rid, key, False, err


with ThreadPoolExecutor(max_workers=4) as ex:
    futs = [ex.submit(fetch_manifest, rid, key) for rid, key in manifest_tasks]
    for fut in as_completed(futs):
        rid, key, ok, payload = fut.result()
        manifest_content[(rid, key)] = (ok, payload)


def parse_sha256sums(text):
    exact_paths = set()
    basenames = set()
    valid_lines = 0
    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        m = re.match(r"^([0-9a-fA-F]{64})\s+\*?(.+?)\s*$", s)
        if m:
            valid_lines += 1
            p = m.group(2).strip()
            if p.startswith("./"):
                p = p[2:]
            exact_paths.add(p)
            basenames.add(os.path.basename(p))
    return valid_lines, exact_paths, basenames


# 4. Build CSV and aggregate summary metrics
HEADER = [
    "record_id", "conceptrecid", "conceptdoi", "doi", "pub_date",
    "creator_name", "orcid_ok", "license", "resource_type", "version",
    "file_count", "empty_files", "has_pdf", "has_tex", "has_omp",
    "has_lean", "lean_count", "has_om", "om_count", "has_sums",
    "has_repo_link", "sums_lines", "non_manifest_files", "sums_covered",
    "pdf_in_sums", "sums_status", "related_ver_links", "pair_role",
    "file_list", "title",
]

stats = Counter()
creators_cnt = Counter()
rtypes_cnt = Counter()
licenses_cnt = Counter()
sums_status_cnt = Counter()
om_record_ids = []
omsc01_missing_om_ids = []
zero_file_ids = []
empty_file_ids = []
omsc01_missing_ver = 0
earlier_missing_ver = 0
exact_sums_records = 0
prefixed_only_records = 0
any_prefixed_manifests_records = 0
flat_exact_pass_records = 0
reproduce_md_records = 0
gh_repo_records = 0
ip_repo_records = 0
both_repo_omsc01 = 0
concept_doi_pair_links_ok = 0

rows = []
for r in latest_records:
    rid = str(r["id"])
    cid = str(r.get("conceptrecid") or "")
    cdoi = str(r.get("conceptdoi") or "")
    doi = str(r.get("doi") or "")
    md = r.get("metadata", {})
    pdate = str(md.get("publication_date") or "")
    creators = md.get("creators") or []
    cname = str(creators[0].get("name") or "") if creators else ""
    orcid_ok = 1 if any((c.get("orcid") or "") == orcid for c in creators) else 0
    lic = str((md.get("license") or {}).get("id") or "")
    rt_obj = md.get("resource_type") or {}
    rtype = str(rt_obj.get("subtype") or rt_obj.get("type") or "")
    ver = str(md.get("version") or "")

    files = r.get("files") or []
    keys = sorted(str(f.get("key") or "") for f in files if f.get("key"))
    file_count = len(keys)
    empty_files = sum(1 for f in files if (f.get("size") or 0) == 0)

    has_pdf = 1 if any(k.lower().endswith(".pdf") for k in keys) else 0
    has_tex = 1 if any(k.lower().endswith(".tex") for k in keys) else 0
    has_omp = 1 if any(k.lower().endswith(".omp") for k in keys) else 0
    lean_count = sum(1 for k in keys if k.lower().endswith(".lean"))
    has_lean = 1 if lean_count > 0 else 0
    om_count = sum(1 for k in keys if k.lower().endswith(".om"))
    has_om = 1 if om_count > 0 else 0
    if "REPRODUCE.md" in keys:
        reproduce_md_records += 1

    mkeys = [k for k in keys if is_manifest_key(k)]
    nmkeys = [k for k in keys if k not in mkeys]
    has_sums = 1 if mkeys else 0
    has_exact_sums = "SHA256SUMS.txt" in mkeys
    has_prefixed_sums = any(k.endswith("_SHA256SUMS.txt") for k in mkeys)
    if has_exact_sums:
        exact_sums_records += 1
    elif has_sums:
        prefixed_only_records += 1
    if has_prefixed_sums:
        any_prefixed_manifests_records += 1

    rels = md.get("related_identifiers") or []
    rel_ids_set = {str(x.get("identifier") or "") for x in rels}
    has_gh = "https://github.com/drakestapleton/omega-principia" in rel_ids_set
    has_ip = "https://interplane.io/drakestapleton/omega-principia" in rel_ids_set
    if has_gh:
        gh_repo_records += 1
    if has_ip:
        ip_repo_records += 1
    if has_omp and has_gh and has_ip:
        both_repo_omsc01 += 1
    has_repo_link = 1 if (has_gh or has_ip) else 0
    rel_ver_links = sum(
        1 for x in rels if x.get("relation") in ("isNewVersionOf", "isPreviousVersionOf")
    )

    # Pair role (matched via immutable conceptrecid)
    if cid in cleanup_concept_pairs:
        rel_kind, partner_cid = cleanup_concept_pairs[cid]
        partner_rid = cid_to_latest_rid.get(partner_cid, partner_cid)
        pair_role = f"PAIR_NEWER:{partner_rid}" if rel_kind == "isNewVersionOf" else f"PAIR_OLDER:{partner_rid}"
        expected_cdoi = f"10.5281/zenodo.{partner_cid}"
        if any(
            x.get("relation") == rel_kind and str(x.get("identifier") or "") == expected_cdoi
            for x in rels
        ):
            concept_doi_pair_links_ok += 1
    elif rid in extra_pairs:
        role_kind, partner = extra_pairs[rid]
        pair_role = f"{role_kind}:{partner}"
    else:
        pair_role = "SINGLETON"

    # Manifest evaluation
    sums_lines = 0
    non_manifest_files = len(nmkeys)
    sums_covered = 0
    pdf_in_sums = 0
    sums_status = "NO_SUMS"

    if has_sums:
        fetch_ok = True
        all_exact_paths = set()
        all_basenames = set()
        exact_file_lines = 0
        exact_file_paths = set()
        for mk in mkeys:
            ok, text = manifest_content.get((rid, mk), (False, "MISSING"))
            if not ok:
                fetch_ok = False
                break
            vl, ep, bp = parse_sha256sums(text)
            sums_lines += vl
            all_exact_paths |= ep
            all_basenames |= bp
            if mk == "SHA256SUMS.txt":
                exact_file_lines = vl
                exact_file_paths = ep

        if not fetch_ok:
            sums_status = "FETCH_ERROR"
        else:
            cov_exact_main = sum(1 for k in nmkeys if k in exact_file_paths) if has_exact_sums else 0
            cov_base = sum(1 for k in nmkeys if k in all_basenames)
            pdf_in_base = 1 if any(k.lower().endswith(".pdf") and k in all_basenames for k in nmkeys) else 0
            pdf_in_exact = (
                1 if (has_exact_sums and any(k.lower().endswith(".pdf") and k in exact_file_paths for k in nmkeys))
                else 0
            )
            sums_covered = cov_exact_main if cov_exact_main == non_manifest_files and non_manifest_files > 0 else cov_base
            pdf_in_sums = pdf_in_exact if cov_exact_main == non_manifest_files and non_manifest_files > 0 else pdf_in_base

            if has_exact_sums and non_manifest_files > 0 and cov_exact_main == non_manifest_files:
                flat_exact_pass_records += 1
                if exact_file_lines == non_manifest_files and len(mkeys) == 1:
                    sums_status = "PASS_FULL"
                else:
                    sums_status = "PASS_FLAT_WITH_EXTRAS"
            elif non_manifest_files > 0 and cov_base == non_manifest_files:
                sums_status = "FAIL_PATH_PREFIX"
            elif cov_base == 0:
                sums_status = "FAIL_STALE"
            elif has_pdf and not pdf_in_base and cov_base == non_manifest_files - 1:
                sums_status = "PARTIAL_NO_PDF"
            else:
                sums_status = "PARTIAL_OTHER"

    title_clean = re.sub(r"[\r\n\t]+", " ", str(md.get("title") or "")).strip()
    file_list_str = "|".join(keys)

    rows.append([
        rid, cid, cdoi, doi, pdate,
        cname, orcid_ok, lic, rtype, ver,
        file_count, empty_files, has_pdf, has_tex, has_omp,
        has_lean, lean_count, has_om, om_count, has_sums,
        has_repo_link, sums_lines, non_manifest_files, sums_covered,
        pdf_in_sums, sums_status, rel_ver_links, pair_role,
        file_list_str, title_clean,
    ])

    # Aggregate counters
    stats["total"] += 1
    if has_omp:
        stats["omsc01"] += 1
        if not ver:
            omsc01_missing_ver += 1
    else:
        stats["earlier"] += 1
        if not ver:
            earlier_missing_ver += 1
    stats["orcid_ok"] += orcid_ok
    stats["has_pdf"] += has_pdf
    stats["has_tex"] += has_tex
    stats["has_omp"] += has_omp
    stats["has_lean"] += has_lean
    stats["total_lean"] += lean_count
    stats["has_om"] += has_om
    stats["total_om"] += om_count
    stats["has_sums"] += has_sums
    stats["has_repo_link"] += has_repo_link
    stats["pdf_in_sums"] += pdf_in_sums
    if rel_ver_links > 0:
        stats["linked_records"] += 1
    if not ver:
        stats["missing_ver"] += 1
    if file_count == 0:
        zero_file_ids.append(rid)
    if empty_files > 0:
        empty_file_ids.append(rid)
    if has_om:
        om_record_ids.append(f"{rid}({om_count})")
    elif has_omp:
        omsc01_missing_om_ids.append(rid)
    creators_cnt[cname] += 1
    rtypes_cnt[rtype or "unknown"] += 1
    licenses_cnt[lic or "unknown"] += 1
    sums_status_cnt[sums_status] += 1

# Atomic CSV write (temp file alongside target avoids cross-device EXDEV)
tmp_csv = f"{out_csv}.tmp.{os.getpid()}"
try:
    with open(tmp_csv, "w", encoding="utf-8", newline="") as fp:
        w = csv.writer(fp, lineterminator="\n")
        w.writerow(HEADER)
        w.writerows(rows)
    os.replace(tmp_csv, out_csv)
finally:
    if os.path.exists(tmp_csv):
        try:
            os.remove(tmp_csv)
        except OSError:
            pass

c_mdrake = creators_cnt.get("Stapleton, M. Drake", 0)
c_drake = creators_cnt.get("Stapleton, Drake", 0)
c_other = stats["total"] - c_mdrake - c_drake
rtype_str = " ".join(f"{k}={v}" for k, v in sorted(rtypes_cnt.items()))
lic_str = " ".join(f"{k}={v}" for k, v in sorted(licenses_cnt.items()))
om_detail = (
    f"records={','.join(om_record_ids) or 'none'}"
    if len(om_record_ids) <= 10
    else f"omsc01_with_om={stats['omsc01'] - len(omsc01_missing_om_ids)}/{stats['omsc01']} omsc01_missing_om={','.join(omsc01_missing_om_ids) or 'none'}"
)

print("=== ZENODO LIVE AUDIT SUMMARY ===")
print(f"AUTH_MODE: {AUTH_MODE}")
print(f"AUDIT_CSV: {out_csv}")
print(f"TOTAL_RECORDS: {stats['total']} (reported_latest={latest_total}, all_versions={len(allv_records)}/{allv_total}, multi_version_concepts={len(multi_version_concepts)}, older_versions={older_version_records})")
print(f"CATEGORY_SPLIT: omsc01={stats['omsc01']} earlier={stats['earlier']}")
print(f"CREATORS: M_Drake={c_mdrake} Drake={c_drake} Other={c_other} orcid_ok={stats['orcid_ok']}/{stats['total']}")
print(f"LICENSES: {lic_str}")
print(f"VERSION: missing={stats['missing_ver']} (omsc01={omsc01_missing_ver}, earlier={earlier_missing_ver}) present={stats['total'] - stats['missing_ver']}")
print(f"RESOURCE_TYPES: {rtype_str}")
print(f"ATTACHMENTS: pdf={stats['has_pdf']} tex={stats['has_tex']} omp={stats['has_omp']} lean={stats['has_lean']} (files={stats['total_lean']}) om={stats['has_om']} (files={stats['total_om']} {om_detail}) reproduce_md={reproduce_md_records}/{stats['omsc01']} zero_file_records={','.join(zero_file_ids) or 'none'} empty_file_records={','.join(empty_file_ids) or 'none'}")
print(f"REPO_LINKS: has_repo_link={stats['has_repo_link']}/{stats['total']} (gh={gh_repo_records}, ip={ip_repo_records}, both_omsc01={both_repo_omsc01}/{stats['omsc01']}, omsc01_missing={stats['omsc01'] - both_repo_omsc01})")
print(f"RELATED_VER_LINKS: linked_records={stats['linked_records']} concept_doi_links_ok={concept_doi_pair_links_ok}/{len(cleanup_concept_pairs)} cleanup_pairs_matched={cleanup_pairs_matched}/{len(seen_cl)} cleanup_pairs_missing={len(cleanup_pairs_missing)} extra_unlinked_pairs={len(extra_pair_list)}")
if extra_pair_list:
    for older, newer, jac, t in extra_pair_list:
        print(f"  EXTRA_UNLINKED_PAIR: older={older} newer={newer} jaccard={jac} title={t}")
print(f"SHA256SUMS_MANIFESTS: has_sums={stats['has_sums']} (exact_SHA256SUMS={exact_sums_records}, prefixed_only={prefixed_only_records}, any_prefixed_leftover={any_prefixed_manifests_records}, no_sums={sums_status_cnt.get('NO_SUMS', 0)})")
print(
    f"SHA256SUMS_COVERAGE: pass_full={sums_status_cnt.get('PASS_FULL', 0)} "
    f"pass_flat_extras={sums_status_cnt.get('PASS_FLAT_WITH_EXTRAS', 0)} "
    f"fail_path_prefix={sums_status_cnt.get('FAIL_PATH_PREFIX', 0)} "
    f"partial_no_pdf={sums_status_cnt.get('PARTIAL_NO_PDF', 0)} "
    f"partial_other={sums_status_cnt.get('PARTIAL_OTHER', 0)} "
    f"fail_stale={sums_status_cnt.get('FAIL_STALE', 0)} "
    f"no_sums={sums_status_cnt.get('NO_SUMS', 0)} "
    f"fetch_error={sums_status_cnt.get('FETCH_ERROR', 0)} "
    f"pdf_in_sums={stats['pdf_in_sums']} flat_exact_pass={flat_exact_pass_records}"
)

if sums_status_cnt.get("FETCH_ERROR", 0) > 0:
    print("ZENODO_AUDIT_GATE: FAIL (manifest fetch errors detected)", file=sys.stderr)
    sys.exit(1)
print("ZENODO_AUDIT_GATE: PASS")
PY
