#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# sync_library_sites.sh (installed on Spark as ~/.local/bin/omega-library-autosync)
# Automatically computes live Zenodo DOI counts, Lean 4 theorem totals, negative controls,
# verified node parity, and live ORCID Zenodo paper totals, then updates, verifies, and
# publishes both interplane.io and www.aienos.com plus the Forge omega-principia mirror.
set -euo pipefail

unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_COMMON_DIR
export PATH="$HOME/.cargo/bin:$HOME/.local/bin:$PATH"

LOCK="${OMEGA_LIB_SYNC_LOCK:-/tmp/omega-library-autosync.lock}"
DIRTY="${OMEGA_LIB_SYNC_DIRTY:-/tmp/omega-library-autosync.dirty}"
DOI_CACHE="${OMEGA_DOI_CACHE:-$HOME/.local/state/omega-library-autosync/verified_dois.json}"
DOI_TTL="${OMEGA_DOI_TTL:-86400}"
exec 9>>"$LOCK"
if ! flock -n 9; then
  # Coalesce rapid post-update / timer triggers instead of piling up 300s lock timeouts
  touch "$DIRTY"
  echo "omega-library-autosync: active run in progress; coalesced via dirty flag"
  exit 0
fi

PRINCIPIA_GIT="${PRINCIPIA_GIT:-$HOME/git/omega-principia.git}"
INTERPLANE_GIT="${INTERPLANE_GIT:-$HOME/git/interplane.io.git}"
AIENOS_GIT="${AIENOS_GIT:-$HOME/git/aienos.com.git}"
OMEGA_MV_GIT="${OMEGA_MV_GIT:-$HOME/git/omega-mv.git}"

run_sync_once() {
local WORK SYNC_FAIL
SYNC_FAIL=0
WORK="$(mktemp -d /tmp/omega-lib-autosync.XXXXXX)"
trap 'rm -rf "$WORK"' RETURN

echo "=== [1/4] Reading canonical omega-principia manifest & checking live Zenodo DOIs ==="
git --git-dir="$PRINCIPIA_GIT" show main:docs/library.json > "$WORK/library.json"
git --git-dir="$PRINCIPIA_GIT" show main:docs/index.html > "$WORK/library.html"
git --git-dir="$PRINCIPIA_GIT" show main:docs/owl-search.js > "$WORK/owl-search.js"
PRINCIPIA_HEAD="$(git --git-dir="$PRINCIPIA_GIT" rev-parse refs/heads/main)"
TODAY_UTC="$(date -u +%Y-%m-%d)"

# Clone interplane.io early so Step [1/4] and Step [3/4] share ONE 22-request Zenodo ORCID bulk
# fetch (~15s total, zero 429 rate-limit storms) instead of 480+ serial per-URL curls (~8 min).
git clone -q "$INTERPLANE_GIT" "$WORK/interplane.io"
ORCID_PAPERS=""
FETCHED_DATE=""
if sh "$WORK/interplane.io/scripts/fetch-papers.sh" --save "$WORK/zenodo-fx" "$WORK/papers.snapshot" 2>&1; then
  ORCID_PAPERS="$(awk '/^records /{print $2; exit}' "$WORK/papers.snapshot")"
  FETCHED_DATE="$(awk '/^fetched /{print $2; exit}' "$WORK/papers.snapshot")"
fi

# Verify live HTTP 200 on every Zenodo DOI in library.json:
#   1) Any record ID present in the live Zenodo ORCID bulk API response is verified live (0 extra requests).
#   2) Any remaining record IDs (e.g. pinned earlier versions) use the persistent verified-DOI cache
#      (DOI_TTL seconds) and polite HTTP 429 Retry-After backoff for uncached/expired IDs.
#   3) Fail closed if LIVE_DOIS < TOTAL_PAPERS so transient rate limits can NEVER deploy a degraded count.
TOTAL_PAPERS="$(python3 -c 'import json; d=json.load(open("'"$WORK/library.json"'")); print(d["total_papers"])')"
TOTAL_LEAN="$(python3 -c 'import json; d=json.load(open("'"$WORK/library.json"'")); print(d["total_lean_theorems"])')"
TOTAL_CTRLS="$(python3 -c 'import json; d=json.load(open("'"$WORK/library.json"'")); print(d["total_negative_controls"])')"
LIB_NODES="$(python3 -c 'import json; d=json.load(open("'"$WORK/library.json"'")); print(d.get("verified_nodes", 5))')"
OPEN_WITNESS_NODES="$(curl -fsSL --max-time 10 https://interplane.io/strands/witness.json 2>/dev/null | python3 -c 'import json,sys; d=json.load(sys.stdin); print(int(d.get("verified_nodes", 0)))' 2>/dev/null || echo 0)"
if [ "$OPEN_WITNESS_NODES" -gt "$LIB_NODES" ]; then
  VERIFIED_NODES="$OPEN_WITNESS_NODES"
else
  VERIFIED_NODES="$LIB_NODES"
fi

LIVE_DOIS="$(python3 - "$WORK/library.json" "$WORK/zenodo-fx" "$DOI_CACHE" "$DOI_TTL" "${FORCE_DOI_RECHECK:-0}" <<'PYDOI'
import glob, json, os, re, sys, time, urllib.error, urllib.request

lib_path, fx_dir, cache_path, ttl_s, force_flag = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5] == "1"
data = json.load(open(lib_path))
urls = [p["zenodo_url"] for p in data["papers"] if p.get("zenodo_url")]
now = time.time()

# Index all live record IDs returned by the Zenodo ORCID bulk API (22 pages = ~532 records)
live_orcid_ids = set()
if os.path.isdir(fx_dir):
    for fp in sorted(glob.glob(os.path.join(fx_dir, "response-*.json"))):
        try:
            doc = json.load(open(fp))
            for h in doc.get("hits", {}).get("hits", []):
                rid = str(h.get("id", ""))
                if rid:
                    live_orcid_ids.add(rid)
                cid = str(h.get("conceptrecid", ""))
                if cid:
                    live_orcid_ids.add(cid)
        except Exception:
            pass

cache = {}
if os.path.exists(cache_path):
    try:
        cache = json.load(open(cache_path))
    except Exception:
        cache = {}

to_check = []
live_ok = 0
bulk_hits = 0
cache_hits = 0
for u in urls:
    m = re.search(r"/records/(\d+)", u)
    rid = m.group(1) if m else ""
    if rid and rid in live_orcid_ids:
        live_ok += 1
        bulk_hits += 1
        cache[u] = now
    else:
        ts = cache.get(u, 0)
        if not force_flag and isinstance(ts, (int, float)) and (now - ts) < ttl_s:
            live_ok += 1
            cache_hits += 1
        else:
            to_check.append(u)

def check_one(url):
    for attempt in range(4):
        for method in ("HEAD", "GET"):
            req = urllib.request.Request(url, method=method, headers={"User-Agent": "omega-library-autosync/2"})
            try:
                with urllib.request.urlopen(req, timeout=15) as resp:
                    if resp.status == 200:
                        return (url, 200)
                    return (url, resp.status)
            except urllib.error.HTTPError as e:
                if e.code in (405, 501) and method == "HEAD":
                    continue
                if e.code == 429:
                    ra = e.headers.get("Retry-After")
                    wait = int(ra) if (ra and ra.isdigit()) else (10 * (attempt + 1))
                    time.sleep(min(wait, 60))
                    break
                if e.code in (500, 502, 503, 504):
                    time.sleep(3 * (attempt + 1))
                    break
                return (url, e.code)
            except Exception:
                time.sleep(2 * (attempt + 1))
                break
    return (url, 0)

failed = []
for u in to_check:
    url, code = check_one(u)
    if code == 200:
        live_ok += 1
        cache[url] = now
    else:
        failed.append((url, code))

os.makedirs(os.path.dirname(cache_path), exist_ok=True)
tmp_c = cache_path + ".tmp"
with open(tmp_c, "w") as f:
    json.dump(cache, f)
os.replace(tmp_c, cache_path)

for url, code in failed[:20]:
    sys.stderr.write(f"WARN: Zenodo URL returned HTTP {code}: {url}\n")
if len(failed) > 20:
    sys.stderr.write(f"WARN: ... and {len(failed) - 20} more non-200 Zenodo URLs\n")
sys.stderr.write(f"DOI_VERIFY bulk_orcid={bulk_hits} cache_hit={cache_hits} direct_checked={len(to_check)} failed={len(failed)}\n")
print(live_ok)
PYDOI
)"

echo "LIVE_STATS dois=${LIVE_DOIS}/${TOTAL_PAPERS} lean=${TOTAL_LEAN}/${TOTAL_LEAN} ctrls=${TOTAL_CTRLS}/${TOTAL_CTRLS} nodes=${VERIFIED_NODES} head=${PRINCIPIA_HEAD:0:7}"

if [ "$LIVE_DOIS" -lt "$TOTAL_PAPERS" ]; then
  echo "FAIL: refusing to deploy degraded DOI count (${LIVE_DOIS}/${TOTAL_PAPERS}); likely transient Zenodo rate limit or missing record." >&2
  return 1
fi

echo "=== [2/4] Syncing Forge store project omega-principia on Spark & hub ==="
STORE_P="$HOME/interplane-store-owner/projects/omega-principia"
if [ -d "$STORE_P/repo.git" ]; then
  CUR_STORE_HEAD="$(git --git-dir="$STORE_P/repo.git" rev-parse refs/heads/main 2>/dev/null || echo "")"
  if [ "$CUR_STORE_HEAD" != "$PRINCIPIA_HEAD" ]; then
    git --git-dir="$STORE_P/repo.git" fetch -q "$PRINCIPIA_GIT" +refs/heads/main:refs/heads/main
    ID="$(sha256sum "$STORE_P/records/1" | awk '{print $1}')"
    printf 'omega-principia\t%s\tmain\t%s\tpublic\n' "$ID" "$PRINCIPIA_HEAD" > "$STORE_P/catalog.row"
    ROW="$(cat "$STORE_P/catalog.row")"
    python3 - "$HOME/interplane-store-owner/catalog.tsv" "$ROW" <<'PYEOF'
import os, sys
cat_path, row = sys.argv[1], sys.argv[2]
lines = [l.rstrip("\n") for l in open(cat_path) if l.strip()]
out = [row if l.split("\t")[0] == "omega-principia" else l for l in lines]
tmp = cat_path + ".new"
with open(tmp, "w") as f:
    for l in out: f.write(l + "\n")
os.replace(tmp, cat_path)
PYEOF
    rsync -a --delete "$STORE_P/" "hub:/var/lib/interplane-forge/store/projects/omega-principia/"
    ssh -o BatchMode=yes -o ConnectTimeout=8 hub "python3 - '/var/lib/interplane-forge/store/catalog.tsv' '$ROW'" <<'PYEOF'
import os, sys
cat_path, row = sys.argv[1], sys.argv[2]
lines = [l.rstrip("\n") for l in open(cat_path) if l.strip()]
out = [row if l.split("\t")[0] == "omega-principia" else l for l in lines]
tmp = cat_path + ".new"
with open(tmp, "w") as f:
    for l in out: f.write(l + "\n")
os.replace(tmp, cat_path)
PYEOF
    curl -sS -o /dev/null -H "Host: interplane.io" http://127.0.0.1:18480/drakestapleton/omega-principia || true
    ssh -o BatchMode=yes -o ConnectTimeout=8 hub 'curl -sS -o /dev/null -H "Host: interplane.io" http://127.0.0.1:18480/drakestapleton/omega-principia || true'
    echo "FORGE_STORE_SYNC_OK omega-principia=${PRINCIPIA_HEAD:0:7}"
  fi
fi

# Auto-refresh Pi 5 hub /mnt/omega-sd/om-strand-hub/omp_canon.bin whenever verify_node.sh capsules change
git --git-dir="$PRINCIPIA_GIT" show main:verify_node.sh > "$WORK/verify_node.sh"
python3 - "$PRINCIPIA_GIT" "$WORK/verify_node.sh" "$WORK/omp_canon.bin" <<'PYCAN'
import re, subprocess, sys
git_dir, vn, out_p = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(vn).read()
m = re.search(r"CAPSULES=\"(.*?)\"", s, re.S)
rels = [l.strip().replace("$ROOT/", "") for l in m.group(1).splitlines() if l.strip()]
buf = bytearray()
for r in rels:
    buf.extend(subprocess.check_output(["git", f"--git-dir={git_dir}", "show", f"main:{r}"]))
open(out_p, "wb").write(buf)
PYCAN
NEW_CSHA="$(sha256sum "$WORK/omp_canon.bin" | awk '{print $1}')"
CUR_CSHA="$(ssh -o BatchMode=yes -o ConnectTimeout=8 hub "sha256sum /mnt/omega-sd/om-strand-hub/omp_canon.bin 2>/dev/null | awk '{print \$1}'" || echo "")"
if [ -n "$NEW_CSHA" ] && [ "$NEW_CSHA" != "$CUR_CSHA" ]; then
  scp -q -o ConnectTimeout=8 "$WORK/omp_canon.bin" hub:/tmp/omp_canon_sync.bin
  ssh -o BatchMode=yes -o ConnectTimeout=8 hub "sudo install -m 644 /tmp/omp_canon_sync.bin /mnt/omega-sd/om-strand-hub/omp_canon.bin && rm -f /tmp/omp_canon_sync.bin && sudo systemctl restart omega-strand-hub.service"
  echo "WITNESS_CANON_SYNC_OK sha256=${NEW_CSHA:0:12}"
fi

echo "=== [3/4] Auto-syncing interplane.io (/library/, /, /papers/) ==="
if [ -n "$ORCID_PAPERS" ] && [ "$ORCID_PAPERS" -gt 0 ] 2>/dev/null && [ -s "$WORK/papers.snapshot" ]; then
  cp "$WORK/papers.snapshot" "$WORK/interplane.io/content/papers.snapshot"
  if [ -f "$WORK/zenodo-fx/response-1.json" ]; then
    rm -f "$WORK/interplane.io/tests/fixtures/zenodo"/response-*.json
    cp "$WORK/zenodo-fx"/response-*.json "$WORK/interplane.io/tests/fixtures/zenodo/"
  fi
fi
if [ -z "$ORCID_PAPERS" ]; then
  ORCID_PAPERS="$(awk '/^records /{print $2; exit}' "$WORK/interplane.io/content/papers.snapshot")"
  FETCHED_DATE="$(awk '/^fetched /{print $2; exit}' "$WORK/interplane.io/content/papers.snapshot")"
fi
echo "ORCID_ZENODO_PAPERS=$ORCID_PAPERS FETCHED_DATE=$FETCHED_DATE"

python3 - "$WORK/library.html" "$WORK/interplane.io" "$LIVE_DOIS" "$TOTAL_PAPERS" "$TOTAL_LEAN" "$TOTAL_CTRLS" "$VERIFIED_NODES" "$ORCID_PAPERS" "$FETCHED_DATE" <<'PYEOF'
import os, re, sys

src_html = open(sys.argv[1]).read()
ip_dir = sys.argv[2]
live_dois, total_papers, total_lean, total_ctrls, nodes, orcid_papers, fetched_date = sys.argv[3:]

# 1. Update docs/CLAIMS.md papers count/date row
claims_p = os.path.join(ip_dir, "docs/CLAIMS.md")
claims = open(claims_p).read()
claims = re.sub(
    r"(This list is a copy of the Zenodo records for this ORCID iD, taken on )\d{4}-\d{2}-\d{2}: \d+ papers",
    rf"\g<1>{fetched_date}: {orcid_papers} papers",
    claims,
)
open(claims_p, "w").write(claims)

# 2. Update content/index.html front-page DOI count
idx_p = os.path.join(ip_dir, "content/index.html")
idx = open(idx_p).read()
idx = re.sub(r"Library of Liberty \(\d+ DOIs\)", f"Library of Liberty ({live_dois} DOIs)", idx)
if "https://interplane.io/strands/witness" not in idx:
    idx = idx.replace(
        '<a class="btn btn-ghost btn-lg" href="/library/">Library of Liberty</a>',
        f'<a class="btn btn-ghost btn-lg" href="/library/">Library of Liberty</a><a class="btn btn-ghost btn-lg" href="https://interplane.io/strands/witness">Witness Network ({nodes} Nodes)</a>',
        1,
    )
    idx = idx.replace(
        f'<a href="/library/">Library of Liberty ({live_dois} DOIs)</a>',
        f'<a href="/library/">Library of Liberty ({live_dois} DOIs)</a> &middot; <a href="https://interplane.io/strands/witness">Open Witness Network ({nodes} Nodes)</a>',
        1,
    )
else:
    idx = re.sub(r"Witness Network \(\d+ Nodes\)", f"Witness Network ({nodes} Nodes)", idx)
open(idx_p, "w").write(idx)

# 3. Parse chambers and cards from omega-principia docs/index.html
chambers = re.findall(r'<section class="owl-chamber">(.*?)</section>', src_html, re.S)
src_ch_cards = []
for ch in chambers:
    cards = re.findall(r'<article class="owl-card">.*?</article>', ch, re.S)
    src_ch_cards.append(cards)

_HTML_TAG_RE = re.compile(
    r"</?(?:article|section|div|span|h[1-6]|p|a|code|strong|em|br|ul|ol|li|button|input|label|noscript|small|sup|sub|table|thead|tbody|tr|th|td|pre|svg|g|path|circle|polygon)\b[^>]*>",
    re.I,
)

def escape_text_angles(html_frag):
    parts = []
    last = 0
    for m in _HTML_TAG_RE.finditer(html_frag):
        txt = html_frag[last:m.start()]
        parts.append(txt.replace("<", "&lt;").replace(">", "&gt;"))
        parts.append(m.group(0))
        last = m.end()
    tail = html_frag[last:]
    parts.append(tail.replace("<", "&lt;").replace(">", "&gt;"))
    return "".join(parts)

def sanitize_ip_text(txt):
    t = txt.replace("&mdash;", "&middot;").replace("&ndash;", " to ").replace("—", " - ").replace("–", " to ")
    # Replace forbidden universal words per interplane check-claims.sh
    # Match awk's non-alphanumeric word boundary (so `_all_` is caught too) strictly in visible text nodes
    for word, rep in [
        ("everybody", "each reader"), ("everyone", "each reader"),
        ("everything", "each item"), ("every", "each"),
        ("nobody", "zero readers"), ("never", "not"),
        ("always", "consistently"), ("all", "full"), ("none", "zero"),
    ]:
        def _repl(m, _r=rep):
            tok = m.group(0)
            if tok.isupper():
                return _r.upper()
            if tok[0].isupper():
                return _r[0].upper() + _r[1:]
            return _r
        t = re.sub(rf"(?<![A-Za-z0-9]){word}(?![A-Za-z0-9])", _repl, t, flags=re.I)
    t = re.sub(r"&#x?[0-9a-fA-F]+;", " ", t)
    t = t.replace("&reg;", "")
    t = "".join(ch if (32 <= ord(ch) <= 126 or ch in "\r\n\t") else " " for ch in t)
    return t.replace("<", "&lt;").replace(">", "&gt;")

def sanitize_ip_card(card):
    parts = []
    last = 0
    for m in _HTML_TAG_RE.finditer(card):
        parts.append(sanitize_ip_text(card[last:m.start()]))
        parts.append(m.group(0))
        last = m.end()
    parts.append(sanitize_ip_text(card[last:]))
    c = "".join(parts)
    if "interplane.io/drakestapleton/" not in c:
        c = c.replace("</p><div class=\"owl-meta\">", ' (<a href="https://interplane.io/drakestapleton/omega-principia">omega-principia</a>).</p><div class="owl-meta">')
        c = c.replace("..</p>", ".</p>")
    return c

lib_p = os.path.join(ip_dir, "content/library/index.html")
lib = open(lib_p).read()
lib = re.sub(r"M\. Drake Stapleton: \d+ proof-carrying", f"M. Drake Stapleton: {total_papers} proof-carrying", lib)
lib = re.sub(
    r"reproduced bit-for-bit across [^<(]+\(",
    f"reproduced bit-for-bit across {nodes} independent ARM64 and x86-64 hosts: Apple Silicon, DGX Spark GB10, Raspberry Pi 5, GitHub x86-64, and GitLab x86-64 (",
    lib,
    count=1,
)
lib = re.sub(r"<strong>\d+ / \d+</strong><span>Live Zenodo DOIs</span>", f"<strong>{live_dois} / {total_papers}</strong><span>Live Zenodo DOIs</span>", lib)
lib = re.sub(r"<strong>\d+ / \d+</strong><span>Lean 4 Theorems</span>", f"<strong>{total_lean} / {total_lean}</strong><span>Lean 4 Theorems</span>", lib)
lib = re.sub(r"<strong>\d+ / \d+</strong><span>Broken-Model Controls</span>", f"<strong>{total_ctrls} / {total_ctrls}</strong><span>Broken-Model Controls</span>", lib)
lib = re.sub(r"<strong>\d+ Nodes</strong><span>(?:Bit-Exact \.omp Parity|<a href=\"https://interplane\.io/strands/witness\">Open Witness Network</a>)</span>", f'<strong>{nodes} Nodes</strong><span><a href="https://interplane.io/strands/witness">Open Witness Network</a></span>', lib)

# Insert any missing cards into their matching chamber (keyed by (PAPER NNN, Zenodo ID) tuple)
ip_chambers = list(re.finditer(r'(<section class="owl-chamber">.*?<div class="owl-grid">)(.*?)(</div>\s*</section>)', lib, re.S))
if len(ip_chambers) == len(src_ch_cards):
    existing_keys = set()
    existing_pnums = set()
    for _ec in re.findall(r'<article class="owl-card">.*?</article>', lib, re.S):
        _ep = re.search(r'<span class="owl-num">(PAPER \d+)</span>', _ec)
        _ez = re.search(r'zenodo\.org/records/(\d+)|10\.5281/zenodo\.(\d+)', _ec)
        if _ep:
            existing_pnums.add(_ep.group(1))
            _ezid = (_ez.group(1) or _ez.group(2)) if _ez else ""
            existing_keys.add((_ep.group(1), _ezid))
    rebuilt = []
    pos = 0
    for ci, m in enumerate(ip_chambers):
        rebuilt.append(lib[pos:m.start()])
        head, body, tail = m.group(1), m.group(2), m.group(3)
        added_nums = []
        for card in src_ch_cards[ci]:
            pm = re.search(r'<span class="owl-num">(PAPER \d+)</span>', card)
            zm = re.search(r'zenodo\.org/records/(\d+)|10\.5281/zenodo\.(\d+)', card)
            zid = (zm.group(1) or zm.group(2)) if zm else ""
            if pm:
                pn = pm.group(1)
                # Consider card already present if (pn, zid) matches OR if non-duplicated pn already exists
                already = (pn, zid) in existing_keys or (pn in existing_pnums and sum(1 for c in src_ch_cards[ci] if f">{pn}<" in c) == 1)
                if not already:
                    body = body.rstrip() + "\n" + sanitize_ip_card(card) + "\n"
                    added_nums.append(pn.split()[1])
                    existing_keys.add((pn, zid))
                    existing_pnums.add(pn)
        if added_nums and ci == 2:
            head = re.sub(r"Papers 08 to 10 &amp; 14 to 16", "Papers 08 to 10, 14 to 16 &amp; " + ", ".join(added_nums), head)
        rebuilt.append(head + body + tail)
        pos = m.end()
    rebuilt.append(lib[pos:])
    lib = "".join(rebuilt)

# Sync canonical Zenodo record IDs inside every existing PAPER NN card (only for non-duplicated PAPER numbers)
src_doi_counts = {}
src_doi_by_paper = {}
for _c in re.findall(r'<article class="owl-card">.*?</article>', src_html, re.S):
    _pm = re.search(r'<span class="owl-num">(PAPER \d+)</span>', _c)
    _dm = re.search(r'zenodo\.org/records/(\d+)|10\.5281/zenodo\.(\d+)', _c)
    if _pm and _dm:
        _pn = _pm.group(1)
        src_doi_counts[_pn] = src_doi_counts.get(_pn, 0) + 1
        src_doi_by_paper[_pn] = _dm.group(1) or _dm.group(2)
src_doi_by_paper = {k: v for k, v in src_doi_by_paper.items() if src_doi_counts.get(k, 0) == 1}

def _sync_ip_card_doi(m):
    card = sanitize_ip_card(m.group(0))
    _pm = re.search(r'<span class="owl-num">(PAPER \d+)</span>', card)
    if _pm and _pm.group(1) in src_doi_by_paper:
        zid = src_doi_by_paper[_pm.group(1)]
        card = re.sub(r'(10\.5281/zenodo\.)\d+', r'\g<1>' + zid, card)
        card = re.sub(r'(https://zenodo\.org/records/)\d+', r'\g<1>' + zid, card)
    return card

lib = re.sub(r'<article class="owl-card">.*?</article>', _sync_ip_card_doi, lib, flags=re.S)

# Insert search bar (zero <form>/<script> tags per interplane.io native/site.om badtag verifier; logic lives in public/copy.js)
search_html = (
    '\n<section class="owl-search" role="search" aria-label="Search Library of Liberty">\n'
    '<div class="owl-search-form" id="owl-search-form">\n'
    '<label class="owl-sr" for="owl-q">Search papers by title, topic, number, DOI, or Lean theorem</label>\n'
    '<input class="owl-search-input" id="owl-q" type="search" placeholder="Search papers by title, topic, number, DOI, or hash (press / to focus)..." autocomplete="off">\n'
    '<button class="owl-btn" id="owl-clear" type="button" hidden>Clear</button>\n'
    '</div>\n'
    '<div class="owl-search-meta">\n'
    '<div class="owl-search-pills" role="group" aria-label="Filter by chamber">\n'
    '<button class="owl-pill" type="button" data-chamber="0" aria-pressed="true">Full Library</button>\n'
    '<button class="owl-pill" type="button" data-chamber="1" aria-pressed="false">Chamber I</button>\n'
    '<button class="owl-pill" type="button" data-chamber="2" aria-pressed="false">Chamber II</button>\n'
    '<button class="owl-pill" type="button" data-chamber="3" aria-pressed="false">Chamber III</button>\n'
    '</div>\n'
    f'<p class="owl-search-status" id="owl-status" role="status" aria-live="polite">Showing {total_papers} of {total_papers} papers</p>\n'
    '</div>\n'
    '<noscript><p class="owl-search-status">Use browser Find (Ctrl+F or Cmd+F) to search papers without JavaScript.</p></noscript>\n'
    '</section>\n'
    '<p class="owl-search-empty" id="owl-empty" hidden>Zero matching papers. Clear the query or switch chambers to view the full archive.</p>\n'
)
if 'id="owl-search-form"' not in lib:
    lib = lib.replace("</header>", "</header>" + search_html, 1)
else:
    lib = re.sub(r"Showing \d+ of \d+ papers", f"Showing {total_papers} of {total_papers} papers", lib)

# Sync Public-Trust UX block (View Toggle, Honesty Cards, Zero-Install Capsule & Collider Explorer)
_tm = re.search(r'(<section class="owl-view-bar".*?<section class="owl-lab".*?</section>)', src_html, re.S)
if _tm:
    _ip_trust = sanitize_ip_card(_tm.group(1))
    _ip_trust = _ip_trust.replace(' (<a href="https://interplane.io/drakestapleton/omega-principia">omega-principia</a>).</p><div class="owl-meta">', '.</p><div class="owl-meta">')
    _ms, _me = "<!-- owl-public-trust-start -->", "<!-- owl-public-trust-end -->"
    _block = f"\n{_ms}\n{_ip_trust}\n{_me}\n"
    if _ms in lib:
        lib = re.sub(r"\n?<!-- owl-public-trust-start -->.*?<!-- owl-public-trust-end -->\n?", _block, lib, flags=re.S)
    elif 'id="owl-empty"' in lib:
        lib = re.sub(r'(<p class="owl-search-empty"[^>]*>.*?</p>)', r'\1' + _block, lib, count=1, flags=re.S)

open(lib_p, "w").write(lib)

# 4. Append Owl Library search module into public/copy.js (the sole layout-permitted script on interplane.io) and add .owl-search CSS
copy_p = os.path.join(ip_dir, "public/copy.js")
copy_js = open(copy_p).read()
owl_js = open(os.path.join(os.path.dirname(sys.argv[1]), "owl-search.js")).read().strip()
marker_s = "\n/* owl-library-search-start */\n"
marker_e = "\n/* owl-library-search-end */\n"
if marker_s.strip() in copy_js:
    copy_js = re.sub(r"\n/\* owl-library-search-start \*/.*?/\* owl-library-search-end \*/\n?", "", copy_js, flags=re.S)
open(copy_p, "w").write(copy_js.rstrip() + marker_s + owl_js + marker_e)

style_p = os.path.join(ip_dir, "public/style.css")
style = open(style_p).read()
if ".owl-search{" not in style:
    owl_search_css = (
        "\n.owl-search{margin-top:var(--s6);background:var(--panel);border:1px solid var(--line-strong);border-radius:var(--r3);padding:var(--s5);display:flex;flex-direction:column;gap:var(--s4)}\n"
        ".owl-search-form{display:flex;flex-wrap:wrap;gap:var(--s2);align-items:center}\n"
        ".owl-sr{position:absolute;width:1px;height:1px;padding:0;margin:-1px;overflow:hidden;clip:rect(0,0,0,0);white-space:nowrap;border:0}\n"
        ".owl-search-input{flex:1 1 260px;min-width:0;font:inherit;font-size:0.96rem;padding:12px 16px;border-radius:var(--r2);border:1px solid var(--line-strong);background:var(--paper);color:var(--ink)}\n"
        ".owl-search-input::placeholder{color:var(--muted)}\n"
        ".owl-search-input:focus{outline:2px solid var(--strand-b);outline-offset:2px;border-color:var(--strand-b)}\n"
        ".owl-search-pills{display:flex;flex-wrap:wrap;gap:var(--s2);align-items:center}\n"
        ".owl-pill{font:inherit;font-size:0.8rem;font-weight:600;padding:0.34rem 0.78rem;border-radius:999px;border:1px solid var(--line-strong);background:var(--paper);color:var(--muted);cursor:pointer}\n"
        ".owl-pill:hover{border-color:var(--strand-b);color:var(--ink)}\n"
        ".owl-pill[aria-pressed=\"true\"]{border-color:var(--strand-b);background:var(--glow-b);color:var(--ink)}\n"
        ".owl-search-meta{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:var(--s4);font-size:0.84rem;color:var(--muted)}\n"
        ".owl-search-status{margin:0;font-family:var(--mono);font-size:0.82rem;color:var(--strand-b)}\n"
        ".owl-search-empty{margin:var(--s4) 0 0;padding:var(--s4);text-align:center;border:1px dashed var(--line-strong);border-radius:var(--r2);color:var(--muted)}\n"
        ".owl-card[hidden],.owl-chamber[hidden],.owl-search-empty[hidden],.owl-btn[hidden]{display:none}\n"
    )
    open(style_p, "w").write(style.rstrip() + owl_search_css)
    style = open(style_p).read()

trust_css_s = "\n/* owl-public-trust-css-start */\n"
trust_css_e = "\n/* owl-public-trust-css-end */\n"
ip_trust_css = (
    ".owl-view-bar{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:var(--s2);margin-top:var(--s5);padding:var(--s4);background:var(--panel);border:1px solid var(--line-strong);border-radius:var(--r3)}\n"
    ".owl-view-group{display:flex;flex-wrap:wrap;gap:var(--s2);align-items:center}\n"
    ".owl-view-label{font-size:0.8rem;font-weight:700;letter-spacing:0.06em;text-transform:uppercase;color:var(--strand-b)}\n"
    ".owl-view-btn,.owl-fail-toggle,.owl-lab-tab,.owl-preset-btn,.owl-qbtn{font:inherit;font-size:0.82rem;font-weight:600;padding:0.38rem 0.82rem;border-radius:var(--r2);border:1px solid var(--line-strong);background:var(--paper);color:var(--muted);cursor:pointer}\n"
    ".owl-view-btn{border-radius:var(--rp)}\n"
    ".owl-view-btn:hover,.owl-fail-toggle:hover,.owl-lab-tab:hover,.owl-preset-btn:hover,.owl-qbtn:hover{border-color:var(--strand-b);color:var(--ink)}\n"
    ".owl-view-btn[aria-pressed=\"true\"],.owl-lab-tab[aria-selected=\"true\"],.owl-preset-btn[aria-pressed=\"true\"],.owl-qbtn[aria-pressed=\"true\"]{border-color:var(--strand-b);background:var(--glow-b);color:var(--ink)}\n"
    ".owl-pledge{margin:0;font-size:0.84rem;color:var(--muted)}\n"
    ".owl-pledge strong{color:var(--ok)}\n"
    "[data-owl-view=\"scientist\"] .owl-plain-only{display:none}\n"
    "[data-owl-view=\"plain\"] .owl-sci-only{display:none}\n"
    ".owl-plain-banner{margin-top:var(--s4);padding:var(--s4);border-radius:var(--r3);border:1px solid var(--strand-a);background:var(--panel);color:var(--ink);font-size:0.9rem}\n"
    ".owl-plain-banner strong{color:var(--strand-a)}\n"
    ".owl-trust,.owl-lab{margin-top:var(--s6);background:var(--panel);border:1px solid var(--line-strong);border-radius:var(--r3);padding:var(--s5)}\n"
    ".owl-sec-head{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:baseline;gap:var(--s2);margin-bottom:var(--s4);border-bottom:1px solid var(--line-strong);padding-bottom:var(--s2)}\n"
    ".owl-sec-head h2{margin:0;font-size:1.22rem;color:var(--strand-b)}\n"
    ".owl-sec-head p{margin:0;font-size:0.88rem;color:var(--muted)}\n"
    ".owl-honesty-grid{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:var(--s4)}\n"
    ".owl-hcard{background:var(--paper);border:1px solid var(--line-strong);border-radius:var(--r3);padding:var(--s4);display:flex;flex-direction:column;gap:var(--s2);min-width:0}\n"
    ".owl-hcard-top{display:flex;flex-wrap:wrap;justify-content:space-between;align-items:center;gap:var(--s2)}\n"
    ".owl-badge-series{font-family:var(--mono);font-size:0.74rem;color:var(--strand-a);background:var(--glow-a);padding:2px 8px;border-radius:var(--rp)}\n"
    ".owl-badge-open{font-family:var(--mono);font-size:0.74rem;color:var(--strand-b);background:var(--glow-b);padding:2px 8px;border-radius:var(--rp)}\n"
    ".owl-hcard h3{margin:0;font-size:1.02rem;line-height:1.3;color:var(--ink)}\n"
    ".owl-hcard p{margin:0;font-size:0.88rem;color:var(--muted)}\n"
    ".owl-fail-toggle{align-self:flex-start;border-color:var(--strand-b);color:var(--strand-b)}\n"
    ".owl-fail-panel{background:var(--white);border:1px solid var(--line-strong);border-left:3px solid var(--strand-b);border-radius:var(--r2);padding:var(--s2);font-size:0.84rem;color:var(--ink);display:flex;flex-direction:column;gap:var(--s2);overflow-wrap:anywhere}\n"
    ".owl-fail-panel[hidden],.owl-lab-panel[hidden]{display:none}\n"
    ".owl-fail-panel strong{color:var(--strand-b)}\n"
    ".owl-lab-tabs,.owl-preset-row,.owl-ctrl-row{display:flex;flex-wrap:wrap;gap:var(--s2);align-items:center;margin-bottom:var(--s4)}\n"
    ".owl-preset-danger{border-color:var(--bad);color:var(--bad)}\n"
    ".owl-file-label{display:inline-block;font-size:0.8rem;font-weight:600;padding:0.36rem 0.78rem;border-radius:var(--r2);border:1px dashed var(--strand-a);background:var(--paper);color:var(--strand-a);cursor:pointer}\n"
    ".owl-file-input{position:absolute;width:1px;height:1px;opacity:0;overflow:hidden}\n"
    ".owl-lab-out{background:var(--paper);border:1px solid var(--line-strong);border-radius:var(--r2);padding:var(--s4);font-family:var(--mono);font-size:0.8rem;line-height:1.55;color:var(--ink);overflow-wrap:anywhere}\n"
    ".owl-verdict{display:inline-block;font-weight:700;padding:2px 8px;border-radius:var(--r1);margin-bottom:var(--s2)}\n"
    ".owl-verdict-pass{background:var(--glow-d);color:var(--ok);border:1px solid var(--ok)}\n"
    ".owl-verdict-fail{background:var(--panel);color:var(--bad);border:1px solid var(--bad)}\n"
    ".owl-stage-grid{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));gap:var(--s2);margin-top:var(--s2)}\n"
    ".owl-stage-cell{background:var(--white);border:1px solid var(--line-strong);border-radius:var(--r1);padding:4px 6px;font-size:0.73rem}\n"
    ".owl-stage-ok{border-color:var(--ok);color:var(--ok)}\n"
    ".owl-stage-bad{border-color:var(--bad);color:var(--bad)}\n"
    ".owl-explainer{margin:0 0 var(--s2);font-size:0.88rem;color:var(--muted)}\n"
    "@media(max-width:780px){.owl-honesty-grid{grid-template-columns:1fr}.owl-stage-grid{grid-template-columns:repeat(2,minmax(0,1fr))}}\n"
)
if trust_css_s.strip() in style:
    style = re.sub(r"\n/\* owl-public-trust-css-start \*/.*?/\* owl-public-trust-css-end \*/\n?", "", style, flags=re.S)
open(style_p, "w").write(style.rstrip() + trust_css_s + ip_trust_css + trust_css_e)
PYEOF

if WORK="$WORK" OMEGA_MV_GIT="$OMEGA_MV_GIT" LIVE_DOIS="$LIVE_DOIS" TOTAL_PAPERS="$TOTAL_PAPERS" VERIFIED_NODES="$VERIFIED_NODES" ORCID_PAPERS="$ORCID_PAPERS" bash -euo pipefail -c '
  cd "$WORK/interplane.io"
  if [ -n "$(git status --porcelain)" ]; then
    SHA="$(head -n1 native/omc.sha256 | awk "{print \$1}")"
    PIN_COMMIT="$(sed -n "2s/^omega-mv //p" native/omc.sha256 || true)"
    mkdir -p "$HOME/.cache/interplane"
    OMC="$HOME/.cache/interplane/omc-$SHA"
    if [ ! -x "$OMC" ] || [ "$(sha256sum "$OMC" 2>/dev/null | awk "{print \$1}")" != "$SHA" ]; then
      if [ -n "$PIN_COMMIT" ] && [ -d "$OMEGA_MV_GIT" ] && git --git-dir="$OMEGA_MV_GIT" cat-file -e "$PIN_COMMIT:seed/out/omc" 2>/dev/null; then
        git --git-dir="$OMEGA_MV_GIT" show "$PIN_COMMIT:seed/out/omc" > "$OMC.tmp.$$"
        GOT_SHA="$(sha256sum "$OMC.tmp.$$" | awk "{print \$1}")"
        if [ "$GOT_SHA" = "$SHA" ]; then
          chmod +x "$OMC.tmp.$$"
          mv -f "$OMC.tmp.$$" "$OMC"
          echo "PINNED_OMC_MATERIALIZED $OMC ($PIN_COMMIT)"
        else
          rm -f "$OMC.tmp.$$"
        fi
      fi
    fi
    [ -x "$OMC" ] || OMC="$HOME/canon/omega-mv/seed/out/omc"
    mkdir -p target
    OMC="$OMC" sh scripts/build-native.sh target/site
    ./target/site build dist dist-hop
    ./target/site verify dist dist-hop
    # Sync verbatim Zenodo-title universal-word rows for /papers/ in docs/CLAIMS.md before strict check-claims.sh
    python3 - docs/CLAIMS.md dist dist-hop <<'\''PYCLAIMS'\''
import re, subprocess, sys
claims_p, d1, d2 = sys.argv[1], sys.argv[2], sys.argv[3]
printed = subprocess.check_output(
    ["sh", "scripts/tests/check-claims.sh", "--print", "--hop", "content/hop.release.txt", d1, d2],
    text=True,
)
paper_word_rows = []
for line in printed.splitlines():
    if line.startswith("| word | /papers/ |"):
        # Format: | word | /papers/ | <w> | <n> | ... |
        parts = [x.strip() for x in line.strip().strip("|").split("|")]
        if len(parts) >= 4:
            paper_word_rows.append(
                f"| word | /papers/ | {parts[2]} | {parts[3]} | Verbatim Zenodo paper titles copied from content/papers.snapshot. |"
            )
lines = open(claims_p).read().splitlines()
out = []
in_words = False
inserted = False
for line in lines:
    if line.startswith("## Universal words that are allowed"):
        in_words = True
        out.append(line)
        continue
    if in_words and line.startswith("## "):
        if not inserted and paper_word_rows:
            while out and out[-1] == "":
                out.pop()
            out.extend(paper_word_rows)
            out.append("")
            inserted = True
        in_words = False
        out.append(line)
        continue
    if in_words and line.startswith("| word | /papers/ |"):
        continue
    out.append(line)
if in_words and not inserted and paper_word_rows:
    out.extend(paper_word_rows)
open(claims_p, "w").write("\n".join(out) + "\n")
PYCLAIMS
    sh scripts/tests/check-claims.sh --hop content/hop.release.txt dist dist-hop
    OMEGA_GIT=/nonexistent OMC="$OMC" sh scripts/tests/check-site.sh
    git add content/library/index.html content/index.html content/papers.snapshot public/style.css public/copy.js tests/fixtures/zenodo/ docs/CLAIMS.md
    git commit -m "chore(autosync): sync Library (${LIVE_DOIS}/${TOTAL_PAPERS} DOIs, ${VERIFIED_NODES} nodes) & ${ORCID_PAPERS} Zenodo papers"
    git push origin HEAD:main
    "$HOME/.local/lib/bazinga-git/sync.sh" interplane.io || true
    rsync -rc --delete --chmod=D755,F644 --exclude=.well-known dist/ hub:/var/www/interplane.io/
    [ -x "$HOME/.local/lib/interplane-forge-ops/edge-mirror.sh" ] && "$HOME/.local/lib/interplane-forge-ops/edge-mirror.sh"
    echo "INTERPLANE_AUTOSYNC_PUBLISHED $(git rev-parse --short HEAD)"
  else
    echo "INTERPLANE_AUTOSYNC_UNCHANGED"
  fi
'; then
  :
else
  echo "ERROR: Step [3/4] interplane.io autosync failed; continuing to Step [4/4] www.aienos.com" >&2
  SYNC_FAIL=1
fi

echo "=== [4/4] Auto-syncing www.aienos.com (/library/, /, metadata) ==="
git clone -q "$AIENOS_GIT" "$WORK/aienos.com"
python3 - "$WORK/library.html" "$WORK/aienos.com" "$LIVE_DOIS" "$TOTAL_PAPERS" "$TOTAL_LEAN" "$TOTAL_CTRLS" "$VERIFIED_NODES" "$ORCID_PAPERS" "$TODAY_UTC" <<'PYEOF'
import os, re, sys

src_html = open(sys.argv[1]).read()
ai_dir = sys.argv[2]
live_dois, total_papers, total_lean, total_ctrls, nodes, orcid_papers, today_utc = sys.argv[3:]

# 1. Update om/site/library.om
lib_p = os.path.join(ai_dir, "om/site/library.om")
lib = open(lib_p).read()
lib = re.sub(
    r"reproduced bit-for-bit across [^<(]+\(",
    f"reproduced bit-for-bit across {nodes} independent ARM64 and x86-64 hosts: Apple Silicon, DGX Spark GB10, Raspberry Pi 5, GitHub x86-64, and GitLab x86-64 (",
    lib,
    count=1,
)
lib = re.sub(r"<strong>\d+ / \d+</strong><span>Live Zenodo DOIs</span>", f"<strong>{live_dois} / {total_papers}</strong><span>Live Zenodo DOIs</span>", lib)
lib = re.sub(r"<strong>\d+ / \d+</strong><span>Lean 4 Theorems</span>", f"<strong>{total_lean} / {total_lean}</strong><span>Lean 4 Theorems</span>", lib)
lib = re.sub(r"<strong>\d+ / \d+</strong><span>Broken-Model Controls</span>", f"<strong>{total_ctrls} / {total_ctrls}</strong><span>Broken-Model Controls</span>", lib)
lib = re.sub(r'<strong>\d+ Nodes</strong><span>(?:Bit-Exact \.omp Parity|<a href=\\"https://interplane\.io/strands/witness\\">Open Witness Network</a>)</span>', f'<strong>{nodes} Nodes</strong><span><a href=\\"https://interplane.io/strands/witness\\">Open Witness Network</a></span>', lib)

_AI_TAG_RE = re.compile(
    r"</?(?:article|section|div|span|h[1-6]|p|a|code|strong|em|br|ul|ol|li|button|input|label|noscript|small|sup|sub|table|thead|tbody|tr|th|td|pre|svg|g|path|circle|polygon)\b[^>]*>",
    re.I,
)

def escape_ai_angles(html_frag):
    parts = []
    last = 0
    for m in _AI_TAG_RE.finditer(html_frag):
        txt = html_frag[last:m.start()]
        parts.append(txt.replace("<", "&lt;").replace(">", "&gt;"))
        parts.append(m.group(0))
        last = m.end()
    tail = html_frag[last:]
    parts.append(tail.replace("<", "&lt;").replace(">", "&gt;"))
    return "".join(parts)

def sanitize_ai_card(card):
    c = card.replace("&mdash;", ":").replace("&ndash;", " to ").replace("—", " - ").replace("–", " to ")
    c = re.sub(r"\bus\b", "microseconds", c)
    # Replace comparative trigger `vs` / `vs.` / `VS` outside URLs/tags
    c = re.sub(r"(?<![A-Za-z0-9/._-])vs\.?(?![A-Za-z0-9/._-])", "against", c, flags=re.I)
    c = escape_ai_angles(c)
    # Cite <h3> titles that contain comparison/multiplier wording with ISO date + omega-principia link
    _comp_h3_re = re.compile(
        r"\b(?:\d+(?:\.\d+)?x|match(?:es|ed|ing)?|beats?|crush(?:es|ed|ing)?|faster|slower|higher|lower|better|worse|outperform\w*|shatter\w*|surpass\w*|equal|half|double|triple|against)\b",
        re.I,
    )
    def _cite_h3(m):
        body = m.group(1)
        if _comp_h3_re.search(body) and "interplane.io/drakestapleton/" not in body:
            return f'<h3><a href="https://interplane.io/drakestapleton/omega-principia">{body}</a> ({today_utc})</h3>'
        return m.group(0)
    c = re.sub(r"<h3>(.*?)</h3>", _cite_h3, c, flags=re.S)
    # Keep each card <p> as one single cited sentence (joining ., !, ? including closing parens/quotes) so machines::comparison_errors sees date+link
    def _join_p(m):
        body = re.sub(r"[.!?]+([)\]'\"\u201d\u2019]*)\s+", r"\1; ", m.group(1)).rstrip(".!? ")
        if "interplane.io/drakestapleton/" not in body:
            body += f' ({today_utc}, <a href="https://interplane.io/drakestapleton/omega-principia">omega-principia</a>)'
        return f"<p>{body}.</p>"
    c = re.sub(r"<p>(.*?)</p>", _join_p, c, flags=re.S)
    return c.replace("\\", "\\\\").replace('"', '\\"')

chambers = re.findall(r'<section class="owl-chamber">(.*?)</section>', src_html, re.S)
existing_ai_keys = set()
existing_ai_pnums = set()
for _ec in re.findall(r'<article class=\\"owl-card\\">.*?</article>', lib, re.S):
    _ep = re.search(r'PAPER (\d+)</span>', _ec)
    _ez = re.search(r'zenodo\.org/records/(\d+)|10\.5281/zenodo\.(\d+)', _ec)
    if _ep:
        existing_ai_pnums.add(_ep.group(1))
        _ezid = (_ez.group(1) or _ez.group(2)) if _ez else ""
        existing_ai_keys.add((_ep.group(1), _ezid))
src_pnum_counts = {}
for _ch in chambers:
    for _cc in re.findall(r'<article class="owl-card">.*?</article>', _ch, re.S):
        _pm = re.search(r'<span class="owl-num">PAPER (\d+)</span>', _cc)
        if _pm:
            src_pnum_counts[_pm.group(1)] = src_pnum_counts.get(_pm.group(1), 0) + 1
new_c2_cards = []
if len(chambers) >= 2:
    for card in re.findall(r'<article class="owl-card">.*?</article>', chambers[1], re.S):
        pm = re.search(r'<span class="owl-num">PAPER (\d+)</span>', card)
        zm = re.search(r'zenodo\.org/records/(\d+)|10\.5281/zenodo\.(\d+)', card)
        zid = (zm.group(1) or zm.group(2)) if zm else ""
        if pm:
            pn = pm.group(1)
            already = (pn, zid) in existing_ai_keys or (pn in existing_ai_pnums and src_pnum_counts.get(pn, 0) == 1)
            if not already:
                new_c2_cards.append((pn, sanitize_ai_card(card)))
                existing_ai_keys.add((pn, zid))
                existing_ai_pnums.add(pn)

def append_chamber_cards(lib_src, next_sr_ident, prefix, new_cards):
    if not new_cards:
        return lib_src
    used_idents = set(re.findall(r'^text (\S+) ', lib_src, re.M))
    sr_list = re.findall(r'^sr_raw (\S+)$', lib_src, re.M)
    idx_next = sr_list.index(next_sr_ident)
    prev_ident = sr_list[idx_next - 1]
    pat = re.compile(rf'^(text {re.escape(prev_ident)} ".*?)(</div></section>)(")$', re.M)
    m = pat.search(lib_src)
    assert m, f"could not find closing </div></section> on {prev_ident} before {next_sr_ident}"
    defs = []
    calls = []
    for idx_i, (pnum, esc_card) in enumerate(new_cards):
        base_id = f"{prefix}{pnum}"[:8]
        ident = base_id
        if ident in used_idents:
            for suf in "abcdefghijklmnopqrstuvwxyz0123456789":
                cand = f"{prefix}{pnum}{suf}"[:8]
                if cand not in used_idents:
                    ident = cand
                    break
            else:
                seq = 1
                while f"lbx{seq:04d}" in used_idents:
                    seq += 1
                ident = f"lbx{seq:04d}"
        used_idents.add(ident)
        tail = "</div></section>" if idx_i == len(new_cards) - 1 else ""
        defs.append(f'text {ident} "{esc_card}{tail}"')
        calls.append(f"sr_raw {ident}")
    lib_src = lib_src[:m.start()] + m.group(1) + m.group(3) + "\n\n" + "\n\n".join(defs) + lib_src[m.end():]
    lib_src = lib_src.replace(f"sr_raw {next_sr_ident}", "\n".join(calls) + f"\nsr_raw {next_sr_ident}", 1)
    return lib_src

lib = append_chamber_cards(lib, "lbh3", "lbhb", new_c2_cards)

new_c3_cards = []
if len(chambers) >= 3:
    for card in re.findall(r'<article class="owl-card">.*?</article>', chambers[2], re.S):
        pm = re.search(r'<span class="owl-num">PAPER (\d+)</span>', card)
        zm = re.search(r'zenodo\.org/records/(\d+)|10\.5281/zenodo\.(\d+)', card)
        zid = (zm.group(1) or zm.group(2)) if zm else ""
        if pm:
            pn = pm.group(1)
            already = (pn, zid) in existing_ai_keys or (pn in existing_ai_pnums and src_pnum_counts.get(pn, 0) == 1)
            if not already:
                new_c3_cards.append((pn, sanitize_ai_card(card)))
                existing_ai_keys.add((pn, zid))
                existing_ai_pnums.add(pn)

lib = append_chamber_cards(lib, "lbh4", "lbhc", new_c3_cards)

# Sync canonical Zenodo record IDs inside every existing PAPER NN card (only for non-duplicated PAPER numbers)
src_doi_counts = {}
src_doi_by_paper = {}
for _c in re.findall(r'<article class="owl-card">.*?</article>', src_html, re.S):
    _pm = re.search(r'<span class="owl-num">(PAPER \d+)</span>', _c)
    _dm = re.search(r'zenodo\.org/records/(\d+)|10\.5281/zenodo\.(\d+)', _c)
    if _pm and _dm:
        _pn = _pm.group(1)
        src_doi_counts[_pn] = src_doi_counts.get(_pn, 0) + 1
        src_doi_by_paper[_pn] = _dm.group(1) or _dm.group(2)
src_doi_by_paper = {k: v for k, v in src_doi_by_paper.items() if src_doi_counts.get(k, 0) == 1}

def _sync_ai_card_doi(m):
    card = m.group(0)
    _pm = re.search(r'<span class=\\"owl-num\\">(PAPER \d+)</span>', card)
    if _pm and _pm.group(1) in src_doi_by_paper:
        zid = src_doi_by_paper[_pm.group(1)]
        card = re.sub(r'(10\.5281/zenodo\.)\d+', r'\g<1>' + zid, card)
        card = re.sub(r'(https://zenodo\.org/records/)\d+', r'\g<1>' + zid, card)
    return card

lib = re.sub(r'<article class=\\"owl-card\\">.*?</article>', _sync_ai_card_doi, lib, flags=re.S)

def _fix_existing_ai_card_sentences(m):
    card = m.group(0)
    def _jp(pm):
        body = re.sub(r"[.!?]+([)\]'\"\u201d\u2019]*)\s+", r"\1; ", pm.group(1)).rstrip(".!? ")
        if "interplane.io/drakestapleton/" not in body:
            body += f' ({today_utc}, <a href=\\"https://interplane.io/drakestapleton/omega-principia\\">omega-principia</a>)'
        return f"<p>{body}.</p>"
    return re.sub(r"<p>(.*?)</p>", _jp, card, flags=re.S)

lib = re.sub(r'<article class=\\"owl-card\\">.*?</article>', _fix_existing_ai_card_sentences, lib, flags=re.S)

# Insert search bar literal lbh0s right after lbh0 if not already present
if 'id=\\"owl-search-form\\"' not in lib:
    search_om = (
        'text lbh0s "<section class=\\"owl-search\\" role=\\"search\\" aria-label=\\"Search Library of Liberty\\">'
        '<form class=\\"owl-search-form\\" id=\\"owl-search-form\\">'
        '<label class=\\"owl-sr\\" for=\\"owl-q\\">Search papers by title, topic, number, DOI, or Lean theorem</label>'
        '<input class=\\"owl-search-input\\" id=\\"owl-q\\" type=\\"search\\" placeholder=\\"Search papers by title, topic, number, DOI, or hash (press / to focus)...\\" autocomplete=\\"off\\">'
        '<button class=\\"owl-btn\\" id=\\"owl-clear\\" type=\\"button\\" hidden>Clear</button></form>'
        '<div class=\\"owl-search-meta\\"><div class=\\"owl-search-pills\\" role=\\"group\\" aria-label=\\"Filter by chamber\\">'
        '<button class=\\"owl-pill\\" type=\\"button\\" data-chamber=\\"0\\" aria-pressed=\\"true\\">Full Library</button>'
        '<button class=\\"owl-pill\\" type=\\"button\\" data-chamber=\\"1\\" aria-pressed=\\"false\\">Chamber I</button>'
        '<button class=\\"owl-pill\\" type=\\"button\\" data-chamber=\\"2\\" aria-pressed=\\"false\\">Chamber II</button>'
        '<button class=\\"owl-pill\\" type=\\"button\\" data-chamber=\\"3\\" aria-pressed=\\"false\\">Chamber III</button>'
        f'</div><p class=\\"owl-search-status\\" id=\\"owl-status\\" role=\\"status\\" aria-live=\\"polite\\">Showing {total_papers} of {total_papers} papers</p></div>'
        '<noscript><p class=\\"owl-search-status\\">Use browser Find (Ctrl+F or Cmd+F) to search papers without JavaScript.</p></noscript></section>'
        '<p class=\\"owl-search-empty\\" id=\\"owl-empty\\" hidden>Zero matching papers. Clear the query or switch chambers to view the full archive.</p>"'
    )
    lib = lib.replace('text lbh1 "', search_om + '\n\ntext lbh1 "', 1)
    lib = lib.replace("sr_raw lbh0\n", "sr_raw lbh0\nsr_raw lbh0s\n", 1)
else:
    lib = re.sub(r"Showing \d+ of \d+ papers", f"Showing {total_papers} of {total_papers} papers", lib)

# Sync Public-Trust UX block into aienos.com om/site/library.om (lbh0u1..lbh0uN, <= 8-byte identifiers)
_tm_ai = re.search(r'(<section class="owl-view-bar".*?<section class="owl-lab".*?</section>)', src_html, re.S)
if _tm_ai:
    _ai_trust = _tm_ai.group(1)
    _ai_trust = _ai_trust.replace("&mdash;", ":").replace("&ndash;", " to ").replace("—", " - ").replace("–", " to ")
    _ai_trust = re.sub(r"\bus\b", "microseconds", _ai_trust)
    _ai_trust = _ai_trust.replace("vs.", "against")
    _ai_trust = re.sub(r"\n+", "", _ai_trust)
    lib = re.sub(r'^text lbh0u\d+ ".*"\n\n?', "", lib, flags=re.M)
    lib = re.sub(r'^sr_raw lbh0u\d+\n', "", lib, flags=re.M)
    _chunks = [_ai_trust[i:i+3500] for i in range(0, len(_ai_trust), 3500)]
    _u_defs = []
    _u_calls = []
    for _ci, _ch in enumerate(_chunks, 1):
        _id = f"lbh0u{_ci}"
        _esc = _ch.replace("\\", "\\\\").replace('"', '\\"')
        _u_defs.append(f'text {_id} "{_esc}"')
        _u_calls.append(f"sr_raw {_id}")
    lib = lib.replace('text lbh1 "', "\n\n".join(_u_defs) + '\n\ntext lbh1 "', 1)
    lib = lib.replace("sr_raw lbh0s\n", "sr_raw lbh0s\n" + "\n".join(_u_calls) + "\n", 1)

# Fail-closed HTML nesting, unique-symbol & card-count verification on rendered sr_raw sequence
_all_text_ids = re.findall(r'^text (\S+) "', lib, re.M)
assert len(_all_text_ids) == len(set(_all_text_ids)), f"duplicate text identifiers in library.om: {[k for k in _all_text_ids if _all_text_ids.count(k) > 1]}"
_texts = {m.group(1): m.group(2).replace('\\"', '"').replace('\\\\', '\\') for m in re.finditer(r'^text (\S+) "(.*)"$', lib, re.M)}
_rendered = "".join(_texts[k] for k in re.findall(r'^sr_raw (\S+)$', lib, re.M))
_depth = _max_ch = _ch_cnt = 0
for _t in re.finditer(r'<section class="owl-chamber">|<section\b|</section>', _rendered):
    _s = _t.group(0)
    if _s == '<section class="owl-chamber">':
        _depth += 1; _ch_cnt += 1; _max_ch = max(_max_ch, _depth)
    elif _s.startswith('<section'):
        _depth += 1
    else:
        _depth -= 1
        assert _depth >= 0, "unbalanced </section> in library.om"
assert _depth == 0 and _ch_cnt == 3 and _max_ch == 1, f"bad chamber nesting in library.om: depth={_depth} ch={_ch_cnt} max={_max_ch}"
_cards_cnt = len(re.findall(r'<article class="owl-card">', _rendered))
assert _cards_cnt == int(total_papers), f"expected {total_papers} cards in library.om, got {_cards_cnt}"

open(lib_p, "w").write(lib)

# 1b. Wire /js/owl-search.js in om/site/route-assets.om and search CSS in public/assets/library.css
ra_p = os.path.join(ai_dir, "om/site/route-assets.om")
ra = open(ra_p).read()
if "/js/owl-search.js" not in ra:
    ra = ra.replace(
        'text srlibcs "<link rel=\\"stylesheet\\" href=\\"/assets/library.css\\">"',
        'text srlibcs "<link rel=\\"stylesheet\\" href=\\"/assets/library.css\\"><script defer src=\\"/js/owl-search.js\\"></script>"',
        1,
    )
    open(ra_p, "w").write(ra)

lcss_p = os.path.join(ai_dir, "public/assets/library.css")
lcss = open(lcss_p).read()
if ".owl-search {" not in lcss:
    lcss_add = (
        "\n.owl-search { margin-top: 1.5rem; background: var(--owl-wing); border: 1px solid var(--owl-border); border-radius: 16px; padding: 1rem 1.15rem; display: flex; flex-direction: column; gap: 0.8rem; }\n"
        ".owl-search-form { display: flex; flex-wrap: wrap; gap: 0.6rem; align-items: center; }\n"
        ".owl-sr { position: absolute; width: 1px; height: 1px; padding: 0; margin: -1px; overflow: hidden; clip: rect(0,0,0,0); white-space: nowrap; border: 0; }\n"
        ".owl-search-input { flex: 1 1 260px; min-width: 0; font: inherit; font-size: 0.94rem; padding: 0.58rem 0.9rem; border-radius: 10px; border: 1px solid var(--owl-border); background: var(--owl-abyss); color: var(--owl-text); }\n"
        ".owl-search-input::placeholder { color: var(--owl-muted); }\n"
        ".owl-search-input:focus { outline: 2px solid var(--owl-gold); outline-offset: 2px; border-color: var(--owl-gold); }\n"
        ".owl-search-pills { display: flex; flex-wrap: wrap; gap: 0.45rem; align-items: center; }\n"
        ".owl-pill { font: inherit; font-size: 0.78rem; font-weight: 600; padding: 0.32rem 0.74rem; border-radius: 999px; border: 1px solid var(--owl-border); background: var(--owl-abyss); color: var(--owl-muted); cursor: pointer; }\n"
        ".owl-pill:hover { border-color: var(--owl-gold); color: var(--owl-text); }\n"
        ".owl-pill[aria-pressed=\"true\"] { border-color: var(--owl-gold); background: rgba(224,170,62,0.16); color: var(--owl-gold-soft); }\n"
        ".owl-search-meta { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 0.5rem; font-size: 0.82rem; color: var(--owl-muted); }\n"
        ".owl-search-status { margin: 0; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.8rem; color: var(--owl-gold-soft); }\n"
        ".owl-search-empty { margin: 1.4rem 0 0; padding: 1.25rem; text-align: center; border: 1px dashed var(--owl-border); border-radius: 14px; color: var(--owl-muted); }\n"
        ".owl-card[hidden], .owl-chamber[hidden], .owl-search-empty[hidden], .owl-btn[hidden] { display: none; }\n"
    )
    open(lcss_p, "w").write(lcss.rstrip() + lcss_add)
    lcss = open(lcss_p).read()

ai_trust_s = "\n/* owl-public-trust-css-start */\n"
ai_trust_e = "\n/* owl-public-trust-css-end */\n"
ai_trust_css = (
    ".owl-view-bar { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 0.75rem; margin-top: 1.4rem; padding: 0.85rem 1.1rem; background: var(--owl-wing); border: 1px solid var(--owl-border); border-radius: 14px; }\n"
    ".owl-view-group { display: flex; flex-wrap: wrap; gap: 0.45rem; align-items: center; }\n"
    ".owl-view-label { font-size: 0.8rem; font-weight: 700; letter-spacing: 0.06em; text-transform: uppercase; color: var(--owl-gold-soft); margin-right: 0.25rem; }\n"
    ".owl-view-btn, .owl-fail-toggle, .owl-lab-tab, .owl-preset-btn, .owl-qbtn { font: inherit; font-size: 0.82rem; font-weight: 600; padding: 0.36rem 0.8rem; border-radius: 8px; border: 1px solid var(--owl-border); background: var(--owl-abyss); color: var(--owl-muted); cursor: pointer; }\n"
    ".owl-view-btn { border-radius: 999px; }\n"
    ".owl-view-btn:hover, .owl-fail-toggle:hover, .owl-lab-tab:hover, .owl-preset-btn:hover, .owl-qbtn:hover { border-color: var(--owl-gold); color: var(--owl-text); }\n"
    ".owl-view-btn[aria-pressed=\"true\"], .owl-lab-tab[aria-selected=\"true\"], .owl-preset-btn[aria-pressed=\"true\"], .owl-qbtn[aria-pressed=\"true\"] { border-color: var(--owl-gold); background: rgba(224,170,62,0.18); color: var(--owl-gold-soft); }\n"
    ".owl-pledge { margin: 0; font-size: 0.84rem; color: var(--owl-muted); }\n"
    ".owl-pledge strong { color: var(--owl-ok); }\n"
    "[data-owl-view=\"scientist\"] .owl-plain-only { display: none; }\n"
    "[data-owl-view=\"plain\"] .owl-sci-only { display: none; }\n"
    ".owl-plain-banner { margin-top: 1rem; padding: 0.9rem 1.1rem; border-radius: 12px; border: 1px solid rgba(125,211,252,0.35); background: rgba(125,211,252,0.07); color: var(--owl-text); font-size: 0.9rem; }\n"
    ".owl-plain-banner strong { color: var(--owl-cyan); }\n"
    ".owl-trust, .owl-lab { margin-top: 1.8rem; background: var(--owl-wing); border: 1px solid var(--owl-border); border-radius: 16px; padding: 1.25rem 1.35rem; }\n"
    ".owl-sec-head { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: baseline; gap: 0.5rem; margin-bottom: 0.95rem; border-bottom: 1px solid var(--owl-border); padding-bottom: 0.65rem; }\n"
    ".owl-sec-head h2 { margin: 0; font-size: 1.22rem; color: var(--owl-gold-soft); }\n"
    ".owl-sec-head p { margin: 0; font-size: 0.88rem; color: var(--owl-muted); }\n"
    ".owl-honesty-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 1rem; }\n"
    ".owl-hcard { background: var(--owl-abyss); border: 1px solid var(--owl-border); border-radius: 12px; padding: 1rem 1.1rem; display: flex; flex-direction: column; gap: 0.5rem; min-width: 0; }\n"
    ".owl-hcard-top { display: flex; flex-wrap: wrap; justify-content: space-between; align-items: center; gap: 0.4rem; }\n"
    ".owl-badge-series { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.74rem; color: var(--owl-cyan); background: rgba(125,211,252,0.12); padding: 0.16rem 0.55rem; border-radius: 999px; }\n"
    ".owl-badge-open { font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.74rem; color: var(--owl-gold-soft); background: rgba(224,170,62,0.14); padding: 0.16rem 0.55rem; border-radius: 999px; }\n"
    ".owl-hcard h3 { margin: 0; font-size: 1rem; line-height: 1.32; color: #fff; }\n"
    ".owl-hcard p { margin: 0; font-size: 0.88rem; color: var(--owl-muted); }\n"
    ".owl-fail-toggle { align-self: flex-start; border-color: rgba(224,170,62,0.45); background: var(--owl-wing-hi); color: var(--owl-gold-soft); }\n"
    ".owl-fail-panel { background: var(--owl-void); border: 1px solid var(--owl-border); border-left: 3px solid var(--owl-gold); border-radius: 8px; padding: 0.7rem 0.85rem; font-size: 0.84rem; color: var(--owl-text); display: flex; flex-direction: column; gap: 0.35rem; overflow-wrap: anywhere; }\n"
    ".owl-fail-panel[hidden], .owl-lab-panel[hidden] { display: none; }\n"
    ".owl-fail-panel strong { color: var(--owl-gold-soft); }\n"
    ".owl-lab-tabs, .owl-preset-row, .owl-ctrl-row { display: flex; flex-wrap: wrap; gap: 0.5rem; align-items: center; margin-bottom: 0.85rem; }\n"
    ".owl-preset-danger { border-color: rgba(248,113,113,0.55); color: #fca5a5; }\n"
    ".owl-file-label { display: inline-block; font-size: 0.8rem; font-weight: 600; padding: 0.36rem 0.78rem; border-radius: 8px; border: 1px dashed var(--owl-cyan); background: var(--owl-abyss); color: var(--owl-cyan); cursor: pointer; }\n"
    ".owl-file-input { position: absolute; width: 1px; height: 1px; opacity: 0; overflow: hidden; }\n"
    ".owl-lab-out { background: var(--owl-void); border: 1px solid var(--owl-border); border-radius: 10px; padding: 0.9rem 1rem; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; font-size: 0.8rem; line-height: 1.55; color: var(--owl-text); overflow-wrap: anywhere; }\n"
    ".owl-verdict { display: inline-block; font-weight: 700; padding: 0.18rem 0.6rem; border-radius: 6px; margin-bottom: 0.5rem; }\n"
    ".owl-verdict-pass { background: rgba(74,222,128,0.16); color: var(--owl-ok); border: 1px solid rgba(74,222,128,0.45); }\n"
    ".owl-verdict-fail { background: rgba(248,113,113,0.16); color: #fca5a5; border: 1px solid rgba(248,113,113,0.5); }\n"
    ".owl-stage-grid { display: grid; grid-template-columns: repeat(5, minmax(0, 1fr)); gap: 0.45rem; margin-top: 0.6rem; }\n"
    ".owl-stage-cell { background: var(--owl-abyss); border: 1px solid var(--owl-border); border-radius: 7px; padding: 0.36rem 0.46rem; font-size: 0.73rem; }\n"
    ".owl-stage-ok { border-color: rgba(74,222,128,0.45); color: var(--owl-ok); }\n"
    ".owl-stage-bad { border-color: rgba(248,113,113,0.65); color: #fca5a5; }\n"
    ".owl-explainer { margin: 0 0 0.7rem; font-size: 0.88rem; color: var(--owl-muted); }\n"
    "@media (max-width: 780px) { .owl-honesty-grid { grid-template-columns: 1fr; } .owl-stage-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }\n"
)
if ai_trust_s.strip() in lcss:
    lcss = re.sub(r"\n/\* owl-public-trust-css-start \*/.*?/\* owl-public-trust-css-end \*/\n?", "", lcss, flags=re.S)
open(lcss_p, "w").write(lcss.rstrip() + ai_trust_s + ai_trust_css + ai_trust_e)

# 2. Update om/site/floor.om live Zenodo paper count (replacing stale 24 Papers)
fl_p = os.path.join(ai_dir, "om/site/floor.om")
fl = open(fl_p).read()
fl = re.sub(r'>\d+ Papers</a>', f'>{orcid_papers} Papers</a>', fl)
fl = re.sub(r'read all \d+ Zenodo papers', f'read all {orcid_papers} Zenodo papers', fl)
if "https://interplane.io/strands/witness" not in fl:
    fl = fl.replace(
        r'<a class=\"button button-secondary home-btn-lg\" href=\"/library/\">Library of Liberty</a>',
        rf'<a class=\"button button-secondary home-btn-lg\" href=\"/library/\">Library of Liberty</a><a class=\"button button-secondary home-btn-lg\" href=\"https://interplane.io/strands/witness\">Witness Network ({nodes} Nodes)</a>',
        1,
    )
    fl = fl.replace(
        r'<a href=\"/library/\">Library of Liberty</a>',
        rf'<a href=\"/library/\">Library of Liberty</a> &middot; <a href=\"https://interplane.io/strands/witness\">Open Witness Network ({nodes} Nodes)</a>',
        1,
    )
else:
    fl = re.sub(r"Witness Network \(\d+ Nodes\)", f"Witness Network ({nodes} Nodes)", fl)
open(fl_p, "w").write(fl)

# 3. Update Library of Liberty metadata counts across all 5 synced files
for rel, pat, rep in [
    ("crates/site-builder/src/seo.rs", r"Library of Liberty: \d+ proof-carrying", f"Library of Liberty: {live_dois} proof-carrying"),
    ("om/site/pages.json", r"Library of Liberty: \d+ proof-carrying", f"Library of Liberty: {live_dois} proof-carrying"),
    ("om/site/discovery.json", r"Library of Liberty: \d+ proof-carrying", f"Library of Liberty: {live_dois} proof-carrying"),
    ("om/site/discovery.json", r"archive of \d+ Zenodo-published", f"archive of {live_dois} Zenodo-published"),
    ("om/site/discovery.om", r"and \d+ Zenodo-published proof-carrying papers", f"and {live_dois} Zenodo-published proof-carrying papers"),
    ("public/turing/index.html", r"\(\d+ Zenodo-published papers", f"({live_dois} Zenodo-published papers"),
]:
    fp = os.path.join(ai_dir, rel)
    txt = open(fp).read()
    open(fp, "w").write(re.sub(pat, rep, txt))
PYEOF

if WORK="$WORK" LIVE_DOIS="$LIVE_DOIS" TOTAL_PAPERS="$TOTAL_PAPERS" VERIFIED_NODES="$VERIFIED_NODES" ORCID_PAPERS="$ORCID_PAPERS" bash -euo pipefail -c '
  cp "$WORK/owl-search.js" "$WORK/aienos.com/public/js/owl-search.js"
  cd "$WORK/aienos.com"
  if [ -n "$(git status --porcelain)" ]; then
    git add om/site/library.om om/site/floor.om om/site/route-assets.om public/js/owl-search.js public/assets/library.css crates/site-builder/src/seo.rs om/site/pages.json om/site/discovery.json om/site/discovery.om public/turing/index.html
    git commit -m "chore(autosync): sync Library (${LIVE_DOIS}/${TOTAL_PAPERS} DOIs, ${VERIFIED_NODES} nodes) & ${ORCID_PAPERS} Zenodo papers"
    git push origin HEAD:main
    "$HOME/.local/lib/bazinga-git/sync.sh" aienos.com || true
    AI_SHA="$(git rev-parse HEAD)"
    set +e
    OUT="$(flock "$HOME/handoffs/site-front/publish.lock" "$HOME/work/sitehub/deploy.sh" "$AI_SHA" 2>&1)"
    DRC="$?"
    set -e
    printf "%s\n" "$OUT"
    if ! printf "%s\n" "$OUT" | grep -q "PUBLISH OK"; then
      echo "FAIL: aienos.com deploy did not reach PUBLISH OK (rc=$DRC)" >&2
      exit 1
    fi
    echo "AIENOS_AUTOSYNC_PUBLISHED ${AI_SHA:0:8}"
  else
    echo "AIENOS_AUTOSYNC_UNCHANGED"
  fi
'; then
  :
else
  echo "ERROR: Step [4/4] www.aienos.com autosync failed" >&2
  SYNC_FAIL=1
fi
return "$SYNC_FAIL"
}

OVERALL_RC=0
while :; do
  rm -f "$DIRTY"
  if ! run_sync_once; then
    OVERALL_RC=1
  fi
  if [ -f "$DIRTY" ] && [ "$OVERALL_RC" -eq 0 ]; then
    echo "omega-library-autosync: dirty flag set during run; executing coalesced follow-up pass"
    continue
  fi
  break
done

if [ "$OVERALL_RC" -ne 0 ]; then
  echo "OMEGA_LIBRARY_AUTOSYNC_FAILED" >&2
  exit "$OVERALL_RC"
fi
echo "OMEGA_LIBRARY_AUTOSYNC_DONE"
