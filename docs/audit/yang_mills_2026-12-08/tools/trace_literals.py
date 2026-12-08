#!/usr/bin/env python3
"""Trace literal integers in capsule physics stages to raw data files in the repo.

For each capsule (src/omsci_*.om), extract integer literals (>=3 significant digits,
not round powers of 10) from functions named run_stage*/check_* (excluding the capsule
builder), then search for decimal renderings (N/10^k, k=0..6) in:
  RAW  = receipts/**, experiments/** files with data extensions (.txt .log .tsv .csv .out .json)
  MD   = receipts/*.md (summary receipts: claims, not logs)
  FIT  = src/su3_*_fit.om / other non-omsci src (analyzers that may hardcode the same data)
Output JSON with per-capsule hit tables.
"""
import json, os, re, sys

REPO = sys.argv[1]
OUT = sys.argv[2]
caps = sys.argv[3:]

def read(p):
    with open(p, 'r', errors='replace') as f:
        return f.read()

def stage_bodies(src):
    bodies = []
    cur = None
    for line in src.splitlines():
        m = re.match(r'^fn (\S+)', line)
        if m:
            name = m.group(1)
            infra = re.match(r'(oflush|oput|ostr|ohex|odec|ofix|gf_|mix64|put|get|cap_|frame_|write_stage|set_wit|rechain|verify_|build_|save_tmp|restore_tmp|pack_lean|run_tamper|main|copy_|neg_ctrl|tamper|digest|hash|pF64|pU64|pStr|fSqrt|fLog|fExp|fAbs)', name)
            if (os.environ.get('ALLFN') and not infra) or (re.match(r'(run_stage|check_|chk_)', name) and 'capsule' not in name):
                cur = [name, []]
            else:
                cur = None
            continue
        if line.startswith('end') and cur is not None:
            bodies.append(cur); cur = None; continue
        if cur is not None:
            cur[1].append(line)
    return bodies

def literals(lines):
    out = set()
    for l in lines:
        s = l.strip()
        if s.startswith('note') or s.startswith('ret '):
            continue
        for tok in re.findall(r'(?<![0-9a-fA-Fx.])([0-9]{3,})(?![0-9.])', s):
            n = int(tok)
            t = tok.rstrip('0')
            if len(t) < 3:  # too few significant digits (e.g. 1000, 2500)
                continue
            out.add(tok)
    return sorted(out, key=lambda x: int(x))

def renderings(tok):
    n = int(tok)
    r = set()
    for k in range(0, 7):
        if k == 0:
            r.add(tok)
            continue
        ip, fp = divmod(n, 10 ** k)
        s = f"{ip}.{fp:0{k}d}"
        r.add(s)
    return r

DATA_EXT = ('.txt', '.log', '.tsv', '.csv', '.out', '.json', '.jsonl')
raw_files, md_files, src_files = [], [], []
YM_DIRS = [os.path.join(REPO,'receipts')] + [os.path.join(REPO,'experiments',d) for d in os.listdir(os.path.join(REPO,'experiments')) if re.match(r'(ym_|yang_mills|physics_1pflop_gauge|frontier_8h|holon)', d)]
for topdir in YM_DIRS:
    top = 'receipts' if topdir.endswith('receipts') else 'experiments'
    for dp, dn, fn in os.walk(topdir):
        for f in fn:
            p = os.path.join(dp, f)
            if f.endswith(DATA_EXT):
                raw_files.append(p)
            elif f.endswith('.md') and top == 'receipts':
                md_files.append(p)
for f in os.listdir(os.path.join(REPO, 'src')):
    if f.endswith('.om') and not f.startswith('omsci_'):
        src_files.append(os.path.join(REPO, 'src', f))

cache = {}

def content(p):
    if p not in cache:
        try:
            cache[p] = read(p)
        except Exception:
            cache[p] = ''
    return cache[p]

INDEX = {}
NUM = re.compile(r'(?<![0-9.])-?([0-9]+(?:\.[0-9]+)?)')
def build_index(files, tag):
    for p in files:
        rel = os.path.relpath(p, REPO)
        for m in NUM.finditer(content(p)):
            t = m.group(1)
            keys = {t}
            if '.' in t:
                ip, fp = t.split('.')
                for k in range(1, len(fp)):
                    keys.add(ip + '.' + fp[:k])           # truncation
                    # rounding
                    v = round(float(t), k)
                    keys.add(f"{v:.{k}f}")
            for k in keys:
                INDEX.setdefault((tag, k), set()).add(rel)

def search_idx(forms, tag):
    out = set()
    for f in forms:
        if '.' not in f and len(f) < 5:
            continue
        out |= INDEX.get((tag, f), set())
    return sorted(out)

def search(forms, files):
    hits = []
    pats = [re.compile(r'(?<![0-9.])' + re.escape(f) + r'(?![0-9])') for f in forms if ('.' in f or len(f) >= 5)]
    # decimal forms may be followed by more digits in a log (truncation): allow prefix match for >=4 sig digits
    pref = [re.compile(r'(?<![0-9.])' + re.escape(f) + r'[0-9]*') for f in forms if '.' in f and len(f.replace('.', '').lstrip('0')) >= 4]
    for p in files:
        c = content(p)
        for pat in pats:
            m = pat.search(c)
            if m:
                hits.append((os.path.relpath(p, REPO), m.group(0), 'exact')); break
        else:
            for pat in pref:
                m = pat.search(c)
                if m:
                    hits.append((os.path.relpath(p, REPO), m.group(0), 'prefix')); break
    return hits

build_index(raw_files, 'raw'); build_index(md_files, 'md'); build_index(src_files, 'src')
print('indexed', len(raw_files), len(md_files), len(src_files), flush=True)
result = {}
for cap in caps:
    path = os.path.join(REPO, 'src', cap)
    src = read(path)
    rec = {'stages': {}}
    for name, lines in stage_bodies(src):
        lits = literals(lines)
        if not lits:
            continue
        rows = []
        for tok in lits:
            forms = renderings(tok)
            rows.append({'lit': tok,
                         'raw_all': search_idx(forms, 'raw'),
                         'raw': search_idx(forms, 'raw')[:6],
                         'md': search_idx(forms, 'md')[:4],
                         'srcfit': search_idx(forms, 'src')[:4]})
        rec['stages'][name] = rows
    allrows = [r for v in rec['stages'].values() for r in v]
    from collections import Counter
    cnt = Counter(f for r in allrows for f in r['raw_all'])
    rec['top_raw_files'] = cnt.most_common(5)
    pass
    rec['n_lits'] = len(allrows)
    rec['n_raw_hit'] = sum(1 for r in allrows if r['raw'])
    rec['n_md_hit'] = sum(1 for r in allrows if r['md'])
    rec['n_src_hit'] = sum(1 for r in allrows if r['srcfit'])
    result[cap] = rec
    print(f"{cap}: lits={rec['n_lits']} raw_hits={rec['n_raw_hit']} md_hits={rec['n_md_hit']} src_hits={rec['n_src_hit']}", flush=True)

json.dump(result, open(OUT, 'w'), indent=1)
