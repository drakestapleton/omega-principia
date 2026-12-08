import json, sys, re
from collections import Counter
d = json.load(open(sys.argv[1]))
out = {}
for cap, v in d.items():
    rows = [r for st in v['stages'].values() for r in st]
    seen = {}
    for r in rows: seen[r['lit']] = r
    rows = list(seen.values())
    def sig(t): return len(t.rstrip('0').lstrip('0'))
    strong = [r for r in rows if sig(r['lit']) >= 5]
    cnt_all = Counter(f for r in rows for f in r['raw_all'])
    cnt_s = Counter(f for r in strong for f in r['raw_all'])
    top = cnt_all.most_common(1)
    tops = cnt_s.most_common(1)
    frac = (top[0][1] / len(rows)) if top and rows else 0
    out[cap] = dict(n=len(rows), n5=len(strong),
                    top_file=top[0][0] if top else None, top_n=top[0][1] if top else 0,
                    frac=round(frac, 2),
                    top5_file=tops[0][0] if tops else None, top5_n=tops[0][1] if tops else 0,
                    n5_any_raw=sum(1 for r in strong if r['raw_all']))
    print(f"{cap.replace('omsci_','')[:52]:52s} n={len(rows):3d} top={out[cap]['top_n']:3d} ({frac:.2f}) n5={len(strong):3d} n5_hit={out[cap]['n5_any_raw']:3d} top5={out[cap]['top5_n']:3d} {out[cap]['top5_file'] or ''}")
json.dump(out, open(sys.argv[2], 'w'), indent=1)
