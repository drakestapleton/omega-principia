"""Static classifier for om2 SU(3)/Yang-Mills programs (audit 2026-12-08).

For each file reports: lines, functions, loops, real input reads (a <=9-byte stdin
read into in_buf is only a CLI command word and is not counted), large f64 lattice
arrays, RNG/update keywords, total `if` predicates, and `if` predicates built only
from numeric literals (constant predicates whose outcome cannot depend on any
computation).

Usage: python3 -I om_classify.py <repo_root> <out.json>
"""
import os, re, sys, json
from collections import Counter

ROOT = sys.argv[1]
OUT = sys.argv[2]
PAT = re.compile(r'(su3|yang|mass_gap|balaban|clay|osterwalder|glueball|polyakov)', re.I)
OPS = {'le','ge','lt','gt','eq','ne','add','sub','mul','div','mod','and','or','xor',
       'shl','shr','not','neg','ulong','long','uint','int','f64','f32','uchar','bool',
       'ushort','short','true','false','band','bor','bxor','min','max','abs'}
NUM = re.compile(r'^-?(0x[0-9a-fA-F]+|\d+(\.\d+)?([eE][-+]?\d+)?(f64|f32)?)$')
RNG = re.compile(r'heatbath|overrelax|xorshift|splitmix|philox|metropolis|cabibbo|rng_|prng|lcg', re.I)

rows = []
for name in sorted(os.listdir(os.path.join(ROOT, 'src'))):
    if not name.endswith('.om') or not PAT.search(name):
        continue
    with open(os.path.join(ROOT, 'src', name), errors='replace') as fh:
        lines = fh.read().split('\n')
    r = dict(file=name, lines=len(lines), fns=0, loops=0, reads=0, big_arrays=0,
             rng=0, ifs=0, const_ifs=0, pass_texts=0)
    for ln in lines:
        t = ln.strip().split()
        if not t:
            continue
        k = t[0]
        if k == 'fn':
            r['fns'] += 1
        elif k in ('for', 'while'):
            r['loops'] += 1
        elif k == 'if':
            r['ifs'] += 1
            rest = t[1:]
            if rest and all(x in OPS or NUM.match(x) for x in rest) and any(NUM.match(x) for x in rest):
                r['const_ifs'] += 1
        elif k == 'global' and len(t) >= 4 and t[-1].isdigit() and int(t[-1]) >= 10000 and t[2] in ('f64', 'f32'):
            r['big_arrays'] += 1
        elif k == 'text' and 'PASS' in ln and '=' in ln:
            r['pass_texts'] += 1
        if re.search(r'\bread\b', ln) and k not in ('note', 'text') and not re.search(r'read 0 in_buf 0 [0-9]\b', ln):
            r['reads'] += 1
        if RNG.search(ln) and k not in ('note', 'text'):
            r['rng'] += 1
    r['publish_variant'] = name.endswith('_publish.om')
    r['capsule'] = any('OMSC01' in l or 'cap_put64' in l for l in lines)
    if r['big_arrays'] and r['rng']:
        cat = 'A_simulation_engine'
    elif r['reads']:
        cat = 'B_reads_input'
    elif r['const_ifs'] and r['const_ifs'] >= 0.5 * max(r['ifs'], 1) and r['pass_texts']:
        cat = 'C_constant_check_capsule'
    elif r['capsule']:
        cat = 'D_capsule_mixed'
    else:
        cat = 'E_other_compute'
    r['category'] = cat
    rows.append(r)

with open(OUT, 'w') as fh:
    json.dump(rows, fh, indent=1)
print('files', len(rows))
for k, v in sorted(Counter(r['category'] for r in rows).items()):
    print(f'{k:28s} {v}')
print('const_ifs total', sum(r['const_ifs'] for r in rows), 'of ifs', sum(r['ifs'] for r in rows))
