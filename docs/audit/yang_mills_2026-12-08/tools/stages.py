"""Per-stage audit of om2 capsule programs.

For every `fn run_stage*` body: count `if` predicates and how many are built only
from numeric literals. A stage whose physics-bearing predicates are all literal can
never fail on any input: its PASS is decided when the source is written.
Also records whether the file reads anything beyond a <=4-byte stdin command word.
"""
import os, re, sys, json
ROOT, INV, OUT = sys.argv[1], sys.argv[2], sys.argv[3]
OPS = {'le','ge','lt','gt','eq','ne','add','sub','mul','div','mod','and','or','xor',
       'shl','shr','not','neg','ulong','long','uint','int','f64','f32','uchar','bool',
       'ushort','short','band','bor','bxor','min','max','abs'}
NUM = re.compile(r'^-?(0x[0-9a-fA-F]+|\d+(\.\d+)?([eE][-+]?\d+)?(f64|f32)?)$')
inv = json.load(open(INV))
out = []
for r in inv:
    src = open(os.path.join(ROOT, 'src', r['file']), errors='replace').read().split('\n')
    reads = [l.strip() for l in src if re.search(r'\bread\b', l) and not l.strip().startswith(('note', 'text'))]
    cmd_only = all(re.search(r'read 0 in_buf 0 [0-9]\b', l) for l in reads)
    stages, cur = {}, None
    for l in src:
        t = l.strip().split()
        if t[:1] == ['fn']:
            cur = t[1] if t[1].startswith('run_stage') else None
            if cur: stages[cur] = dict(ifs=0, const=0, loops=0, calls=set())
            continue
        if cur and t:
            if t[0] == 'if':
                stages[cur]['ifs'] += 1
                rest = t[1:]
                if rest and all(x in OPS or NUM.match(x) for x in rest) and any(NUM.match(x) for x in rest):
                    stages[cur]['const'] += 1
            elif t[0] in ('for', 'while'):
                stages[cur]['loops'] += 1
    taut = [s for s, v in stages.items() if v['ifs'] and v['const'] == v['ifs']]
    out.append(dict(file=r['file'], category=r['category'], reads_beyond_cmd=bool(reads) and not cmd_only,
                    n_stages=len(stages), tautological_stages=sorted(taut),
                    stage_detail={k: dict(ifs=v['ifs'], const=v['const'], loops=v['loops']) for k, v in stages.items()}))
json.dump(out, open(OUT, 'w'), indent=1)
cap = [o for o in out if o['n_stages']]
print('files with run_stage* :', len(cap))
print('  with >=1 all-literal stage:', sum(1 for o in cap if o['tautological_stages']))
print('  with ALL stages all-literal:', sum(1 for o in cap if len(o['tautological_stages']) == o['n_stages']))
print('  reading any input beyond stdin command word:', sum(1 for o in cap if o['reads_beyond_cmd']))
print('files without run_stage*:', len(out) - len(cap), ' of which read real input:', sum(1 for o in out if not o['n_stages'] and o['reads_beyond_cmd']))
