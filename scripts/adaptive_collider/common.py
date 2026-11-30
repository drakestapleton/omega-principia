"""Process boundary, registered corpus and replay artifacts for the host referee."""
import hashlib
import itertools
import json
import os
import platform
import resource
import subprocess
import tempfile
import time
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXP = ROOT / "experiments/adaptive_collider"
PROTOCOL = EXP / "protocol.tsv"
RULES = ("floor_bits", "ceil_bits", "greedy", "lookahead")
ONE = bytes([3, 0, 1, 0, 0, 0])
FRED = bytes([5, 0, 1, 0, 7, 5])
TRAP = bytes([5, 0, 1, 0, 5, 4])


def encode(obj):
    return (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def filehash(path):
    return digest(Path(path).read_bytes())


def cpu():
    who = (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)
    return sum(t for w in who for t in resource.getrusage(w)[:2])


def call(command, data=b"", timeout=5, cwd=None):
    return subprocess.run(command, input=data, capture_output=True, cwd=cwd,
                          timeout=timeout, check=True, env={"PATH": os.defpath, "LC_ALL": "C"}).stdout


def value(folder, name, data, *, private=False, timeout=5):
    path = folder / name
    if private and platform.system() == "Linux":
        from isolation import isolated
        output = isolated(path,data,timeout)
    else:
        output = call([str(path)],data,timeout)
    if len(output) != 1:
        raise ValueError(f"{name}: invalid depth frame")
    return output[0]


def vote(folder, case, mask, rules=RULES):
    return [value(folder, rule, case, private=True) if mask & 1 << i else 255
            for i, rule in enumerate(rules)]


def decision(folder, mask, case, truth, votes, mode="controller"):
    return value(folder, mode, bytes([mask, case[0], truth, *votes]))


def labels(folder, case):
    a, b = (value(folder, which, case) for which in ("oracle", "reference"))
    if a != b:
        raise ValueError(f"reference conflict on {case.hex()}")
    return a


def manifest(folder, compiler):
    names = (*RULES, "oracle", "reference", "controller", "score")
    return {"compiler": filehash(compiler), "protocol": filehash(PROTOCOL),
            "programs": {n: [filehash(folder/(n+".om")), filehash(folder/n)] for n in names}}


def receipt(folder, env, case=ONE, mask=3, seed=0, rules=RULES):
    votes = vote(folder, case, mask, rules)
    disagreement = decision(folder, mask, case, 255, votes)
    truth = value(folder, "oracle", case)
    kept = decision(folder, mask, case, truth, votes)
    return {"version": 1, "canonicalization": "adjacency-v1", "case": case.hex(),
            "manifest": env, "seed": seed, "before": mask, "votes": votes,
            "label": truth, "after": kept, "rules": list(rules),
            "disagreement": disagreement, "reason": "disagreement" if disagreement else "fixed-order"}


def packet(record):
    return encode({"sha256": digest(encode(record)), "record": record})


def replay(folder, env, blob, case, mask, seed, rules=RULES):
    item = json.loads(blob)
    if packet(item["record"]) != blob:
        raise ValueError("receipt integrity")
    fresh = receipt(folder, env, case, mask, seed, rules)
    for field in ("manifest", "label", *fresh):
        if item["record"].get(field) != fresh[field]:
            raise ValueError(f"receipt {field} mismatch")
    if packet(fresh) != blob:
        raise ValueError("receipt field or encoding mismatch")
    return fresh


def raw_cases(n):
    def extend(rows):
        v = len(rows)
        if v == n:
            yield bytes([n, *rows, *([0] * (5-n))])
            return
        for row in range(1 << v):
            if all(not row >> i & 1 or row & rows[i] == rows[i] for i in range(v)):
                yield from extend([*rows, row])
    yield from extend([])


def adjacency(wire):
    n = wire[0]
    return tuple((wire[v+1] >> u) & 1 for v in range(n) for u in range(n))


def orbit(wire):
    n = wire[0]
    rows = wire[1:n+1]
    for order in itertools.permutations(range(n)):
        for dual in (False, True):
            moved = [sum(((rows[u] >> v if dual else rows[v] >> u) & 1) << j
                         for j, u in enumerate(order)) for v in order]
            yield bytes([n, *moved, *([0]*(5-n))])


@lru_cache(maxsize=None)
def canonical(wire):
    return min(orbit(wire), key=adjacency)


def edges(case):
    return sum(v.bit_count() for v in case[1:])


def fixed_code(case):
    variants = (w for w in orbit(case) if all(w[i+1] < 1 << i for i in range(w[0])))
    return min(sum(w[i+1] << (i*(i-1)//2) for i in range(w[0])) for w in variants)


def split():
    dev, hidden = [], []
    for n in (3, 4, 5):
        classes = {canonical(w) for w in raw_cases(n)}
        fixtures = {w for w in map(canonical, (ONE, FRED, TRAP)) if w[0] == n}
        fixtures.update(w for w in classes if edges(w) == n*(n-1)//2)
        choices = sorted(classes-fixtures, key=lambda w: (digest(b"42:"+w.hex().encode()), w))
        count = (len(choices)+2)//3
        hidden.extend(choices[:count])
        dev.extend(sorted(fixtures) + choices[count:])
    assert set(dev).isdisjoint(hidden)
    return sorted(dev), sorted(hidden)


def closure(n, rows):
    rows = list(rows)
    for k in range(n):
        for v in range(n):
            if rows[v] >> k & 1:
                rows[v] |= rows[k]
    if any(row >> i & 1 for i, row in enumerate(rows)):
        raise ValueError("cyclic input")
    return bytes([n, *rows, *([0]*(5-n))])


def build(dest):
    subprocess.run(["sh", str(ROOT/"scripts/adaptive_collider/build.sh"), str(dest)],
                   check=True, timeout=30)
