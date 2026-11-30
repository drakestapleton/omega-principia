"""Registered structural-twin search and family-disjoint private comparison."""
from collections import defaultdict
from common import *
from council import sample, prompt, expression, emit


def groups(folder,cases):
    table = {}
    for case in cases:
        n = case[0]
        e = value(folder,"extensions",case,private=True)
        vs = vote(folder,case,15)
        table[case] = {"weak": (n,e), "full": (n,e,*vs), "votes":vs,
                       "balance":value(folder,"balance",case,private=True)}
    return table


def candidates(table, kind):
    keys = defaultdict(list)
    for c, row in table.items():
        keys[row[kind]].append(c)
    return sorted(pair for members in keys.values() for pair in itertools.combinations(sorted(members),2))


def disjoint_pairs(pairs):
    used, selected = set(), []
    for a,b in pairs:
        if a not in used and b not in used:
            selected.append((a,b))
            used.update((a,b))
    return selected


def examine(folder,cases,partition,measure=None):
    start = cpu()
    table = groups(folder,cases)
    eligible = {kind:candidates(table,kind) for kind in ("full","weak")}
    label_cases = sorted({c for pairs in eligible.values() for pair in pairs for c in pair})
    # One independent-reference comparison per label. Count BOTH executable invocations.
    labels_seen = {}
    for case in label_cases:
        if partition == "dev" and (2*len(labels_seen)+2 > 64 or cpu()-start >= 60):
            break
        labels_seen[case] = labels(folder,case)
    results = {}
    examples = []
    for kind, pairs in eligible.items():
        audited = [(a,b) for a,b in pairs if a in labels_seen and b in labels_seen]
        unequal = [(a,b) for a,b in audited if labels_seen[a] != labels_seen[b]]
        selected = disjoint_pairs(unequal)
        scores = {r:dict(correct=0,wrong=0,tie=0,missing=0) for r in (*RULES,"balance","council")}
        details = []
        for a,b in selected:
            y = labels_seen[a]-labels_seen[b]
            values = {r:(table[a]["votes"][i],table[b]["votes"][i]) for i,r in enumerate(RULES)}
            values["balance"] = table[a]["balance"],table[b]["balance"]
            try:
                values["council"] = tuple(value(folder,measure,c,private=True) for c in (a,b)) if measure else None
            except (ValueError,subprocess.SubprocessError):
                values["council"] = None
            for name,p in values.items():
                outcome = "missing" if p is None else "tie" if p[0]==p[1] else "correct" if (p[0]-p[1])*y>0 else "wrong"
                scores[name][outcome] += 1
            detail = {"a":a.hex(),"b":b.hex(),"depths":[labels_seen[a],labels_seen[b]],
                      "signature":table[a][kind],"predictions":values}
            details.append(detail)
            if kind=="full":
                examples.append(detail)
        results[kind] = {"signature_pairs":len(pairs),"audited":len(audited),"different_depth":len(unequal),
                         "family_disjoint":len(selected),"scores":scores,"pairs":details}
    return {"partition":partition,"cpu_s":cpu()-start,"queries":len(labels_seen)*2,
            "classes":len(cases),"results":results},examples


def propose_measure(folder,examples):
    trace = []
    if not examples:
        return None,{"reason":"no full-signature development twins","trace":[]}
    brief = "Use these dev twins to propose a structural harder-member measurement. "+str(examples)
    data = sample("sci_math",prompt(brief,0,0),trace)
    if data is not None:
        try:
            expr = expression(data)
            hashes = emit(expr,"structural",folder,measurement=True)
            return "structural",{"trace":trace,"expression":expr,"hashes":hashes}
        except (ValueError,subprocess.SubprocessError) as exc:
            trace[-1]["rejection"] = str(exc)
    return None,{"reason":"no executable measurement","trace":trace}
