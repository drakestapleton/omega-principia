"""Validate an archived study from scratch on the registered Linux host."""
import argparse
import json
import os
import tempfile
from pathlib import Path
from common import (RULES, build, canonical, decision, digest, encode, filehash,
                    labels, manifest, replay, split, vote)
from study import sorted_cases, counts


def verify(archive, folder):
    study = json.loads((archive/"scores.json").read_bytes())
    reg = json.loads((archive/"registration.json").read_bytes())["manifest"]
    dev, hidden = split()
    assert reg["dev"] == digest(encode([c.hex() for c in dev]))
    assert reg["holdout"] == digest(encode([c.hex() for c in hidden]))
    expected = manifest(folder,os.environ["OMC"])
    assert all(reg[k] == val for k,val in expected.items())
    for name,sha in reg["referee_sha256"].items():
        # The original transport created three inert AppleDouble sidecars. No interpreter
        # or launcher loads them. All executable sources must match their registration.
        if name in ("._build.sh","._checks.py","._common.py"):
            continue
        assert Path(name).name == name
        source=Path(__file__).with_name(name)
        if name=="archive.py" and (archive/"registration-sources"/name).exists():
            source=archive/"registration-sources"/name
        assert filehash(source)==sha, name
    assert all(filehash(folder/k)==v for k,v in reg["observables"].items())
    checked = 0
    eliminated = 0
    false_eliminations = 0
    sealed = []
    score_lock = json.loads((archive/"hidden-vote-lock.json").read_bytes())
    truths = {case:labels(folder,case) for case in hidden}
    by_pool = {}
    scored = 0
    for row in study["rows"]:
        pair = archive/f"{row['phase']}-{row['seed']}"
        run = pair/row["policy"]
        frozen = json.loads((pair/"frozen.json").read_bytes())
        arm_seal = json.loads((run/"sealed.json").read_bytes())
        assert arm_seal == {k:v for k,v in row.items() if k!="scores"}
        sealed.append(filehash(run/"sealed.json"))
        assert row["calls"]<=4 and row["shared_cpu_s"]+row["cpu_s"]<=60
        assert len(row["scores"])==len(row["checkpoints"])
        for snapshot in row["scores"]:
            assert sum(sum(c.values()) for c in snapshot.values())==study["hidden"]
        if not frozen["usable"]:
            assert not row["receipts"] and not row["mask"]
            assert all(counts(folder,hidden,{},truths,0)==snapshot for snapshot in row["scores"])
            scored += len(row["scores"])*len(hidden)
            continue
        rules = frozen["rules"]
        if row["phase"]=="live":
            for rule in rules:
                source = pair/(rule+".om")
                from common import call
                assert filehash(source)==frozen["manifest"]["live_programs"][rule][0]
                (folder/rule).write_bytes(call([os.environ["OMC"]],source.read_bytes()))
                (folder/rule).chmod(0o700)
                assert filehash(folder/rule)==frozen["manifest"]["live_programs"][rule][1]
        pool_id = tuple(filehash(folder/r) for r in rules)
        if pool_id not in by_pool:
            by_pool[pool_id] = {c:vote(folder,c,(1<<len(rules))-1,rules)+[255]*(4-len(rules)) for c in hidden}
        vs = by_pool[pool_id]
        assert score_lock[f"{row['phase']}-{row['seed']}"]==digest(encode({c.hex():v for c,v in vs.items()}))
        for (_,saved_mask),saved_score in zip(row["checkpoints"],row["scores"]):
            assert counts(folder,hidden,vs,truths,saved_mask)==saved_score
            scored += len(hidden)
        mask = (1<<len(rules))-1
        rules = tuple(rules)+RULES[:4-len(rules)]
        pool = sorted_cases(dev,row["policy"])
        for seen,name in zip(row["scans"],row["receipts"]):
            payload = (run/name).read_bytes()
            assert name==digest(payload)+".receipt"
            for i,scan in enumerate(seen):
                case = pool[i]
                assert scan["case"]==case.hex() and canonical(case)==case
                votes=vote(folder,case,mask,rules)
                flag=decision(folder,mask,case,255,votes)
                assert scan["votes"]==votes and scan["disagreement"]==flag
                assert row["policy"]=="fixed" or bool(flag)==(i==len(seen)-1)
            assert seen and (row["policy"]!="fixed" or len(seen)==1)
            rec = replay(folder,frozen["manifest"],payload,case,mask,row["seed"],rules)
            exact = labels(folder,case)
            for j,p in enumerate(rec["votes"]):
                if mask & 1<<j and not rec["after"] & 1<<j:
                    eliminated += 1
                    false_eliminations += int(p==exact)
            mask=rec["after"]
            pool.remove(case)
            checked+=1
        assert mask==row["mask"] and len(row["receipts"])<=len(row["scans"])
    assert json.loads((archive/"discovery-lock.json").read_bytes())["paired_seals"]==sealed
    assert not false_eliminations
    return {"receipts_replayed":checked,"eliminations_checked":eliminated,
            "incorrect_eliminations":false_eliminations,"checkpoint_class_scores_reproduced":scored}

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("run_directory",type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        folder=Path(tmp)
        build(folder)
        print(json.dumps(verify(args.run_directory,folder)))
