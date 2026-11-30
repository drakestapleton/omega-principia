"""Run sealed paired arms and release hidden scores only after every arm is locked."""
import argparse
import math
import signal
import sys
import shutil
from collections import Counter
from common import *
from council import checked, expression, proposals, verifier
from twins import examine, propose_measure

CAP, CPU = 4, 60
REASONS = ("correct","wrong","split","invalid","empty")


def save(path,obj):
    with path.open("xb") as stream:
        stream.write(encode(obj))


def sorted_cases(cases,policy):
    if policy == "fixed":
        return sorted(cases,key=lambda w:(w[0],-edges(w),fixed_code(w)))
    return sorted(cases,key=lambda w:(w[0],edges(w),adjacency(w)))


def select(folder,rules,mask,pool,policy,deadline,scans):
    for case in pool:
        if cpu() >= deadline:
            return None,"budget"
        start = cpu()
        vs = vote(folder,case,mask,rules)
        delta = decision(folder,mask,case,255,vs)
        scans.append({"case":case.hex(),"votes":vs,"disagreement":delta})
        if cpu()-start > 5:
            return None,"incomplete search"
        if policy == "fixed" or delta:
            return case,"selected"
    return None,"pool agreement" if policy=="adaptive" else "exhausted"


def arm(folder,env,dev,phase,policy,seed,rules,shared,outdir):
    start = cpu()
    deadline = start + CPU - shared
    mask = (1<<len(rules))-1
    pool = sorted_cases(dev,policy)
    records,checkpoints,scans,trace = [],[],[],[]
    stop = "budget"
    calls = 0
    completed = 0
    first = None
    # Two unused positions in a live two-rule frame never participate.
    rules = tuple(rules)+tuple(RULES[:4-len(rules)])
    while calls < CAP and cpu()<deadline:
        if mask.bit_count() <= 1:
            stop = "singleton" if mask else "empty"
            break
        round_scans = []
        scans.append(round_scans)
        try:
            suggestion = None
            if phase=="live" and policy=="adaptive":
                suggestion = verifier(seed,pool,mask,trace)
                if suggestion is None:
                    stop = "unresolved verifier"
                    break
            case,stop = select(folder,rules,mask,pool,policy,deadline,round_scans)
            if case is None:
                break
            if suggestion is not None and suggestion != case:
                stop = "verifier did not select smallest disagreement"
                break
            if cpu() >= deadline:
                stop = "budget"
                break
            # First oracle evaluation and independent fresh-process replay both cost a call.
            calls += 1
            r = receipt(folder,env,case,mask,seed,rules)
            completed += 1
            checkpoints.append([calls,mask])
            blob = packet(r)
            if cpu() >= deadline or calls >= CAP:
                stop = "budget before receipt replay"
                break
            calls += 1
            replay(folder,env,blob,case,mask,seed,rules)
            completed += 1
            path = outdir/(digest(blob)+".receipt")
            if path.exists():
                assert path.read_bytes() == blob
            else:
                path.write_bytes(blob)
            old = mask
            mask = r["after"]
            records.append(path.name)
            checkpoints.append([calls,mask])
            if old != mask and first is None:
                first = [calls,shared+cpu()-start]
            pool.remove(case)
            stop = "call cap"
        except (ValueError,OSError,subprocess.SubprocessError) as exc:
            stop = "unresolved: "+str(exc)
            break
    checkpoints.append([calls,mask])
    return dict(mask=mask,calls=calls,completed=completed,checkpoints=checkpoints,receipts=records,
                first_elimination=first,stop=stop,scans=scans,verifier_trace=trace)


def tree_ticks(pid):
    # Linux child counters include terminated AND waited-for descendants.
    try:
        stat = Path(f"/proc/{pid}/stat").read_text().rsplit(")",1)[1].split()
        own = sum(int(x) for x in stat[11:15])
        children = Path(f"/proc/{pid}/task/{pid}/children").read_text().split()
        return own + sum(tree_ticks(c) for c in children)
    except (FileNotFoundError,ProcessLookupError):
        return 0


def metered(fn,folder,allowance):
    # One process group per arm, all descendants serial. wait4 includes reaped child CPU.
    path = folder/"result.json"
    started = time.monotonic()
    pid = os.fork()
    if pid == 0:
        try:
            os.setsid()
            os.chdir(folder)
            save(path,fn())
            os._exit(0)
        except BaseException as exc:
            os.write(2,(repr(exc)+"\n").encode())
            os._exit(1)
    ticks = os.sysconf("SC_CLK_TCK")
    killed = False
    while True:
        done,status,usage = os.wait4(pid,os.WNOHANG)
        if done:
            break
        if not killed and (tree_ticks(pid)/ticks>=allowance or time.monotonic()-started>120):
            try:
                os.killpg(pid,signal.SIGKILL)
                killed = True
            except ProcessLookupError:
                pass
        time.sleep(.005)
    charged = usage.ru_utime+usage.ru_stime
    valid = os.waitstatus_to_exitcode(status)==0 and not killed and charged<=allowance
    if not valid:
        raise RuntimeError(f"arm failed, no valid result: cpu={charged:.6f}, status={status}")
    return json.loads(path.read_bytes()),{"cpu_s":charged,"wall_s":time.monotonic()-started,
                                        "peak_rss_kib":usage.ru_maxrss}


def closed_failure():
    return dict(mask=0,calls=0,completed=0,checkpoints=[[0,0]],receipts=[],first_elimination=None,
                stop="shared proposal failure",scans=[],verifier_trace=[])


def counts(folder,hidden,pred,truths,mask):
    by_n = {str(n):dict.fromkeys(REASONS,0) for n in (3,4,5)}
    for c in hidden:
        vs = pred.get(c,[255]*4)
        result = decision(folder,mask,c,truths[c],vs,"score")
        by_n[str(c[0])][REASONS[result]] += 1
    return by_n


def controls(folder,kind):
    if kind=="council":
        assert expression(bytes([40,160,101,7])) == "add n 1"
        for bad in (b"",bytes([160]),b"bad"):
            try: expression(bad)
            except ValueError: continue
            raise AssertionError("invalid OMG proposal accepted")
        try: checked(folder/"oracle","0"*64)
        except ValueError: pass
        else: raise AssertionError("bad strand digest accepted")
        assert decision(folder,3,ONE,255,[2,2,255,255])==0
    else:
        for mask,vs,expect in [(3,[2,2,0,0],0),(3,[1,1,0,0],1),(3,[1,2,0,0],2),
                               (3,[255,2,0,0],3),(0,[2,2,0,0],4)]:
            assert decision(folder,mask,ONE,2,vs,"score")==expect
        with tempfile.TemporaryDirectory() as tmp:
            def consume():
                subprocess.run([sys.executable,"-c","while True: pass"],check=True)
            try: metered(consume,Path(tmp),.09)
            except RuntimeError: pass
            else: raise AssertionError("child CPU escaped cap")
        # Same filesystem isolation as the candidate binaries. Only the probe itself is mounted.
        with tempfile.TemporaryDirectory() as private_dir:
            canary=Path(private_dir)/"private-score-canary"
            canary.write_bytes(b"private score")
            assert os.access(canary,os.R_OK)
            rc = subprocess.run(["bwrap","--unshare-all","--ro-bind","/usr","/usr",
                                 "--ro-bind","/lib","/lib","--","/usr/bin/test","-r",str(canary)]).returncode
            assert rc==1
        pool = [bytes([3,0,1,3,0,0]),ONE]
        chosen,_ = select(folder,RULES,3,pool,"adaptive",cpu()+2,[])
        assert chosen==ONE
        assert select(folder,RULES,3,[pool[0]],"adaptive",cpu()+2,[])[0] is None
        assert select(folder,RULES,3,pool,"adaptive",cpu(),[])[1]=="budget"
    print(kind+" controls PASS")


def run(out):
    if platform.system()!="Linux" or __debug__ is False:
        raise RuntimeError("study requires Linux isolation and assertions enabled")
    out.mkdir(mode=0o700,parents=True,exist_ok=False)
    binaries=out/"programs"
    t=cpu()
    common_started=time.monotonic()
    build(binaries)
    common_cost=cpu()-t
    common_wall=time.monotonic()-common_started
    env=manifest(binaries,os.environ["OMC"])
    dev,hidden=split()
    env.update(dev=digest(encode([c.hex() for c in dev])),holdout=digest(encode([c.hex() for c in hidden])))
    env["observables"]={k:filehash(binaries/k) for k in ("balance","extensions")}
    source_paths = sorted((ROOT/"scripts/adaptive_collider").glob("*.py")) + sorted((ROOT/"scripts/adaptive_collider").glob("*.sh"))
    env["referee_sha256"]={p.name:filehash(p) for p in source_paths}
    save(out/"registration.json",{"manifest":env,"host":platform.platform(),"cpu_affinity":sorted(os.sched_getaffinity(0)),
                                 "compiler_build_cpu_s":common_cost,"oracles_per_arm":CAP,"cpu_seconds":CPU})
    controls(binaries,"study")
    controls(binaries,"council")
    audit=parity_tests(binaries)
    save(out/"audit.json",audit)
    # Seal the discovery measurements before private scoring or hidden-pair enumeration.
    tw,examples=examine(binaries,dev,"dev")
    measure,measure_trace=propose_measure(binaries,examples)
    save(out/"twins-dev.json",{"study":tw,"measurement":measure_trace})
    rows=[]
    pairs=[]
    for phase in ("offline","live"):
        for seed in range(10):
            pair=out/f"{phase}-{seed}"
            pair.mkdir()
            start=cpu()
            wall_start=time.monotonic()
            proof=call([os.environ["LEAN"],str(ROOT/"proofs/AdaptiveCollider.lean")],timeout=10)
            proof_cpu=cpu()-start
            if phase=="offline":
                prop={"rules":list(RULES),"trace":[]}
            else:
                prop=proposals(seed,pair)
            names=prop["rules"]
            usable=len(names)>=2
            pair_env=dict(env)
            if phase=="live":
                for n in names:
                    shutil.copy2(pair/n,binaries/n)
                pair_env["live_programs"]={n:[filehash(pair/(n+".om")),filehash(pair/n)] for n in names}
                if usable:
                    try:
                        predictions=[vote(binaries,c,3,names) for c in dev]
                        usable=any(v[0]!=v[1] for v in predictions)
                        usable=usable and all(0<=x<=c[0]*(c[0]-1)//2 for c,vs in zip(dev,predictions) for x in vs)
                    except (ValueError,subprocess.SubprocessError): usable=False
                # Conformance-only verifier call when discovery cannot start.
                if not usable:
                    diagnostic=verifier(seed,[ONE],3,prop["trace"])
                    prop["verifier_fixture_only"]=diagnostic.hex() if diagnostic else None
            prop.update(usable=usable,manifest=pair_env,lean_sha256=digest(proof))
            save(pair/"frozen.json",prop)
            shared=common_cost+cpu()-start
            pairs.append((phase,seed,names,pair))
            shared_wall=common_wall+time.monotonic()-wall_start
            policies=["adaptive","fixed"]
            if seed%2: policies.reverse()
            if phase=="live" and usable: policies.append("deterministic")
            for policy in policies:
                work=pair/policy
                work.mkdir()
                fn=(lambda: arm(binaries,pair_env,dev,phase,policy,seed,names,shared,work)) if usable else closed_failure
                result,usage=metered(fn,work,CPU-shared)
                row=dict(phase=phase,seed=seed,policy=policy,shared_cpu_s=shared,shared_wall_s=shared_wall,shared_build_cpu_s=common_cost,shared_proof_cpu_s=proof_cpu,**usage,**result)
                rows.append(row)
                save(work/"sealed.json",row)
    # No arm can receive feedback past this barrier. Re-load the original per-pair bytes when scoring.
    save(out/"discovery-lock.json",{"paired_seals":[filehash(out/f"{r['phase']}-{r['seed']}"/r['policy']/"sealed.json") for r in rows]})
    private_start=cpu()
    sealed_votes={}
    for phase,seed,names,pair in pairs:
        if not json.loads((pair/"frozen.json").read_bytes())["usable"]: continue
        votes_by_case={}
        for c in hidden:
            vs=[]
            for n in names:
                try: vs.append(value(pair if phase=="live" else binaries,n,c,private=True))
                except (ValueError,subprocess.SubprocessError): vs.append(255)
            votes_by_case[c]=vs+[255]*(4-len(vs))
        sealed_votes[(phase,seed)]=votes_by_case
    save(out/"hidden-vote-lock.json",{f"{p}-{s}":digest(encode({c.hex():v for c,v in vs.items()}))
                                      for (p,s),vs in sealed_votes.items()})
    truths={c:labels(binaries,c) for c in hidden}
    for row in rows:
        vs=sealed_votes.get((row["phase"],row["seed"]),{})
        row["scores"]=[counts(binaries,hidden,vs,truths,m) for _,m in row["checkpoints"]]
    hidden_tw,_=examine(binaries,hidden,"hidden",measure)
    save(out/"twins-hidden.json",hidden_tw)
    save(out/"scores.json",{"rows":rows,"hidden":len(hidden),"dev":len(dev),"scoring_cpu_s":cpu()-private_start})
    print(f"finished {len(rows)} arms, {len(hidden)} hidden classes")

if __name__=="__main__":
    import sys
    from checks import parity_tests
    ap=argparse.ArgumentParser()
    ap.add_argument("out",type=Path)
    run(ap.parse_args().out.resolve())
