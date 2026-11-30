"""Adapter for the Nov 28 Science Droid Council, native CPU strand inference."""
import shutil
from common import *

BASE = Path.home()/"work/science-droids"
STRANDS = Path.home()/".local/share/omega-droids/strands"
SAMPLER = Path.home()/"workspace/omega-helix/build/verify-om/ollm"
SAMPLER_SHA = "8191f94462e25382aa10db3737a73119480bed909a506b68a1111fa43a4bf024"
ARTIFACTS = {
    "sci_math": ("0b9e7683b492c6067b26beab5287ea8f229d47228a0a8fdc916bb0ef567377a9",
                 "935665335e68c8364699c80663b6a48a2cc3ff709e72447b8123be96751c2133"),
    "sci_verify": ("5e0f1b5878b53d19ba0b5a1c88175a822d0b538003eba22997c0681368ee6b4a",
                   "86100527d820764f088856345b46f239abda9ef78269e460bb666b1b5033b1b1")}
OPS = dict(enumerate(("add","sub","mul","div","rem","and","or","xor"),40))
SLOTS = ("n","extensions","relation_count","minimal","maximal","incomparable")


def checked(path, expect):
    if filehash(path) != expect:
        raise ValueError(f"artifact digest mismatch: {path.name}")
    return path


def sample(role, prompt, trace):
    start = cpu()
    record = {"role":role,"prompt_hex":prompt.hex(),"tokens":32,"top_k":1,"temperature_milli":700}
    trace.append(record)
    try:
        bh, sh = ARTIFACTS[role]
        sampler = checked(SAMPLER,SAMPLER_SHA)
        base = checked(BASE/role/(role+"_droid.ck"),bh)
        strand = checked(STRANDS/(role+".sp2"),sh)
        record.update(base=bh,strand=sh,sampler=SAMPLER_SHA)
        output = call([sampler,"spwsamp",base,prompt,"32","1","700",strand],timeout=5)
        if len(output) != 33 or output[-1:] != b"\n":
            raise ValueError("unexpected sampler frame")
        record["output_hex"] = output.hex()
        return output[:-1]
    except (ValueError,OSError,subprocess.SubprocessError) as exc:
        record["error"] = str(exc)
        if isinstance(exc,subprocess.CalledProcessError):
            record.update(exit=exc.returncode,stdout=exc.stdout.hex(),stderr=exc.stderr.hex())
        return None
    finally:
        record["cpu_s"] = cpu()-start


def expression(tokens):
    # Decode exactly one native OMG unsigned prefix expression followed by END.
    it = iter(tokens)
    def term():
        t = next(it)
        if 100 <= t < 132:
            return str(t-100)
        if 160 <= t < 166:
            return SLOTS[t-160]
        if t in OPS:
            return " ".join((OPS[t],term(),term()))
        raise ValueError(f"unexpected OMG expression token {t}")
    try:
        expr = term()
        if next(it) != 7:
            raise ValueError("missing OMG function end")
        return expr
    except StopIteration:
        raise ValueError("truncated OMG expression") from None


def prompt(brief,seed,variant):
    # The typed suffix requests a return expression. The byte sampler hashes its entire prompt.
    return f"{brief} seed={seed} sample={variant}\n".encode()+bytes([1,3,29]+[5,29]*6+[6,10])


def emit(expr, name, dest, measurement=False):
    code = ("fn "+("observe" if measurement else "predict")+" n ulong rel ulong to ulong\n"
            "extensions = ext_count n rel 0\nrelation_count = relations n rel\n"
            "minimal = starts n rel 0\nmaximal = starts n rel 1\n"
            "incomparable = sub div mul n sub n 1 2 relation_count\nret "+expr+"\nend\n")
    pieces = [b"om2\n"]+[(ROOT/"src"/p).read_bytes() for p in
            ("omsci_adaptive_wire.om","omsci_poset_features.om","omsci_poset_observables.om")]
    main = ROOT/("scripts/adaptive_collider/observable_main.om" if measurement else "src/omsci_adaptive_main.om")
    source = b"".join([*pieces,code.encode(),main.read_bytes()])
    path = dest/name
    path.with_suffix(".om").write_bytes(source)
    path.write_bytes(call([os.environ["OMC"]],source))
    path.chmod(0o700)
    return [digest(source),filehash(path)]


def proposals(seed,dest):
    trace, accepted = [], []
    brief = "Predict additional optimal sorting comparisons. Inputs n, extensions, relations, minima, maxima, incomparable. Return one OMG expression."
    for k in range(2):
        data = sample("sci_math",prompt(brief,seed,k),trace)
        if data is None:
            continue
        try:
            expr = expression(data)
            rule = f"math{k}"
            hashes = emit(expr,rule,dest)
            accepted.append(rule)
            trace[-1].update(expression=expr,hashes=hashes)
        except (ValueError,subprocess.SubprocessError) as exc:
            trace[-1]["rejection"] = str(exc)
    return {"trace":trace,"rules":accepted}


def verifier(seed,cases,mask,trace):
    brief = "Return zero-based index of smallest disagreement. survivors="+str(mask)+" ordered="+",".join(w.hex() for w in cases)
    data = sample("sci_verify",prompt(brief,seed,0),trace)
    if data is None:
        return None
    try:
        expr = expression(data)
        if not expr.isdecimal() or int(expr) >= len(cases):
            raise ValueError("expected in-range literal index")
        return cases[int(expr)]
    except ValueError as exc:
        trace[-1]["rejection"] = str(exc)
        return None
