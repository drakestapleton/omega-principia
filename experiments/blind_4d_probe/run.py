"""Generate paired readings directly from continuum Gaussian finite-dimensional laws."""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.stats import t as student
from selector import rates

HERE = Path(__file__).resolve().parent
TRAIN = [0.06, 0.12, 0.18, 0.24]
TEST = [0.32, 0.38, 0.44, 0.50]
BLOCKS, SIZE = 96, 32768
# Original 14 candidates: a*(X²-1)+b*(X⁴-3), centered and unit-variance normalized.
COEFS = [(1, 0)] + [(a, 1) for a in range(-6, 7)]
KEY = dict(zip([f"P{i:02d}" for i in np.random.default_rng(27319).permutation(14)], COEFS))
IDS = sorted(KEY)


def integral(t):
    def integrand(p):
        energy = np.sqrt(1 + p*p)
        return p**4 * np.exp(-p*p - t*energy) / energy
    return quad(integrand, 0, np.inf, epsabs=1e-13)[0]


def generate(times, seed, null=False):
    gen = np.random.default_rng(seed)
    out = np.empty((BLOCKS, len(IDS), len(times)))
    for j,t in enumerate(times):
        rho = 0 if null else integral(t)/integral(0)
        for k in range(BLOCKS):
            x,z = gen.standard_normal((2,SIZE))
            y = rho*x + np.sqrt(1-rho*rho)*z
            h, v = x*x-1, y*y-1
            f, w = h*h-4*h-2, v*v-4*v-2  # fourth Hermite polynomial
            m22 = np.mean(h*v)
            m24 = np.mean(h*w + f*v)
            m44 = np.mean(f*w)
            for i,label in enumerate(IDS):
                a,b = KEY[label]
                u = a+6*b
                out[k,i,j] = (u*u*m22 + u*b*m24 + b*b*m44)/(2*u*u+24*b*b)
    return out


def main():
    train = generate(TRAIN, 41027)
    payload = json.dumps(dict(ids=IDS,times=TRAIN,blocks=train.tolist()))
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root/'train.json').write_text(payload)
        shutil.copy(HERE/'selector.py',root)
        frozen = subprocess.check_output([sys.executable,'-I','selector.py','train.json'],cwd=root)
    win = json.loads(frozen)['selected']
    base = next(label for label in IDS if KEY[label] == (-6,1))
    print("Training payload SHA256",hashlib.sha256(payload.encode()).hexdigest())
    print("Frozen decision SHA256",hashlib.sha256(frozen).hexdigest(),win,flush=True)
    held = generate(TEST, 83071)[:,[IDS.index(base),IDS.index(win)],:]
    null = generate(TEST, 11389, True)[:,[IDS.index(base),IDS.index(win)],:]
    means = held.mean(axis=0)
    loo = (BLOCKS*means-held)/(BLOCKS-1)
    if np.any(loo<=0) or np.any(means<=0):
        print("UNRESOLVED: nonpositive held-out mean in log fit"); return
    slope = rates(TEST,means)
    js = rates(TEST,loo)
    diff = slope[0]-slope[1]
    jd = js[:,0]-js[:,1]
    se = np.sqrt(BLOCKS-1)*jd.std()
    margin = student.ppf(.975,BLOCKS-1)*se
    nz = np.max(np.abs(null.mean(axis=0)/(null.std(axis=0,ddof=1)/np.sqrt(BLOCKS))))
    print("Reveal baseline, selected (a,b):",base,KEY[base],win,KEY[win])
    print("Test times",TEST,"mean normalized correlators [baseline, selected]",means.tolist())
    print("Test slopes",slope.tolist(),"baseline minus selected",diff,"95% paired block-jackknife CI",[diff-margin,diff+margin])
    print("Independent-pair control max |z|",nz)
    print("PASS" if diff-margin>0 and nz<4 else "UNRESOLVED")


if __name__ == '__main__':
    main()
