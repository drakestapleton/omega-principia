"""Reproduce raw specialist outputs and measure sampler RSS, CPU and wall time."""
import argparse
import json
import resource
import sys
import time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/"adaptive_collider"))
from council import sample

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("archive",type=Path)
    args=parser.parse_args()
    rows=[]
    for frozen in sorted(args.archive.glob("live-*/frozen.json")):
        pair=json.loads(frozen.read_text())
        for i,record in enumerate(pair["trace"]):
            start=time.monotonic()
            observed=[]
            sample(record["role"],bytes.fromhex(record["prompt_hex"]),observed)
            check=observed[0]
            for key in ("sampler","base","strand","tokens","top_k","temperature_milli","output_hex"):
                if check.get(key)!=record.get(key) or key not in check:
                    raise ValueError(f"{frozen.parent.name} {record['role']} differs at {key}")
            rows.append({"pair":frozen.parent.name,"sample":i,"role":record["role"],
                         "cpu_s":check["cpu_s"],"wall_s":time.monotonic()-start})
    print(json.dumps({"replayed":len(rows),"rows":rows,
                      "max_sampler_rss_kib":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}))

if __name__=="__main__":
    main()
