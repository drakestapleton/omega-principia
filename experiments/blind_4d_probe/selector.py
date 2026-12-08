"""No model, probe key, evaluator, or holdout inputs. Run in an isolated directory."""
import json
import sys
from pathlib import Path
import numpy as np


def rates(times, curves):
    """Last axis is separation. Log slope is invariant under constant rescaling."""
    t = np.asarray(times)
    weights = -(t - t.mean()) / ((t - t.mean())**2).sum()
    return np.log(curves) @ weights


if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_text())
    means = np.asarray(data["blocks"]).mean(axis=0)
    scores = {label: float(rates(data["times"], curve))
              for label, curve in zip(data["ids"], means) if np.all(curve > 0)}
    winner = min(scores, key=lambda label: (scores[label], label))
    print(json.dumps({"selected": winner, "scores": scores}, sort_keys=True))
