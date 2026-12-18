"""Validate the fixed contrast screen on independent draws (not a CI test).

Run: python experiments/regression_contrast_simulation.py build/libopendp.dylib
The scale below is in encoded physical Gaussian coordinates, not privacy loss.
"""
import argparse
from itertools import product
import math
import os
from pathlib import Path
import sys

import numpy as np

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("library")
parser.add_argument("--trials", type=int, default=500)
parser.add_argument("--seed", type=int, default=845823)
args = parser.parse_args()
os.environ["OPENDP_LEAN_LIBRARY"] = str(Path(args.library).resolve())
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
import opendp.prelude as dp

rng = np.random.default_rng(args.seed)
print("n collinearity scale bias empirical_SD rms_SE available returned_coverage MCSE fit_unavailable")
for n, collinearity, scale in product((64, 256), (0., .9), (0., .02, .5, 4.)):
    model = dp.LinearModel("y ~ x + z", bounds={"x": 1., "z": 1., "y": 6.}, max_rows=n,
                           retain_moments=True, response_gram=True)
    plan = model.plan()
    estimates, selected, variances, covers = [], [], [], []
    failures = 0
    for _ in range(args.trials):
        x, u = rng.uniform(-1, 1, (2, n))
        z = collinearity*x + (1-collinearity)*u
        noise = np.clip(rng.standard_normal(n), -3, 3)
        y = .25 + .75*x - .5*z + noise
        physical = np.array(plan.transformation([[[float(v)] for v in row] for row in zip(x,z,y)]))
        draw = physical + rng.normal(0,scale,physical.size)
        try:
            moments = plan.moments_from_release(draw, scale=scale)
            state, = plan.fit_from_moments(moments)
        except dp.OpenDPException:
            failures += 1
            continue
        if state.rank_ < 2:
            failures += 1
        estimates.append(state.coef_[0][0])
        model._ingest_release((state,moments))
        out = model.contrast((0.,1.,0.))
        if out["interval"] is not None:
            selected.append(out["estimate"])
            variances.append(out["se"]**2)
            covers.append(out["interval"][0] <= .75 <= out["interval"][1])
    coverage = np.mean(covers) if covers else math.nan
    mcse = math.sqrt(coverage*(1-coverage)/len(covers)) if covers else math.nan
    print(f"{n} {collinearity:g} {scale:g} {np.mean(estimates)-.75:.4f} "
          f"{np.std(selected,ddof=1) if len(selected)>1 else math.nan:.4f} "
          f"{math.sqrt(np.mean(variances)) if variances else math.nan:.4f} "
          f"{len(covers)}/{args.trials} {coverage:.4f} {mcse:.4f} {failures}/{args.trials}", flush=True)
