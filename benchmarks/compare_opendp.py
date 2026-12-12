"""Compare public vector mechanisms to the compact Lean sampling experiment."""
import math
import os
import platform
import statistics
import time

import numpy as np
import opendp.prelude as dp
from importlib.metadata import version

dp.enable_features("contrib")
n = 100_000
print(f"OpenDP {version('opendp')}; {platform.platform()}; n={n}")

def timing(name, f):
    f()
    times = []
    for _ in range(5):
        start = time.perf_counter()
        out = f()
        times.append(time.perf_counter() - start)
        assert len(out) == n
    print(f"{name}: best={min(times)*1e3:.3f} ms median={statistics.median(times)*1e3:.3f} ms")

# Lean uses p(z) proportional to 2^(-z^2) and 2^(-|z|).
# OpenDP's f64 scales approximate these parameters, not exactly.
int_domain = dp.vector_domain(dp.atom_domain(T=int), size=n)
ints = np.zeros(n, dtype=np.int32)
float_domain = dp.vector_domain(dp.atom_domain(T=float, nan=False), size=n)
floats = np.zeros(n, dtype=np.float64)

for name, make, metric, scale in [
    ("integer Gaussian matched", dp.m.make_gaussian, dp.l2_distance(T=int), math.sqrt(1/(2*math.log(2)))),
    ("integer Gaussian scale 1", dp.m.make_gaussian, dp.l2_distance(T=int), 1.0),
    ("integer Laplace matched", dp.m.make_laplace, dp.l1_distance(T=int), 1/math.log(2)),
    ("integer Gaussian conversion only", dp.m.make_gaussian, dp.l2_distance(T=int), 0.0),
]:
    m = make(int_domain, metric, scale=scale) >> dp.as_array()
    timing(name, lambda: m(ints))

for k in [-1074, -50, -5]:
    m = dp.m.make_gaussian(float_domain, dp.l2_distance(T=float), scale=1.0, k=k) >> dp.as_array()
    timing(f"float Gaussian k={k}", lambda: m(floats))

m = dp.m.make_gaussian(float_domain, dp.l2_distance(T=float), scale=0.0, k=-50) >> dp.as_array()
timing("float Gaussian conversion only", lambda: m(floats))

for nbytes in [401005, 649958]:
    times = []
    for _ in range(5):
        start = time.perf_counter()
        os.urandom(nbytes)
        times.append(time.perf_counter() - start)
    print(f"os.urandom {nbytes} bytes: median={statistics.median(times)*1e3:.3f} ms")
