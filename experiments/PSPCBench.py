"""Measure public-input candidate selection construction and execution.

Run after scripts/build-native.sh with the native library path.
Timings are diagnostic; no machine-specific latency assertions.
"""
import os
from pathlib import Path
import sys
from time import perf_counter

os.environ["OPENDP_LEAN_LIBRARY"] = sys.argv[1]
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
import opendp.prelude as dp

domain = dp.int_domain(T=dp.i8, bounds=(-4, 4))
base = dp.m.make_laplace(domain, dp.absolute_distance(), scale=2.)
calls = 0


def scored(x):
    global calls
    calls += 1
    return (2., x)


candidate = base >> scored


def measure(name, build, repetitions):
    global calls
    start = perf_counter()
    selection = build()
    setup = perf_counter() - start
    calls = 0
    start = perf_counter()
    for _ in range(repetitions):
        selection(0)
    elapsed = perf_counter() - start
    print(f"{name:32} setup={setup*1e3:10.3f} ms  "
          f"invoke={elapsed/repetitions*1e3:10.3f} ms  "
          f"draws/invoke={calls/repetitions:8.2f}", flush=True)


measure("base", lambda: candidate, 1000)
for distribution in ("negative_binomial", "poisson"):
    for mean in (1., 10., 100., 1000.):
        repetitions = max(10, min(200, int(2000 / mean)))
        measure(f"{distribution} best {mean:g}",
                lambda: dp.c.make_select_private_candidate_best(
                    candidate, mean, distribution=distribution), repetitions)
        measure(f"{distribution} first {mean:g}",
                lambda: dp.c.make_select_private_candidate_at_least(
                    candidate, mean, 2., distribution=distribution), repetitions)

# Non-geometric shapes exercise the same certified rate solver.
for eta in (-0.5, 0., 0.5):
    measure(f"negative_binomial eta={eta:g}", lambda: dp.c.make_select_private_candidate_best(
        candidate, 100., eta=eta), 30)

# For negative shapes and a large mean, isolate count generation by
# using a passing threshold instead of executing all proposed releases.
for eta in (-0.9, -0.5, 0., 0.5):
    measure(f"first eta={eta:g}, mean=1000", lambda: dp.c.make_select_private_candidate_at_least(
        candidate, 1000., 2., eta=eta), 30)
