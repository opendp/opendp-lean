"""Compatibility tests for public parameter search."""
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
import opendp.prelude as dp

for threshold in (-5, 5):
    for predicate in (lambda x: x <= threshold, lambda x: x >= threshold):
        assert dp.binary_search(predicate, T=int) == threshold
assert dp.binary_search(lambda x: x <= 5, (0, None)) == 5
assert dp.binary_search(lambda x: x >= -5, (None, 10), return_sign=True) == (-5, 1)
assert dp.binary_search(lambda x: x > 5., (0., 10.)) == math.nextafter(5., math.inf)
assert dp.exponential_bounds_search(lambda x: x > 0, int) == (0, 1)
assert dp.exponential_bounds_search(lambda x: x > 0, float) == (0., .5)
visited = []
def positive(value):
    visited.append(value)
    return value > 0
assert dp.binary_search(positive, (-sys.float_info.max, sys.float_info.max)) == math.ulp(0.)
assert len(visited) <= 66  # bisect representable values, not numerical magnitude
assert dp.binary_search(lambda x: x < 0, (-sys.float_info.max, sys.float_info.max)) == -math.ulp(0.)
try:
    dp.binary_search(positive, (0, 10**1000))
except dp.OpenDPException as error:
    assert error.variant == "Search"
else:
    raise AssertionError("out-of-range integer bound accepted")

# A valid interval can begin above the initial point.
def predicate(x):
    if x <= 0:
        raise ValueError("outside constructor domain")
    return x >= 5
assert dp.binary_search(predicate, T=int) == 5

# Overflow is unavailable range information, not a failing Boolean.
def bounded_predicate(x):
    if x >= 100:
        raise dp.OpenDPException("Overflow", "unavailable")
    return x <= 5
assert dp.binary_search(bounded_predicate, bounds=(0, 1000)) == 5
try:
    dp.binary_search(lambda _: (_ for _ in ()).throw(KeyboardInterrupt()), T=int)
except dp.OpenDPException as error:
    assert error.variant == "Interrupted"
else:
    raise AssertionError("interruption swallowed")

class Chain:
    def __init__(self, p):
        self.p = p
    def check(self, d_in, d_out):
        return self.p * d_in <= d_out
assert dp.binary_search_param(Chain, 2, 10, (0, 10)) == 5
assert dp.binary_search_chain(Chain, 2, 10, (0, 10)).p == 5

for bounds in ((0,), (0, 1, 2)):
    try:
        dp.binary_search(lambda _: True, bounds)
    except ValueError:
        pass
    else:
        raise AssertionError("malformed bounds accepted")
try:
    dp.binary_search(lambda _: True, (0, 1))
except dp.OpenDPException as error:
    assert error.variant == "Search"
else:
    raise AssertionError("constant predicate accepted")
