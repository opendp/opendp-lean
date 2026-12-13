"""Public Python framework smoke tests, using only the adapter API."""
import os
from pathlib import Path
import sys

os.environ["OPENDP_LEAN_LIBRARY"] = sys.argv[1]
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
import opendp.prelude as dp

# A typed, backend-composed heterogeneous pipeline with native metadata.
domain = dp.vector_domain(dp.atom_domain(T=dp.Nat, bounds=(1, 5)), size=2)
space = (domain, dp.symmetric_distance())
sum_t = space >> dp.t.then_bounded_sum(upper=3)
assert sum_t.input_space == space
assert domain.member([2, 5]) and not domain.member([0, 5]) and not domain.member([2])
assert sum_t.invoke([2, 5]) == 5 and sum_t.map(2) == (6, 6)
assert sum_t.check(2, iter((6, 7))) and not sum_t.check(2, iter((7, 5)))
clamped = space >> (dp.t.then_bounded_sum(upper=3) >> dp.t.then_clamp(upper=4))
assert clamped.output_domain == dp.atom_domain(T=dp.Nat, bounds=(None, 4))
m = clamped >> dp.t.then_nonzero() >> dp.m.make_randomized_response_bool(0.5)
del clamped, sum_t
assert m.input_domain == domain and m.check(1, (0, 0))
assert type(m([2, 5])) is bool

# Signed vector values and a pair of private releases use native bulk
# interchange, composition and exact descriptor checking.
domain = dp.vector_domain(dp.atom_domain(T=int, bounds=(-4, 4)), size=2)
space = (domain, dp.l2_distance())
g = space >> dp.m.then_gaussian(scale=2)
assert g.input_metric == dp.l2_distance() and g.input_domain == domain
assert g.map(2.).allows_zcdp(0.5)
joint = g.pair(g)
assert joint.map(2.).allows_zcdp(1)
a, b = joint([-4, 4])
assert len(a) == len(b) == 2 and all(type(x) is int for x in a + b)

# Overflow must fail, never silently truncate before the backend.
for bad in ([1, 2**64], [1, -1]):
    try:
        dp.t.make_identity(dp.vector_domain(dp.atom_domain(T=dp.Nat)),
                           dp.symmetric_distance())(bad)
    except OverflowError:
        pass
    else:
        raise AssertionError("unsigned interchange silently truncated")

# Existing framework syntax, with the new MultiDP check convention.
space = (dp.vector_domain(dp.atom_domain(T=int)), dp.symmetric_distance())
count = space >> dp.t.then_count(TO=dp.i8)
assert count.output_domain == dp.atom_domain(T=dp.i8)
assert count.output_domain.member(-128) and not count.output_domain.member(128)
assert not count.output_domain.member(1.5)
assert count.invoke([1, -2, 1]) == 3
assert count.invoke([0] * 130) == 127
assert not count.output_space == (dp.atom_domain(T=dp.i16), dp.absolute_distance())
assert count.check(1, 1)
private = count >> dp.m.then_laplace(scale=2.)
assert private.check(1, (0.5, 0))
from fractions import Fraction
assert not private.check(1, (Fraction(1, 2) - Fraction(1, 2**60), 0))
