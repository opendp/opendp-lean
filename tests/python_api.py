"""Public Python framework smoke tests, using only the adapter API."""
import os
from pathlib import Path
import sys

os.environ["OPENDP_LEAN_LIBRARY"] = sys.argv[1]
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
import opendp.prelude as dp

# Native composition of a supported mechanism retains exact descriptors.
domain = dp.atom_domain(T=dp.i8, bounds=(-4, 4))
space = (domain, dp.absolute_distance())
identity = space >> (dp.t.then_identity() >> dp.t.then_identity())
assert identity.output_space == space and identity.invoke(-4) == -4
assert identity.check(2, 2) and not identity.check(2, 1)
private = identity >> dp.m.then_laplace(scale=2.)
assert private.input_domain == domain and private.check(1, (0.5, 0))
assert -128 <= private(-4) <= 127
from fractions import Fraction
assert not private.check(1, (Fraction(1, 2) - Fraction(1, 2**60), 0))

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

# Directional comparison must use the decoded budget, not a consumed iterator.
t = (dp.atom_domain(T=dp.Nat), dp.directional_distance()) >> dp.t.then_identity()
assert t.check((6, 6), iter((6, 7))) and not t.check((6, 6), iter((7, 5)))
