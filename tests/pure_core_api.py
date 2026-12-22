"""Exercise the independent native pure-core Phase A path through Python."""
from copy import copy
from fractions import Fraction
from pathlib import Path
import os
import sys

os.environ["OPENDP_LEAN_LIBRARY"] = sys.argv[1]
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))

from opendp.pure_core import Outcome, Tag, open_filter


def main():
    parent = open_filter(-7, radius=3, budget=12, child_budget=6)
    first = parent.submit()
    second = copy(parent).submit()
    assert first.tag == second.tag == Tag.RELEASED
    assert parent.submit() == Outcome(Tag.DENIED)
    assert parent.report(1) == Outcome(Tag.RELEASED, Fraction(12))
    a, b = first.value, second.value
    del first, second, parent

    assert a.submit(1, declared_failure=True) == Outcome(Tag.CHARGED_FAILURE)
    released = copy(a).submit(2)
    assert released.tag == Tag.RELEASED and type(released.value) is int
    assert a.submit(1) == Outcome(Tag.DENIED)
    assert a.report(3) == Outcome(Tag.RELEASED, Fraction(9, 2))
    assert a.report(1) == Outcome(Tag.RELEASED, Fraction(3, 2))
    assert a.report(4) == Outcome(Tag.DENIED)
    assert b.report(3) == Outcome(Tag.RELEASED, Fraction(0))
    assert b.submit(1).tag == Tag.RELEASED

    # Approximate zCDP: a Laplace release at scale 1 and radius 1 costs ρ = 1/2.
    zparent = open_filter(5, radius=1, budget=(1, Fraction(1, 10)), child_budget=(1, Fraction(1, 10)))
    zchild = zparent.submit().value
    assert zparent.submit() == Outcome(Tag.DENIED)
    assert zparent.report(1) == Outcome(Tag.RELEASED, (Fraction(1), Fraction(1, 10)))
    assert zchild.submit(1).tag == Tag.RELEASED
    assert zchild.submit(1).tag == Tag.RELEASED
    assert zchild.submit(1) == Outcome(Tag.DENIED)
    assert zchild.report(1) == Outcome(Tag.RELEASED, (Fraction(1), Fraction(0)))
    for invalid in ((1, 1), (-1, 0), -1):
        try:
            open_filter(0, radius=1, budget=invalid)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted invalid budget {invalid}")

    root = open_filter(8, radius=1, budget=1)
    assert root.submit(0) == Outcome(Tag.DENIED)
    assert root.submit(1).tag == Tag.RELEASED
    assert root.submit(1) == Outcome(Tag.DENIED)


if __name__ == "__main__":
    main()
