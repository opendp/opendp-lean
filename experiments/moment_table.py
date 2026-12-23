"""Stage 1 host round trip for the moment table (MOMENT_MODEL_DESIGN.md, "Carrier").

Packs rows into a table space, evaluates `make_moment_table_rows >> fit`, and
compares it with the same fit on the old batch space: outputs bitwise, maps at
{(): per_group k} against the old map at k, keyed bounds through `map`, and
invariants. Run with
OPENDP_LEAN_LIBRARY=build/libopendp.dylib PYTHONPATH=python python3 experiments/moment_table.py
"""
import opendp.prelude as dp
from opendp._backend import (OpenDPException, Transformation, _Value, _call, _moment_batch_space,
                             _moment_table_rows, _moment_table_space, _space, _with_domain)
from opendp.fitting import _linear_terms_value

checks = 0
failures = []


def expect(name, ok):
    global checks
    checks += 1
    if not ok:
        failures.append(name)


def raises(f):
    try:
        f()
    except (OpenDPException, ValueError):
        return True
    return False


def per_group(k, by=()):
    return [{"by": by, "per_group": k}]


workloads = [
    ("scalar Gram", {"x1": 1., "x2": 1., "x3": 1., "y": 1.}, None, "y ~ x1 + x2 + x3",
     lambda i: [[(i % 5) / 5], [-(i % 3) / 3], [.25], [(i % 7) / 7 - .5]]),
    ("factor", {"g": None, "x": 2., "y": 10.}, {"g": {"levels": ["A", "B", "C"], "other": "C"}}, "y ~ x + factor(g)",
     lambda i: {"g": "ABCZ"[i % 4], "x": (i % 5) / 4, "y": float(i % 9)}),
]

for label, bounds, schema, formula, row in workloads:
    for fixed in (False, True):
        n = 6
        domain = dp.moments_domain(bounds, max_rows=n, fixed=fixed, schema=schema)
        model = dp.LinearModel(formula, response_gram=True)
        plan = model.plan(domain)
        tag = _Value(_call("value_first", _call("moment_views", plan._bound._h)))
        extra = _linear_terms_value(())
        space = _space(domain, dp.symmetric_distance())
        factors = () if schema is None else (0,)
        batch = _moment_batch_space(space, factors=factors)
        old = _with_domain(Transformation(_call("make_fit_layout", batch._h, tag._h, extra._h)), domain)
        table = _moment_table_space(space, factors=factors)
        bridge = _moment_table_rows(table)
        new = _with_domain(bridge >> old, domain)
        name = f"{label} fixed={fixed}"
        rows = [row(i) for i in range(n)]
        expect(f"{name}: bitwise", new(rows) == old(rows) == plan.transformation(rows))
        for case, data in (("n-1", rows[:-1]), ("empty", []), ("n+1", rows + [row(n)])):
            a = raises(lambda: old(data))
            b = raises(lambda: new(data))
            expect(f"{name}: membership {case} agrees", a == b)
        for k in (1, 2, 3):
            expect(f"{name}: map k={k}", new.map(per_group(k)) == old.map(k))
        # Derived totals: 2 groups of at most 3 rows bound the change by 6.
        lane = 0 if schema is not None else None
        if lane is not None:
            expect(f"{name}: L0·L∞ total", new.map([{"by": (0,), "num_groups": 2, "per_group": 3}]) == old.map(6))
            expect(f"{name}: exclusive flag is carried",
                   new.map([{"by": (0,), "num_groups": 2, "per_group": 3, "exclusive": True}]) == old.map(6))
            expect(f"{name}: tighter of two", new.map([{"by": (0,), "num_groups": 2, "per_group": 3},
                                                       {"by": (), "per_group": 4}]) == old.map(4))
        expect(f"{name}: underivable rejected", raises(lambda: new.map([{"by": (), "num_groups": 1}])))
        key_columns = 0 if schema is None else 1
        expect(f"{name}: non-key column rejected",
               raises(lambda: new.map([{"by": (key_columns,), "num_groups": 1, "per_group": 1}])))
        expect(f"{name}: check", new.check(per_group(2), old.map(2)) and not new.check(per_group(4), old.map(2)))

# Invariants on a factor lane: lengths per level code (level codes are the packed keys).
domain = dp.moments_domain({"g": None, "y": 1.}, max_rows=4, fixed=False,
                           schema={"g": {"levels": ["A", "B"], "other": "B"}})
space = _space(domain, dp.symmetric_distance())
expect("length table accepted", not raises(lambda: _moment_table_space(
    space, factors=(0,), invariants=[{"by": (0,), "lengths": {0: 2, 1: 1}}])))
expect("key range on a factor lane refused", raises(lambda: _moment_table_space(
    space, factors=(0,), invariants=[{"by": (0,), "key_range": (2,)}])))
expect("lane out of range refused", raises(lambda: _moment_table_space(
    space, factors=(0,), invariants=[{"by": (3,)}])))

plan = dp.LinearModel("y ~ factor(g)", response_gram=True).plan(domain)
tag = _Value(_call("value_first", _call("moment_views", plan._bound._h)))
batch = _moment_batch_space(space, factors=(0,))
extra = _linear_terms_value(())
fit = _with_domain(Transformation(_call("make_fit_layout", batch._h, tag._h, extra._h)), domain)
table = _moment_table_space(space, factors=(0,), invariants=[{"by": (0,), "lengths": {0: 2, 1: 1}}])
gated = _with_domain(_moment_table_rows(table) >> fit, domain)
a, b = {"g": "A", "y": .5}, {"g": "B", "y": -.5}
expect("lengths: A,A,B is a member", not raises(lambda: gated([a, a, b])))
expect("lengths: A,B,B is not", raises(lambda: gated([a, b, b])))
expect("lengths: A,A is not", raises(lambda: gated([a, a])))
expect("lengths: member output equals the unconstrained fit", gated([a, b, a]) == fit([a, b, a]))

# A maximum group length: no level has more than two rows.
capped = _moment_table_space(space, factors=(0,), invariants=[{"by": (0,), "max_length": 2}])
limited = _with_domain(_moment_table_rows(capped) >> fit, domain)
expect("max_length: A,A,B is a member", not raises(lambda: limited([a, a, b])))
expect("max_length: A,A,A is not", raises(lambda: limited([a, a, a])))
expect("max_length: member output equals the unconstrained fit", limited([b, a, b]) == fit([b, a, b]))

print(f"{checks} checks, {len(failures)} failures")
for f in failures:
    print("FAILED:", f)
raise SystemExit(1 if failures else 0)
