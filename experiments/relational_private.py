"""Private execution experiment on Lean-generated, admitted plans only.

This is an internal integration probe, not a certified public constructor.
The plan, aggregate and sensitivity must originate from the same trusted
Lean analysis. The bound input is assumed immutable and within its public
domain/row cap. The engine is trusted for exact aggregate correspondence.
"""


def _private_query(plan, aggregate, magnitude, execute, *, scale, pair=False):
    import opendp.prelude as dp

    noise = dp.m.make_laplace(dp.int_domain(T=dp.i64),
                              dp.absolute_distance(), scale=scale)
    if pair:
        # Native pairing consumes distinct randomness, even when its input
        # is shared. Pairing sampled outputs instead would be a different law.
        noise = noise.pair(noise)

    def privacy_map(distance):
        # Integer multiplication is exact. The probe uses small distances;
        # the native interchange rejects unrepresentable radii.
        if type(distance) is not int or distance < 0:
            raise ValueError("expected a nonnegative integer distance")
        return noise.map(distance * magnitude)

    def invoke(bound_input):
        # The raw aggregate is local to this trusted execution boundary.
        # No lazy release or aggregate is returned to the caller.
        value = execute(plan, aggregate, bound_input)
        return noise(value)

    return invoke, privacy_map


def polars_private(plan, aggregate, magnitude, *, scale, pair=False):
    from relational_backends import polars_plan, polars_aggregate

    def execute(p, a, frame):
        return polars_aggregate(a, polars_plan(p, frame)).collect().item()

    return _private_query(plan, aggregate, magnitude, execute, scale=scale, pair=pair)


def duckdb_private(plan, aggregate, magnitude, *, scale, pair=False):
    from relational_backends import duckdb_plan, duckdb_aggregate

    def execute(p, a, relation):
        return duckdb_aggregate(a, duckdb_plan(p, relation)).fetchone()[0]

    return _private_query(plan, aggregate, magnitude, execute, scale=scale, pair=pair)
