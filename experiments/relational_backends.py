"""Experimental lowerings for the Lean relational semantics.

The caller binds an immutable relation satisfying the analyzed domain and
public row-count cap. Integer columns must be non-null Int64/BIGINT.
These internal functions do not validate private data, certify a plan, or
release a private aggregate. Only lower Lean-produced, admitted syntax.
"""


def _names(n):
    return [f"c{i}" for i in range(n)]


def _polars_expr(expr):
    import polars as pl

    match expr:
        case ["column", i]:
            return pl.col(f"c{i}")
        case ["literal", x]:
            return pl.lit(x, dtype=pl.Int64)
        case ["clip", e, lo, hi]:
            return _polars_expr(e).clip(lo, hi)
        case _:
            raise ValueError("unsupported expression")


def polars_plan(plan, frame):
    import polars as pl

    match plan:
        case ["input"]:
            return frame
        case ["seq", p, q]:
            return polars_plan(q, polars_plan(p, frame))
        case ["filter", l, r]:
            return frame.filter(_polars_expr(l) < _polars_expr(r))
        case ["project", exprs]:
            # with_columns broadcasts literals to the existing row count,
            # including zero rows. A literal-only select need not do so.
            temps = [f"_odp_{i}" for i in range(len(exprs))]
            return frame.with_columns(
                [_polars_expr(e).alias(t) for e, t in zip(exprs, temps)]
            ).select([pl.col(t).alias(c) for t, c in zip(temps, _names(len(exprs)))])
        case _:
            raise ValueError("unsupported plan")


def polars_aggregate(aggregate, frame):
    import polars as pl

    match aggregate:
        case ["count"]:
            term = pl.lit(1, dtype=pl.Int64)
        case ["sum", e]:
            term = _polars_expr(e)
        case _:
            raise ValueError("unsupported aggregate")
    return frame.with_columns(term.alias("_odp_term")).select(
        pl.col("_odp_term").sum().fill_null(0)
    )


def _sql_expr(expr):
    match expr:
        case ["column", i]:
            return f"c{i}"
        case ["literal", x]:
            return f"CAST({x} AS BIGINT)"
        case ["clip", e, lo, hi]:
            return f"LEAST(GREATEST({_sql_expr(e)}, CAST({lo} AS BIGINT)), CAST({hi} AS BIGINT))"
        case _:
            raise ValueError("unsupported expression")


def duckdb_plan(plan, relation):
    match plan:
        case ["input"]:
            return relation
        case ["seq", p, q]:
            return duckdb_plan(q, duckdb_plan(p, relation))
        case ["filter", l, r]:
            return relation.filter(f"{_sql_expr(l)} < {_sql_expr(r)}")
        case ["project", exprs]:
            return relation.project(", ".join(
                f"{_sql_expr(e)} AS {c}" for e, c in zip(exprs, _names(len(exprs)))
            ))
        case _:
            raise ValueError("unsupported plan")


def duckdb_aggregate(aggregate, relation):
    match aggregate:
        case ["count"]:
            term = "CAST(1 AS BIGINT)"
        case ["sum", e]:
            term = _sql_expr(e)
        case _:
            raise ValueError("unsupported aggregate")
    return relation.aggregate(f"CAST(COALESCE(SUM({term}), 0) AS BIGINT)")
