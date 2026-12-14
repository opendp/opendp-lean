"""Compare actual backend execution to Lean-generated semantic oracles."""
import json
import sys
from collections import Counter
from pathlib import Path

import duckdb
import polars as pl

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
from relational_backends import (
    duckdb_aggregate, duckdb_plan, polars_aggregate, polars_plan,
)


for case in json.loads(Path(sys.argv[1]).read_text()):
    rows = case["rows"]
    p, a = case["plan"], case["aggregate"]
    expected = Counter(map(tuple, case["expectedRows"]))
    frame = pl.DataFrame({"c0": pl.Series([r[0] for r in rows], dtype=pl.Int64)}).lazy()
    polars = polars_plan(p, frame)
    assert Counter(polars.collect().rows()) == expected
    assert polars_aggregate(a, polars).collect().item() == case["expected"]

    with duckdb.connect() as conn:
        conn.execute("CREATE TABLE input(c0 BIGINT NOT NULL)")
        if rows:
            conn.executemany("INSERT INTO input VALUES (?)", rows)
        relation = duckdb_plan(p, conn.table("input"))
        assert Counter(relation.fetchall()) == expected
        assert duckdb_aggregate(a, relation).fetchone() == (case["expected"],)
