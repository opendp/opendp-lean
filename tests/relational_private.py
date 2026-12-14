"""Exercise private execution with a Lean-generated public query."""
import json
import os
import sys
from pathlib import Path

import duckdb
import polars as pl

root = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(root / "python"), str(root / "experiments")]
os.environ["OPENDP_LEAN_LIBRARY"] = sys.argv[2]
from relational_private import polars_private, duckdb_private

# The first fixture has a nontrivial inferred sensitivity and duplicate rows.
case = json.loads(Path(sys.argv[1]).read_text())[0]
args = case["plan"], case["aggregate"], case["magnitude"]
rows = case["rows"]
frame = pl.DataFrame({"c0": pl.Series([r[0] for r in rows], dtype=pl.Int64)}).lazy()

with duckdb.connect() as conn:
    conn.execute("CREATE TABLE input(c0 BIGINT NOT NULL)")
    conn.executemany("INSERT INTO input VALUES (?)", rows)
    for constructor, bound_input in [
        (polars_private, frame), (duckdb_private, conn.table("input"))
    ]:
        release, privacy_map = constructor(*args, scale=2.)
        assert privacy_map(1).allows(2.5, 0.)
        assert not privacy_map(1).allows(2.49, 0.)
        assert type(release(bound_input)) is int
        joint, joint_map = constructor(*args, scale=2., pair=True)
        assert joint_map(1).allows(5., 0.)
        assert not joint_map(1).allows(4.99, 0.)
        result = joint(bound_input)
        assert len(result) == 2 and all(type(x) is int for x in result)
