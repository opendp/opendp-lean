"""The generator must reject ABI shapes it cannot unwrap correctly."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ffi"))
from generate import operations

with TemporaryDirectory() as directory:
    out = Path(directory)
    manifest = out / "exports.tsv"
    bulk = "odp_lean_value_array\tV\tarray\nodp_lean_value_as_array\t?array\tV\n"
    bulk += "odp_lean_value_bytes\tV\tbytes\n"
    for kind in ("int64", "nat64"):
        bulk += f"odp_lean_value_{kind}_array\tV\twords\nodp_lean_value_as_{kind}_array\t!words\tV\n"
    bulk += "odp_lean_value_f32_array\t?V\twords\nodp_lean_value_as_f32_array\t!words\tV\n"
    bulk += "odp_lean_measure_compose\t!M\tmeasurements\n"
    for shape in ("??V", "??u64", "?status", "status", "io:??V", "io:V", "io:?V", "eio:?V", "eio:T", "!S", "!!V", "!?V", "!array"):
        manifest.write_text(bulk + f"odp_lean_test\t{shape}\tV\n")
        try:
            list(operations(out))
        except ValueError as err:
            assert "unsupported return" in str(err)
        else:
            raise AssertionError(f"accepted unsupported return {shape}")
    for invalid in (bulk.replace("odp_lean_value_as_array\t?array\tV\n", ""),
                    bulk.replace("odp_lean_value_as_array\t?array\tV", "odp_lean_value_as_array\tarray\tV")):
        manifest.write_text(invalid)
        try:
            list(operations(out))
        except ValueError as err:
            assert "bulk export value_as_array" in str(err)
        else:
            raise AssertionError("accepted missing or incompatible bulk export")
    for shape in ("?u64", "??V", "?callback"):
        manifest.write_text(bulk + f"odp_lean_test\t?V\t{shape}\n")
        try:
            list(operations(out))
        except ValueError as err:
            assert "unsupported argument" in str(err)
        else:
            raise AssertionError(f"accepted unsupported argument {shape}")
    manifest.write_text(bulk + "odp_lean_test\t?V\t?T ?S V ?V\n")
    assert list(operations(out)) == [("test", "?V", "?T ?S V ?V")]
