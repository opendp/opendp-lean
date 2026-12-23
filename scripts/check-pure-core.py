"""Keep the pure core free of the old stateful shell and of runtime primitives."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:(?:public|meta) )*import (?:all )?(OpenDP\.[\w.]+)", re.M)
SHELL = {"OpenDP.Queryable", "OpenDP.QueryableRefinement", "OpenDP.PureRuntime"}


def check(module, path, visited):
    if module in SHELL or module.startswith("OpenDP.Dynamic."):
        raise SystemExit("pure core imports a shell module: " + " -> ".join((*path, module)))
    if module in visited:
        return
    visited.add(module)
    source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
    if module.startswith("OpenDP.PureCore.") and re.search(r"\b(IO\.RealWorld|IO\.Ref|ST\.Ref|Std\.Mutex|EIO|unsafe|implemented_by|unsafeCast)\b", source):
        raise SystemExit(f"runtime primitives in pure core module: {module}")
    for dependency in IMPORT.findall(source):
        check(dependency, (*path, module), visited)


check("OpenDP.PureCore", (), set())
