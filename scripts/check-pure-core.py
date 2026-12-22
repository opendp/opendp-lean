"""Keep the verified pure-core import graph separate from the native shell."""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^\s*(?:(?:public|meta) )*import (?:all )?(OpenDP\.[\w.]+)", re.M)
SHELL = {
    "OpenDP.PureCore.ABI", "OpenDP.PureCore.Runtime", "OpenDP.PureCore.LaplaceFilter",
    "OpenDP.Queryable", "OpenDP.QueryableRefinement",
}


def check(module, path, visited):
    if module in SHELL or module.startswith("OpenDP.Dynamic."):
        raise SystemExit("pure core imports a shell module: " + " -> ".join((*path, module)))
    if module in visited:
        return
    visited.add(module)
    source = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
    if module.startswith("OpenDP.PureCore.") and re.search(r"\b(IO\.RealWorld|Std\.Mutex|EIO)\b", source):
        raise SystemExit(f"runtime primitives in pure core module: {module}")
    for dependency in IMPORT.findall(source):
        check(dependency, (*path, module), visited)


check("OpenDP.PureCore", (), set())
