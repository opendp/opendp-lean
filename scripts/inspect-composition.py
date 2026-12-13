"""Inspect the compiled generic chain bodies, rather than inferred source types."""
import re
import sys

source = open(sys.argv[1]).read()
for name in ("chainCompatible", "thenMeasurementCompatible"):
    pattern = rf"(?m)^LEAN_EXPORT [^;\n]*l_OpenDP_{name}(?:___redArg)?\([^;\n]*\)\s*\{{"
    matches = list(re.finditer(pattern, source))
    if not matches:
        # Compiler symbol spelling may change between releases.
        print(f"Inspect {name}: matching lines")
        print("\n".join(line for line in source.splitlines() if f"OpenDP_{name}" in line)[:5000])
        continue
    for match in matches:
        end = source.find("\n}", match.end())
        print(f"Generic emitted {name}:\n{source[match.start():end+2]}")
