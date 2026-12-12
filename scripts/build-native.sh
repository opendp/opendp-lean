#!/usr/bin/env bash
set -euo pipefail

mkdir -p build
lake build +OpenDP:c
lake env lean ffi/Describe.lean
python3 ffi/generate.py build
generated=.lake/build/ir/OpenDP.c
test -f "$generated"
# Print actual emitted composition functions for inspection (no per-type dispatch).
python3 scripts/inspect-composition.py "$generated"
runtime="$(lean --print-prefix)/lib/lean"
case "$(uname -s)" in
    Linux)
        suffix=so; rpath='$ORIGIN'
        platform=(-L "$runtime" -Wl,--no-as-needed -lInit_shared -lleanshared_2 -lleanshared_1 -lleanshared -Wl,-z,defs -Wl,--gc-sections)
        ;;
    Darwin)
        suffix=dylib; rpath='@loader_path'
        platform=(-mmacosx-version-min=13.0 -Wl,-dead_strip)
        ;;
    *) echo "Unsupported platform" >&2; exit 1 ;;
esac
# Keep the toolchain's shared runtime next to the library.
cp -L "$runtime"/*."$suffix" build/
lake env leanc -O2 -shared -fPIC -fvisibility=hidden -ffunction-sections -fdata-sections "-Wl,-rpath,$rpath" -I.lake/build/ir -Ibuild ffi/opendp.c "${platform[@]}" -o "build/libopendp.$suffix"
if [ "$suffix" = so ]; then
    ldd build/libopendp.so
    nm -D build/libopendp.so | grep ' odp_init$'
else
    otool -L build/libopendp.dylib
    nm -gU build/libopendp.dylib | grep ' _odp_init$'
fi
# Inspect the linked symbols without assuming Lean's internal mangling is stable.
echo "Logical tape and compact runtime symbols (if retained):"
nm "build/libopendp.$suffix" | grep -E 'CompactPrimary.*(logical|asLogical|cursor)|Compact.*runBuffered|Sampling.*(loopRun|readByte)' || true
python3 tests/ffi.py "$(pwd)/build/libopendp.$suffix"

# Build only the benchmark's generated C and use the runtime initializer.
# A normal Lake executable link also builds proof-time native dependencies.
for module in "$@"; do
    lake build "+$module:c"
    lake env leanc -O2 -fvisibility=hidden -ffunction-sections -fdata-sections "-Wl,-rpath,$rpath" "$generated" ".lake/build/ir/$module.c" "${platform[@]}" -o "build/$module"
    "build/$module"
done
