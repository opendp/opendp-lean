#!/usr/bin/env bash
set -euo pipefail

mkdir -p build
lake build nativeLinkInfo
lake env lean tests/core.lean
lake env lean ffi/Describe.lean
python3 tests/ffi_shapes.py
python3 ffi/generate.py build
while IFS= read -r module; do
    generated=".lake/build/ir/${module//./\/}.c"
    lake env leanc -fsyntax-only -include "$(pwd)/build/lean-exports.h" "$generated"
done < build/export-modules.txt
# Print actual emitted composition functions for inspection (no per-type dispatch).
python3 scripts/inspect-composition.py .lake/build/ir/OpenDP/Core.c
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
lake env leanc -O2 -shared -fPIC -fvisibility=hidden -ffunction-sections -fdata-sections "-Wl,-rpath,$rpath" -I.lake/build/ir -Ibuild ffi/opendp.c @build/native-link.rsp "${platform[@]}" -o "build/libopendp.$suffix"
if [ "$suffix" = so ]; then
    ldd build/libopendp.so
    nm -D build/libopendp.so | grep ' odp_init$'
else
    otool -L build/libopendp.dylib
    nm -gU build/libopendp.dylib | grep ' _odp_init$'
fi
python3 tests/ffi.py "$(pwd)/build/libopendp.$suffix"
python3 tests/python_api.py "$(pwd)/build/libopendp.$suffix"
if [ "$suffix" = so ]; then
    LD_LIBRARY_PATH="$(pwd)/build${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" cargo test --manifest-path rust/Cargo.toml
fi

# Benchmark branch only: measure native canonical sampling.
timeout 180 lake exe noiseBench canonical
