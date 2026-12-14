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

# Comparison branch only. Use the same exact affine constraint, scale,
# location and draw count as the native Lean benchmark.
reference="$(mktemp -d)"
trap 'rm -rf "$reference"' EXIT
git -C "$reference" init -q
git -C "$reference" fetch --depth=1 https://github.com/opendp/opendp.git 85c8778093c314ab6ff80ff4bed2ea840f573312
git -C "$reference" checkout --detach FETCH_HEAD
cat >> "$reference/rust/src/measurements/canonical_noise/test.rs" <<'RUST'

#[test]
fn canonical_native_comparison() -> Fallible<()> {
    use std::{hint::black_box, time::Instant};
    for a in [rbig!(1), rbig!(1 / 1000000000000)] {
        let tradeoff = CanonicalTradeoff {
            fixed_point: RBig::ONE / (rbig!(2) + &a),
            segments: vec![Segment { start: RBig::ZERO, a: a.clone(), delta: RBig::ZERO }],
        };
        let scale = RBig::ONE;
        let start = Instant::now();
        let mut checksum = 0u64;
        for _ in 0..1000 {
            let x: f64 = PartialSample::new(CanonicalRV {
                shift: RBig::ZERO, scale: &scale, tradeoff: &tradeoff,
            }).value()?;
            checksum = checksum.wrapping_add(black_box(x.to_bits()));
        }
        println!("Canonical Rust slope {a}: {} ns/draw (1000 draws), checksum {checksum}",
            start.elapsed().as_nanos() / 1000);
    }
    Ok(())
}
RUST
timeout 900 cargo test --manifest-path "$reference/rust/Cargo.toml" --release --features contrib --lib canonical_native_comparison -- --nocapture
