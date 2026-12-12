# OpenDP Lean — native viability experiment

This is not a DP implementation yet. It tests whether one can compile a
proof-carrying transformation and call it from an ordinary C ABI, without
running a Lean interpreter or maintaining a second implementation.

## Reproduce

Install elan and Python 3, then run `bash scripts/build-native.sh` on Linux or
macOS. The pinned Lean toolchain supplies the compiler and runtime.

Lean checks a natural-number absolute-distance stability bound for shift,
clamp and composition. Lake generates C from those same definitions; leanc
compiles the generated C and a small ownership/marshalling shim. The Python
test loads the native library with ctypes and exercises composition,
destruction of its inputs, exact overflow handling and stability-map calls.
No `sorry`, custom axioms, or executable overrides are intended.

## Boundary

Foreign callers see only opaque handles and fixed-width scalars, not Lean
object layout. The shim depends on the pinned Lean runtime's reference
counting and initialization ABI. This experiment assumes one runtime,
one initialization, one calling thread, and no library unloading.
The shared library is built with a relative runtime search path and the
matching Lean shared libraries are copied next to it. CI artifacts are
experimental, not audited standalone release packages.

Next: relocatable runtime bundling, Windows and multi-threaded callers,
dependent runtime type dispatch, probability semantics and verified samplers.
The Lean kernel, compiler, native runtime and C shim are trusted; the
compiler is not itself verified. This test does not establish differential
privacy, floating-point correctness, or native performance.
