"""Exercise the actual compiled shared object, not Lean's evaluator."""

import ctypes as c
import sys

lib = c.CDLL(sys.argv[1])
handle = c.c_void_p
u64 = c.c_uint64

lib.odp_init.argtypes = []
lib.odp_init.restype = c.c_int
assert lib.odp_init() == 0

for name in ("shift", "clamp"):
    fn = getattr(lib, "odp_" + name)
    fn.argtypes = [u64]
    fn.restype = handle

lib.odp_chain.argtypes = [handle, handle]
lib.odp_chain.restype = handle
lib.odp_free.argtypes = [handle]
lib.odp_free.restype = None
for name in ("eval", "map"):
    fn = getattr(lib, "odp_" + name)
    fn.argtypes = [handle, u64, c.POINTER(u64)]
    fn.restype = c.c_int

MAX = 2**64 - 1
out = u64(123)
shift = lib.odp_shift(7)
clamp = lib.odp_clamp(10)
assert shift and clamp

assert lib.odp_eval(shift, MAX, c.byref(out)) == 1
assert out.value == 123
combined = lib.odp_chain(shift, clamp)
assert combined
lib.odp_free(shift)
lib.odp_free(clamp)

try:
    for x, expected in [(0, 7), (2, 9), (5, 10), (MAX, 10)]:
        assert lib.odp_eval(combined, x, c.byref(out)) == 0
        assert out.value == expected
    assert lib.odp_map(combined, MAX, c.byref(out)) == 0
    assert out.value == MAX
finally:
    lib.odp_free(combined)

# Exercise repeated allocation and deallocation of closures.
for i in range(1000):
    t = lib.odp_shift(i)
    assert lib.odp_eval(t, 1, c.byref(out)) == 0
    assert out.value == i + 1
    lib.odp_free(t)

print("Native Python FFI checks passed")
