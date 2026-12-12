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

# Dynamic invocation with a different input and output carrier, and full
# space-compatibility checks even when carrier codes coincide.
import statistics
import time

def bind(name, args, result=handle):
    fn = getattr(lib, name)
    fn.argtypes = args
    fn.restype = result
    return fn

count = bind("odp_dyn_count", [])()
cap = bind("odp_dyn_clamp", [u64])(2)
identity = bind("odp_dyn_identity_array", [])()
chain = bind("odp_dyn_chain", [handle, handle])
invoke = bind("odp_dyn_invoke", [handle, handle])
free_t = bind("odp_dyn_free", [handle], None)
free_v = bind("odp_value_free", [handle], None)
pack_nat = bind("odp_value_nat", [u64])
pack_array = bind("odp_value_array", [c.POINTER(c.c_double), c.c_size_t])
as_nat = bind("odp_value_as_nat", [handle, c.POINTER(u64)], c.c_int)
copy_array = bind("odp_value_copy_array", [handle, c.POINTER(c.c_double), c.c_size_t], c.c_int)
map_distance = bind("odp_dyn_map", [handle, handle])
pair = bind("odp_value_pair", [handle, handle])
first = bind("odp_value_first", [handle])
second = bind("odp_value_second", [handle])
pack_bool = bind("odp_value_bool", [c.c_uint8])
as_bool = bind("odp_value_as_bool", [handle, c.POINTER(u64)], c.c_int)
identity_output = bind("odp_dyn_identity_output", [handle])
nonzero = bind("odp_dyn_nonzero", [handle])
rr = bind("odp_rr", [])()
then_measure = bind("odp_then_measurement", [handle, handle])
measure_seeded = bind("odp_measure_seeded", [handle, handle, c.c_uint8])
measure_map = bind("odp_measure_map", [handle, handle])
free_m = bind("odp_measure_free", [handle], None)

def unpack(v, getter):
    assert v and getter(v, c.byref(out)) == 0
    x = out.value
    free_v(v)
    return x

composed = chain(count, cap)
assert composed
assert not chain(cap, cap)  # same carrier, different domain
assert not chain(cap, count)  # different carrier
free_t(count)
free_t(cap)

data = (c.c_double * 4)(0.5, -2.0, 3.0, 8.0)
v = pack_array(data, len(data))
w = invoke(identity, v)
assert v and w
data[0] = 99.0  # must not mutate Lean-owned input
free_v(v)
out_arr = (c.c_double * 4)()
assert copy_array(w, out_arr, 4) == 0
assert list(out_arr) == [0.5, -2.0, 3.0, 8.0]
assert copy_array(w, out_arr, 3) != 0
assert as_nat(w, c.byref(out)) != 0
r = invoke(composed, w)
free_v(w)
assert r and as_nat(r, c.byref(out)) == 0 and out.value == 2
assert copy_array(r, out_arr, 4) != 0
assert not invoke(composed, r)
free_v(r)
d = pack_nat(7)
bound = map_distance(composed, d)
assert bound
assert unpack(first(bound), as_nat) == 7
assert unpack(second(bound), as_nat) == 7
assert not map_distance(composed, bound)
free_v(bound)

# Three carrier types, three distance types, and a distinct measure budget.
# Construct the chain at runtime and release every constituent before invoking.
nz = nonzero(composed)
assert nz and not nonzero(identity)
assert not then_measure(composed, rr)
id_bool = identity_output(nz)
tail = chain(nz, id_bool)
assert tail
full = chain(composed, tail)
assert full
m = then_measure(full, rr)
assert m
for t in (composed, nz, id_bool, tail, full, identity):
    free_t(t)
free_m(rr)

# The finite law is randomized response under a hidden uniform seed.
# Here enumerate all seeds explicitly as a deterministic integration test.
for n in (0, 4):
    v = pack_array(data, n)
    assert v
    outcomes = [unpack(measure_seeded(m, v, i), as_bool) for i in range(4)]
    assert sum(outcomes) == (1 if n == 0 else 3)
    assert not measure_seeded(m, v, 4)
    free_v(v)
assert unpack(measure_map(m, d), as_nat) == 3
free_v(d)
zero = pack_nat(0)
assert unpack(measure_map(m, zero), as_nat) == 1
free_v(zero)
wrong = pack_bool(1)
assert not measure_map(m, wrong)
free_v(wrong)
free_m(m)

# Measure only bulk copies and an O(1) identity invocation, not analytics.
n = 100_000
data = (c.c_double * n)()
dest = (c.c_double * n)()
identity = bind("odp_dyn_identity_array", [])()
times = []
for _ in range(50):
    start = time.perf_counter_ns()
    v = pack_array(data, n)
    w = invoke(identity, v)
    assert copy_array(w, dest, n) == 0
    free_v(w)
    free_v(v)
    times.append(time.perf_counter_ns() - start)
free_t(identity)
print(f"Dynamic bulk f64 roundtrip: median {statistics.median(times)/1e6:.3f} ms for {n} elements")
print("Typed dynamic FFI checks passed")
