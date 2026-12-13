"""Exercise the generated ABI with native Lean code."""
import ctypes as c
import sys
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1]).parent))
from bindings import configure

lib = configure(c.CDLL(sys.argv[1]))
assert lib.odp_init() == 0
u64 = c.c_uint64
out = u64(123)

# Dynamic invocation with a different input and output carrier, and full
# space-compatibility checks even when carrier codes coincide.
import statistics
import time
import math
import struct

count = lib.odp_dyn_count()
cap = lib.odp_dyn_clamp(2)
identity = lib.odp_dyn_identity_array()
chain = lib.odp_dyn_chain
invoke = lib.odp_dyn_invoke
free_t = lib.odp_dyn_free
free_v = lib.odp_value_free
pack_nat = lib.odp_value_nat
pack_array = lib.odp_value_array
as_nat = lib.odp_value_as_nat
copy_array = lib.odp_value_copy_array
map_distance = lib.odp_dyn_map
pair = lib.odp_value_pair
first = lib.odp_value_first
second = lib.odp_value_second
pack_bool = lib.odp_value_bool
as_bool = lib.odp_value_as_bool
identity_output = lib.odp_dyn_identity_output
nonzero = lib.odp_dyn_nonzero
rr = lib.odp_rr()
then_measure = lib.odp_then_measurement
measure_invoke = lib.odp_measure_invoke
measure_map = lib.odp_measure_map
free_m = lib.odp_measure_free

def bits(x):
    return struct.unpack('=Q', struct.pack('=d', x))[0]

def allows(g, epsilon, num=0, den=1):
    assert g and lib.odp_guarantee_allows(g, bits(epsilon), num, den, c.byref(out)) == 0
    return bool(out.value)

def unpack(v, getter):
    assert v and getter(v, c.byref(out)) == 0
    x = out.value
    free_v(v)
    return x

# Bulk integer conversion preserves all word patterns and rejects the wrong carrier.
words = (u64 * 4)(0, 1, 2**63, 2**64 - 1)
for kind, other in (("int64", "nat64"), ("nat64", "int64")):
    pack = getattr(lib, f"odp_value_{kind}_array")
    copy = getattr(lib, f"odp_value_copy_{kind}_array")
    v = pack(words, 4)
    buf = (u64 * 4)()
    assert v and lib.odp_value_integer_list_len(v, c.byref(out)) == 0 and out.value == 4
    assert copy(v, buf, 4) == 0 and list(buf) == list(words)
    assert copy(v, buf, 3) != 0
    assert getattr(lib, f"odp_value_copy_{other}_array")(v, buf, 4) != 0
    assert list(buf) == list(words)
    free_v(v)

# A space is independent of its producing object. Native identity uses the
# exact descriptors and rejects private inputs outside the declared domain.
space = lib.odp_dyn_output_space(cap)
bounded_space = lib.odp_space_nat(1, 2, 0, 2)
wrong_metric = lib.odp_space_nat(0, 2, 0, 2)
assert space and bounded_space and wrong_metric
assert lib.odp_space_equal(space, bounded_space, c.byref(out)) == 0 and out.value == 1
assert lib.odp_space_equal(space, wrong_metric, c.byref(out)) == 0 and out.value == 0
assert not lib.odp_space_nat(1, 3, 3, 2)
id_bounded = lib.odp_space_identity(space)
for p in (space, bounded_space, wrong_metric):
    lib.odp_space_free(p)
bad = pack_nat(3)
assert not invoke(id_bounded, bad)
free_v(bad)
free_t(id_bounded)

rows = lib.odp_space_nat_vector(7, 1, 4, 2)
row_id = lib.odp_space_identity(rows)
for xs, ok in (([1, 4], True), ([1, 5], False), ([1], False)):
    v = lib.odp_value_nat64_array((u64 * len(xs))(*xs), len(xs))
    assert lib.odp_space_member(rows, v, c.byref(out)) == 0 and bool(out.value) == ok
    w = invoke(row_id, v)
    assert bool(w) == ok
    if w:
        free_v(w)
    free_v(v)
lib.odp_space_free(rows)
free_t(row_id)

# Metadata comes from the native descriptor, not foreign cached parameters.
space = lib.odp_space_int_vector(1, 64, 7, 2**64 - 4, 4, 2)
assert lib.odp_space_carrier_tag(space, c.byref(out)) == 0 and out.value == 5
assert lib.odp_space_metric_tag(space, c.byref(out)) == 0 and out.value == 5
assert lib.odp_space_distance_tag(space, c.byref(out)) == 0 and out.value == 9
assert unpack(lib.odp_space_lower(space), lib.odp_value_as_int64_bits) == 2**64 - 4
assert unpack(lib.odp_space_upper(space), lib.odp_value_as_int64_bits) == 4
assert unpack(lib.odp_space_size(space), as_nat) == 2
lib.odp_space_free(space)

# Construct a heterogeneous private pipeline from independent space handles.
rows = lib.odp_space_nat_vector(7, 1, 4, 2)
t = lib.odp_make_bounded_sum(rows, 3)
assert t and not lib.odp_make_clamp(rows, 2)
v = lib.odp_value_nat64_array((u64 * 2)(2, 4), 2)
assert unpack(invoke(t, v), as_nat) == 5
s = lib.odp_dyn_output_space(t)
clipped = lib.odp_make_clamp(s, 1)
lib.odp_space_free(s)
s = lib.odp_dyn_output_space(clipped)
nonzero_t = lib.odp_make_nonzero(s)
lib.odp_space_free(s)
p = chain(t, clipped)
q = chain(p, nonzero_t)
m = then_measure(q, rr)
assert m
for obj in (t, clipped, nonzero_t, p, q):
    free_t(obj)
lib.odp_space_free(rows)
assert unpack(measure_invoke(m, v), as_bool) in (0, 1)
free_v(v)
free_m(m)

# The same public noise constructor dispatches by input space, retaining
# exact bounds, optional size and the appropriate distance semantics.
for make, space in (
    (lib.odp_make_laplace, lib.odp_space_int(64, 3, 2**64 - 4, 4)),
    (lib.odp_make_laplace, lib.odp_space_int_vector(0, 64, 3, 2**64 - 4, 4, 0)),
    (lib.odp_make_gaussian, lib.odp_space_int_vector(1, 64, 7, 2**64 - 4, 4, 2)),
):
    m = make(space, bits(2.0))
    assert m and not make(space, bits(0.0))
    inp = lib.odp_measure_input_space(m)
    assert lib.odp_space_equal(space, inp, c.byref(out)) == 0 and out.value == 1
    for obj in (space, inp):
        lib.odp_space_free(obj)
    free_m(m)
space = lib.odp_space_int_vector(0, 64, 0, 0, 0, 0)
assert not lib.odp_make_gaussian(space, bits(2.0))
lib.odp_space_free(space)

# Different carrier widths are different spaces even with equal user bounds.
small = lib.odp_space_int(8, 0, 0, 0)
wide = lib.odp_space_int(16, 0, 0, 0)
assert lib.odp_space_integer_width(small, c.byref(out)) == 0 and out.value == 8
assert lib.odp_space_equal(small, wide, c.byref(out)) == 0 and out.value == 0
assert not lib.odp_space_int(8, 2, 0, 128)
assert not lib.odp_space_int(7, 0, 0, 0)
m = lib.odp_make_laplace(small, bits(2.0))
v = lib.odp_value_int64_bits(128)
assert not measure_invoke(m, v)
free_v(v)
free_m(m)
lib.odp_space_free(small)
lib.odp_space_free(wide)

# The same signed count and Laplace constructors compose without a fixture.
rows = lib.odp_space_int_vector(2, 64, 0, 0, 0, 0)
t = lib.odp_make_count(rows, 64)
lib.odp_space_free(rows)
assert t
s = lib.odp_dyn_output_space(t)
m = lib.odp_make_laplace(s, bits(2.0))
lib.odp_space_free(s)
p = then_measure(t, m)
assert p
v = lib.odp_value_int64_array((u64 * 3)(2, 2**64-1, 2), 3)
assert unpack(invoke(t, v), lib.odp_value_as_int64_bits) == 3
d = pack_nat(1)
g = measure_map(p, d)
assert allows(g, 0.5) and not allows(g, 0.49)
free_v(g)
free_v(d)
free_t(t)
free_m(m)
unpack(measure_invoke(p, v), lib.odp_value_as_int64_bits)
free_v(v)
free_m(p)

composed = chain(count, cap)
assert composed
assert not chain(cap, cap)  # same carrier, different domain
absolute = lib.odp_dyn_absolute_identity(2)
assert not chain(cap, absolute)  # same carrier AND domain, different metric
invalid = pack_nat(3)
assert not invoke(absolute, invalid)  # bounded input, correct carrier
free_t(absolute)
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
# Invalid domain values must also be rejected before randomized execution.
bounded = then_measure(nz, rr)
for t in (composed, nz, id_bool, tail, full, identity):
    free_t(t)
assert bounded and not lib.odp_measure_pair(m, bounded)
assert not measure_invoke(bounded, invalid)
free_v(invalid)
free_m(bounded)
free_m(rr)

# Hidden OS randomness: only test successful invocation and range.
# Distribution is checked by the Lean theorem, not a flaky statistical test.
for n in (0, 4):
    v = pack_array(data, n)
    assert v
    for _ in range(8):
        assert unpack(measure_invoke(m, v), as_bool) in (0, 1)
    free_v(v)
# Compose actual measurements, not just their accounting maps.
joint = lib.odp_measure_pair(m, m)
assert joint
g = measure_map(joint, d)
assert allows(g, math.log(9) + 1e-12) and not allows(g, math.log(8))
assert allows(g, math.log(9) + 1e-12, 1, 10) and not allows(g, -1)
assert lib.odp_guarantee_allows(g, bits(3.0), 0, 0, c.byref(out)) != 0
free_v(g)
v = pack_array(data, 4)
release = measure_invoke(joint, v)
assert release
assert unpack(first(release), as_bool) in (0, 1)
assert unpack(second(release), as_bool) in (0, 1)
free_v(release)
free_v(v)
free_m(joint)
g = measure_map(m, d)
assert allows(g, math.log(3) + 1e-12) and not allows(g, math.log(2))
free_v(g)
free_v(d)
zero = pack_nat(0)
g = measure_map(m, zero)
assert allows(g, 0)
free_v(g)
free_v(zero)
wrong = pack_bool(1)
assert not measure_map(m, wrong)
free_v(wrong)
free_m(m)

# Parameterized mechanisms use the same packed measurement and guarantee ABI.
# Signed interchange is distinct from Nat even for positive values.
pack_int = lib.odp_value_int64_bits
as_int = lib.odp_value_as_int64_bits
for word in (0, 1, (1 << 63) - 1, 1 << 63, (1 << 64) - 1):
    v = pack_int(word)
    assert as_nat(v, c.byref(out)) != 0
    assert unpack(v, as_int) == word

for invalid_scale in (0.0, -1.0, math.inf, math.nan):
    assert not lib.odp_make_discrete_laplace(bits(invalid_scale))
noise = lib.odp_make_discrete_laplace(bits(3.0))
assert noise
d = pack_nat(1)
g = measure_map(noise, d)
assert allows(g, math.nextafter(1 / 3, math.inf)) and not allows(g, 1 / 3)
free_v(g)
assert not measure_invoke(noise, d)
free_v(d)
v = pack_int((1 << 64) - 7)
release = measure_invoke(noise, v)
assert release and as_nat(release, c.byref(out)) != 0
free_v(release)
free_v(v)
free_m(noise)

assert not lib.odp_make_rr(bits(0.49))
certain = lib.odp_make_rr(bits(1.0))
assert certain
v = pack_bool(1)
assert unpack(measure_invoke(certain, v), as_bool) == 1
free_v(v)
free_m(certain)

# Gaussian releases and exact rational zCDP accounting, including composition.
assert not lib.odp_make_discrete_gaussian(bits(0.0))
gaussian = lib.odp_make_discrete_gaussian(bits(3.0))
joint = lib.odp_measure_pair(gaussian, gaussian)
assert gaussian and joint
d = pack_nat(1)
g = measure_map(joint, d)
assert lib.odp_guarantee_allows_zcdp(g, 1, 9, c.byref(out)) == 0 and out.value == 1
assert lib.odp_guarantee_allows_zcdp(g, 1, 10, c.byref(out)) == 0 and out.value == 0
assert not allows(g, 100)  # positive rho does not certify pure DP
assert allows(g, 4, 1, 1000000)
assert not allows(g, 0, 1, 1000000)
eps = pack_array((c.c_double * 3)(0, 4, 100), 3)
logs = lib.odp_guarantee_log_delta_batch(g, eps)
assert logs
log_out = (c.c_double * 3)()
assert copy_array(logs, log_out, 3) == 0
assert log_out[0] <= 0 and log_out[1] < math.log(1e-6) and log_out[2] < -1000
free_v(logs)
free_v(eps)
logs = pack_array((c.c_double * 2)(-10, -1000), 2)
eps = lib.odp_guarantee_epsilon_batch(g, logs)
assert eps
eps_out = (c.c_double * 2)()
assert copy_array(eps, eps_out, 2) == 0
assert 0 < eps_out[0] < 3 and 15 < eps_out[1] < 22
free_v(eps)
free_v(logs)

# Retain a fixed-grid state across independent additions, without changing
# the existing guarantee reporting or ownership convention.
orders = pack_array((c.c_double * 4)(2, 4, 8, 16), 4)
single = measure_map(gaussian, d)
state = lib.odp_accountant_new(single, orders)
assert state and not lib.odp_accountant_new(orders, orders)
updated = lib.odp_accountant_add(state, single)
assert updated
snapshot = lib.odp_accountant_guarantee(updated)
assert snapshot and lib.odp_guarantee_allows_zcdp(snapshot, 1, 9, c.byref(out)) == 0 and out.value == 1
assert lib.odp_guarantee_allows_zcdp(snapshot, 1, 10, c.byref(out)) == 0 and out.value == 0
free_v(snapshot)
free_v(updated)

laplace = lib.odp_make_discrete_laplace(bits(3.0))
pure = measure_map(laplace, d)
mixed = lib.odp_accountant_add(state, pure)
snapshot = lib.odp_accountant_guarantee(mixed)
assert allows(snapshot, 4, 1, 1000) and not allows(snapshot, 4)
free_v(snapshot)
free_v(mixed)
free_v(pure)
free_m(laplace)
free_v(state)
free_v(single)
free_v(orders)
free_v(g)
free_v(d)
v = pack_int(0)
release = measure_invoke(joint, v)
assert release
a, b = first(release), second(release)
assert a and b
free_v(a)
free_v(b)
free_v(release)
free_v(v)
free_m(joint)
free_m(gaussian)

# Joint vector mechanisms: shape is checked before sampling, and their
# different metrics must not be composed merely because the carrier agrees.
l = lib.odp_make_vector_laplace(2, bits(2.0))
g = lib.odp_make_vector_gaussian(2, bits(2.0))
assert l and g and not lib.odp_measure_pair(l, g)
assert not lib.odp_make_vector_gaussian(2, bits(0.0))
# The radius is not its square. Fractional binary64 radii are decoded exactly.
radius = lib.odp_value_radius(bits(1.5))
assert radius and lib.odp_value_as_radius(radius, c.byref(out)) == 0 and out.value == bits(1.5)
certificate = measure_map(g, radius)
assert lib.odp_guarantee_allows_zcdp(certificate, 9, 32, c.byref(out)) == 0 and out.value == 1
assert lib.odp_guarantee_allows_zcdp(certificate, 1, 4, c.byref(out)) == 0 and out.value == 0
free_v(certificate)
free_v(radius)
for invalid in (-1.0, math.inf, math.nan):
    assert not lib.odp_value_radius(bits(invalid))
xs = lib.odp_value_int_list_empty()
assert not measure_invoke(l, xs)
for x in (4, (1 << 64) - 3):
    a = pack_int(x)
    ys = lib.odp_value_int_list_cons(a, xs)
    free_v(a)
    free_v(xs)
    xs = ys
assert xs
for m in (l, g):
    release = measure_invoke(m, xs)
    assert release
    for _ in range(2):
        head = lib.odp_value_int_list_head(release)
        tail = lib.odp_value_int_list_tail(release)
        assert head and tail
        free_v(head)
        free_v(release)
        release = tail
    assert not lib.odp_value_int_list_head(release)
    free_v(release)
    free_m(m)
free_v(xs)

# Bulk vector releases retain saturation through checked transformation
# chaining. Use a vector large enough to exercise entropy refills.
n = 2048
space = lib.odp_space_int_vector(1, 8, 4, 0, 0, n)
t = lib.odp_space_identity(space)
g = lib.odp_make_gaussian(space, bits(2.0))
m = then_measure(t, g)
assert m
free_t(t)
free_m(g)
lib.odp_space_free(space)
v = lib.odp_value_int64_array((u64 * n)(*([127] * n)), n)
release = measure_invoke(m, v)
assert release
for _ in range(n):
    head = lib.odp_value_int_list_head(release)
    tail = lib.odp_value_int_list_tail(release)
    assert head and tail
    word = unpack(head, lib.odp_value_as_int64_bits)
    assert word <= 127 or word >= 2**64 - 128
    free_v(release)
    release = tail
assert not lib.odp_value_int_list_head(release)
free_v(release)
free_v(v)
free_m(m)

# Exact discrete Laplace count: unlike randomized response, this is a
# numerical statistic with an unbounded, almost surely terminating sampler.
count = lib.odp_dyn_count()
noise = lib.odp_discrete_laplace_count()
private_count = then_measure(count, noise)
assert private_count
free_t(count)
free_m(noise)
d = pack_nat(1)
g = measure_map(private_count, d)
assert allows(g, math.log(2) + 1e-12) and not allows(g, 0)
free_v(g)
free_v(d)
v = pack_array(data, 4)
for _ in range(8):
    assert unpack(measure_invoke(private_count, v), as_nat) >= 0
free_v(v)
free_m(private_count)

# Content-sensitive bounded aggregation, including an above-bound record,
# exact directional stability, and a private release on the same input.
xs = lib.odp_value_nat_list_empty()
for x in (2, 9, 1):
    ys = lib.odp_value_nat_list_cons(x, xs)
    assert ys
    free_v(xs)
    xs = ys
sum_t = lib.odp_dyn_bounded_sum(3)
assert unpack(invoke(sum_t, xs), as_nat) == 6
d = pack_nat(1)
bound = map_distance(sum_t, d)
assert unpack(first(bound), as_nat) == 3
assert unpack(second(bound), as_nat) == 3
free_v(bound)
noise = lib.odp_discrete_laplace_count()
private_sum = then_measure(sum_t, noise)
assert private_sum
free_t(sum_t)
free_m(noise)
g = measure_map(private_sum, d)
assert allows(g, math.log(8) + 1e-12) and not allows(g, math.log(7))
free_v(g)
free_v(d)
assert unpack(measure_invoke(private_sum, xs), as_nat) >= 0
free_v(xs)
free_m(private_sum)

# Measure only bulk copies and an O(1) identity invocation, not analytics.
n = 100_000
data = (c.c_double * n)()
dest = (c.c_double * n)()
identity = lib.odp_dyn_identity_array()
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

# Publish once, then invoke concurrently from foreign threads. Each worker
# owns independent retained references; main frees its own after submission.
from concurrent.futures import ThreadPoolExecutor
from threading import Barrier
barrier = Barrier(4)
t = lib.odp_dyn_count()
v = lib.odp_value_array(data, n)

def worker(t, v):
    lib.odp_thread_attach()
    try:
        barrier.wait(timeout=10)
        local = u64()
        for _ in range(1000):
            result = lib.odp_dyn_invoke(t, v)
            assert result and lib.odp_value_as_nat(result, c.byref(local)) == 0
            assert local.value == n
            lib.odp_value_free(result)
    finally:
        lib.odp_value_free(v)
        lib.odp_dyn_free(t)
        lib.odp_thread_detach()

with ThreadPoolExecutor(max_workers=4) as pool:
    jobs = [pool.submit(worker, lib.odp_dyn_retain(t), lib.odp_value_retain(v)) for _ in range(4)]
    lib.odp_dyn_free(t)
    lib.odp_value_free(v)
    for job in jobs:
        job.result()
print("Shared-handle foreign thread checks passed")
