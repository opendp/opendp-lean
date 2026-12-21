"""Exercise the generated ABI with native Lean code."""
import ctypes as c
import sys
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1]).parent))
from bindings import configure, odp_callback, odp_callback_invoke, odp_callback_ref

lib = configure(c.CDLL(sys.argv[1]))
assert lib.odp_init() == 0
u64 = c.c_uint64
out = u64(123)

import math
import struct

def result(fn, *args):
    dst = fn.argtypes[-1]._type_()
    assert fn(*args, c.byref(dst)) == 0
    return dst

def expect_error(fn, code, *args):
    dst = fn.argtypes[-1]._type_()
    assert fn(*args, c.byref(dst)) == code and not dst

def chain(*args):
    return result(lib.odp_dyn_chain, *args)
def invoke(*args):
    return result(lib.odp_dyn_invoke, *args)
free_t = lib.odp_dyn_free
free_v = lib.odp_value_free
pack_nat = lib.odp_value_nat
pack_array = lib.odp_value_array
as_nat = lib.odp_value_as_nat
copy_array = lib.odp_value_copy_array
def map_distance(*args):
    return result(lib.odp_dyn_map, *args)
pair = lib.odp_value_pair
first = lib.odp_value_first
second = lib.odp_value_second
pack_bool = lib.odp_value_bool
as_bool = lib.odp_value_as_bool
def then_measure(*args):
    return result(lib.odp_then_measurement, *args)
def measure_invoke(*args):
    return result(lib.odp_measure_invoke, *args)
def measure_map(*args):
    return result(lib.odp_measure_map, *args)
free_m = lib.odp_measure_free

def make_space(kind, metric, *args, vector=False, size=None):
    domain = getattr(lib, "odp_domain_" + kind)(*args)
    if not domain:
        return None
    if vector:
        element = domain
        try:
            domain = lib.odp_domain_vector(element, size is not None, size or 0)
        finally:
            lib.odp_domain_free(element)
        if not domain:
            return None
    try:
        return lib.odp_space_new(domain, metric)
    finally:
        lib.odp_domain_free(domain)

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
    buf[:] = [17] * 4
    assert copy(v, buf, 3) != 0 and list(buf) == [17] * 4
    assert getattr(lib, f"odp_value_copy_{other}_array")(v, buf, 4) == 6
    assert list(buf) == [17] * 4
    free_v(v)

# Float interchange preserves all non-NaN encodings and canonicalizes NaNs
# as required by Lean's logical model (including for binary64 bulk buffers).
patterns = [0, 0x80000000, 1, 0x7f7fffff, 0xff800000, 0x7fc12345, 0xffc54321]
words = (u64 * len(patterns))(*patterns)
v = lib.odp_value_f32_array(words, len(words))
assert v and lib.odp_value_f32_array_len(v, c.byref(out)) == 0 and out.value == len(words)
buf = (u64 * len(words))()
assert lib.odp_value_copy_f32_array(v, buf, len(buf)) == 0
assert list(buf) == patterns[:-2] + [0x7fc00000] * 2
free_v(v)
assert not lib.odp_value_f32_array((u64 * 2)(1, 1 << 32), 2)

patterns = [0, 0x8000000000000000, 1, 0x7fefffffffffffff, 0xfff0000000000000,
            0x7ff8000000012345, 0xfff8000000054321]
fmt = f"={len(patterns)}Q"
data = (c.c_double * len(patterns)).from_buffer_copy(struct.pack(fmt, *patterns))
v = pack_array(data, len(data))
space = make_space("float", 7, 0, 1, 0, 0, vector=True)
t = lib.odp_space_identity(space)
lib.odp_space_free(space)
release = invoke(t, v)
free_v(v)
free_t(t)
buf = (c.c_double * len(data))()
assert copy_array(release, buf, len(buf)) == 0
assert list(struct.unpack(fmt, bytes(buf))) == patterns[:-2] + [0x7ff8000000000000] * 2
free_v(release)

# Membership is defined independently of metric compatibility.
domain = lib.odp_domain_float(0, 1, 0, 0)
nan = lib.odp_value_float_bits(bits(float('nan')))
assert domain and lib.odp_domain_member(domain, nan, c.byref(out)) == 0 and out.value == 1
assert not lib.odp_space_new(domain, 8)  # Absolute float distance requires non-NaN data.
free_v(nan)
lib.odp_domain_free(domain)

# Native compatibility decides which spaces exist.
assert not make_space("bool", 5)
assert not make_space("int", 1, 64, 0, 0, 0)
assert not make_space("float", 5, 0, 1, 0, 0, vector=True)
assert not make_space("nat", 255, 0, 0, 0, 0)

# A space is independent of its producing object. Native identity uses the
# exact descriptors and rejects private inputs outside the declared domain.
space = make_space("nat", 1, 0, 2, 0, 2)
bounded_space = make_space("nat", 1, 0, 2, 0, 2)
wrong_metric = make_space("nat", 0, 0, 2, 0, 2)
assert space and bounded_space and wrong_metric
assert lib.odp_space_equal(space, bounded_space, c.byref(out)) == 0 and out.value == 1
assert lib.odp_space_equal(space, wrong_metric, c.byref(out)) == 0 and out.value == 0
assert not make_space("nat", 1, 0, 3, 3, 2)
id_bounded = lib.odp_space_identity(space)
a, b, c1 = pack_nat(6), pack_nat(7), pack_nat(5)
d_in = pair(a, a)
yes = pair(a, b)
no = pair(b, c1)
assert lib.odp_dyn_check(id_bounded, d_in, yes, c.byref(out)) == 0 and out.value == 1
assert lib.odp_dyn_check(id_bounded, d_in, no, c.byref(out)) == 0 and out.value == 0
assert lib.odp_dyn_check(id_bounded, d_in, a, c.byref(out)) == 6
for h in (a, b, c1, d_in, yes, no):
    free_v(h)
for p in (space, bounded_space, wrong_metric):
    lib.odp_space_free(p)
bad = pack_nat(3)
expect_error(lib.odp_dyn_invoke, 12, id_bounded, bad)
free_v(bad)
free_t(id_bounded)

rows = make_space("nat", 7, 0, 3, 1, 4, vector=True, size=2)
row_id = lib.odp_space_identity(rows)
for xs, ok in (([1, 4], True), ([1, 5], False), ([1], False)):
    v = lib.odp_value_nat64_array((u64 * len(xs))(*xs), len(xs))
    assert lib.odp_space_member(rows, v, c.byref(out)) == 0 and bool(out.value) == ok
    if ok:
        free_v(invoke(row_id, v))
    else:
        expect_error(lib.odp_dyn_invoke, 12, row_id, v)
    free_v(v)
lib.odp_space_free(rows)
free_t(row_id)

# Metadata comes from the native descriptor, not foreign cached parameters.
space = make_space("int", 5, 64, 3, 2**64 - 4, 4, vector=True, size=2)
assert lib.odp_space_carrier_tag(space, c.byref(out)) == 0 and out.value == 5
assert lib.odp_space_metric_tag(space, c.byref(out)) == 0 and out.value == 5
assert lib.odp_space_distance_tag(space, c.byref(out)) == 0 and out.value == 10
assert unpack(lib.odp_space_lower(space), lib.odp_value_as_int64_bits) == 2**64 - 4
assert unpack(lib.odp_space_upper(space), lib.odp_value_as_int64_bits) == 4
assert unpack(lib.odp_space_size(space), as_nat) == 2
lib.odp_space_free(space)

# The same public noise constructor dispatches by input space, retaining
# exact bounds, optional size and the appropriate distance semantics.
for make, space in (
    (lib.odp_make_laplace, make_space("int", 0, 64, 3, 2**64 - 4, 4)),
    (lib.odp_make_laplace, make_space("int", 4, 64, 3, 2**64 - 4, 4, vector=True)),
    (lib.odp_make_gaussian, make_space("int", 5, 64, 3, 2**64 - 4, 4, vector=True, size=2)),
):
    m = make(space, bits(2.0))
    zero = make(space, bits(0.0))
    assert m and zero
    free_m(zero)
    inp = lib.odp_measure_input_space(m)
    assert lib.odp_space_equal(space, inp, c.byref(out)) == 0 and out.value == 1
    for obj in (space, inp):
        lib.odp_space_free(obj)
    free_m(m)
space = make_space("int", 4, 64, 0, 0, 0, vector=True)
assert not lib.odp_make_gaussian(space, bits(2.0))
lib.odp_space_free(space)

# Different carrier widths are different spaces even with equal user bounds.
small = make_space("int", 0, 8, 0, 0, 0)
wide = make_space("int", 0, 16, 0, 0, 0)
assert lib.odp_space_integer_width(small, c.byref(out)) == 0 and out.value == 8
assert lib.odp_space_equal(small, wide, c.byref(out)) == 0 and out.value == 0
assert not make_space("int", 0, 8, 2, 0, 128)
assert not make_space("int", 0, 7, 0, 0, 0)
m = lib.odp_make_laplace(small, bits(2.0))
v = lib.odp_value_int64_bits(128)
expect_error(lib.odp_measure_invoke, 12, m, v)
free_v(v)
free_m(m)
lib.odp_space_free(small)
lib.odp_space_free(wide)

# Checked composition, ownership, and descriptor equality on supported mechanisms.
space = make_space("int", 0, 8, 3, 2**64 - 4, 4)
t = lib.odp_space_identity(space)
s = lib.odp_dyn_output_space(t)
u = lib.odp_space_identity(s)
p = chain(t, u)
assert p
m = lib.odp_make_laplace(s, bits(2.0))
wrong = make_space("int", 0, 16, 3, 2**64 - 4, 4)
other = lib.odp_make_laplace(wrong, bits(2.0))
failed = lib.odp_then_measurement.argtypes[-1]._type_()
assert lib.odp_then_measurement(p, other, c.byref(failed)) == 3
assert not failed
private = then_measure(p, m)
assert private
for h in (space, s, wrong):
    lib.odp_space_free(h)
for h in (t, u, p):
    free_t(h)
for h in (m, other):
    free_m(h)
d = pack_nat(1)
g = measure_map(private, d)
assert allows(g, 0.5) and not allows(g, 0.49)
free_v(g)
free_v(d)
v = lib.odp_value_int64_bits(2**64 - 4)
release = unpack(measure_invoke(private, v), lib.odp_value_as_int64_bits)
assert release < 128 or release >= 2**64 - 128
free_v(v)
v = lib.odp_value_int64_bits(5)
expect_error(lib.odp_measure_invoke, 12, private, v)
free_v(v)
free_m(private)

# Packed float descriptors use the same verified predicate for membership.
s = make_space("float", 2, 3, 0, bits(-1.0), bits(1.0), vector=True, size=2)
assert s and unpack(lib.odp_space_lower(s), lib.odp_value_as_float_bits) == bits(-1.0)
for xs, ok in (([-1., 1.], True), ([0., math.nan], False), ([0.], False), ([0., 2.], False)):
    v = pack_array((c.c_double * len(xs))(*xs), len(xs))
    assert lib.odp_space_member(s, v, c.byref(out)) == 0 and bool(out.value) == ok
    free_v(v)
lib.odp_space_free(s)

# Packed float-array ownership and copy semantics.
s = make_space("float", 2, 0, 1, 0, 0, vector=True)
identity = lib.odp_space_identity(s)
lib.odp_space_free(s)
data = (c.c_double * 4)(0.5, -2.0, 3.0, 8.0)
v = pack_array(data, len(data))
w = invoke(identity, v)
data[0] = 99.0
free_v(v)
out_arr = (c.c_double * 4)()
assert copy_array(w, out_arr, 4) == 0
assert list(out_arr) == [0.5, -2.0, 3.0, 8.0]
assert copy_array(w, out_arr, 3) != 0
assert as_nat(w, c.byref(out)) != 0
free_v(w)
free_t(identity)

# Parameterized mechanisms use the same packed measurement and guarantee ABI.
# Signed interchange is distinct from Nat even for positive values.
pack_int = lib.odp_value_int64_bits
as_int = lib.odp_value_as_int64_bits
for word in (0, 1, (1 << 63) - 1, 1 << 63, (1 << 64) - 1):
    v = pack_int(word)
    assert as_nat(v, c.byref(out)) != 0
    assert unpack(v, as_int) == word

scalar = make_space("int", 0, 64, 0, 0, 0)
for invalid_scale in (-1.0, math.inf, math.nan):
    assert not lib.odp_make_laplace(scalar, bits(invalid_scale))
noise = lib.odp_make_laplace(scalar, bits(3.0))
assert noise
d = pack_nat(1)
g = measure_map(noise, d)
assert allows(g, math.nextafter(1 / 3, math.inf)) and not allows(g, 1 / 3)
free_v(g)
expect_error(lib.odp_measure_invoke, 6, noise, d)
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
assert not lib.odp_make_gaussian(scalar, bits(-1.0))
gaussian = lib.odp_make_gaussian(scalar, bits(3.0))
joint = result(lib.odp_measure_pair, gaussian, gaussian)
assert gaussian and joint
d = pack_nat(1)
g = measure_map(joint, d)
assert lib.odp_guarantee_allows_zcdp(g, 1, 9, c.byref(out)) == 0 and out.value == 1
assert lib.odp_guarantee_allows_zcdp(g, 1, 10, c.byref(out)) == 0 and out.value == 0
assert not allows(g, 100)  # positive rho does not certify pure DP
assert allows(g, 4, 1, 1000000)
assert not allows(g, 0, 1, 1000000)
eps = pack_array((c.c_double * 3)(0, 4, 100), 3)
logs = lib.odp_guarantee_log_delta_batch(g, eps, 0)
assert logs
log_out = (c.c_double * 3)()
assert copy_array(logs, log_out, 3) == 0
assert log_out[0] <= 0 and log_out[1] < math.log(1e-6) and log_out[2] < -1000
free_v(logs)
free_v(eps)
logs = pack_array((c.c_double * 2)(-10, -1000), 2)
eps = lib.odp_guarantee_epsilon_batch(g, logs, 0)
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

laplace = lib.odp_make_laplace(scalar, bits(3.0))
lib.odp_space_free(scalar)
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
ls = make_space("int", 4, 64, 0, 0, 0, vector=True, size=2)
gs = make_space("int", 5, 64, 0, 0, 0, vector=True, size=2)
l = lib.odp_make_laplace(ls, bits(2.0))
g = lib.odp_make_gaussian(gs, bits(2.0))
assert l and g
failed = lib.odp_measure_pair.argtypes[-1]._type_()
assert lib.odp_measure_pair(l, g, c.byref(failed)) == 4
assert not failed
assert not lib.odp_make_gaussian(gs, bits(-1.0))
lib.odp_space_free(ls)
lib.odp_space_free(gs)
# The radius is not its square. Fractional binary64 radii are decoded exactly.
radius = lib.odp_value_float_bits(bits(1.5))
assert radius and lib.odp_value_as_float_bits(radius, c.byref(out)) == 0 and out.value == bits(1.5)
certificate = measure_map(g, radius)
assert lib.odp_guarantee_allows_zcdp(certificate, 9, 32, c.byref(out)) == 0 and out.value == 1
assert lib.odp_guarantee_allows_zcdp(certificate, 1, 4, c.byref(out)) == 0 and out.value == 0
free_v(certificate)
free_v(radius)
for invalid in (-1.0, math.inf, math.nan):
    assert not lib.odp_value_radius(bits(invalid))
xs = lib.odp_value_int64_array((u64 * 1)(4), 1)
expect_error(lib.odp_measure_invoke, 12, l, xs)
free_v(xs)
xs = lib.odp_value_int64_array((u64 * 2)(4, 2**64 - 3), 2)
for m in (l, g):
    release = measure_invoke(m, xs)
    buf = (u64 * 2)()
    assert release and lib.odp_value_copy_int64_array(release, buf, 2) == 0
    free_v(release)
    free_m(m)
free_v(xs)

# Bulk vector release through checked chaining, including saturation
# and entropy refills. Use the existing packed-copy ABI.
n = 2048
space = make_space("int", 5, 8, 0, 0, 0, vector=True, size=n)
t = lib.odp_space_identity(space)
g = lib.odp_make_gaussian(space, bits(2.0))
m = then_measure(t, g)
assert m
free_t(t)
free_m(g)
lib.odp_space_free(space)
v = lib.odp_value_int64_array((u64 * n)(*([127] * n)), n)
release = measure_invoke(m, v)
buf = (u64 * n)()
assert release and lib.odp_value_copy_int64_array(release, buf, n) == 0
assert all(word <= 127 or word >= 2**64 - 128 for word in buf)
free_v(release)
free_v(v)
free_m(m)

# Continuous releases use exact locations and the ordinary noise constructors.
space = make_space("rat", 10)
x = lib.odp_value_rat_from_f64_bits(bits(-0.75))
radius = lib.odp_value_radius(bits(0.5))
assert space and x and radius
assert lib.odp_space_member(space, x, c.byref(out)) == 0 and out.value == 1
for invalid in (math.inf, -math.inf, math.nan):
    assert not lib.odp_value_rat_from_f64_bits(bits(invalid))
for make in (lib.odp_make_laplace, lib.odp_make_gaussian):
    for invalid in (-1.0, math.inf, math.nan):
        assert not make(space, bits(invalid))
    m = make(space, bits(2.0))
    assert m
    cert = measure_map(m, radius)
    if make == lib.odp_make_laplace:
        assert allows(cert, 0.25) and not allows(cert, 0.249)
    else:
        assert lib.odp_guarantee_allows_zcdp(cert, 1, 32, c.byref(out)) == 0 and out.value == 1
        assert lib.odp_guarantee_allows_zcdp(cert, 1, 33, c.byref(out)) == 0 and out.value == 0
    free_v(cert)
    release = measure_invoke(m, x)
    word = unpack(release, lib.odp_value_as_float_bits)
    assert math.isfinite(struct.unpack('=d', struct.pack('=Q', word))[0])
    free_m(m)
free_v(x)
free_v(radius)
lib.odp_space_free(space)

# Mixed startup keeps the ordinary release in order and allocates separate
# slots for two occurrences of the same fixed constructor.
space = make_space("int", 0, 64, 0, 0, 0)
odo = lib.odp_make_odometer(space)
radius, v = pack_nat(1), pack_int(0)
fixed_caps = pack_array((c.c_double * 1)(1.0), 1)
deltas = pack_array((c.c_double * 1)(0.0), 1)
fixed = result(lib.odp_make_adaptive_composition, space, radius, fixed_caps, deltas, 0)
ordinary = lib.odp_make_laplace(space, bits(1.0))
filter_m = result(lib.odp_make_scalar_privacy_filter, odo, radius, bits(3.0), bits(0.25), 0)
measurement = type(fixed)
roster = result(lib.odp_measure_compose, (measurement * 4)(fixed, ordinary, fixed, filter_m), 4)
g = measure_map(roster, radius)
assert allows(g, 6, 1, 4) and not allows(g, 5.99, 1, 4)
free_v(g)
outputs = measure_invoke(roster, v)
assert lib.odp_value_list_len(outputs, c.byref(out)) == 0 and out.value == 4
left, sample, right, filt = [lib.odp_value_list_get(outputs, i) for i in range(4)]
assert left and sample and right and filt
unpack(sample, lib.odp_value_as_int64_bits)
alias = lib.odp_value_retain(left)
assert alias.value == left.value
free_v(outputs)
free_m(roster)
free_m(fixed)
free_m(filter_m)

# A completed private answer is rendered as a declared failure. The callback
# sees one integer release. Neither denied retry invokes it.
seen_releases = []

@odp_callback_ref
def keep_context(_):
    pass

@odp_callback_invoke
def declare_failure(_, borrowed):
    word = u64()
    seen_releases.append(lib.odp_value_as_int64_bits(borrowed, c.byref(word)))
    return pack_bool(False).value

failure_renderer = odp_callback(1, declare_failure, keep_context, keep_context)
failed = result(lib.odp_measure_postprocess, ordinary, c.byref(failure_renderer))
assert unpack(result(lib.odp_queryable_eval, alias, failed), as_bool) == 0
expect_error(lib.odp_queryable_eval, 12, left, failed)
free_v(left)
expect_error(lib.odp_queryable_eval, 12, alias, failed)
assert seen_releases == [0]
free_m(failed)

free_v(result(lib.odp_queryable_eval, right, ordinary))
expect_error(lib.odp_queryable_eval, 12, right, ordinary)
for _ in range(3):
    free_v(result(lib.odp_queryable_eval, filt, ordinary))
expect_error(lib.odp_queryable_eval, 12, filt, ordinary)
outside = pack_nat(2)
wrong_kind = pack_int(1)
expect_error(lib.odp_odometer_privacy_loss, 5, filt, outside)
expect_error(lib.odp_odometer_privacy_loss, 6, filt, wrong_kind)
free_v(outside)
free_v(wrong_kind)
# Both errors leave the accumulated ledger available to a valid report.
loss = result(lib.odp_odometer_privacy_loss, filt, radius)
assert result(lib.odp_realized_loss_cost, loss, 0, bits(0)).value == bits(3)
free_v(loss)
for obj in (alias, right, filt, fixed_caps, deltas, radius, v):
    free_v(obj)
free_m(ordinary)
free_v(odo)
lib.odp_space_free(space)

# One root submission returns a binary product containing a nested roster.
# Its startup exposes both values and the child handle before any routing.
space = make_space("int", 0, 64, 0, 0, 0)
odo = lib.odp_make_odometer(space)
radius, report_at, v = pack_nat(2), pack_nat(1), pack_int(0)
root_m = result(lib.odp_make_scalar_privacy_filter, odo, radius, bits(10.0), bits(0.5), 0)
child_m = result(lib.odp_make_scalar_privacy_filter, odo, radius, bits(2.0), bits(0.25), 0)
ordinary = lib.odp_make_laplace(space, bits(1.0))
roster = result(lib.odp_measure_compose, (type(ordinary) * 2)(child_m, ordinary), 2)
mixed = result(lib.odp_measure_pair, ordinary, roster)
g = measure_map(mixed, radius)
assert allows(g, 6, 1, 4) and not allows(g, 5.99, 1, 4)
free_v(g)
root = measure_invoke(root_m, v)
alias = lib.odp_value_retain(root)
startup = result(lib.odp_queryable_eval, root, mixed)
unpack(first(startup), lib.odp_value_as_int64_bits)
nested = second(startup)
assert lib.odp_value_list_len(nested, c.byref(out)) == 0 and out.value == 2
child = lib.odp_value_list_get(nested, 0)
assert child
unpack(lib.odp_value_list_get(nested, 1), lib.odp_value_as_int64_bits)
free_v(nested)
free_v(startup)

# Returning no callback value raises the real ABI error after the private
# draw. The charge remains; reporting reprices the retained maps at 1.
failed_draws = []

@odp_callback_invoke
def no_answer(_, borrowed):
    word = u64()
    failed_draws.append(lib.odp_value_as_int64_bits(borrowed, c.byref(word)))
    return None

failure_renderer = odp_callback(1, no_answer, keep_context, keep_context)
failed = result(lib.odp_measure_postprocess, ordinary, c.byref(failure_renderer))
expect_error(lib.odp_queryable_eval, 9, root, failed)
free_v(root)
loss = result(lib.odp_odometer_privacy_loss, alias, report_at)
assert result(lib.odp_realized_loss_cost, loss, 3, bits(0)).value == bits(5)
assert result(lib.odp_realized_loss_cost, loss, 4, bits(0)).value == bits(0.25)
free_v(loss)
unpack(result(lib.odp_queryable_eval, child, ordinary), lib.odp_value_as_int64_bits)
unpack(result(lib.odp_queryable_eval, alias, ordinary), lib.odp_value_as_int64_bits)
expect_error(lib.odp_queryable_eval, 12, alias, failed)
assert failed_draws == [0]
for obj in (child, alias, report_at, radius, v, odo):
    free_v(obj)
for m in (failed, mixed, roster, child_m, ordinary, root_m):
    free_m(m)
lib.odp_space_free(space)

# Exact RDP children retain both coordinates. Retaining a child aliases
# that state; submitting the same constructor again allocates fresh state.
space = make_space("int", 0, 64, 0, 0, 0)
odo = lib.odp_make_odometer(space)
radius = pack_nat(1)
orders = pack_array((c.c_double * 2)(2, 4), 2)
caps = pack_array((c.c_double * 2)(0.5, 0.75), 2)
filter_m = result(lib.odp_make_exact_rdp_filter, odo, radius, orders, caps, bits(0))
cheap = lib.odp_make_gaussian(space, bits(2.0))
expensive = lib.odp_make_gaussian(space, bits(1.0))
v = pack_int(0)
parent = result(lib.odp_odometer_invoke, odo, v)
queryable = result(lib.odp_queryable_eval, parent, filter_m)
sibling = result(lib.odp_queryable_eval, parent, filter_m)
branch = result(lib.odp_queryable_eval, parent, filter_m)
grandchild = result(lib.odp_queryable_eval, branch, filter_m)
retained_grandchild = lib.odp_value_retain(grandchild)
free_v(grandchild)
free_v(branch)
# Keep the descendant alive through its retained token, not through
# either of its ancestors or its original token.
retained = lib.odp_value_retain(queryable)
expect_error(lib.odp_queryable_eval, 12, queryable, expensive)
free_v(result(lib.odp_queryable_eval, queryable, cheap))
free_v(queryable)
free_v(parent)
# The next query fits order two, but not order four of the retained
# child. Its live sibling did not spend either coordinate.
expect_error(lib.odp_queryable_eval, 12, retained, cheap)
free_v(result(lib.odp_queryable_eval, sibling, cheap))
# A retained descendant may also start a fresh child after both of its
# ancestors have been freed. The start reserves its parent's full cap.
great_grandchild = result(lib.odp_queryable_eval, retained_grandchild, filter_m)
expect_error(lib.odp_queryable_eval, 12, retained_grandchild, cheap)
free_v(retained_grandchild)
free_v(result(lib.odp_queryable_eval, great_grandchild, cheap))
# Both argument rejections are public, including after ancestor release.
expect_error(lib.odp_odometer_privacy_loss, 6, great_grandchild, v)
outside = pack_nat(2)
expect_error(lib.odp_odometer_privacy_loss, 5, great_grandchild, outside)
free_v(outside)
# Retain after the rejected reports and release the original token. A
# valid report through the surviving alias still measures the same charge.
retained_leaf = lib.odp_value_retain(great_grandchild)
free_v(great_grandchild)
leaf_loss = result(lib.odp_odometer_privacy_loss, retained_leaf, radius)
assert lib.odp_realized_loss_fits(leaf_loss, 2, bits(4), bits(0.25), bits(0), c.byref(out)) == 0 and out.value == 0
assert lib.odp_realized_loss_fits(leaf_loss, 2, bits(4), bits(0.5), bits(0), c.byref(out)) == 0 and out.value == 1
free_v(leaf_loss)
expect_error(lib.odp_queryable_eval, 12, retained_leaf, cheap)
free_v(retained_leaf)
spent = result(lib.odp_odometer_privacy_loss, retained, radius)
assert lib.odp_realized_loss_fits(spent, 2, bits(4), bits(0.5), bits(0), c.byref(out)) == 0 and out.value == 1
assert lib.odp_guarantee_allows_renyi(spent, bits(4), bits(0.5), bits(0), c.byref(out)) != 0
free_v(spent)
g = measure_map(filter_m, radius)
assert lib.odp_guarantee_allows_renyi(g, bits(4), bits(0.75), bits(0), c.byref(out)) == 0 and out.value == 1
for obj in (radius, orders, caps, v, retained, sibling, g):
    free_v(obj)
for obj in (filter_m, cheap, expensive):
    free_m(obj)
free_v(odo)
lib.odp_space_free(space)

# Scalar privacy filters charge actual cost rather than reserving a fixed slot.
space = make_space("int", 0, 64, 0, 0, 0)
odo = lib.odp_make_odometer(space)
radius, v = pack_nat(1), pack_int(0)
for concentrated, make, cap, scales in (
    (0, lib.odp_make_laplace, 0.75, (4.0, 2.0)),
    (1, lib.odp_make_gaussian, 0.625, (2.0, 1.0)),
):
    m = result(lib.odp_make_scalar_privacy_filter, odo, radius, bits(cap), bits(0), concentrated)
    q = measure_invoke(m, v)
    initial = result(lib.odp_odometer_privacy_loss, q, radius)
    assert result(lib.odp_realized_loss_cost, initial, concentrated, bits(0)).value == bits(0)
    free_v(initial)
    cheap, expensive = (make(space, bits(scale)) for scale in scales)
    free_v(result(lib.odp_queryable_eval, q, cheap))
    free_v(result(lib.odp_queryable_eval, q, expensive))
    expect_error(lib.odp_queryable_eval, 12, q, cheap)
    outside = pack_nat(2)
    expect_error(lib.odp_odometer_privacy_loss, 5, q, outside)
    free_v(outside)
    loss = result(lib.odp_odometer_privacy_loss, q, radius)
    assert result(lib.odp_realized_loss_cost, loss, concentrated, bits(0)).value == bits(cap)
    free_v(loss)
    g = measure_map(m, radius)
    if concentrated:
        assert lib.odp_guarantee_allows_zcdp(g, 5, 8, c.byref(out)) == 0 and out.value == 1
    else:
        assert allows(g, cap)
    for obj in (g, q):
        free_v(obj)
    for obj in (m, cheap, expensive):
        free_m(obj)
free_v(radius)
free_v(v)
free_v(odo)
lib.odp_space_free(space)

# The same callback descriptor can initialize two independent closures.
# A callback may reenter the ABI and return an owned alias of its input.
events, seen = [], []

@odp_callback_ref
def retain_context(token):
    events.append(("retain", token))

@odp_callback_ref
def release_context(token):
    events.append(("release", token))

@odp_callback_invoke
def echo(token, borrowed):
    word = u64()
    seen.append((token, as_nat(borrowed, c.byref(word)), word.value))
    return lib.odp_value_retain(borrowed).value

callback = odp_callback(1, echo, retain_context, release_context)
space = make_space("nat", 0, 0, 0, 0, 0)
t = lib.odp_make_extrinsic_transformation(space, space, c.byref(callback), c.byref(callback))
assert t and events == [("retain", 1)] * 2
lib.odp_space_free(space)
alias = lib.odp_dyn_retain(t)
free_t(t)
v = pack_nat(42)
release = invoke(alias, v)
free_v(v)
assert unpack(release, as_nat) == 42
v = pack_nat(7)
distance = map_distance(alias, v)
free_v(v)
assert unpack(distance, as_nat) == 7
assert seen == [(1, 0, 42), (1, 0, 7)]
assert events == [("retain", 1)] * 2
free_t(alias)
assert events == [("retain", 1)] * 2 + [("release", 1)] * 2

# Publish once, then invoke concurrently from foreign threads. Each worker
# owns independent retained references; main frees its own after submission.
from concurrent.futures import ThreadPoolExecutor
from threading import Barrier
barrier = Barrier(4)
s = make_space("int", 0, 32, 0, 0, 0)
t = lib.odp_space_identity(s)
lib.odp_space_free(s)
v = pack_int(42)

def worker(t, v):
    lib.odp_thread_attach()
    try:
        barrier.wait(timeout=10)
        local = u64()
        for _ in range(100):
            result = invoke(t, v)
            assert result and lib.odp_value_as_int64_bits(result, c.byref(local)) == 0
            assert local.value == 42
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
