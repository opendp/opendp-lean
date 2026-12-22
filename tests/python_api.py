"""Public Python framework smoke tests, using only the adapter API."""
import os
from concurrent.futures import ThreadPoolExecutor
from threading import Event
from inspect import signature
from itertools import product
from pathlib import Path
import sys

os.environ["OPENDP_LEAN_LIBRARY"] = sys.argv[1]
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "python"))
import opendp.prelude as dp

# Constructor generation must retain existing language-facing signatures.
assert dp.sklearn.linear_model.LinearRegression is dp.LinearRegression
assert dp.sklearn.linear_model.Ridge is dp.Ridge
assert dp.sklearn.decomposition.PCA is dp.PCA
assert dp.sklearn.preprocessing.StandardScaler is dp.StandardScaler
assert dp.domain_of(list[int]) == dp.vector_domain(dp.int_domain())
assert dp.domain_of("Vec<int>") == dp.domain_of(list[int])
assert dp.domain_of(dict[int, float]) == dp.domain_of("HashMap<int, float>")
assert dp.metric_of("AbsoluteDistance<f64>") == dp.absolute_distance(T=float)
assert dp.metric_of("LInfDistance< f64 >") == dp.linf_distance(T=float)
assert dp.metric_of("LengthDistance") == dp.length_distance()
assert dp.space_of(list[int])[1] == dp.symmetric_distance()
assert dp.space_of(float)[1] == dp.absolute_distance(T=float)
try:
    dp.Context.compositor([1, 2], dp.unit_of(contributions=1), dp.loss_of(epsilon=1),
                          domain=dp.vector_domain(dp.int_domain(), size=2))
except ValueError:
    pass
else:
    raise AssertionError("fixed-size vectors require even symmetric distance")
assert str(signature(dp.m.make_laplace)) == '(input_domain, input_metric=None, scale=None)'
assert str(signature(dp.m.then_noisy_top_k)) == '(*, scale, k, algorithm, negate=False)'

# Native composition of a supported mechanism retains exact descriptors.
domain = dp.int_domain(T=dp.i8, bounds=(-4, 4))
space = (domain, dp.absolute_distance())
# Initialize on a worker that exits before the main thread uses its handles.
with ThreadPoolExecutor(max_workers=1) as pool:
    identity = pool.submit(lambda: space >> (dp.t.then_identity() >> dp.t.then_identity())).result()
assert identity.output_space == space and identity.invoke(-4) == -4
assert domain.member(-4) and not domain.member(5) and not domain.member(1.5)
assert identity.check(2, 2) and not identity.check(2, 1)
try:
    identity.check(-1, 1)
except (ValueError, OverflowError):
    pass
else:
    raise AssertionError("invalid distance was treated as a failed relation")
try:
    identity >> dp.t.make_identity(dp.int_domain(T=dp.i8, bounds=(-5, 5)), dp.absolute_distance())
except dp.OpenDPException as err:
    assert err.variant == "DomainMismatch"
else:
    raise AssertionError("incompatible descriptors were accepted")
private = identity >> dp.m.then_laplace(scale=2.)
assert private.input_domain == domain and private.check(1, (0.5, 0))
assert -128 <= private(-4) <= 127
from fractions import Fraction
assert not private.check(1, (Fraction(1, 2) - Fraction(1, 2**60), 0))
assert private.check(1, dp.PrivacyBudget(approx_dp=(0.5, 0)))
assert not private.check(1, dp.PrivacyBudget(approx_dp=(0.49, 0)))
for computation, bound in ((identity, 0), (private, (0.49, 0))):
    try:
        computation.check(1, bound, debug=True)
    except dp.OpenDPException as err:
        assert err.variant == "RelationDebug"
    else:
        raise AssertionError("debug check did not report the failed relation")

# Standalone bounds replace their own representation without mutating the
# source guarantee or discarding another representation.
empty = dp.PrivacyGuarantee()
# Library-trusted and user-trusted features are independent.
dp.enable_features("unproven")
for attach in (lambda: empty.with_approx_dp(0.5, 0.), lambda: empty.with_zCDP(0.125),
               lambda: empty.with_renyiDP(lambda xs: xs),
               lambda: empty.with_log_profile(lambda xs: xs)):
    try:
        attach()
    except dp.OpenDPException as exc:
        assert exc.variant == "Feature"
    else:
        raise AssertionError("accepted an extrinsic guarantee without opt-in")
dp.disable_features("unproven")
dp.enable_features("honest-but-curious")
pure = empty.with_approx_dp(0.5, 0.)
mixed = pure.with_zCDP(0.125)
changed = mixed.with_approx_dp(1., 0.)
assert not empty.allows(1., 0.)
assert not pure.allows_zcdp(0.125)
assert mixed.allows(0.5, 0.) and mixed.allows_zcdp(0.125)
assert not changed.allows(0.5, 0.) and changed.allows_zcdp(0.125)
assert not empty.with_approx_dp(Fraction(1, 2) + Fraction(1, 2**60), 0.).allows(0.5, 0.)
# A mixed float/integer comparison must not round the original query.
# NumPy is optional for the adapter.
try:
    import numpy as np
except ImportError:
    pass
else:
    e = np.int64(2**53 + 3)
    assert empty.with_approx_dp(float(e), 0.).delta(e) > 0.
    a = np.int64(2**53 + 1)
    curve = empty.with_renyiDP(lambda orders: [a] * len(orders))
    assert not curve.allows(dp.PrivacyBudget(renyiDP=(2., float(a), 0.)))
    print("NumPy privacy-reporting rounding regressions passed")
# Exact binary64 slack must survive both budget checking and inversion.
tiny = 2.**-100
bound = empty.with_approx_dp(1., tiny)
assert bound.allows(dp.PrivacyBudget(approx_dp=(1., tiny)))
assert bound.epsilon(tiny) == 1.
assert not bound.allows(1., tiny / 2)
assert empty.with_zCDP(tiny).allows_zcdp(tiny)
for bad in (-1., float("nan"), float("inf")):
    try:
        empty.with_zCDP(bad)
    except (ValueError, OverflowError):
        pass
    else:
        raise AssertionError("invalid bound accepted")
# The native callback is retained by derived guarantees, not by the original
# Python wrapper. It receives sorted queries and can run on foreign threads.
import gc
import weakref
def rdp_curve(orders):
    assert orders == sorted(orders)
    return [a * 0.125 for a in orders]
ref = weakref.ref(rdp_curve)
rdp = empty.with_renyiDP(rdp_curve)
derived = rdp.with_approx_dp(10., 0.)
del rdp, rdp_curve
gc.collect()
assert ref() is not None
budget = dp.PrivacyBudget(renyiDP=(4., 0.5, 0.))
with ThreadPoolExecutor(max_workers=1) as pool:
    assert pool.submit(derived.allows, budget).result()
del derived
gc.collect()
assert ref() is None
assert not empty.with_renyiDP(lambda orders: []).allows(budget)
profile = empty.with_log_profile(lambda eps: [0. if e < 1. else -float("inf") for e in eps])
assert profile.delta([1., 0.5]) == [0., 1.]
dp.disable_features("honest-but-curious")
assert mixed.allows(0.5, 0.)  # Disabling a feature does not revoke existing objects.
try:
    mixed.with_zCDP(0.25)
except dp.OpenDPException as exc:
    assert exc.variant == "Feature"
else:
    raise AssertionError("disabled feature still permits new assertions")

# A user transformation composes with verified computations without claiming
# their proofs for the foreign function.
d = dp.int_domain(T=dp.i8, bounds=(-4, 4))
m = dp.absolute_distance()
args = (d, m, d, m, lambda x: -x, lambda s: s)
try:
    dp.t.make_user_transformation(*args)
except dp.OpenDPException as exc:
    assert exc.variant == "Feature"
else:
    raise AssertionError("user plugin requires opt-in")
dp.enable_features("honest-but-curious")
plugin = dp.t.make_user_transformation(*args)
native = dp.t.make_identity(d, m)
assert plugin(-3) == 3 and plugin.check(2, 2)
assert (native >> plugin >> native)(-3) == 3
try:
    dp.t._make_user_transformation(*args)
except dp.OpenDPException as exc:
    assert exc.variant == "Feature"
else:
    raise AssertionError("internal plugin requires unproven opt-in")
dp.enable_features("unproven")
internal = dp.t._make_user_transformation(*args)
dp.disable_features("unproven", "honest-but-curious")
assert (plugin >> internal)(-3) == -3
# Search uses only public relation checks and never invokes the mechanism.
make_noise = lambda scale: dp.m.make_laplace(d, m, scale)
scale = dp.binary_search_param(make_noise, 1, (0.5, 0), bounds=(1., 4.))
assert make_noise(scale).check(1, (0.5, 0))
assert dp.binary_search_chain(make_noise, 1, (0.5, 0), bounds=(1., 4.)).check(1, (0.5, 0))
def make_custom_laplace(input_domain, input_metric, scale):
    assert isinstance(input_domain, type(d)) and input_metric == dp.absolute_distance()
    return dp.m.make_laplace(input_domain, input_metric, scale=scale)
dp.register(make_custom_laplace)
registered_context = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=.5),
                                           domain=d, split_evenly_over=1)
registered_query = registered_context.query().custom_laplace()
assert registered_query.param(bounds=(1., 4.)) == 2.
assert registered_query.resolve(bounds=(1., 4.)).param == 2.
registered_query.release(bounds=(1., 4.))
standalone = dp.Query((d, dp.absolute_distance()), "approx_dp", d_in=1, d_out=.5).laplace()
assert standalone.param(bounds=(1., 4.)) == 2.
assert isinstance(standalone.release(data=1, bounds=(1., 4.)), int)
inferred_context = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=.5),
                                         split_evenly_over=1)
assert inferred_context.query().laplace().param(bounds=(1., 4.)) == scale
public_context = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=.5),
                                       domain=d, split_evenly_over=1)
assert public_context.query().laplace().param(bounds=(1., 4.)) == scale
assert isinstance(public_context.query().laplace().release(bounds=(1., 4.)), int)
assert len(public_context.current_privacy_loss()) == 1 and not public_context.remaining_privacy_loss()
weighted = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=1.),
                                 domain=d, split_by_weights=[1, 3])
first_query = weighted.query().laplace()
assert first_query.param(bounds=(1., 8.)) == 4.
first_query.release(bounds=(1., 8.))
second_query = weighted.query().laplace()
assert second_query.resolve(bounds=(1., 8.)).check(1, weighted.remaining_privacy_loss()[0])
second_query.release(bounds=(1., 8.))
assert len(weighted.current_privacy_loss()) == 2 and not weighted.remaining_privacy_loss()
assert weighted.d_in == 1 and len(weighted.d_mids_consumed) == 2
assert weighted.query_space == (d, dp.absolute_distance())
weighted.d_mids_consumed.clear()
assert len(weighted.current_privacy_loss()) == 2
weighted_descending = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=1.),
                                            domain=d, split_by_weights=[3, 1])
stale = weighted_descending.query().laplace(scale=1.5)
weighted_descending.query().laplace(scale=2.).release()
try:
    stale.release()
except ValueError:
    pass
else:
    raise AssertionError("stale query exceeded the next native allocation")
assert len(weighted_descending.remaining_privacy_loss()) == 1
other_space_measurement = dp.m.make_laplace(dp.int_domain("i32"), dp.absolute_distance(), scale=4.)
try:
    weighted_descending(other_space_measurement)
except ValueError as error:
    assert "input spaces disagree" in str(error)
else:
    raise AssertionError("wrong-space submission accepted")
assert len(weighted_descending.remaining_privacy_loss()) == 1

# A native callback may reenter the binding, but must not consume a second
# slot while the first runs. Host postprocessing, by contrast, runs after admission.
reentrant = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=1.),
                                 domain=d, split_evenly_over=2)
next_release = dp.m.make_laplace(d, m, scale=2.)
context_entered, context_resume = Event(), Event()
def during_native(_):
    try:
        reentrant(next_release)
    except dp.OpenDPException as error:
        assert "already answering" in str(error)
    else:
        raise AssertionError("reentrant admission should fail")
    assert len(reentrant.remaining_privacy_loss()) == 1
    context_entered.set()
    if not context_resume.wait(10):
        raise RuntimeError("test did not resume Context callback")
    return 0

dp.enable_features("honest-but-curious")
reentrant_measurement = dp.m.make_user_measurement(d, m, during_native, next_release.map, TO=int)
reentrant_query = reentrant.query() >> reentrant_measurement >> (lambda _: reentrant(next_release))
with ThreadPoolExecutor(max_workers=1) as pool:
    pending = pool.submit(reentrant_query.release)
    try:
        assert context_entered.wait(10)
        try:
            reentrant(next_release)
        except dp.OpenDPException as error:
            assert "already answering" in str(error)
        else:
            raise AssertionError("concurrent admission should fail")
        assert len(reentrant.remaining_privacy_loss()) == 1
    finally:
        context_resume.set()
    assert isinstance(pending.result(timeout=10), int)
dp.disable_features("honest-but-curious")
assert len(reentrant.current_privacy_loss()) == 2
filtered = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=1.), domain=d)
filtered_query = filtered.query(epsilon=.5).laplace()
assert filtered_query.param(bounds=(1., 4.)) == 2.
filtered_query.release(bounds=(1., 4.))
assert filtered.current_privacy_loss().approx_dp()[0] == .5
assert filtered.remaining_privacy_loss()._parameters[0] == .5
filtered.query().laplace(scale=2.).release()
assert filtered.current_privacy_loss().approx_dp()[0] == 1.
parent = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=2.),
                               domain=d, split_evenly_over=2)
child_query = parent.query().identity().compositor(split_evenly_over=2)
assert len(parent.current_privacy_loss()) == 0
child = child_query.release()
assert len(parent.current_privacy_loss()) == 1
parent.query().laplace(scale=1.).release()
child.query().laplace(scale=2.).release()
child.query().laplace(scale=2.).release()
assert len(child.current_privacy_loss()) == 2
direct_parent = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=1.),
                                      domain=d, split_evenly_over=1)
interactive = dp.c.make_adaptive_composition(d, dp.absolute_distance(), 1,
                                           [dp.PrivacyBudget(approx_dp=(.5, 0))])
direct_child = direct_parent(interactive)
direct_child(dp.m.make_laplace(d, dp.absolute_distance(), scale=2.))
assert len(direct_parent.current_privacy_loss()) == 1
filter_parent = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=1.), domain=d)
filter_child = filter_parent.query(epsilon=.5).compositor().release()
filter_child.query(epsilon=.5).laplace(scale=2.).release()
assert filter_parent.current_privacy_loss().approx_dp()[0] == .5
failed_filter = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=1.), domain=d)
def fail_after_release(_):
    raise RuntimeError("postprocessing failed")
failed_measurement = dp.m.make_laplace(d, dp.absolute_distance(), scale=2.).postprocess(fail_after_release)
try:
    failed_filter.query(epsilon=.5).then(failed_measurement).release()
except RuntimeError:
    pass
else:
    raise AssertionError("postprocessing should fail")
assert failed_filter.current_privacy_loss().approx_dp()[0] == .5
unbounded = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(epsilon=float('inf')), domain=d)
unbounded.query(epsilon=.5).laplace(scale=2.).release()
unbounded.query().laplace(scale=1.).release()
assert unbounded.current_privacy_loss().approx_dp()[0] == 1.5
zctx = dp.Context.compositor(1, dp.unit_of(absolute=1), dp.loss_of(rho=.5), domain=d)
zchild = zctx.query(rho=.5).compositor(split_evenly_over=1).release()
zchild.query().gaussian(scale=1.).release()
assert zctx.current_privacy_loss().approx_zcdp()[0] <= .5
try:
    unbounded.remaining_privacy_loss()
except ValueError:
    pass
else:
    raise AssertionError("an unbounded odometer has no remaining budget")
search_budget = dp.PrivacyBudget(approx_dp=(0.5, 0))
search_accountant = dp.c.make_adaptive_composition(d, m, 1, [search_budget])
search_context = dp.Context(search_accountant, search_accountant(1), 1, "approx_dp", search_budget)
search_query = search_context.query().identity().laplace()
assert search_query.param(bounds=(1., 4.)) == scale
assert search_query.resolve(bounds=(1., 4.)).check(1, search_budget)
assert isinstance(search_query.release(bounds=(1., 4.)), int)
partial_context = dp.Context(search_accountant, search_accountant(1), 1, "approx_dp", search_budget)
assert (partial_context.query() >> dp.t.then_identity() >> dp.m.then_laplace(scale=2.)).resolve().check(1, search_budget)
release = plugin >> dp.m.make_laplace(d, m, 2.)
assert release.check(1, (0.5, 0))
assert -128 <= release(1) <= 127
joint_plugin = release.pair(dp.m.make_laplace(d, m, scale=2.))
assert joint_plugin.check(1, (1., 0.))
a, b = joint_plugin(1)
assert -128 <= a <= 127 and -128 <= b <= 127

# A foreign randomized release is executed independently each time.
# The counter instruments execution; the actual mechanism is native.
calls = []
verified = dp.m.make_laplace(d, m, scale=2.)
def sample(x):
    calls.append(None)
    return verified(x)
try:
    dp.m.make_user_measurement(d, m, sample, verified.map, TO=int)
except dp.OpenDPException as exc:
    assert exc.variant == "Feature"
else:
    raise AssertionError("measurement plugin requires opt-in")
dp.enable_features("honest-but-curious")
external = dp.m.make_user_measurement(d, m, sample, verified.map, TO=int)
dp.disable_features("honest-but-curious")
joint = (native >> external).pair(external)
assert joint.check(1, (1., 0.))
assert len(joint(0)) == 2 and len(calls) == 2
assert len(joint(0)) == 2 and len(calls) == 4
dp.enable_features("unproven")
for register in (dp.m.make_user_measurement, dp.m._make_user_measurement):
    try:
        register(d, m, verified.invoke, verified.map, TO=int)
    except dp.OpenDPException as exc:
        assert exc.variant == "Feature"
    else:
        raise AssertionError("unproven feature authorized a measurement plugin")
dp.disable_features("unproven")
dp.enable_features("honest-but-curious")
internal_measurement = dp.m._make_user_measurement(d, m, verified.invoke, verified.map, TO=int)
bad_map = dp.m.make_user_measurement(d, m, verified.invoke, lambda _: 0.5, TO=int)
dp.disable_features("honest-but-curious")
assert internal_measurement.check(1, (0.5, 0.))
try:
    bad_map.map(1)
except dp.OpenDPException as exc:
    assert exc.variant == "Callback"
else:
    raise AssertionError("invalid privacy map accepted")

# Probability and log-probability reporting have distinct arguments.
pure = private.map(1)
assert pure.epsilon(delta=0.) == 0.5
assert pure.epsilon(delta=[0., 1.]) == [0.5, 0.]
assert pure.epsilon_from_log_delta(float("-inf"), direction="forward") == 0.5
assert pure.delta(epsilon=0.5, direction="reverse") == 0.
assert pure.log_delta(epsilon=[0.5, 1.]) == [float("-inf")] * 2
assert 0. < pure.beta(alpha=0.05) <= 1.
assert pure.beta(alpha=[0.05]) == [pure.beta(alpha=0.05)]

# Signed vector values and a pair of private releases use native bulk
# interchange, composition and exact descriptor checking.
domain = dp.vector_domain(dp.int_domain(T=int, bounds=(-4, 4)), size=2)
space = (domain, dp.l2_distance())
g = space >> dp.m.then_gaussian(2)
assert g.input_metric == dp.l2_distance() and g.input_domain == domain
assert g.map(2.).allows_zcdp(0.5)
assert g.check(2., dp.PrivacyBudget(zCDP=(0.5, 1e-6)))
assert not g.check(2., dp.PrivacyBudget(zCDP=(0.49, 1e-6)))
assert g.check(2., dp.PrivacyBudget(renyiDP=(4., 2., 0.)))
assert not g.check(2., dp.PrivacyBudget(renyiDP=(4., 1.99, 0.)))
accountant = dp.PrivacyAccountant(g.map(2.), orders=[2., 4., 8.])
snapshot = accountant.guarantee()
accountant.add(g.map(2.))
assert snapshot.allows(dp.PrivacyBudget(zCDP=(0.5, 0.)))
assert accountant.guarantee().allows(dp.PrivacyBudget(zCDP=(1., 0.)))
assert not accountant.guarantee().allows(dp.PrivacyBudget(zCDP=(0.5, 0.)))

# A curve can reenter the mutable adapter during native tabulation.
# Reject the nested update rather than deadlocking or silently losing it.
dp.enable_features("honest-but-curious")
base = dp.PrivacyGuarantee().with_renyiDP(lambda orders: [a * 0.125 for a in orders])
accountant = dp.PrivacyAccountant(base, orders=[2., 4., 8.])
rejected = []
def reentrant_curve(orders):
    try:
        accountant.add(base)
    except dp.OpenDPException as exc:
        rejected.append(exc.variant)
    else:
        rejected.append(None)
    return [a * 0.125 for a in orders]

incoming = dp.PrivacyGuarantee().with_renyiDP(reentrant_curve)
dp.disable_features("honest-but-curious")
accountant.add(incoming)
assert rejected and set(rejected) == {"FailedFunction"}
assert accountant.guarantee().allows(dp.PrivacyBudget(renyiDP=(4., 1., 0.)))
assert not accountant.guarantee().allows(dp.PrivacyBudget(renyiDP=(4., 0.99, 0.)))
accountant.add(base)
assert accountant.guarantee().allows(dp.PrivacyBudget(renyiDP=(4., 1.5, 0.)))
import math
report = g.map(2.)
e = report.epsilon(delta=1e-6)
assert 0. < e < 10. and math.isclose(e, report.epsilon_from_log_delta(math.log(1e-6)))
assert report.epsilon(delta=[1e-6]) == [e]
assert math.isinf(report.epsilon(delta=0.))
log_d = report.log_delta(epsilon=2.)
d = report.delta(epsilon=2.)
assert 0. < d < 1. and math.isclose(d, math.exp(log_d))
assert report.log_delta(epsilon=100.) < -1000.
assert report.delta(epsilon=100.) == math.ulp(0.)
identity = space >> dp.t.then_identity()
length = identity >> (g >> len)
joint = length.pair(dp.c.make_chain_pm(tuple, g))
# The native list contains scalar/vector and pair release types; host
# postprocessing still applies to each constituent after private execution.
composed = dp.c.make_composition([length, joint, g])
assert composed.input_space == space and composed.map(2.).allows_zcdp(2)
assert not composed.map(2.).allows_zcdp(Fraction(199, 100))
a, (b, c), d = composed([-4, 4])
assert a == b == len(c) == len(d) == 2
assert type(c) is tuple and type(d) is list
nested = dp.c.make_composition([composed, length])
assert nested([-4, 4])[1] == 2
try:
    dp.c.make_composition([g, (dp.vector_domain(space[0].element_domain, size=3), space[1])
                              >> dp.m.then_gaussian(scale=2.)])
except dp.OpenDPException as exc:
    assert exc.variant == "DomainMismatch"
else:
    raise AssertionError("composition accepted mismatched domain sizes")
del length, g, identity
assert joint.map(2.).allows_zcdp(1)
a, b = joint([-4, 4])
assert a == len(b) == 2 and type(b) is tuple and all(type(x) is int for x in b)

# Overflow must fail, never silently truncate before the backend.
for bad in ([1, 2**64], [1, -1]):
    try:
        dp.t.make_identity(dp.vector_domain(dp.int_domain(T=dp.Nat)),
                           dp.symmetric_distance())(bad)
    except OverflowError:
        pass
    else:
        raise AssertionError("unsigned interchange silently truncated")

# Directional comparison must use the decoded budget, not a consumed iterator.
t = (dp.int_domain(T=dp.Nat), dp.directional_distance()) >> dp.t.then_identity()
assert t.check((6, 6), iter((6, 7))) and not t.check((6, 6), iter((7, 5)))

# Floating-point and Boolean domains have distinct descriptors and predicates.
fd = dp.float_domain(bounds=(-1., 1.), nan=False)
assert fd.member(-1.) and not fd.member(float("nan"))
vd = dp.vector_domain(fd, size=2)
t = (vd, dp.length_distance()) >> dp.t.then_identity()
assert t.input_domain == vd and t([-1., 1.]) == [-1., 1.]
assert not vd.member([0., 2.]) and not vd.member([0.])
# Values just outside the domain must not be rounded onto its boundary.
outside = 1 + Fraction(1, 2**60)
assert not fd.member(outside) and not vd.member([0., outside])
try:
    t([0., outside])
except ValueError:
    pass
else:
    raise AssertionError("vector interchange silently rounded the input")
try:
    (dp.float_domain(bounds=(-1., outside)), dp.absolute_distance(T=float)) >> dp.t.then_identity()
except ValueError:
    pass
else:
    raise AssertionError("binary64 domain bounds were silently rounded")
assert dp.bool_domain().member(True) and not dp.bool_domain().member(1)
assert dp.atom_domain(T=int) == dp.int_domain(T=int)

# The declared sensitivity dtype and data carrier are independent.
fd = dp.float_domain(bounds=(-1., 1.), nan=False)
space = (fd, dp.absolute_distance(T=float))
identity = space >> dp.t.then_identity()
assert identity.output_space == space and identity.check(0.5, 0.75)
lap = identity >> dp.m.then_laplace(2.)
g = dp.m.make_gaussian(fd, space[1], 2.)
assert lap.input_space == space and g.input_space == space
assert lap.check(0.5, (0.25, 0)) and not lap.check(0.5, (0.249, 0))
assert g.map(0.5).allows_zcdp(Fraction(1, 32))
assert not g.map(0.5).allows_zcdp(Fraction(1, 33))
import math
assert all(type(x) is float and math.isfinite(x) for x in (lap(-0.75), g(0.75)))

# Integer-valued adjacency floors a floating radius without changing the carrier.
space = (dp.int_domain(T=int), dp.absolute_distance(T=float))
l = space >> dp.m.then_laplace(scale=2.)
g = space >> dp.m.then_gaussian(scale=2.)
assert l.input_space == space and g.input_space == space
assert l.check(1.75, (0.5, 0)) and not l.check(2., (0.5, 0))
assert g.map(1.75).allows_zcdp(Fraction(1, 8))
assert not g.map(2.).allows_zcdp(Fraction(1, 8))
space = (dp.vector_domain(dp.int_domain(T=int), size=2), dp.l1_distance(T="f32"))
l = space >> dp.m.then_laplace(scale=2.)
assert l.input_space == space and l.check(1.75, (0.5, 0))
assert not l.check(2., (0.5, 0))
assert len(l([0, 1])) == 2

# Packed continuous vector mechanisms use the actual L1/L2 radius.
space = (dp.vector_domain(dp.float_domain(bounds=(-4., 4.), nan=False), size=2), dp.l1_distance(T=float))
l = space >> dp.m.then_laplace(scale=2.)
assert l.input_space == space and l.check(7., (3.5, 0))
assert not l.check(7., (3.49, 0))
assert len(l([3., -4.])) == 2
space = (space[0], dp.l2_distance(T=int))
g = space >> dp.m.then_gaussian(scale=2.)
assert g.input_space == space and g.map(5).allows_zcdp(Fraction(25, 8))
assert not g.map(5).allows_zcdp(Fraction(3, 1))
assert len(g([3., -4.])) == 2

# The unsigned carrier range, not analyst bounds, controls release saturation.
domain = dp.int_domain(T=dp.u8, bounds=(5, 10))
assert domain.member(5) and not domain.member(256)
l = (domain, dp.absolute_distance(T=float)) >> dp.m.then_laplace(scale=2.)
assert l.input_domain == domain and l.check(1.75, (0.5, 0))
assert 0 <= l(5) <= 255
domain = dp.vector_domain(dp.int_domain(T=dp.u64), size=2)
g = (domain, dp.l2_distance(T=float)) >> dp.m.then_gaussian(scale=2.)
assert g.input_domain == domain and g.map(2.).allows_zcdp(Fraction(1, 2))
assert all(0 <= x < 2**64 for x in g([0, 2**64 - 1]))

# Binary32 is a data carrier, not a restriction on the sensitivity dtype.
import struct
fd = dp.float_domain(T="f32", bounds=(-4., 4.))
assert fd.member(0.5) and not fd.member(0.1)

# Both floating carriers reject implicit overflow, even if infinity itself
# is a member of the domain.
from decimal import Decimal
for dtype in ("f32", float):
    unbounded = dp.float_domain(T=dtype)
    assert unbounded.member(float("inf"))
    assert not unbounded.member(Decimal("1e400"))
space = (fd, dp.absolute_distance(T=float))
l = space >> dp.m.then_laplace(scale=2.)
assert l.input_space == space and l.check(0.5, (0.25, 0))
vd = dp.vector_domain(fd, size=2)
space = (vd, dp.l2_distance(T="f32"))
g = space >> dp.m.then_gaussian(scale=2.)
assert g.input_space == space and g.map(1.5).allows_zcdp(Fraction(9, 32))
assert not g.map(1.5).allows_zcdp(Fraction(9, 33))
release = g([3., -4.])
assert len(release) == 2
for x in [l(0.5), *release]:
    assert math.isfinite(x) and struct.unpack("=f", struct.pack("=f", x))[0] == x


# Fixed adaptive budgets are allocated by the measurement, not the queryable
# constructor. Rejection preserves a slot and fresh invocations reset it.
domain = dp.int_domain(T=dp.i8, bounds=(-4, 4))
metric = dp.absolute_distance()
comp = dp.c.make_adaptive_composition(domain, metric, 1, [
    dp.PrivacyBudget(approx_dp=(0.25, 0.0)),
    dp.PrivacyBudget(approx_dp=(0.5, 0.0)),
])
assert isinstance(comp, dp.Measurement)
assert comp.map(1).allows(0.75, 0.0) and comp.map(0).allows(0.75, 0.0)
try:
    comp.map(2)
except dp.OpenDPException as exc:
    assert exc.variant == "InvalidDistance"
else:
    raise AssertionError("compositor map covered a larger radius")
q = comp(-4)
cheap = dp.m.make_laplace(domain, metric, scale=4.)
expensive = dp.m.make_laplace(domain, metric, scale=2.)
try:
    q(expensive)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("fixed allocations were pooled")
assert isinstance(q(cheap >> int), int)
assert isinstance(q(expensive), int)
try:
    q(cheap)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("exhausted queryable accepted a query")
assert isinstance(comp(-4)(cheap), int)

# A certified pair is one fixed-slot request, not two analyst calls. Its
# published combined cost takes the first slot and leaves the cheaper tail.
paired_slots = dp.c.make_adaptive_composition(domain, metric, 1, [
    dp.PrivacyBudget(approx_dp=(0.5, 0.0)),
    dp.PrivacyBudget(approx_dp=(0.25, 0.0)),
])
pair = cheap.pair(cheap)
paired_q = paired_slots(-4)
left, right = paired_q(pair)
assert isinstance(left, int) and isinstance(right, int)
assert isinstance(paired_q(cheap), int)
try:
    paired_q(cheap)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("paired release did not consume exactly one allocation")

# Chain a verified transformation into a mixed direct invocation. The
# ordinary answer is available before the fixed child is used, and the
# composed map must still reject distances outside the child's radius.
for mixed in (cheap.pair(comp), dp.c.make_composition([cheap, comp])):
    chained = dp.t.make_identity(domain, metric) >> mixed
    assert chained.map(1).allows(1., 0.)
    try:
        chained.map(2)
    except dp.OpenDPException as exc:
        assert exc.variant == "InvalidDistance"
    else:
        raise AssertionError("chaining widened a mixed measurement's privacy radius")
    sample, child = chained(-4)
    assert isinstance(sample, int)
    assert isinstance(child(cheap), int)

# A callback runs outside the queryable lock. Its allocation is reserved
# during execution and remains spent even if it fails.
q = comp(-4)
entered, resume = Event(), Event()
reentrant = []
def fail_release(_):
    try:
        q(cheap)
    except dp.OpenDPException as exc:
        reentrant.append(exc.variant)
    else:
        reentrant.append(None)
    entered.set()
    if not resume.wait(10):
        raise RuntimeError("test did not resume callback")
    raise RuntimeError("data-independent callback failure")

dp.enable_features("honest-but-curious")
failing = dp.m.make_user_measurement(domain, metric, fail_release, cheap.map, TO=int)
dp.disable_features("honest-but-curious")
with ThreadPoolExecutor(max_workers=1) as pool:
    pending = pool.submit(q, failing)
    try:
        assert entered.wait(10) and reentrant == ["FailedFunction"]
        try:
            q(cheap)
        except dp.OpenDPException as exc:
            assert exc.variant == "FailedFunction"
        else:
            raise AssertionError("busy queryable accepted a concurrent query")
    finally:
        resume.set()
    try:
        pending.result(timeout=10)
    except dp.OpenDPException as exc:
        assert exc.variant == "Callback"
    else:
        raise AssertionError("callback failure was not propagated")

# Only the second slot remains, even though the first invocation failed.
assert isinstance(q(expensive), int)
try:
    q(cheap)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("failed callback refunded its allocation")


# The same fixed-slot compositor can account in exact zCDP.
zcomp = dp.c.make_adaptive_composition(domain, metric, 1, [
    dp.PrivacyBudget(zCDP=(0.125, 0.0)),
    dp.PrivacyBudget(zCDP=(0.5, 0.0)),
])
assert zcomp.map(1).allows_zcdp(0.625)
zq = zcomp(-4)
assert isinstance(zq(dp.m.make_gaussian(domain, metric, scale=2.)), int)
assert isinstance(zq(dp.m.make_gaussian(domain, metric, scale=1.)), int)

# Fixed RDP slots retain their common order and admit by that bound.
rcomp = dp.c.make_adaptive_composition(domain, metric, 1, [
    dp.PrivacyBudget(renyiDP=(4, 0.5, 0.0)),
    dp.PrivacyBudget(renyiDP=(4, 2.0, 0.0)),
])
assert rcomp.map(1).allows(dp.PrivacyBudget(renyiDP=(4, 2.5, 0.0)))
assert not rcomp.map(1).allows(dp.PrivacyBudget(renyiDP=(4, 2.49, 0.0)))
rq = rcomp(-4)
try:
    rq(dp.m.make_gaussian(domain, metric, scale=1.))
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("RDP compositor pooled allocations")
assert isinstance(rq(dp.m.make_gaussian(domain, metric, scale=2.)), int)
assert isinstance(rq(dp.m.make_gaussian(domain, metric, scale=1.)), int)




# Odometers re-evaluate all prior maps at the requested input distance,
# including a release whose postprocessing failed.
odo = dp.c.make_fully_adaptive_composition(domain, metric)
q = odo(-4)
assert q.privacy_loss(1).fits(dp.PrivacyBudget(approx_dp=(0., 0.)))
def fail_release(_):
    raise ValueError("postprocessing failed")
try:
    q(dp.m.make_laplace(domain, metric, scale=2.).postprocess(fail_release))
except ValueError:
    pass
else:
    raise AssertionError("expected postprocessing failure")
q(dp.m.make_laplace(domain, metric, scale=4.))
assert q.privacy_loss(1).fits(dp.PrivacyBudget(approx_dp=(0.75, 0.)))
assert not q.privacy_loss(1).fits(dp.PrivacyBudget(approx_dp=(0.74, 0.)))
assert q.privacy_loss(2).fits(dp.PrivacyBudget(approx_dp=(1.5, 0.)))
assert odo(-4).privacy_loss(2).fits(dp.PrivacyBudget(approx_dp=(0., 0.)))
# A Gaussian contributes exact concentrated/Rényi cost without a pure bound.
q(dp.m.make_gaussian(domain, metric, scale=2.))
loss = q.privacy_loss(1)
assert isinstance(loss, dp.RealizedPrivacyLoss) and not hasattr(loss, "epsilon")
assert not loss.fits(dp.PrivacyBudget(approx_dp=(100., 0.)))
assert loss.pure_dp() == float("inf")
assert loss.zcdp() == 0.28125
assert loss.renyi_dp(4.) == 1.125

# A filter wraps the odometer's admission rule, preserving loss queries.
budget = dp.PrivacyBudget(renyiDP=(4, 2.5, 0))
filt = dp.c.make_privacy_filter(odo, 1, budget)
assert filt.map(0).allows(budget)
q = filt(-4)
assert q.privacy_loss(1).fits(dp.PrivacyBudget(approx_dp=(0., 0.)))
q(dp.m.make_gaussian(domain, metric, scale=1.))
assert q.privacy_loss(1).fits(dp.PrivacyBudget(renyiDP=(4, 2., 0)))
try:
    q(dp.m.make_gaussian(domain, metric, scale=1.))
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("filter exceeded its cap")
q(dp.m.make_gaussian(domain, metric, scale=2.))
assert q.privacy_loss(1).fits(budget)
assert not q.privacy_loss(1).fits(dp.PrivacyBudget(renyiDP=(4, 2.49, 0)))
try:
    dp.c.make_privacy_filter(dp.c.make_fully_adaptive_composition(domain, metric, 1), 2, budget)
except dp.OpenDPException:
    pass
else:
    raise AssertionError("filter widened the odometer radius")

# Reports see an admitted charge during private execution, without
# exposing whether the release has finished or refunding failed releases.
q = dp.c.make_privacy_filter(odo, 1, dp.PrivacyBudget(approx_dp=(0.25, 0.)))(-4)
observed = []
def report_then_fail(_):
    observed.append(q.privacy_loss(1).pure_dp())
    raise ValueError("data-independent failure")

dp.enable_features("honest-but-curious")
reporting_child = dp.m.make_user_measurement(domain, metric, report_then_fail, cheap.map, TO=int)
dp.disable_features("honest-but-curious")
try:
    q(reporting_child)
except dp.OpenDPException as exc:
    assert exc.variant == "Callback"
else:
    raise AssertionError("failed release returned a value")
assert observed == [0.25] and q.privacy_loss(1).pure_dp() == 0.25

# Positive mixture slack is charged multiplicatively, not additively.
# A deliberately loose certificate for a data-independent release is valid.
dp.enable_features("honest-but-curious")
mix_cost = dp.PrivacyGuarantee().with_zCDP(0., 0.125)
mix_calls = []
mix_child = dp.m.make_user_measurement(
    domain, metric, lambda _: (mix_calls.append(None), 0)[1], lambda _: mix_cost, TO=int)
dp.disable_features("honest-but-curious")
mix_cap = dp.PrivacyBudget(zCDP=(0., 15/64))
mix_filter = dp.c.make_privacy_filter(odo, 1, mix_cap)
assert mix_filter.map(1).allows(mix_cap)
q = mix_filter(-4)
assert q(mix_child) == q(mix_child) == 0
try:
    q(mix_child)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("mixture filter exceeded its cap")
assert len(mix_calls) == 2
loss = q.privacy_loss(1)
assert loss.approx_zcdp() == (0., 15/64)
assert loss.fits(mix_cap)
assert not loss.fits(dp.PrivacyBudget(zCDP=(0., 14/64)))
assert loss.zcdp() == float("inf")

# Approximate DP uses the same admission arithmetic but a different certificate.
dp.enable_features("honest-but-curious")
approx_calls = []
approx_cost = dp.PrivacyGuarantee().with_approx_dp(0.25, 0.125)
approx_child = dp.m.make_user_measurement(
    domain, metric, lambda _: (approx_calls.append(None), 0)[1],
    lambda _: approx_cost, TO=int)
dp.disable_features("honest-but-curious")
approx_cap = dp.PrivacyBudget(approx_dp=(0.75, 15/64))
approx_filter = dp.c.make_privacy_filter(odo, 1, approx_cap)
assert approx_filter.map(1).allows(approx_cap)
q = approx_filter(-4)
assert q(approx_child) == q(approx_child) == 0
try:
    q(approx_child)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("approximate DP filter exceeded its slack cap")
assert len(approx_calls) == 2
loss = q.privacy_loss(1)
assert loss.approx_dp() == (0.5, 15/64)
assert loss.fits(approx_cap)
assert not loss.fits(dp.PrivacyBudget(approx_dp=(0.5, 14/64)))
assert loss.pure_dp() == float("inf")

# A live roster can adapt the next sibling call to both a certified
# release and a report at the call boundary. Parent reports retain the
# declared caps; sibling reports replay only their own accepted maps.
roster_parent = odo(-4)
roster_left = roster_parent(dp.c.make_privacy_filter(odo, 1, dp.PrivacyBudget(approx_dp=(0.5, 0.125))))
roster_right = roster_parent(dp.c.make_privacy_filter(odo, 1, dp.PrivacyBudget(approx_dp=(0.25, 0.125))))
first = roster_left(cheap)
left_report = roster_left.privacy_loss(1).approx_dp()
right_report = roster_right.privacy_loss(1).approx_dp()
assert left_report == (0.25, 0.0) and right_report == (0.0, 0.0)
prefer_less_spent = first % 2 == 1 and right_report < left_report
for handle in ((roster_right, roster_left) if prefer_less_spent else (roster_left, roster_right)):
    assert isinstance(handle(cheap), int)
assert roster_parent.privacy_loss(1).approx_dp() == (0.75, 15/64)
assert roster_left.privacy_loss(1).approx_dp() == (0.5, 0.0)
assert roster_right.privacy_loss(1).approx_dp() == (0.25, 0.0)

# Dropping a prior sibling neither refunds its declared cap nor changes
# which live cell an older sibling reaches after another child is created.
del handle, roster_left
roster_new = roster_parent(dp.c.make_privacy_filter(odo, 1, dp.PrivacyBudget(approx_dp=(0.25, 0.125))))
assert roster_parent.privacy_loss(1).approx_dp() == (1.0, 169/512)
try:
    roster_right(cheap)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("creating a sibling reset a live filter's exhausted budget")
assert roster_new.privacy_loss(1).approx_dp() == (0.0, 0.0)
assert isinstance(roster_new(cheap), int)
assert roster_right.privacy_loss(1).approx_dp() == roster_new.privacy_loss(1).approx_dp() == (0.25, 0.0)

# Choose which kind of child to start from an earlier certified reply
# and a root report at the supported boundary. The capped root admits
# the first of those starts and denies the second;
# both the earlier and the newly admitted binding keep their own budgets.
one_call = dp.PrivacyBudget(approx_dp=(0.25, 0.0))
serial_filter = dp.c.make_privacy_filter(odo, 1, one_call)
serial_fixed = dp.c.make_adaptive_composition(domain, metric, 1, [one_call])
serial_root = dp.c.make_privacy_filter(odo, 1, dp.PrivacyBudget(approx_dp=(0.5, 0.0)))(-4)
older = serial_root(serial_filter)
reply = older(cheap)
spent = serial_root.privacy_loss(1).approx_dp()
assert spent == (0.25, 0.0)
if (reply + int(4 * spent[0])) % 2:
    admitted_child, denied_child = serial_fixed, serial_filter
else:
    admitted_child, denied_child = serial_filter, serial_fixed
newer = serial_root(admitted_child)
for handle, request in ((serial_root, denied_child), (older, cheap)):
    try:
        handle(request)
    except dp.OpenDPException as exc:
        assert exc.variant == "FailedFunction"
    else:
        raise AssertionError("adaptive registration did not preserve a capped budget")
assert isinstance(newer(cheap), int)
assert serial_root.privacy_loss(1).approx_dp() == (0.5, 0.0)
assert older.privacy_loss(1).approx_dp() == (0.25, 0.0)

# Traverse three levels of starts. A certified release and covered
# reports at root, descendant branch, and filter leaf choose the next
# branch cap and leaf kinds. A leaf reports its admitted one-shot maps,
# while a branch reports its admitted start maps.
branch_budget = dp.PrivacyBudget(approx_dp=(0.5, 0.0))
branch_measurement = dp.c.make_privacy_filter(odo, 1, branch_budget)
outer_root = dp.c.make_privacy_filter(odo, 1, dp.PrivacyBudget(approx_dp=(1.0, 0.0)))(-4)
# Consecutive standalone reads before the first submission neither make
# a charge nor consume an allocation. Choose the first cap from the read.
initial_outer_loss = outer_root.privacy_loss(1).approx_dp()
assert outer_root.privacy_loss(1).approx_dp() == initial_outer_loss == (0.0, 0.0)
first_branch = dp.c.make_privacy_filter(odo, 1, dp.PrivacyBudget(approx_dp=(0.5 - initial_outer_loss[0], 0.0)))
left_branch = outer_root(first_branch)
old_subtree = left_branch(serial_filter)
old_leaf = old_subtree(serial_filter)
assert old_leaf.privacy_loss(1).approx_dp() == (0.0, 0.0)
first_deep_reply = old_leaf(cheap)
outer_report = outer_root.privacy_loss(1).approx_dp()
deep_report = old_subtree.privacy_loss(1).approx_dp()
leaf_report = old_leaf.privacy_loss(1).approx_dp()
assert outer_report == (0.5, 0.0)
assert deep_report == leaf_report == (0.25, 0.0)
assert old_leaf.privacy_loss(1).approx_dp() == leaf_report
if (first_deep_reply + int(2 * outer_report[0] + 4 * deep_report[0] + 4 * leaf_report[0])) % 2:
    next_left, next_right = serial_filter, serial_fixed
    right_branch, final_outer_loss = outer_root(serial_filter), 0.75
else:
    next_left, next_right = serial_fixed, serial_filter
    right_branch, final_outer_loss = outer_root(branch_measurement), 1.0
left_subtree = left_branch(serial_filter)
right_subtree = right_branch(serial_filter)
left_leaf = left_subtree(next_left)
right_leaf = right_subtree(next_right)
for handle, request in ((left_branch, serial_filter), (old_subtree, serial_fixed), (old_leaf, cheap)):
    try:
        handle(request)
    except dp.OpenDPException as exc:
        assert exc.variant == "FailedFunction"
    else:
        raise AssertionError("descendant start changed an existing exhausted budget")
assert isinstance(right_leaf(cheap), int) and isinstance(left_leaf(cheap), int)
assert old_subtree.privacy_loss(1).approx_dp() == deep_report
assert old_leaf.privacy_loss(1).approx_dp() == leaf_report
assert left_branch.privacy_loss(1).approx_dp() == (0.5, 0.0)
assert right_branch.privacy_loss(1).approx_dp() == (0.25, 0.0)
assert outer_root.privacy_loss(1).approx_dp() == (final_outer_loss, 0.0)

# Fixed allocations cannot transfer slack or epsilon to the following slot.
approx_slots = dp.c.make_adaptive_composition(domain, metric, 1,
    [dp.PrivacyBudget(approx_dp=(0.5, 0.25)), dp.PrivacyBudget(approx_dp=(0.25, 0.0625))])
assert approx_slots.map(1).allows(dp.PrivacyBudget(approx_dp=(0.75, 19/64)))
q = approx_slots(-4)
assert q(approx_child) == 0
try:
    q(approx_child)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("approximate DP slot transferred unused slack")
assert len(approx_calls) == 3

# Fixed allocations do not transfer unused slack to the next slot.
mix_slots = dp.c.make_adaptive_composition(domain, metric, 1,
    [dp.PrivacyBudget(zCDP=(0., 0.25)), dp.PrivacyBudget(zCDP=(0., 0.0625))])
assert mix_slots.map(1).allows(dp.PrivacyBudget(zCDP=(0., 19/64)))
assert not mix_slots.map(1).allows(dp.PrivacyBudget(zCDP=(0., 18/64)))
q = mix_slots(-4)
assert q(mix_child) == 0
try:
    q(mix_child)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("unused slot capacity was transferred")
assert len(mix_calls) == 3

# A native approximate RDP curve is admissible at a fixed public order.
dp.enable_features("honest-but-curious")
rdp_cost = dp.PrivacyGuarantee().with_renyiDP(lambda orders: [0.5 for _ in orders], 0.125)
rdp_child = dp.m.make_user_measurement(domain, metric, lambda _: 0, lambda _: rdp_cost, TO=int)
dp.disable_features("honest-but-curious")
rdp_slot = dp.PrivacyBudget(renyiDP=(4., 0.5, 0.125))
rdp_slots = dp.c.make_adaptive_composition(domain, metric, 1, [rdp_slot, rdp_slot])
assert rdp_slots.map(1).allows(dp.PrivacyBudget(renyiDP=(4., 1., 15/64)))
assert not rdp_slots.map(1).allows(dp.PrivacyBudget(renyiDP=(4., 1., 14/64)))
q = rdp_slots(-4)
assert q(rdp_child) == q(rdp_child) == 0

# Fixed allocations and the filter select the same witness. A tighter
# approximate curve must not override the selected exact representation.
dp.enable_features("honest-but-curious")
mixed_cost = rdp_cost.with_zCDP(1.)
mixed_child = dp.m.make_user_measurement(domain, metric, lambda _: 0,
    lambda _: mixed_cost, TO=int)
dp.disable_features("honest-but-curious")
q = rdp_slots(-4)
try:
    q(mixed_child)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("fixed slot admitted a different mixture certificate")
assert q(rdp_child) == q(rdp_child) == 0

rdp_cap = dp.PrivacyBudget(renyiDP=(4., 1., 15/64))
rdp_filter = dp.c.make_privacy_filter(odo, 1, rdp_cap)
assert rdp_filter.map(1).allows(rdp_cap)
q = rdp_filter(-4)
assert q(rdp_child) == q(rdp_child) == 0
try:
    q(rdp_child)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("approximate RDP filter exceeded its cap")
loss = q.privacy_loss(1)
assert loss.approx_renyi_dp(4.) == (1., 15/64)
assert loss.fits(rdp_cap)
assert not loss.fits(dp.PrivacyBudget(renyiDP=(4., 1., 14/64)))
assert loss.renyi_dp(4.) == float("inf")

# A host curve can reenter admission. Its intervening charge invalidates
# the outer snapshot, which must neither execute nor overwrite the ledger.
q = rdp_filter(-4)
reentered, outer_calls = [], []
def reentrant_rdp(orders):
    if not reentered:
        reentered.append(q(rdp_child))
    return [0.5 for _ in orders]

dp.enable_features("honest-but-curious")
reentrant_cost = dp.PrivacyGuarantee().with_renyiDP(reentrant_rdp, 0.125)
outer = dp.m.make_user_measurement(
    domain, metric, lambda _: outer_calls.append(True) or 0, lambda _: reentrant_cost, TO=int)
dp.disable_features("honest-but-curious")
try:
    q(outer)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("stale admission snapshot was accepted")
assert reentered == [0] and not outer_calls
assert q.privacy_loss(1).approx_renyi_dp(4.) == (0.5, 0.125)
assert q(rdp_child) == 0
assert q.privacy_loss(1).fits(rdp_cap)

# Nested capped queryables charge declared caps at creation, even if the
# child has not answered yet. Exhausting a parent must not revoke children.
nested_filter = dp.c.make_privacy_filter(odo, 1, rdp_slot)
nested_fixed = dp.c.make_adaptive_composition(domain, metric, 1, [rdp_slot])
parent = rdp_filter(-4)
left = parent(nested_filter)
assert parent.privacy_loss(1).approx_renyi_dp(4.) == (0.5, 0.125)
assert left.privacy_loss(1).approx_renyi_dp(4.) == (0., 0.)
right = parent(nested_fixed)
assert parent.privacy_loss(1).fits(rdp_cap)
try:
    parent(nested_filter)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("parent did not reserve the full child cap")
grandchild = left(nested_fixed)
assert right(rdp_child) == 0
assert grandchild(rdp_child) == 0
assert left.privacy_loss(1).fits(rdp_slot)
assert parent.privacy_loss(1).approx_renyi_dp(4.) == (1., 15/64)

# Cross-measure nesting: the positive-slack zCDP cap becomes a linear
# RDP curve, and the parent's charge is independent of the child's use.
z_inner = dp.c.make_privacy_filter(odo, 1, dp.PrivacyBudget(zCDP=(0.125, 0.125)))
q = rdp_filter(-4)
z_child = q(z_inner)
assert q.privacy_loss(1).approx_renyi_dp(4.) == (0.5, 0.125)
assert z_child(mix_child) == 0
assert q.privacy_loss(1).approx_renyi_dp(4.) == (0.5, 0.125)

# Flat composition returns independent children, and its full product
# guarantee is reserved once by an uncapped parent. Use a verified continuous
# Gaussian, not a trusted callback, for all private releases in this test.
fd = dp.float_domain(bounds=(-4., 4.), nan=False)
fm = dp.absolute_distance(T=float)
float_odo = dp.c.make_fully_adaptive_composition(fd, fm)
gaussian = dp.m.make_gaussian(fd, fm, scale=2.)
gaussian_cap = dp.PrivacyBudget(zCDP=(0.125, 0.))
child_filter = dp.c.make_privacy_filter(float_odo, 1., gaussian_cap)
flat = dp.c.make_composition([child_filter, child_filter.pair(gaussian)])
flat_cap = dp.PrivacyBudget(zCDP=(0.375, 0.))
assert flat.map(1.).allows(flat_cap)
assert not flat.map(1.).allows(dp.PrivacyBudget(zCDP=(0.374, 0.)))
uncapped = float_odo(0.)
left, (right, sample) = uncapped(flat)
assert isinstance(sample, float)
assert uncapped.privacy_loss(1.).approx_zcdp() == (0.375, 0.)
assert left.privacy_loss(1.).approx_zcdp() == (0., 0.)
assert isinstance(right(gaussian), float)
assert isinstance(left(gaussian), float)
assert uncapped.privacy_loss(1.).approx_zcdp() == (0.375, 0.)
assert left.privacy_loss(1.).approx_zcdp() == (0.125, 0.)
try:
    left(gaussian)
except dp.OpenDPException as exc:
    assert exc.variant == "FailedFunction"
else:
    raise AssertionError("flat composition did not preserve the child cap")


# A selection measurement round-trips its stateful metric and exposes both
# certified bounds, independent of the chosen accounting representation.
scores = dp.vector_domain(dp.int_domain(T=dp.u64), size=2)
metric = dp.linf_distance(T=float, monotonic=True)
select = (scores, metric) >> dp.m.then_noisy_max(scale=1., algorithm='exponential', negate=True)
assert select.input_domain == scores and select.input_metric == metric
assert select.map(1.5).allows(1., 0.) and select.map(1.5).allows_zcdp(0.125)
assert not select.map(1.5).allows_zcdp(0.124)
assert select([2**64-1, 2**64-2]) in (0, 1)

flip = (scores, metric) >> dp.m.then_noisy_max(scale=1., algorithm="permute_and_flip")
assert flip.map(1.5).allows(1., 0.)
assert not flip.map(1.5).allows_zcdp(0.125)
assert flip([2**64-1, 2**64-2]) in (0, 1)


top = (scores, metric) >> dp.m.then_noisy_top_k(scale=1., k=2, algorithm="permute_and_flip")
assert top.map(1.5).allows(2., 0.)
assert not top.map(1.5).allows(1., 0.)
assert sorted(top([2**64-1, 2**64-2])) == [0, 1]

# Zero scale is deterministic, but zero-cost adjacency still identifies signed zeros.
space = (dp.vector_domain(dp.float_domain(T="f32"), size=2), dp.l2_distance(T=float))
g = space >> dp.m.then_gaussian(scale=0.)
assert g.check(0., (0., 0.)) and not g.check(1., (100., 0.))
result = g([-0., 1.5])
assert result == [0., 1.5] and math.copysign(1., result[0]) == 1.
space = (dp.vector_domain(dp.int_domain(T=int), size=2), dp.l1_distance(T=float))
l = space >> dp.m.then_laplace(scale=0.)
assert l.check(0.5, (0., 0.)) and not l.check(1., (100., 0.))
assert l([1, -2]) == [1, -2]


exp_top = (scores, metric) >> dp.m.then_noisy_top_k(scale=1., k=2, algorithm="exponential")
assert exp_top.map(1.5).allows_zcdp(0.25)
assert not exp_top.map(1.5).allows_zcdp(0.249)



# Float scores use exact subnormal units; the metric radius stays binary64.
scores = dp.vector_domain(dp.float_domain(T=float), size=2)
metric = dp.linf_distance(T=float, monotonic=True)
select = (scores, metric) >> dp.m.then_noisy_max(scale=0.5, algorithm="exponential")
assert select.input_space == (scores, metric)
assert select.map(0.25).allows(0.5, 0.) and select.map(0.25).allows_zcdp(0.03125)
assert not select.map(0.25).allows(0.49, 0.)
assert select([float("inf"), 0.]) in (0, 1)
scores = dp.vector_domain(dp.float_domain(T="f32"), size=3)
top = (scores, metric) >> dp.m.then_noisy_top_k(scale=0.5, k=2, algorithm="permute_and_flip", negate=True)
assert top.map(0.25).allows(1., 0.)
assert not top.map(0.25).allows(0.99, 0.)
assert len(set(top([0.5, -0.25, 0.]))) == 2

# Zero-scale selection is deterministic, with the same last-index tie
# rule for integer and floating scores. Fractional integral radii round down.
scores = dp.vector_domain(dp.int_domain(T=int), size=3)
metric = dp.linf_distance(T=float)
select = (scores, metric) >> dp.m.then_noisy_max(scale=0., algorithm="exponential")
assert select([-2, -2, -3]) == 1
assert select.map(0.5).allows(0., 0.) and not select.map(1.).allows(100., 0.)
scores = dp.vector_domain(dp.float_domain(T=float), size=3)
top = (scores, metric) >> dp.m.then_noisy_top_k(scale=0., k=2, algorithm="permute_and_flip", negate=True)
assert top([-0., 0., 1.]) == [1, 0]
assert top.map(0.).allows(0., 0.) and not top.map(0.25).allows(100., 0.)

# Integer sensitivity width is independent of the release carrier.
for dtype, limit in ((dp.i8, 127), (dp.u8, 255)):
    space = (dp.float_domain(), dp.absolute_distance(T=dtype))
    identity = space >> dp.t.then_identity()
    assert identity.input_space == space and identity.check(limit, limit)
    g = space >> dp.m.then_gaussian(scale=2.)
    assert g.map(2).allows_zcdp(Fraction(1, 2))
    for invalid in (-1, limit + 1):
        try:
            g.map(invalid)
        except (dp.OpenDPException, OverflowError):
            pass
        else:
            raise AssertionError("integer distance outside its declared range")
assert dp.absolute_distance(T=dp.i8) != dp.absolute_distance(T=dp.i16)

# Selection sensitivity types are independent of the score carrier.
metric = dp.linf_distance(T="f32", monotonic=True)
scores = dp.vector_domain(dp.int_domain(T=int), size=2)
select = (scores, metric) >> dp.m.then_noisy_max(scale=1., algorithm="exponential")
assert select.input_metric == metric and select.map(1.5).allows(1., 0.)
assert not select.map(1.5).allows(0.99, 0.)
scores = dp.vector_domain(dp.float_domain(T=float), size=2)
select = (scores, metric) >> dp.m.then_noisy_max(scale=0.5, algorithm="exponential")
assert select.map(0.25).allows_zcdp(0.03125)
assert not select.map(0.25).allows(0.49, 0.)

metric = dp.linf_distance(T="i8", monotonic=True)
select = (scores, metric) >> dp.m.then_noisy_max(scale=1., algorithm="exponential")
assert select.input_metric == metric and select.map(2).allows(2., 0.)
try:
    select.map(128)
except dp.OpenDPException:
    pass
else:
    raise AssertionError("out-of-range selection sensitivity accepted")

# Map descriptors and joint distances survive native identity and validation.
map_domain = dp.map_domain(dp.int_domain(T=dp.u16, bounds=(0, 9)),
                           dp.int_domain(T=dp.i8, bounds=(-4, 4)))
map_metric = dp.l01inf_distance(T=float)
map_id = dp.t.make_identity(map_domain, map_metric)
assert map_id.input_space == (map_domain, map_metric)
assert map_id({9: -4, 0: 3}) == {9: -4, 0: 3} and map_id({}) == {}
assert map_domain.member({1: 4}) and not map_domain.member({10: 4})
assert map_id.map((2, 3.5, 2.)) == (2, 3.5, 2.)
assert map_id.check((2, 3.5, 2.), (2, 4., 2.))
assert not map_id.check((2, 3.5, 2.), (2, 4., 1.))

# The thresholded measurement uses the same map interchange as identity.
threshold_domain = dp.map_domain(dp.int_domain(T=dp.u16), dp.int_domain(T=dp.i8))
threshold_space = (threshold_domain, dp.l01inf_distance())
thresholded = threshold_space >> dp.m.then_laplace_threshold(scale=0., threshold=3)
assert thresholded.input_space == threshold_space
assert thresholded({9: 3, 1: 4, 5: 0}) == {1: 4}
assert thresholded.check((0, 10, 10), (0., 0.))
assert not thresholded.check((1, 1, 1), (0., 0.))
private_threshold = dp.m.make_laplace_threshold(*threshold_space, scale=2., threshold=4)
assert private_threshold.check((2, 3, 2), (1.5, 0.5))
assert not private_threshold.check((2, 6, 5), (3., 0.5))
assert private_threshold({}) == {}

# A deterministic count has (0,1)-DP at nonzero distance and (0,0)-DP
# at zero. Its sampled version exposes the exact amplified slack and
# makes the endpoint sampling behavior observable without statistical tests.
population = dp.vector_domain(dp.int_domain(T=dp.i8, bounds=(-4, 4)))
metric = dp.symmetric_distance()
dp.enable_features("honest-but-curious")
zero = dp.PrivacyGuarantee().with_approx_dp(0., 0.)
unit = dp.PrivacyGuarantee().with_approx_dp(0., 1.)
count = dp.m.make_user_measurement(population, metric, len,
    lambda d: zero if d == 0 else unit, TO=int)
dp.disable_features("honest-but-curious")
empty = dp.c.make_poisson(count >> str, 0.)
full = dp.c.make_poisson(count >> str, 1.)
quarter = dp.c.make_poisson(count, 0.25)
assert empty.input_space == (population, metric)
assert empty([1, 1, 2]) == "0" and full([1, 1, 2]) == "3"
assert empty.check(3, (0., 0.)) and quarter.check(1, (0., 0.25))
assert not quarter.check(1, (0., 0.125))
assert quarter.check(2, (0., 0.5)) and not quarter.check(2, (0., 0.25))

# A composed child receives one shared subsample, not one per component.
# Empty input is deterministic even at interior rates.
pair = dp.c.make_poisson(dp.c.make_composition([count, count >> str]), 0.25)
assert pair([]) == [0, "0"]
for _ in range(8):
    a, b = pair([1] * 8)
    assert str(a) == b
assert pair.check(0, (0., 0.))


# Packed binary64 records use the same population semantics and release
# path as integer lists, including multiplicity and domain descriptors.
population = dp.vector_domain(dp.float_domain(bounds=(-4., 4.), nan=False))
dp.enable_features("honest-but-curious")
count = dp.m.make_user_measurement(population, metric, len,
    lambda d: zero if d == 0 else unit, TO=int)
dp.disable_features("honest-but-curious")
sampled = dp.c.make_poisson(count, 1.)
assert sampled.input_space == (population, metric)
assert sampled([1., 1., 2.]) == 3
assert dp.c.make_poisson(count, 0.25).check(1, (0., 0.25))

# A clipped count is 1-stable under insert/delete adjacency, including
# duplicate records. The native Gaussian supplies only zCDP certificates.
# Amplification must use the reporting curve, not require a pure-DP bound.
population = dp.vector_domain(dp.int_domain(T=dp.i8, bounds=(-4, 4)))
count_domain = dp.int_domain(T=dp.i8, bounds=(0, 127))
count_metric = dp.absolute_distance()
dp.enable_features("honest-but-curious")
clipped_count = dp.t.make_user_transformation(population, metric,
    count_domain, count_metric, lambda xs: min(len(xs), 127), lambda d: d)
dp.disable_features("honest-but-curious")
gaussian = clipped_count >> dp.m.make_gaussian(count_domain, count_metric, scale=2.)
sampled = dp.c.make_poisson(gaussian, 0.25)
assert sampled.input_space == gaussian.input_space
assert sampled.check(0, (0., 0.))
assert isinstance(sampled([1, 1, 2]), int)
base_log = gaussian.map(1).log_delta(epsilon=1.)
sample_log = sampled.map(1).log_delta(epsilon=1.)
assert -math.inf < sample_log <= base_log + math.log(0.25) + 1e-10
assert dp.c.make_poisson(gaussian, 0.).map(3).log_delta(epsilon=0.) == -math.inf
# Full sampling retains the actual child map, including non-unit distances.
assert dp.c.make_poisson(gaussian, 1.).check(3, dp.PrivacyBudget(zCDP=(9/8, 0.)))

# The sampled Gaussian also exposes a composable, exact Rényi curve.
# Cover an integer and a noninteger order, without requiring tightness
# of the current conservative joint-convexity bound.
for order in (1.5, 4.):
    cap = math.log1p(0.25 * math.expm1((order - 1.) * order / 8.)) / (order - 1.)
    assert sampled.check(1, dp.PrivacyBudget(renyiDP=(order, cap + 1e-10, 0.)))
    assert not sampled.check(1, dp.PrivacyBudget(renyiDP=(order, 0., 0.)))
assert dp.c.make_poisson(gaussian, 0.).check(3, dp.PrivacyBudget(renyiDP=(4., 0., 0.)))

# Fractional L2 sensitivity uses floor of the squared radius.
gaussian_space = (threshold_domain, dp.l02inf_distance())
gaussian_threshold = gaussian_space >> dp.m.then_gaussian_threshold(scale=2., threshold=5)
assert gaussian_threshold.input_space == gaussian_space
assert gaussian_threshold.map((2, 1.5, 1.)).allows(dp.PrivacyBudget(zCDP=(0.25, 0.1)))
assert not gaussian_threshold.map((2, 1.5, 1.)).allows(dp.PrivacyBudget(zCDP=(0.125, 0.1)))
assert gaussian_threshold({}) == {}

# At order two the low-rate bound must improve on linear amplification.
# Reuse the Gaussian above rather than introducing another workload.
rate = 1. / 64.
cap = math.log1p(rate**2 / (1. - rate) * math.expm1(0.25))
assert dp.c.make_poisson(gaussian, rate).check(
    1, dp.PrivacyBudget(renyiDP=(2., cap + 1e-12, 0.)))

# Floating map descriptors retain their value-domain metadata.
float_map = dp.map_domain(dp.int_domain(T=dp.u16), dp.float_domain(T="f32", bounds=(-4., 5.)))
float_map_identity = dp.t.make_identity(float_map, dp.l02inf_distance())
assert float_map_identity.input_domain == float_map
assert float_map_identity({1: -2.5, 9: 0.5}) == {1: -2.5, 9: 0.5}
assert not float_map.member({1: 6.})

def test_private_candidate_selection(gaussian):
    # Materialized postprocessing preserves arbitrary host-owned releases.
    class HostCandidate:
        pass

    owned = []
    def create_scored(_):
        candidate = HostCandidate()
        owned.append(weakref.ref(candidate))
        return (2., candidate)

    domain = dp.int_domain(T=dp.i8, bounds=(-4, 4))
    metric = dp.absolute_distance()
    host_base = dp.m.make_laplace(domain, metric, scale=2.)
    # A heterogeneous native composition can supply the scored child directly,
    # without materializing a foreign scoring callback.
    identity = dp.t.make_identity(domain, metric)
    base = (identity >> identity) >> host_base
    selected = dp.c.make_select_private_candidate_best(base.pair(host_base), 1.)
    nested = dp.c.make_composition([selected, base])
    assert nested.check(1, 1.5) and not nested.check(1, 1.49)
    (score, candidate), release = nested(0)
    assert isinstance(score, float) and isinstance(candidate, int) and isinstance(release, int)

    dp.enable_features("honest-but-curious")
    host = dp.m.make_user_measurement(domain, metric, create_scored, host_base.map, TO=dp.ExtrinsicObject)
    dp.disable_features("honest-but-curious")
    result = host(0)
    assert result[0] == 2. and result[1] is owned[-1]()
    del result
    gc.collect()
    assert owned[-1]() is None
    materialized = (host_base >> create_scored)._materialized()
    assert materialized.map(1).allows(0.5, 0.)
    result = materialized(0)
    assert result[0] == 2. and result[1] is owned[-1]()
    del result
    gc.collect()
    assert owned[-1]() is None

    assert dp.c.make_select_private_candidate_best(host, 1.)(0)[0] == 2.

    # Selection invokes materialized postprocessing on each release and owns only
    # the winning candidate. Public test instrumentation is independent of data.
    owned.clear()
    scored = host_base >> create_scored
    best = dp.c.make_select_private_candidate_best(scored, 3.)
    assert best.map(1).allows(1.5, 0.)
    result = best(0)
    assert result[0] == 2. and result[1] is owned[-1]()
    assert all(ref() is None for ref in owned[:-1])
    del result
    gc.collect()
    assert owned[-1]() is None

    owned.clear()
    first = dp.c.make_select_private_candidate_at_least(scored, 3., 2.)
    assert first.map(1).allows(1., 0.)
    assert first(0)[0] == 2. and len(owned) == 1
    once = dp.c.make_select_private_candidate_best(scored, 1.)
    assert once.map(1).allows(.5, 0.)
    assert once(0)[0] == 2.
    assert dp.c.make_select_private_candidate_best(host_base >> (lambda x: (float("nan"), x)), 1.)(0) is None
    assert dp.c.make_select_private_candidate_at_least(scored, 1., 3.)(0) is None

    # Validation is ordinary rejection, including materialized host scores.
    class InvalidScore:
        def __float__(self):
            raise RuntimeError("conversion failed")

    for invalid in (None, (2**53 + 1, None), ("invalid", None), (InvalidScore(), None)):
        malformed = host_base >> (lambda _, invalid=invalid: invalid)
        assert dp.c.make_select_private_candidate_best(malformed, 1.)(0) is None
        assert dp.c.make_select_private_candidate_at_least(malformed, 1., 0.)(0) is None
    def invalid_postprocess(_):
        raise ValueError("no score")
    assert dp.c.make_select_private_candidate_best(host_base >> invalid_postprocess, 1.)(0) is None
    for score in (float("inf"), -float("inf"), -0.0, 2**53):
        scored_edge = host_base >> (lambda x, score=score: (score, x))
        result = dp.c.make_select_private_candidate_best(scored_edge, 1.)(0)
        assert result[0] == score and math.copysign(1., result[0]) == math.copysign(1., score)

    # A native two-element composition is also a scored pair. Integer
    # scores convert exactly and the output has the ordinary pair shape.
    composed = dp.c.make_select_private_candidate_best(
        dp.c.make_composition([host_base, host_base]), 1.)
    score, candidate = composed(0)
    assert isinstance(score, float) and isinstance(candidate, int)
    assert composed.check(1, 1.)

    # Poisson at mean one is not a fixed single repetition. Its privacy map
    # accounts for the independent count via its generating function.
    poisson_scored = gaussian >> (lambda x: (2., x))
    # Exercise the non-geometric rate certificate and reverse-order
    # accounting together on a child without a pure-DP bound.
    negative = dp.c.make_select_private_candidate_best(poisson_scored, 3., eta=-0.5)
    assert negative.check(1, dp.PrivacyBudget(renyiDP=(2., 2.5, 0.)))
    assert negative([1, 2])[0] == 2.
    # Zero-zCDP remains zero after repetition, as required by subsampling.
    assert dp.c.make_poisson(negative, 0.5).check(0, 0.)

    poisson_best = dp.c.make_select_private_candidate_best(poisson_scored, 1., distribution="poisson")
    poisson_first = dp.c.make_select_private_candidate_at_least(poisson_scored, 1., 3., distribution="poisson")
    cap = math.expm1(0.25)
    for selection in (poisson_best, poisson_first):
        assert selection.check(1, dp.PrivacyBudget(renyiDP=(2., cap + 1e-10, 0.)))
        assert not selection.check(1, dp.PrivacyBudget(renyiDP=(2., 0.25, 0.)))
    assert poisson_first([1, 2]) is None
    assert poisson_best.check(0, 0.)
    assert dp.c.make_select_private_candidate_at_least(poisson_scored, 3., 2.).check(0, 0.)

    # The directional maximum bound improves independent-count composition at
    # larger means. This budget is strictly between the two analytic bounds.
    poisson_large = dp.c.make_select_private_candidate_best(poisson_scored, 100., distribution="poisson")
    assert poisson_large.check(1, dp.PrivacyBudget(renyiDP=(2., 22., 0.)))
    assert not poisson_large.check(1, dp.PrivacyBudget(renyiDP=(2., 20., 0.)))


test_private_candidate_selection(gaussian)

# A count disclosed with probability 1/2 and otherwise suppressed has
# a common (0,1/2)-approximate zCDP witness. Subsampling scales the
# latent bad-event weight, not merely a reported hockey-stick bound.
import secrets
dp.enable_features("honest-but-curious")
mixture_cost = dp.PrivacyGuarantee().with_zCDP(0., 0.5)
mixture_count = dp.m.make_user_measurement(population, metric,
    lambda xs: len(xs) if secrets.randbits(1) else -1,
    lambda d: zero if d == 0 else mixture_cost, TO=int)
dp.disable_features("honest-but-curious")
amplified_mixture = dp.c.make_poisson(mixture_count, 0.25).map(1)
assert amplified_mixture.allows(dp.PrivacyBudget(renyiDP=(4., 0., 0.125)))
assert not amplified_mixture.allows(dp.PrivacyBudget(renyiDP=(4., 0., 0.0625)))

# Continuous thresholding uses the same map and partition metric API.
float_threshold_domain = dp.map_domain(dp.int_domain(T=dp.u16), dp.float_domain(T="f32"))
float_l1 = (float_threshold_domain, dp.l01inf_distance(T=float))
float_l2 = (float_threshold_domain, dp.l02inf_distance())
zero_threshold = float_l1 >> dp.m.then_laplace_threshold(scale=0., threshold=-2.5)
assert zero_threshold({1: -3., 2: -2.5, 3: -0., 4: -float("inf"), 5: float("inf")}) == {1: -3., 4: -float("inf")}
assert zero_threshold.map((2, 0., float("inf"))).allows(0., 0.)
assert not zero_threshold.map((2, 0.25, 0.25)).allows(0., 0.)
continuous_laplace = float_l1 >> dp.m.then_laplace_threshold(scale=2., threshold=8.)
assert continuous_laplace.map((2, 1.5, 1.)).allows(0.75, 0.027)
assert not continuous_laplace.map((2, 1.5, 1.)).allows(0.5, 0.)
continuous_gaussian = float_l2 >> dp.m.then_gaussian_threshold(scale=2., threshold=8.)
assert continuous_gaussian.input_space == float_l2
assert continuous_gaussian.map((2, 1.5, 1.)).allows(dp.PrivacyBudget(zCDP=(0.25, 0.01)))
assert continuous_gaussian.map((4, 2., 2.)).allows(dp.PrivacyBudget(zCDP=(0.5, 0.003)))
assert not continuous_gaussian.map((2, 1.5, 1.)).allows(dp.PrivacyBudget(zCDP=(0.249, 0.01)))
assert continuous_gaussian({}) == {}
released = continuous_gaussian({1: 100., 2: 0., 3: float("inf")})
assert released[3] == float("inf") and released.keys() <= {1, 3}
assert all(value > 8. for value in released.values())

# At an admissible threshold exactly equal to the exclusive contribution
# bound, continuous symmetry still certifies a nontrivial delta.
float64_map = dp.map_domain(dp.int_domain(T=dp.i32), dp.float_domain())
for constructor, metric, budget in (
    (dp.m.make_laplace_threshold, dp.l01inf_distance(T=float), dp.PrivacyBudget(approx_dp=(1., 0.51))),
    (dp.m.make_gaussian_threshold, dp.l02inf_distance(), dp.PrivacyBudget(zCDP=(0.5, 0.51))),
):
    m = constructor(float64_map, metric, scale=1., threshold=1.)
    assert m.map((1, 1., 1.)).allows(budget)

# A loose Linf radius must not prevent calibration when the Lp radius
# already supplies a tighter per-coordinate bound.
assert private_threshold.map((2, 2, 100)).allows(1., 0.5)
assert continuous_gaussian.map((2, 1.5, 100.)).allows(dp.PrivacyBudget(zCDP=(0.28125, 0.1)))

# The staircase maps group distance in units of the public width, including
# fractional distance for the continuous kernel.
for metric in (dp.l1_distance(T=int), dp.linf_distance(T=int)):
    space = (dp.vector_domain(dp.int_domain(T=int), size=2), metric)
    staircase = space >> dp.m.then_k_norm_staircase(epsilon=0.5, delta=2., r=1.)
    assert staircase.map(0).allows(0., 0.)
    assert staircase.map(2).allows(0.5, 0.)
    assert not staircase.map(3).allows(0.5, 0.)
    assert staircase.map(3).allows(1., 0.)
    assert len(staircase([0, 0])) == 2
    for epsilon, delta, r in ((0., 2., 1.), (.5, 0., 1.), (.5, 2., 0.),
                              (.5, 1., 2.), (.5, 1.5, 1.), (.5, 2., .5)):
        try:
            dp.m.make_k_norm_staircase(*space, epsilon=epsilon, delta=delta, r=r)
        except (dp.OpenDPException, ValueError):
            pass
        else:
            raise AssertionError("invalid discrete staircase parameters accepted")
for dtype in (float, "f32"):
    for metric in (dp.l1_distance(T=float), dp.linf_distance(T=float)):
        space = (dp.vector_domain(dp.float_domain(T=dtype), size=2), metric)
        staircase = space >> dp.m.then_k_norm_staircase(epsilon=0.5, delta=0.5, r=0.25)
        assert staircase.map(0.5).allows(0.5, 0.)
        assert not staircase.map(0.75).allows(0.5, 0.)
        assert staircase.map(0.75).allows(1., 0.)
        released = staircase([float("inf"), 0.])
        assert len(released) == 2 and released[0] == float("inf")

    empty_space = (dp.vector_domain(dp.float_domain(T=dtype), size=0), dp.l1_distance(T=float))
    empty_staircase = empty_space >> dp.m.then_k_norm_staircase(epsilon=.5, delta=.5, r=.25)
    assert len(empty_staircase([])) == 0

# An arbitrary host release survives native composition without coercion.
# It also supports None, which is distinct from a failed native callback.
dp.enable_features("honest-but-curious")
class HostRelease:
    pass

host_domain = dp.int_domain(dp.i8, bounds=(-4, 4))
host_release = HostRelease()
host_measurement = dp.m.make_user_measurement(
    host_domain, dp.absolute_distance(), lambda x: host_release,
    lambda d: dp.PrivacyGuarantee().with_approx_dp(0., 0.),
    TO=dp.ExtrinsicObject)
none_measurement = dp.m.make_user_measurement(
    host_domain, dp.absolute_distance(), lambda x: None,
    lambda d: dp.PrivacyGuarantee().with_approx_dp(0., 0.),
    TO=dp.ExtrinsicObject)
assert host_measurement(0) is host_release
assert none_measurement(0) is None
assert dp.c.make_composition([host_measurement, none_measurement])(0) == [host_release, None]
dp.disable_features("honest-but-curious")
# Both scales and carriers use the same exact partition normalization.
assert private_threshold.map((0, 100, 100)).allows(0., 0.)
integer_float_radius_space = (threshold_domain, dp.l01inf_distance(T=float))
integer_float_radius = dp.m.make_laplace_threshold(*integer_float_radius_space, scale=2., threshold=4)
assert integer_float_radius.map((2, 0.5, float("inf"))).allows(0., 0.)
assert integer_float_radius.map((2, 2., float("inf"))).allows(1., 0.5)
assert continuous_gaussian.map((2, float("inf"), 1.)).allows(dp.PrivacyBudget(zCDP=(0.25, 0.01)))

# The L1 Gaussian path uses the packed squared norm, not the square of L1.
majorized_gaussian = threshold_space >> dp.m.then_gaussian_threshold(scale=2., threshold=8)
assert majorized_gaussian.input_space == threshold_space
assert majorized_gaussian.map((4, 5, 2)).allows(dp.PrivacyBudget(zCDP=(1.125, 0.0035)))
assert not majorized_gaussian.map((4, 5, 2)).allows(dp.PrivacyBudget(zCDP=(1., 0.1)))

# Fractional L1 Gaussian sensitivity packs the remainder into one coordinate.
float_majorized = float_l1 >> dp.m.then_gaussian_threshold(scale=2., threshold=8.)
assert float_majorized.map((4, 4.5, 2.)).allows(dp.PrivacyBudget(zCDP=(1.03125, 0.0031)))
assert not float_majorized.map((4, 4.5, 2.)).allows(dp.PrivacyBudget(zCDP=(1.031, 0.1)))

# A user transition is stateful, effectful, and distinct from a native
# budget queryable. Its entire transcript is covered by the asserted map.
dp.enable_features("honest-but-curious")
def spawn_public_queryable(_):
    seen = []
    def transition(query, is_internal):
        assert not is_internal
        if query == "fail":
            raise ValueError("transition failed")
        seen.append(query)
        return list(seen)
    return dp.new_queryable(transition)

interactive = dp.m.make_user_measurement(
    host_domain, dp.absolute_distance(), spawn_public_queryable,
    lambda d: dp.PrivacyGuarantee().with_approx_dp(0., 0.),
    TO=dp.UserQueryable)
q = interactive(0)
assert q("a") == ["a"] and q(None) == ["a", None]
try:
    q("fail")
except dp.OpenDPException as err:
    assert err.variant == "Callback"
else:
    raise AssertionError("transition failure was not propagated")
assert q("b") == ["a", None, "b"]
q = dp.c.make_fully_adaptive_composition(host_domain, dp.absolute_distance())(0)
left, right = q(dp.c.make_composition([interactive, interactive]))
assert left("left") == ["left"] and right("right") == ["right"]
q = dp.c.make_adaptive_composition(host_domain, dp.absolute_distance(), 1,
    [dp.PrivacyBudget(approx_dp=(0., 0.))])(0)
child = q(interactive)
assert child("fresh") == ["fresh"]

# Foreign interactive transcript assertions do not establish a common
# good protocol at positive slack, even if every accounting coordinate fits.
foreign_calls = []
def spawn_approximate(_):
    foreign_calls.append(True)
    return spawn_public_queryable(None)

approx_foreign = (dp.PrivacyGuarantee().with_approx_dp(0., 0.125)
    .with_zCDP(0., 0.125).with_renyiDP(lambda orders: [0. for _ in orders], 0.125))
approx_interactive = dp.m.make_user_measurement(
    host_domain, dp.absolute_distance(), spawn_approximate,
    lambda _: approx_foreign, TO=dp.UserQueryable)
paired_interactive = dp.c.make_composition([interactive, approx_interactive])
foreign_odo = dp.c.make_fully_adaptive_composition(host_domain, dp.absolute_distance())
for budget in (dp.PrivacyBudget(approx_dp=(0., 0.125)),
               dp.PrivacyBudget(zCDP=(0., 0.125)),
               dp.PrivacyBudget(renyiDP=(4., 0., 0.125))):
    for parent in (dp.c.make_adaptive_composition(host_domain, dp.absolute_distance(), 1, [budget]),
                   dp.c.make_privacy_filter(foreign_odo, 1, budget)):
        q = parent(0)
        for child in (approx_interactive, paired_interactive):
            try:
                q(child)
            except dp.OpenDPException as err:
                assert err.variant == "FailedFunction"
            else:
                raise AssertionError("uncertified approximate foreign interactive admission")
        assert q(interactive)("exact") == ["exact"]
assert not foreign_calls

# An admitted initializer error spends the cap without publishing a child.
def fail_initializer(_):
    raise ValueError("initializer failed")

failed_child = dp.m.make_user_measurement(
    host_domain, dp.absolute_distance(), fail_initializer,
    lambda _: dp.PrivacyGuarantee().with_approx_dp(1., 0.), TO=dp.UserQueryable)
cap = dp.PrivacyBudget(approx_dp=(1., 0.))
parent = dp.c.make_privacy_filter(
    dp.c.make_fully_adaptive_composition(host_domain, dp.absolute_distance()), 1, cap)(0)
for expected in ("Callback", "FailedFunction"):
    try:
        parent(failed_child)
    except dp.OpenDPException as err:
        assert err.variant == expected
    else:
        raise AssertionError("failed initialization returned a child")
assert parent.privacy_loss(1).fits(cap)
assert not parent.privacy_loss(1).fits(dp.PrivacyBudget(approx_dp=(0.99, 0.)))
assert parent(interactive)("after failure") == ["after failure"]
dp.disable_features("honest-but-curious")

# Custom domains and metrics are native descriptors, not wrapper-only checks.
dp.enable_features("honest-but-curious")
custom = dp.user_domain("record", lambda x: isinstance(x, dict) and "n" in x,
                        descriptor={"field": "n"})
distance = dp.user_distance("record distance", le=lambda a, b: a["r"] <= b["r"])
s = (custom, distance)
identity = dp.t.make_identity(s)
assert custom.member({"n": 2}) and not custom.member({})
assert identity({"n": 2}) == {"n": 2}
assert identity.check({"r": 1}, {"r": 2}) and not identity.check({"r": 2}, {"r": 1})
assert identity.input_domain == custom and identity.input_metric == distance
assert identity.input_domain.descriptor == {"field": "n"}
assert (identity >> identity)({"n": 2}) == {"n": 2}
other = dp.user_domain("record", lambda x: True)
try:
    identity >> dp.t.make_identity(other, distance)
except dp.OpenDPException as err:
    assert err.variant == "DomainMismatch"
else:
    raise AssertionError("distinct custom domains with the same name composed")
transform = dp.t.make_user_transformation(
    custom, distance, dp.int_domain(dp.i32), dp.absolute_distance(),
    lambda x: x["n"], lambda d: d["r"])
assert (identity >> transform)({"n": 3}) == 3
assert transform.check({"r": 1}, 1)
assert dp.t.make_identity(custom, dp.symmetric_distance()).map(2) == 2
other_metric = dp.user_distance("record distance", le=lambda a, b: a["r"] <= b["r"])
try:
    identity >> dp.t.make_identity(custom, other_metric)
except dp.OpenDPException as err:
    assert err.variant == "MetricMismatch"
else:
    raise AssertionError("distinct custom metrics composed")
m = dp.m.make_user_measurement(custom, distance, lambda x: 42,
    lambda d: dp.PrivacyGuarantee().with_approx_dp(0., 0.), TO=int)
parent = dp.c.make_adaptive_composition(custom, distance, {"r": 1},
    [dp.PrivacyBudget(approx_dp=(0., 0.))])
assert parent.check({"r": 1}, (0., 0.))
assert parent({"n": 3})(m) == 42
try:
    parent.map({"r": 2})
except dp.OpenDPException as err:
    assert err.variant == "InvalidDistance"
else:
    raise AssertionError("custom metric ignored the parent radius")

# A native queryable must retain an opaque input even after its Python
# owner is gone, and release it when the last native owner disappears.
public = dp.user_domain("public record",
    lambda x: isinstance(x, HostRelease) and x.label == "public")
public_metric = dp.symmetric_distance()
record = HostRelease()
record.label = "public"
record_ref = weakref.ref(record)
q = dp.c.make_adaptive_composition(public, public_metric, 1,
    [dp.PrivacyBudget(approx_dp=(0., 0.))])(record)
del record
gc.collect()
assert record_ref() is not None
read_public = dp.m.make_user_measurement(public, public_metric, lambda x: x.label,
    lambda d: dp.PrivacyGuarantee().with_approx_dp(0., 0.), TO=dp.ExtrinsicObject)
assert q(read_public) == "public"
del q
gc.collect()
assert record_ref() is None
dp.disable_features("honest-but-curious")
# A canonical measurement consumes a specification, not a caller-supplied
# proof, and exposes only its own privacy profile.
canonical_domain = dp.float_domain()
canonical_metric = dp.absolute_distance(T=float)
specification = dp.m.make_laplace(canonical_domain, canonical_metric, 1.).map(1.)
canonical = dp.m.make_canonical_noise(canonical_domain, canonical_metric,
                                      d_in=1., privacy_guarantee=specification)
assert canonical.check(0., (0., 0.))
assert canonical.check(1., (1., 0.))
assert not canonical.check(2., (1., 0.))
assert isinstance(canonical(0.), float)
zero = dp.m.make_canonical_noise(canonical_domain, canonical_metric,
                                d_in=0., privacy_guarantee=specification)
assert zero(float("inf")) == sys.float_info.max

# A public rational L2 radius must survive native map/check interchange,
# including numerator and denominator values larger than a machine word.
domain = dp.vector_domain(dp.float_domain(), size=2)
space = (domain, dp.l2_distance(T=Fraction))
radius = Fraction(2**79 + 17, 2**81 + 9)
identity = dp.t.make_identity(*space)
assert identity.map(radius) == radius and identity.check(radius, radius)
assert not identity.check(radius, radius - Fraction(1, 2**160))
g = identity >> dp.m.then_gaussian(scale=1.)
assert g.map(radius).allows_zcdp(radius**2 / 2 + Fraction(1, 2**40))
assert not g.map(radius).allows_zcdp(radius**2 / 2 - Fraction(1, 2**40))

# One verified joint workload, with independent field norms and a
# private actual row count, composes through the ordinary Gaussian API.
domain = dp.moments_domain([(2, 2.), (1, 1.)], max_rows=3, fixed=False)
space = (domain, dp.symmetric_distance())
blocks = [(1., ()), (1., (0,)), (1., (0, 0)), (1., (1, 0))]
moments = space >> dp.t.then_field_moments(blocks=blocks)
rows = [[[1., 1.], [0.5]]]
assert moments.input_space == space and moments.output_metric == dp.l2_distance(T=Fraction)
assert domain.member(rows) and not domain.member([[[2., 2.], [0.5]]])
assert domain.member([]) and not domain.member(rows * 4)
assert moments(rows) == [1., 1., 1., 1., 1., 1., 1., .5, .5]
radius = moments.map(1)
assert isinstance(radius, Fraction) and Fraction(5) <= radius < 6
assert moments.check(1, radius) and not moments.check(1, radius - Fraction(1, 2**100))
g = moments >> dp.m.then_gaussian(scale=2.)
assert g.input_domain == domain and len(g(rows)) == 9
assert g.map(1).allows_zcdp(radius**2 / 8 + Fraction(1, 2**30))
# Fixing the count makes the Gram and count diameter certificates apply.
fixed = dp.moments_domain([(2, 2.)], max_rows=1)
m = (fixed, dp.symmetric_distance()) >> dp.t.then_field_moments(
    blocks=[(1., ()), (1., (0, 0))])
assert m.map(2) < 6 and m.map(1) == m.map(0)

# The compact Gram reuses the exact rational L2 output space and one
# joint diameter bound. Its off-diagonal coefficient is public.
domain = dp.moments_domain([(2, 2.)], max_rows=1)
off = 1.414213562373095
compact = (domain, dp.symmetric_distance()) >> dp.t.then_field_moments(
    blocks=[(1., ()), (1., (0,), off)])
assert compact([[[1., 1.]]]) == [1., 1., off, 1.]
assert compact.map(2) < 6 and compact.map(1) == compact.map(0)

# Calibration uses the public cap, without constructing any private rows.
for fixed_count in (False, True):
    large = dp.moments_domain([(10, 1.)], max_rows=100_000_000, fixed=fixed_count)
    gram = dp.t.make_field_moments(
        large, dp.symmetric_distance(), blocks=[(1., (0,), off)])
    edit = 2 if fixed_count else 1
    assert gram.output_domain.size == 55
    assert 0 <= gram.map(0) * 10_000 < gram.map(edit)
    if fixed_count:
        assert gram.map(1) == gram.map(0)
        assert gram.map(2) < Fraction(1415, 1000)
    else:
        assert gram.map(1) < Fraction(1001, 1000)

try:
    dp.t.make_field_moments(domain, dp.symmetric_distance(), blocks=[(1., (0,), 2.)])
except dp.OpenDPException:
    pass
else:
    raise AssertionError("excessive compact Gram coefficient accepted")

# A weight is a nonnegative scalar, not a signed radius-bounded field.
# The Gram's repeated feature factor and nonnegative weight give a
# sqrt(2) rather than 2 replacement multiplier.
domain = dp.moments_domain([(2, 2.), (1, 1., True)], max_rows=1)
weighted = (domain, dp.symmetric_distance()) >> dp.t.then_field_moments(
    blocks=[(1., (1, 0, 0))])
assert weighted([[[1., 1.], [.5]]]) == [.5, .5, .5, .5]
assert not domain.member([[[1., 1.], [-.5]]])
assert weighted.input_domain == domain and weighted.map(2) < 6

# Mixed pooled and partitioned weighted Grams share one row metric,
# one compact coordinate encoding and one joint sensitivity map.
domain = dp.moments_domain([(2, 2.), (1, 1., True), (2, 1., True)], max_rows=1)
off = 1.414213562373095
mixed = (domain, dp.symmetric_distance()) >> dp.t.then_field_moments(
    blocks=[(1., (1,)), (1., (1, 0), off), (1., (2, 1, 0), off)])
assert mixed([[[1., 1.], [.5], [0., 1.]]]) == [
    .5, .5, .5*off, .5, 0., 0., 0., .5, .5*off, .5]
assert mixed.map(1) == mixed.map(0) and mixed.map(2) < 8.2

# Trace precision is one additional coordinate, not a private Python
# callback. The deficit preserves the ideal addition budget.
domain = dp.moments_domain([(2, 1.)], max_rows=1, fixed=False)
off = 1.414213562373095
trace = (domain, dp.symmetric_distance()) >> dp.t.then_field_moments(
    blocks=[(1., (0,), off, 1., -1.)])
rows = [[[.5, .5]]]
assert trace(rows) == [.25, .25*off, .25, -.5]
assert trace.map(1) < Fraction(101, 100)
assert len((trace >> dp.m.then_gaussian(scale=1.))(rows)) == 4

# A nonnegative weight and partition are applied to both the Gram
# and its deficit, so the extra precision shares the original budget.
domain = dp.moments_domain([(2, 1.), (1, 1., True), (2, 1., True)], max_rows=1, fixed=False)
weighted_trace = (domain, dp.symmetric_distance()) >> dp.t.then_field_moments(
    blocks=[(1., (2, 1, 0), off, 1., -1.)])
assert weighted_trace([[[.5, .5], [.5], [0., 1.]]]) == [
    0., 0., 0., .125, .125*off, .125, 0., -.25]
assert weighted_trace.map(1) < Fraction(101, 100)

# Radial deficits on sum and cross-product blocks do not forfeit the
# joint two-field angle certificate. Each deficit is an actual output.
domain = dp.moments_domain([(1, 1.), (1, 1.)], max_rows=1)
joint = (domain, dp.symmetric_distance()) >> dp.t.then_field_moments(
    blocks=[(1., (0,), (0, 1., -1.)), (1., (1,)), (1., (0, 0)),
            (1., (1, 1)), (1., (0, 1), (0, 1., -1.))])
assert joint([[[.5], [-1.]]]) == [.5, -.75, -1., .25, 1., -.5, -.75]
assert joint.map(2) < Fraction(7, 2)
try:
    dp.t.make_field_moments(domain, dp.symmetric_distance(),
        blocks=[(1., (0,), (0, 2., -2.))])
except dp.OpenDPException:
    pass
else:
    raise AssertionError("excessive radial precision accepted")

# Each row is a whole fixed-layout privacy unit (two time slots).
# Release within-unit scatter and one oriented lag product directly,
# not a separate noisy release of every pair of slots.
domain = dp.moments_domain([(1, 1.), (1, 1.)], max_rows=2, fixed=False)
structured = (domain, dp.symmetric_distance()) >> dp.t.then_polynomial_moments(
    coordinates=[
        [(1., [(0, 0), (0, 0)]), (-2., [(0, 0), (1, 0)]), (1., [(1, 0), (1, 0)])],
        [(1., [(0, 0), (1, 0)])],
    ])
assert structured([[[.5], [-.5]], [[1.], [0.]]]) == [2., -.25]
assert structured.map(1) < Fraction(413, 100)
assert (structured >> dp.m.then_gaussian(scale=3.)).map(1).allows_zcdp(1.)
try:
    dp.t.make_polynomial_moments(domain, dp.symmetric_distance(),
        coordinates=[[(1., [(0, 1)])]])
except dp.OpenDPException:
    pass
else:
    raise AssertionError("out-of-range polynomial coordinate accepted")

# Mix distinct geometries in one encoded experiment. The shared trace
# budget is preserved and all other blocks use the direct sum.
domain = dp.moments_domain([(1, 1.), (1, 1.)], max_rows=1, fixed=False)
modes = [[(Fraction(1, 9), (3, -3))], [(Fraction(1, 9), (3, 3))]]
requests = [
    {"blocks": [(1., ())]},
    {"fields": (0, 1), "modes": modes, "partition": 2},
    {"groups": [(1, [(1., (0, 1))])]},
    {"coordinates": [[(1., [(0, 0)])]]},
]
joint = (domain, dp.symmetric_distance()) >> dp.t.then_moments(requests=requests)
assert joint([[[1.], [-1.]]]) == [1., 4., 0., -1., 1.]
assert joint.map(1) < Fraction(437, 100)
assert (joint >> dp.m.then_gaussian(scale=4.)).map(1).allows_zcdp(1.)
# Consumers share physical requests and receive their original order only
# after the common Gaussian. Reordering the consumers leaves the layout fixed.
from opendp._backend import _compile_moment_views
consumers = {"first": requests, "second": [requests[1], requests[0]]}
shared, views = _compile_moment_views(domain, dp.symmetric_distance(), consumers=consumers)
reordered, reversed_views = _compile_moment_views(domain, dp.symmetric_distance(),
    consumers=dict(reversed(list(consumers.items()))))
assert views == reversed_views
data = [[[1.], [-1.]]]
assert shared(data) == reordered(data)
assert shared.map(1) == joint.map(1)
assert shared.output_domain.size == 5
def decode_views(release):
    return {name: view(release) for name, view in views.items()}
assert decode_views(shared(data)) == {"first": [1., 4., 0., -1., 1.], "second": [4., 0., 1.]}
measurement = (shared >> dp.m.then_gaussian(scale=4.)).postprocess(decode_views)
released = measurement(data)
assert released["first"][1:3] == released["second"][:2]
assert released["first"][0] == released["second"][2]
# Joint scalar OLS/ridge on bounded synthetic rows. A single shared
# quadratic statistic supports both reconstruction objectives.
reg_domain = dp.moments_domain([(1, 1.), (1, 1.)], max_rows=64)
quadratic = {"blocks": [(1., (0, 0)), (1., (0, 1))]}
reg, reg_views = _compile_moment_views(reg_domain, dp.symmetric_distance(),
    consumers={"ols": [quadratic], "ridge": [quadratic]})
assert reg.output_domain.size == 2
reg_data = [[[x], [.5*x]] for x in [-1., -.5, .5, 1.]*16]
def reconstruct_regression(encoded):
    g, c = reg_views["ols"](encoded)
    rg, rc = reg_views["ridge"](encoded)
    return c / max(g, 1.), rc / (max(rg, 1.) + 8.)
assert reconstruct_regression(reg(reg_data)) == (.5, 5/12)
# Calibrate against the actual finite-precision transformation map.
import math
scale = math.nextafter(float(reg.map(2)), math.inf)
private_reg = reg >> dp.m.then_gaussian(scale=scale)
assert private_reg.map(2).allows_zcdp(.5)
ols, ridge = private_reg.postprocess(reconstruct_regression)(reg_data)
assert math.isfinite(ols) and math.isfinite(ridge)
assert abs(ridge) <= abs(ols)

# The fitting workload uses the same checked products and exactly one
# native Gaussian. All equality checks on random states reuse one draw.
def test_native_fitting():
    from dataclasses import replace
    from opendp.fitting import PCA, Ridge, StandardScaler, compile_fit

    fit_metric = dp.symmetric_distance()
    fit_budget = dp.PrivacyBudget(zCDP=(.5, 0.))
    response = [1., 1., 2., 4.]
    fit_rows = [
        ([[0., 1.], [1., 0.], [2., -1.], [0., 0.]], True),
        ([[0., -1., 1.], [1., 1., 1.], [2., 3., 1.], [3., 5., 1.]], False),
    ]
    for X, fixed in fit_rows:
        p = len(X[0])
        records = [[x, [y]] for x, y in zip(X, response, strict=True)]
        domain = dp.moments_domain([(p, 6.), (1, 6.)], max_rows=4 if fixed else 6, fixed=fixed)
        scaler, ridge, pca = StandardScaler(), Ridge(1.), PCA(1)
        standardized_ridge = Ridge(1., standardized=True)
        d_in = 2 if fixed else 1
        public_count = int(not fixed)
        alone = compile_fit(domain, fit_metric, models=[ridge], response=1)
        joint = compile_fit(domain, fit_metric, models=[scaler, ridge, pca], response=1)
        reordered = compile_fit(domain, fit_metric, models=[pca, ridge, scaler, ridge], response=1)
        width = public_count + p + p*(p+1)//2 + 1 + p
        encoded = alone.transformation(records)
        for plan in (joint, reordered):
            assert plan.transformation(records) == encoded
            assert plan.transformation.output_domain.size == width
            assert [plan.transformation.map(d) for d in range(3)] == [
                alone.transformation.map(d) for d in range(3)]
        diag = compile_fit(domain, fit_metric, models=[scaler])
        pca_plan = compile_fit(domain, fit_metric, models=[pca])
        assert diag.transformation.output_domain.size == public_count + 2*p
        assert pca_plan.transformation.output_domain.size == public_count + p + p*(p+1)//2

        # These exact experiments use public synthetic rows and zero scale.
        scaler_state = diag.make_measurement(scale=0.)(records)[0]
        ridge_state = alone.make_measurement(scale=0.)(records)[0]
        pca_state = pca_plan.make_measurement(scale=0.)(records)[0]
        exact, moments = joint.make_measurement(scale=0., retain_moments=True)(records)
        assert exact == (scaler_state, ridge_state, pca_state)
        assert moments == alone.make_moment_measurement(scale=0.)(records)
        assert moments == reordered.make_moment_measurement(scale=0.)(records)
        assert reordered.fit_from_moments(moments) == (pca_state, ridge_state, scaler_state, ridge_state)
        standardized, = moments.fit(standardized_ridge)
        assert standardized == compile_fit(
            domain, models=[standardized_ridge], response=1).make_measurement(scale=0.)(records)[0]
        if "np" in globals():
            Xn, yn = np.array(X), np.array(response)
            mean, variance = Xn.mean(axis=0), Xn.var(axis=0)
            scales = np.where(variance == 0, 1., np.sqrt(variance))
            Z = (Xn-mean)/scales
            centered = Xn-mean
            scatter = centered.T @ centered
            # These well-conditioned small fixtures use an absolute tolerance
            # well above the binary64 error of the reference and Jacobi sweeps.
            def equal(a, b):
                np.testing.assert_allclose(a, b, rtol=0, atol=5e-12)
            equal(scaler_state.mean_, mean)
            equal(scaler_state.var_, variance)
            equal(scaler_state.scale_, scales)
            equal(scaler_state.transform(X), Z)
            beta = np.linalg.solve(scatter+np.eye(p), centered.T @ yn)
            equal(ridge_state.coef_, beta)
            equal(ridge_state.intercept_, yn.mean()-mean @ beta)
            equal(ridge_state.predict(X), yn.mean()+centered @ beta)
            beta_z = np.linalg.solve(Z.T @ Z+np.eye(p), Z.T @ yn)
            beta_raw = beta_z/scales
            equal(standardized.coef_, beta_raw)
            equal(standardized.intercept_, yn.mean()-mean @ beta_raw)
            held_out = np.array([[.75, 0.]] if fixed else [[.75, 0., 1.]])
            public = np.vstack((Xn, held_out))
            equal(standardized.predict(public), yn.mean()+((public-mean)/scales) @ beta_z)
            if fixed:
                equal(standardized.predict(held_out), [2.])
            values, vectors = np.linalg.eigh(scatter)
            loading = np.array(pca_state.components_).T
            equal(loading @ loading.T, vectors[:, -1:] @ vectors[:, -1:].T)
            equal(pca_state.explained_variance_, [values[-1]/3])
            equal(pca_state.transform(X), centered @ loading)
        if fixed:
            # The R fixture below the ABI uses the same tagged moments.
            assert moments.statistics == (3., 0., 5., -2., 2., 8., 5., -1.)
            assert math.isclose(ridge_state.intercept_, 73/29, abs_tol=5e-14)
            indefinite = replace(moments, statistics=(0., 0., 1., 2., 1., 0., 1., 0.))
            repaired, principal = indefinite.fit(ridge, PCA(2))
            assert math.isclose(repaired.coef_[0], 5/8, abs_tol=5e-14)
            assert math.isclose(repaired.coef_[1], -3/8, abs_tol=5e-14)
            assert all(math.isclose(a, b, abs_tol=5e-14) for a, b in
                       zip(principal.explained_variance_, (1., 0.), strict=True))
            overflow = replace(moments, statistics=(0., 0., -1., 0., -1., 0., 1., 0.))
            try:
                overflow.fit(Ridge(math.ulp(0.)))
            except dp.OpenDPException:
                pass
            else:
                raise AssertionError("unrepresentable reconstruction accepted")
            tied = replace(moments, statistics=(0., 0., 2., 0., 2., 0., 0., 0.))
            tied_pca, = tied.fit(PCA(2))
            rows = tied_pca.components_
            for i, u in enumerate(rows):
                for j, v in enumerate(rows):
                    assert math.isclose(sum(a*b for a,b in zip(u,v)), i == j, abs_tol=5e-14)
            assert tied_pca.explained_variance_ == (2/3, 2/3)
        else:
            assert scaler_state.scale_[-1] == 1 and scaler_state.var_[-1] == 0
            assert diag.make_measurement(scale=0.)([])[0].scale_ == (1.,)*p

        # The checked allowance includes the transformation's numerical error
        # and uses two edits when replacing a row of a fixed-size domain.
        sigma = math.nextafter(float(joint.transformation.map(d_in)), math.inf)
        base_measurement = joint.transformation >> dp.m.then_gaussian(scale=sigma)
        noisy_plan = compile_fit(domain, fit_metric, models=[scaler, ridge, pca, standardized_ridge],
                                 response=1)
        joint_measurement = noisy_plan.make_measurement(scale=sigma, retain_moments=True)
        assert joint_measurement.check(d_in, fit_budget)
        for d in (0, 1, 2):
            assert joint_measurement.map(d).delta([0., 1., 2.]) == base_measurement.map(d).delta([0., 1., 2.])
        noisy_states, noisy_moments = joint_measurement(records)
        assert noisy_states == noisy_plan.fit_from_moments(noisy_moments)
        assert noisy_states == noisy_moments.fit(scaler, ridge, pca, standardized_ridge)

    try:
        # The response-free release cannot be interpreted as ridge statistics.
        pca_plan.make_moment_measurement(scale=0.)(records).fit(Ridge())
    except dp.OpenDPException:
        pass
    else:
        raise AssertionError("response-free release accepted for ridge")
    other_bounds = dp.moments_domain([(p, 7.), (1, 6.)], max_rows=6, fixed=False)
    other_plan = compile_fit(other_bounds, models=[ridge], response=1)
    assert other_plan.transformation.output_domain.size == alone.transformation.output_domain.size
    try:
        other_plan.fit_from_moments(moments)
    except dp.OpenDPException:
        pass
    else:
        raise AssertionError("release with different public bounds accepted")
    # A width-one zero-scatter fit still has one orthonormal direction.
    scalar_domain = dp.moments_domain([(1, 1.)], max_rows=1)
    state = compile_fit(scalar_domain, models=[PCA(1)]).make_measurement(scale=0.)([[[1.]]])[0]
    assert state.components_ == ((1.,),) and state.explained_variance_ == (0.,)

    # An unrelated large eigenvalue must not hide the trailing rank-one block.
    block_domain = dp.moments_domain([(3, 2.**24), (1, 1.)], max_rows=4)
    block_plan = compile_fit(block_domain, models=[Ridge(), PCA(3)], response=1)
    block_rows = [[[2**24, 0, 0], [0]], [[-2**24, 0, 0], [0]],
                  [[0, 1, 1], [1]], [[0, -1, -1], [-1]]]
    ridge_block, pca_block = block_plan.make_measurement(scale=0.)(block_rows)
    b0, b1, b2 = ridge_block.coef_
    assert b0 == 0.
    assert math.isclose(3*b1+2*b2, 2., abs_tol=5e-14, rel_tol=0.)
    assert math.isclose(2*b1+3*b2, 2., abs_tol=5e-14, rel_tol=0.)
    if "np" in globals():
        np.testing.assert_allclose(pca_block.explained_variance_, np.array([2**49, 4., 0.])/3,
                                   rtol=5e-14, atol=5e-14)
        second = np.array(pca_block.components_[1])
        direction = np.array([0., 1., 1.])/np.sqrt(2.)
        np.testing.assert_allclose(np.outer(second, second), np.outer(direction, direction),
                                   rtol=0, atol=5e-14)


test_native_fitting()


def test_fitting_from_checked_views():
    from opendp.fitting import PCA, Ridge, StandardScaler, bind_fit, compile_fit, fit_moment_requests

    domain = dp.moments_domain([(2, 3.), (1, 4.), (1, 2.)], max_rows=5, fixed=False)
    metric = dp.symmetric_distance()
    ridge, pca, scaler = Ridge(), PCA(2), StandardScaler()
    roles = {"feature": 0, "response": 1}
    requests = fit_moment_requests(domain, metric, models=[ridge], **roles)
    ridge_tx, _ = dp.t.compile_moment_views(domain, metric, consumers={"ridge": requests})
    consumers = {
        "scaler": fit_moment_requests(domain, metric, models=[scaler]),
        "pca": fit_moment_requests(domain, metric, models=[pca]),
        "ridge": fit_moment_requests(domain, metric, models=[Ridge(3.)], **roles),
        "duplicate": requests,
    }
    shared, _ = dp.t.compile_moment_views(domain, metric, consumers=consumers)
    assert shared.output_domain.size == ridge_tx.output_domain.size == 9
    assert [shared.map(d) for d in range(3)] == [ridge_tx.map(d) for d in range(3)]

    # A preexisting workload uses a unit-scale compact Gram and computes
    # yX in reversed factor order. Names and order do not identify roles.
    stats = {"count": [(1., [])], "sx": [(1., [0])], "xx": [(1., [0], 1.)],
             "sy": [(1., [1])], "yx": [(1., [1, 0])]}
    existing = {name: [{"blocks": blocks}] for name, blocks in reversed(tuple(stats.items()))}
    existing.update({"sum_u": [{"blocks": [(1., [2])]}], "alias": existing["sx"]})
    tx, views = dp.t.compile_moment_views(domain, metric, consumers=existing)
    models = (scaler, ridge, pca)
    fit = bind_fit(tx, models=models, **roles)
    assert fit.transformation is tx
    assert tx.output_domain.size == 10
    sigma = math.nextafter(float(tx.map(1)), math.inf)
    gaussian = tx >> dp.m.then_gaussian(scale=sigma)
    fitted_measurement = fit.make_measurement(scale=sigma, retain_moments=True)
    assert gaussian.check(1, dp.PrivacyBudget(zCDP=(.5, 0.)))
    for d in range(3):
        assert fitted_measurement.map(d).delta([0., 1., 2.]) == gaussian.map(d).delta([0., 1., 2.])

    records = [[[0., 1.], [1.], [.5]], [[1., 0.], [3.], [1.]], [[2., -1.], [2.], [-1.]]]
    draw = gaussian(records)
    moments = fit.moments_from_release(draw, scale=sigma)
    assert moments.statistics == tuple(q for name in stats for q in views[name](draw))
    full_scaler = bind_fit(tx, models=[scaler])
    diagonal = compile_fit(domain, models=[scaler])
    diag_moments = diagonal.make_moment_measurement(scale=0.)(records)
    assert diag_moments.summary.feature_gram is None
    assert diag_moments.summary.response_sums is None
    assert diag_moments.summary.feature_squares == (5., 2.)
    assert full_scaler.fit_from_moments(moments) == (fit.fit_from_moments(moments)[0],)
    assert full_scaler.moments_from_release(draw).summary.feature_squares == moments.summary.feature_squares
    projected = diagonal.project_moments(moments)
    assert projected.summary.feature_squares == moments.summary.feature_squares
    assert projected.summary.feature_gram is None and projected.noise.view.size == 10
    assert projected.fit(scaler) == full_scaler.fit_from_moments(moments)
    for operation in (
        lambda: bind_fit(tx, models=[pca]).fit_from_moments(diag_moments),
        lambda: bind_fit(tx, models=[ridge], response=1, response_gram=True),
        lambda: bind_fit(tx, models=[scaler], response_gram=True),
        lambda: compile_fit(domain, models=[scaler], response_gram=True),
        lambda: fit_moment_requests(domain, models=[scaler], response_gram=True),
    ):
        try:
            operation()
        except (ValueError, dp.OpenDPException):
            pass
        else:
            raise AssertionError("accepted a missing selected block or response role")
    response_only = compile_fit(domain, models=[scaler], response=1, response_gram=True)
    _, response_moments = response_only.make_measurement(scale=0., retain_moments=True)(records)
    moments_only = response_only.make_moment_measurement(scale=0.)(records)
    assert response_moments.statistics == moments_only.statistics
    assert response_moments.summary.response_gram == ((14.,),)
    assert response_moments.summary.response_sums is None
    assert response_moments.noise == moments_only.noise and moments_only.noise.scale == 0.
    assert fit.fit_from_moments(moments) == moments.fit(*models)
    assert moments.fit(Ridge(3.)) == bind_fit(tx, models=[Ridge(3.)], **roles).fit_from_moments(moments)
    assert views["sx"].exact(draw) == views["alias"].exact(draw)
    assert len(views["sum_u"](draw)) == 1
    original, alias = views["sx"], views["alias"]
    u = [1, 0]
    cov = original.ideal_covariance(u, alias, u, scale=sigma)
    assert original.ideal_covariance(u, original, u, scale=sigma) + \
        alias.ideal_covariance(u, alias, u, scale=sigma) - 2*cov == 0

    wrong, _ = dp.t.compile_moment_views(domain, metric, consumers={
        **existing, "yx": [{"blocks": [(1., [2, 0])]}],
    })
    assert wrong.output_domain.size == tx.output_domain.size
    try:
        bind_fit(wrong, models=models, **roles)
    except dp.OpenDPException:
        pass
    else:
        raise AssertionError("an equally wide release with uX instead of yX was accepted")


test_fitting_from_checked_views()


def test_linear_models():
    import csv
    from dataclasses import replace
    from opendp.fitting import LinearModel, PCA, Ridge, StandardScaler, bind_fit, compile_fit, fit_moment_requests

    def rejected(fn):
        try:
            fn()
        except (ValueError, dp.OpenDPException):
            return
        raise AssertionError("invalid linear operation accepted")

    with (Path(__file__).parent / "fixtures/linear_models.csv").open() as fixture:
        reader = csv.reader(fixture)
        names = next(reader)
        public = [list(map(float, row)) for row in reader]
    columns = [*names, "u"]
    domain = dp.moments_domain([(1, 2.), (1, 2.), (1, 6.), (1, 3.), (1, 1., True), (1, 1., True)],
                               max_rows=6)
    rows = [[[v] for v in (*row, i/8)] for i, row in enumerate(public)]
    metric = dp.symmetric_distance()
    ols = LinearModel("y1 + y2 ~ x1 * x2", columns=columns, weight="w")
    ridge = LinearModel("y1, y2 ~ x1 + x2 + x2:x1 + x1", columns=columns, weight="w", alpha=1/8)
    explicit = LinearModel(columns=columns, responses=["y1", "y2"],
                           terms=["x1", "x2", ["x1", "x2"]], weight="w")
    models = [ols, ridge, explicit]
    plan = compile_fit(domain, models=models)
    states, released = plan.make_measurement(scale=0., retain_moments=True)(rows)
    assert states[0] == states[2] and states[0].rank_ == 3
    assert released.statistics[0] == .75 and released.summary.response_gram is None
    assert released.fit(0., .125) == states[:2]
    enriched = compile_fit(domain, models=models, response_gram=True)
    enriched_states, enriched_moments = enriched.make_measurement(scale=0., retain_moments=True)(rows)
    summary = enriched_moments.summary
    assert enriched_states == states == plan.fit_from_moments(enriched_moments)
    assert enriched_moments.statistics == released.statistics + (17/4, 11/8, 2.)
    assert summary.response_gram == ((17/4, 11/8), (11/8, 2.))
    assert summary.mass == 3/4 and not summary.mass_is_public
    assert summary.feature_squares == tuple(row[i] for i, row in enumerate(summary.feature_gram))
    rejected(lambda: enriched.fit_from_moments(released))
    rejected(lambda: replace(enriched_moments, _payload=(
        enriched_moments._payload[0], enriched_moments.statistics[:-1])).fit(0.))
    assert tuple(states[0].named_coefficients["y1"]) == ("(Intercept)", "x1", "x2", "x1:x2")
    public_x = [{"x1": 2., "x2": -1.}]
    predictions = [state.predict(public_x)[0] for state in states[:2]]
    for actual, expected in zip(predictions, [(449/78, 9/2), (5., 19/5)], strict=True):
        assert all(math.isclose(a, b, rel_tol=0, abs_tol=2e-12) for a, b in zip(actual, expected, strict=True))
    if "np" in globals():
        x1, x2, y1, y2, w = np.array(public).T
        X = np.column_stack((np.ones(len(w)), x1, x2, x1*x2))
        Y = np.column_stack((y1, y2))
        A = np.block([[np.array([[summary.mass]]), np.array([summary.feature_sums])],
                      [np.array(summary.feature_sums)[:, None], np.array(summary.feature_gram)]])
        B = np.vstack((summary.response_sums, np.array(summary.feature_response).T))
        C = np.array(summary.response_gram)
        expected_residuals = (np.diag([25/156, 0.]), [[11/54, 91/5400], [91/5400, 23/540]])
        for alpha, state, expected_residual in zip((0., .125), enriched_states[:2], expected_residuals, strict=True):
            augmented = np.vstack((X*np.sqrt(w[:, None]), np.diag([0., *([alpha**.5]*3)])))
            response = np.vstack((Y*np.sqrt(w[:, None]), np.zeros((4, 2))))
            reference = np.linalg.lstsq(augmented, response, rcond=None)[0]
            H = np.column_stack((state.intercept_, state.coef_)).T
            np.testing.assert_allclose(H, reference, rtol=0, atol=2e-12)
            residuals = Y - X @ H
            recovered = C - B.T @ H - H.T @ B + H.T @ A @ H
            np.testing.assert_allclose(recovered, residuals.T @ (w[:, None]*residuals), rtol=0, atol=2e-12)
            np.testing.assert_allclose(recovered, expected_residual, rtol=0, atol=2e-12)

    # A fixed row count does not replace a zero released weight total.
    for mass in (0., -1.):
        nonpositive = plan.moments_from_release([mass]*plan.transformation.output_domain.size)
        assert nonpositive.summary.mass == mass
        rejected(lambda: nonpositive.fit(0.))
    mean_fit = LinearModel("y1 ~ 1", columns=columns, weight="w")
    mean_state = compile_fit(domain, models=[mean_fit]).make_measurement(scale=0.)(rows)[0]
    assert mean_state.rank_ == 0 and mean_state.predict([{}]) == [sum(r[2]*r[4] for r in public)/.75]
    no_intercept = [LinearModel(formula, columns=columns, weight="w")
                    for formula in ("y1 ~ 0 + x1", "y1 ~ x1 - 1")]
    no_plan = compile_fit(domain, models=no_intercept, response_gram=True)
    (no_a, no_b), no_moments = no_plan.make_measurement(scale=0., retain_moments=True)(rows)
    assert no_a == no_b and no_a.intercept_ == (0.,)
    assert no_moments.summary.mass is no_moments.summary.feature_sums is no_moments.summary.response_sums is None
    assert no_moments.summary.response_gram == ((17/4,),)
    expected = sum(row[0]*row[2]*row[4] for row in public)/sum(row[0]**2*row[4] for row in public)
    assert no_a.predict([{"x1": 1.}]) == [expected]

    two_cols = dp.moments_domain([(2, 4.), (1, 6.)], max_rows=6)
    roles = {"x1": (0, 0), "x2": (0, 1), "y": 1}
    unweighted_rows = [[row[:2], [row[2]]] for row in public]
    ordinary = LinearModel("y ~ x1 + x2", columns=roles, alpha=.125)
    native_plan = compile_fit(two_cols, models=[ordinary], response_gram=True)
    vector_plan = bind_fit(native_plan.transformation, models=[Ridge(.125)], response=1, response_gram=True)
    unweighted_draw = native_plan.transformation(unweighted_rows)
    native_moments = native_plan.moments_from_release(unweighted_draw)
    vector_moments = vector_plan.moments_from_release(unweighted_draw)
    assert native_moments.summary == vector_moments.summary
    assert vector_moments.summary.mass == 6 and vector_moments.summary.mass_is_public
    assert len(vector_moments.noise.view) == len(vector_moments.statistics) == 9
    native, = native_plan.fit_from_moments(vector_moments)
    old, = vector_plan.fit_from_moments(native_moments)
    assert native.coef_ == (old.coef_,) and native.intercept_ == (old.intercept_,)

    scaler, pca, vector_ridge = StandardScaler(), PCA(1), Ridge(.125)
    mixed_models = [scaler, ordinary, pca, vector_ridge]
    vector_roles = {"feature": 0, "response": 1}
    alone = compile_fit(two_cols, models=[ordinary])
    standalone = (compile_fit(two_cols, models=[scaler]), alone, compile_fit(two_cols, models=[pca]),
                  compile_fit(two_cols, models=[vector_ridge], **vector_roles))
    assert standalone[0].transformation.output_domain.size == 4
    assert standalone[0].make_moment_measurement(scale=0.)(unweighted_rows).summary.feature_gram is None
    assert standalone[2].transformation.output_domain.size == 5
    for fixed in (True, False):
        for response_gram in (False, True):
            mixed_domain = dp.moments_domain(two_cols.fields, max_rows=6, fixed=fixed)
            plan_args = {**vector_roles, "response_gram": response_gram}
            repeated = [3, 1, 0, 3, 2, 1]
            mixed = compile_fit(mixed_domain, models=mixed_models, **plan_args)
            reordered = compile_fit(mixed_domain, models=[mixed_models[i] for i in repeated], **plan_args)
            formula = compile_fit(mixed_domain, models=[ordinary], response_gram=response_gram)
            width = 8 + int(not fixed) + int(response_gram)
            for candidate in (mixed, reordered, formula):
                assert candidate.transformation.output_domain.size == width
                assert [candidate.transformation.map(d) for d in range(3)] == [
                    formula.transformation.map(d) for d in range(3)]

            # Use the same physical draw for both request orders, and check
            # the actual combined transformation against one Gaussian.
            sigma = 1/8
            gaussian = mixed.transformation >> dp.m.then_gaussian(scale=sigma)
            draw = gaussian(unweighted_rows)
            moments = mixed.moments_from_release(draw, scale=sigma)
            assert moments.statistics == reordered.moments_from_release(draw).statistics
            assert moments.summary.mass_is_public == fixed
            assert (moments.summary.response_gram is not None) == response_gram
            assert sorted(j for row in moments.noise.view.rows for j, _ in row) == list(range(width))
            fitted = mixed.fit_from_moments(moments)
            assert reordered.fit_from_moments(moments) == tuple(fitted[i] for i in repeated)
            assert fitted[1].coef_ == (fitted[3].coef_,) and fitted[1].intercept_ == (fitted[3].intercept_,)
            if fixed:
                assert fitted == tuple(plan.fit_from_moments(moments)[0] for plan in standalone)
            measurement = mixed.make_measurement(scale=sigma, retain_moments=True)
            map_scale = float(mixed.transformation.map(2))
            map_gaussian = mixed.transformation >> dp.m.then_gaussian(scale=map_scale)
            map_fit = mixed.make_measurement(scale=map_scale, retain_moments=True)
            moment_measurement = mixed.make_moment_measurement(scale=map_scale)
            for d in range(3):
                expected = map_gaussian.map(d).delta([0., 1., 2.])
                assert map_fit.map(d).delta([0., 1., 2.]) == expected
                assert moment_measurement.map(d).delta([0., 1., 2.]) == expected
            states, retained = measurement(unweighted_rows)
            assert states == mixed.fit_from_moments(retained)
            assert retained.noise == moments.noise
            assert mixed.make_moment_measurement(scale=sigma)(unweighted_rows).noise == retained.noise

    # An unrepresentable PCA variance on a finite joint draw does not
    # suppress a scaler or a formula reading the same immutable release.
    tiny = dp.moments_domain(two_cols.fields, max_rows=1, fixed=True)
    mean_model = LinearModel("y ~ 1", columns={"y": 1})
    joint = compile_fit(tiny, models=[pca, scaler, mean_model])
    pca_only = compile_fit(tiny, models=[pca])
    mean_only = compile_fit(tiny, models=[mean_model])
    draw = joint.transformation([[[0., 0.], [3.]]])
    layout = pca_only.project_moments(joint.moments_from_release(draw)).noise.view
    for row in layout.rows[2:]:
        ((j, _),) = row
        draw[j] = sys.float_info.max
    root = joint.moments_from_release(draw, scale=.125)
    before = root.statistics
    selected = pca_only.project_moments(root)
    assert selected.summary.mass == 1 and selected.summary.mass_is_public
    assert selected.summary.feature_squares == (sys.float_info.max,) * 2
    rejected(lambda: pca_only.fit_from_moments(root))
    unavailable, scaled, mean = joint.fit_from_moments(root)
    assert unavailable is None and scaled.mean_ == (0., 0.)
    assert (mean,) == mean_only.fit_from_moments(root)
    assert mean.predict([{}]) == [3.] and root.statistics == before
    assert joint.fit_from_moments(root) == (None, scaled, mean)

    # Scaler and PCA need no declared vector response. Each formula state
    # keeps the labels of its own request, even when the physical terms agree.
    relabeled = LinearModel("target ~ a + b", columns={"a": (0, 0), "b": (0, 1), "target": 1}, alpha=.125)
    labels = compile_fit(two_cols, models=[relabeled, pca, ordinary, scaler], response_gram=True)
    alternate, _, original, _ = labels.fit_from_moments(native_moments)
    assert alternate.coef_ == original.coef_
    assert alternate.response_names_ == ("target",) and original.response_names_ == ("y",)
    assert alternate.feature_names_ == ("a", "b") and original.feature_names_ == ("x1", "x2")
    no_intercept_linear = LinearModel("y ~ x1 + x2 - 1", columns=roles, alpha=.125)
    no_intercept_plan = compile_fit(two_cols, models=[no_intercept_linear])
    vector_cover = compile_fit(two_cols, models=[no_intercept_linear, vector_ridge], **vector_roles)
    vector_states, vector_release = vector_cover.make_measurement(scale=0., retain_moments=True)(unweighted_rows)
    assert vector_states[0] == no_intercept_plan.fit_from_moments(vector_release)[0]
    assert vector_states[0].intercept_ == (0.,)
    formula_cover = compile_fit(two_cols, models=[no_intercept_linear, scaler, ordinary])
    assert formula_cover.fit_from_moments(native_moments) == (
        vector_states[0], standalone[0].fit_from_moments(native_moments)[0], native)
    rejected(lambda: compile_fit(two_cols, models=[ordinary, vector_ridge]))  # No vector response.
    weighted_roles = {**roles, "w": 2}
    extra_domain = dp.moments_domain([*two_cols.fields, (1, 1., True)], max_rows=6)
    weighted = LinearModel("y ~ x1+x2", columns=weighted_roles, weight="w")
    for fixed in (True, False):
        d = dp.moments_domain(extra_domain.fields, max_rows=6, fixed=fixed)
        data = [r + [[p[4]]] for r, p in zip(unweighted_rows, public, strict=True)]
        # The weighted formula and unweighted vector ridge have disjoint
        # terms. Neither release covers the other, even at a public row count.
        union_models = [weighted, vector_ridge, pca, scaler]
        union = compile_fit(d, models=union_models, **vector_roles)
        reordered = compile_fit(d, models=union_models[::-1], **vector_roles)
        roles_by_model = ({}, vector_roles, {}, {})
        parts = [compile_fit(d, models=[model], **args) for model, args in zip(union_models, roles_by_model, strict=True)]
        requested = {str(i): fit_moment_requests(d, models=[model], **args)
                     for i, (model, args) in enumerate(zip(union_models, roles_by_model, strict=True))}
        expected, _ = dp.t.compile_moment_views(d, metric, consumers=requested)
        tx = union.transformation
        assert tx.output_domain.size == 17 + int(not fixed)
        exact = tx(data)
        external = expected(data)
        assert exact == reordered.transformation(data) == external
        for distance in range(3):
            assert tx.map(distance) == reordered.transformation.map(distance) == expected.map(distance)
        states, clean = union.make_measurement(scale=0., retain_moments=True)(data)
        assert states == tuple(p.make_measurement(scale=0.)(data)[0] for p in parts)
        assert states == union.fit_from_moments(clean)
        bound = bind_fit(expected, models=union_models, **vector_roles)
        external_release = bound.moments_from_release(external)
        assert external_release.statistics == clean.statistics
        assert external_release.noise.view == clean.noise.view
        assert bound.fit_from_moments(external_release) == states
        scale = .125
        draw = [x + (i % 5 - 2)*scale for i, x in enumerate(exact)]
        retained = union.moments_from_release(draw, scale=scale)
        fitted = union.fit_from_moments(retained)
        assert reordered.fit_from_moments(retained) == fitted[::-1]
        for part, state in zip(parts, fitted, strict=True):
            selected = part.project_moments(retained)
            assert part.fit_from_moments(selected) == (state,)
            assert selected.noise.scale == scale and selected.noise.view.size == len(draw)
            rejected(lambda: union.fit_from_moments(selected))

        # A private weighted mass can fail even when the unweighted mass is
        # public. Withhold only the weighted fit from this finite draw.
        weighted_view = parts[0].project_moments(retained).noise.view
        ((mass_j, mass_coefficient),) = weighted_view.rows[0]
        assert mass_coefficient == 1
        bad_mass = draw.copy()
        bad_mass[mass_j] = -1.
        bad_root = union.moments_from_release(bad_mass, scale=scale)
        assert parts[0].project_moments(bad_root).summary.mass == -1.
        assert union.fit_from_moments(bad_root) == (None, *fitted[1:])
        assert reordered.fit_from_moments(bad_root) == (*fitted[:0:-1], None)
        assert union.fit_from_moments(retained) == fitted
        sigma = float(tx.map(2))
        gaussian = tx >> dp.m.then_gaussian(scale=sigma)
        fit = union.make_measurement(scale=sigma, retain_moments=True)
        release = union.make_moment_measurement(scale=sigma)
        for distance in range(3):
            epsilons = [0., 1., 2.]
            assert fit.map(distance).delta(epsilons) == gaussian.map(distance).delta(epsilons)
            assert release.map(distance).delta(epsilons) == gaussian.map(distance).delta(epsilons)

        # A compact shared Gram supplies the diagonal without adding a
        # second square, and the no-intercept formula adds just x₁y, x₂y.
        pca_union = compile_fit(d, models=[no_intercept_linear, pca, scaler])
        assert pca_union.transformation.output_domain.size == 7 + int(not fixed)
        mixed_scaler = compile_fit(d, models=[no_intercept_linear, scaler])
        assert mixed_scaler.transformation.output_domain.size == 7 + int(not fixed)
        moments = pca_union.make_moment_measurement(scale=0.)(data)
        full = compile_fit(d, models=[pca]).project_moments(moments)
        diagonal = compile_fit(d, models=[scaler]).project_moments(moments)
        assert full.summary.feature_squares == diagonal.summary.feature_squares
        assert full.noise.view.rows[-3::2] == diagonal.noise.view.rows[-2:]
    clipped = LinearModel("y ~ x1+x2", columns=roles, design_clip={"radius": 2.})
    blocks = compile_fit(two_cols, models=[clipped, pca])
    block_parts = [compile_fit(two_cols, models=[m]) for m in (clipped, pca)]
    states, retained = blocks.make_measurement(scale=0., retain_moments=True)(unweighted_rows)
    assert states == tuple(part.fit_from_moments(retained)[0] for part in block_parts)
    for part in block_parts:
        assert part.project_moments(retained).statistics == part.make_moment_measurement(scale=0.)(unweighted_rows).statistics
    for distance in range(3):
        joint_bound = Fraction(blocks.transformation.map(distance))
        sum_sq = sum(Fraction(part.transformation.map(distance))**2 for part in block_parts)
        assert joint_bound >= 0 and joint_bound**2 >= sum_sq
    rejected(lambda: fit_moment_requests(two_cols, models=[clipped, pca]))

    gram_entries = [[(1., [(0, 1), (0, 0)])], [(1., [(0, 0), (0, 0)])]]
    unscale = 1 / Fraction(math.nextafter(math.sqrt(2.), 0.))
    for fixed in (True, False):
        domain_with_extra = dp.moments_domain(extra_domain.fields, max_rows=6, fixed=fixed)
        uses = {
            "fit": fit_moment_requests(domain_with_extra, models=[ordinary]),
            "pca": fit_moment_requests(domain_with_extra, models=[pca]),
            "entries": [{"coordinates": gram_entries}],
        }
        covered, covered_views = dp.t.compile_moment_views(domain_with_extra, metric, consumers=uses)
        baseline_tx = compile_fit(domain_with_extra, models=[ordinary]).transformation
        assert covered.output_domain.size == baseline_tx.output_domain.size == (8 if fixed else 9)
        assert [covered.map(d) for d in range(3)] == [baseline_tx.map(d) for d in range(3)]
        assert covered_views["entries"].adjoint([1, 0]) == covered_views["pca"].adjoint(
            [0] * (len(covered_views["pca"]) - 2) + [unscale, 0])

    extra_request = [{"coordinates": [*gram_entries, [(1., [(2, 0)])]]}]
    reordered_uses = {**dict(reversed(tuple(uses.items()))), "extra": extra_request, "twice": uses["pca"] * 2}
    uses["extra"] = extra_request
    tx, views = dp.t.compile_moment_views(domain_with_extra, metric, consumers=uses)
    reordered_tx, repeated_views = dp.t.compile_moment_views(domain_with_extra, metric, consumers=reordered_uses)
    assert reordered_tx.output_domain.size == tx.output_domain.size == 10
    assert [reordered_tx.map(d) for d in range(3)] == [tx.map(d) for d in range(3)]
    extra_domain = domain_with_extra
    bound = bind_fit(tx, models=mixed_models, **vector_roles)
    assert bound.transformation is tx
    extra_rows = [[*row, [i/8]] for i, row in enumerate(unweighted_rows)]
    exact = tx(extra_rows)
    assert exact == reordered_tx(extra_rows)
    assert views["extra"](exact) == [*views["entries"](exact), 15/8]
    assert repeated_views["twice"](exact) == views["pca"](exact)*2
    extra_alone = compile_fit(extra_domain, models=[ordinary])
    assert bound.moments_from_release(exact).summary == extra_alone.moments_from_release(
        extra_alone.transformation(extra_rows)).summary
    gaussian = tx >> dp.m.then_gaussian(scale=.125)
    draw = gaussian(extra_rows)
    source = bound.moments_from_release(draw, scale=.125)
    noise = source.noise
    assert noise.view.size == 10 and noise.scale == .125
    a, b = views["entries"], views["extra"]
    u, v = [1, 0], [1, 0, 0]
    assert a.exact(draw) == b.exact(draw)[:2]
    assert a.adjoint(u) == b.adjoint(v)
    assert a.ideal_covariance(u, a, u, scale=.125) + b.ideal_covariance(v, b, v, scale=.125) == (
        2*a.ideal_covariance(u, b, v, scale=.125))
    ((j, ratio),), _ = a.rows
    assert ratio == unscale
    basis = [0.] * tx.output_domain.size
    basis[j] = 1.
    assert a.exact(basis) == [ratio, 0]
    assert noise.view(draw) == list(source.statistics)
    assert bound.moments_from_release(draw).noise.scale is None
    assert bound.fit_from_moments(source) == compile_fit(extra_domain, models=mixed_models,
                                                       **vector_roles).fit_from_moments(source)
    assert source.noise is noise
    for d in range(3):
        assert bound.make_measurement(scale=.125).map(d).delta([0., 1., 2.]) == gaussian.map(d).delta([0., 1., 2.])
    wrong_model = LinearModel("w ~ x1+x2", columns=weighted_roles)
    wrong_requests = fit_moment_requests(extra_domain, models=[wrong_model])
    wrong_tx, _ = dp.t.compile_moment_views(extra_domain, metric, consumers={
        "wrong": wrong_requests, "extra": [{"blocks": [(1., [1])]}],
    })
    assert wrong_tx.output_domain.size == tx.output_domain.size
    rejected(lambda: bind_fit(wrong_tx, models=mixed_models, **vector_roles))
    rejected(lambda: bind_fit(tx, models=mixed_models, response_gram=True, **vector_roles))

    # All response components of one field use the compact response Gram.
    vector_domain = dp.moments_domain([(2, 4.), (2, 7.)], max_rows=6)
    vector_model = LinearModel("y1 + y2 ~ x1+x2",
                               columns={"x1": (0, 0), "x2": (0, 1), "y1": (1, 0), "y2": (1, 1)})
    vector_requests = fit_moment_requests(vector_domain, models=[vector_model], response_gram=True)
    assert vector_requests[-1]["blocks"][0][1] == [1]
    compact = compile_fit(vector_domain, models=[vector_model], response_gram=True)
    vector_rows = [[row[:2], row[2:4]] for row in public]
    compact_release = compact.make_moment_measurement(scale=0.)(vector_rows)
    compact_summary = compact_release.summary
    assert compact_summary.response_gram == tuple(tuple(sum(row[i]*row[j] for row in public)
                                                         for j in (2, 3)) for i in (2, 3))
    permuted = LinearModel("y2 + y1 ~ x2 + x1", columns=vector_model.columns)
    subset = LinearModel("y2 ~ 0 + x1", columns=vector_model.columns)
    reverse = compile_fit(vector_domain, models=[permuted], response_gram=True)
    smaller = compile_fit(vector_domain, models=[subset], response_gram=True)
    reverse_summary = reverse.project_moments(compact_release).summary
    assert reverse_summary.mass_is_public and reverse_summary.mass == len(public)
    for block in ("feature_gram", "feature_response", "response_gram"):
        assert getattr(reverse_summary, block) == tuple(row[::-1] for row in getattr(compact_summary, block)[::-1])
    smaller_summary = smaller.project_moments(compact_release).summary
    assert smaller_summary.mass is smaller_summary.feature_sums is smaller_summary.response_sums is None
    assert smaller_summary.feature_response == ((compact_summary.feature_response[1][0],),)
    assert smaller_summary.response_gram == ((compact_summary.response_gram[1][1],),)
    joint = compile_fit(vector_domain, models=[subset, vector_model, permuted], response_gram=True)
    (sub_state, full_state, rev_state), retained = joint.make_measurement(scale=0., retain_moments=True)(vector_rows)
    assert retained.statistics == compact_release.statistics
    assert sub_state == smaller.fit_from_moments(compact_release)[0]
    assert tuple(rev_state.named_coefficients) == ("y2", "y1")
    assert tuple(rev_state.named_coefficients["y2"]) == ("(Intercept)", "x2", "x1")
    assert math.isclose(rev_state.coef_[0][0], full_state.coef_[1][1], abs_tol=2e-14)
    swapped_roles = LinearModel("y1 ~ y2", columns=vector_model.columns)
    swapped = compile_fit(vector_domain, models=[swapped_roles])
    assert swapped.project_moments(compact_release).summary == swapped.make_moment_measurement(scale=0.)(vector_rows).summary

    from dataclasses import replace
    no_intercept = LinearModel("y1 ~ 0 + x1 + x2", columns=vector_model.columns)
    base = compile_fit(vector_domain, models=[no_intercept]).make_moment_measurement(scale=0.)(vector_rows)
    # The source Gram has eigenvalues 3 and -1. Repairing it first would
    # change the first diagonal from 1 to 1.5 and the target slope to 2/3.
    indefinite = replace(base, _payload=(base._payload[0], (1., 2., 1., 1., 1.)))
    one = compile_fit(vector_domain, models=[LinearModel("y1 ~ 0 + x1", columns=vector_model.columns)])
    assert one.fit_from_moments(indefinite)[0].coef_ == ((1.,),)
    with_intercept = compile_fit(vector_domain, models=[LinearModel("y1 ~ x1", columns=vector_model.columns)])
    squared_term = compile_fit(vector_domain, models=[LinearModel("y1 ~ x1:x1", columns=vector_model.columns)])
    rejected(lambda: with_intercept.project_moments(indefinite))
    rejected(lambda: squared_term.project_moments(compact_release))
    malformed = replace(indefinite, _payload=(base._payload[0], (1., float("inf"), 1., 1., 1.)))
    rejected(lambda: one.project_moments(malformed))
    rejected(lambda: one.fit_from_moments(malformed))
    signed_zero = replace(indefinite, _payload=(base._payload[0], (1., 2., 1., -0., 1.)))
    assert math.copysign(1., one.project_moments(signed_zero).statistics[-1]) == -1.
    collinear = [[row[:1]*2, [row[2]]] for row in public]
    least = compile_fit(two_cols, models=[LinearModel("y ~ x1 + x2", columns=roles)]).make_measurement(scale=0.)(collinear)[0]
    assert least.rank_ == 1 and math.isclose(*least.coef_[0], abs_tol=2e-14)
    xbar = sum(row[0] for row in public)/len(public)
    slope = sum((row[0]-xbar)*row[2] for row in public)/sum((row[0]-xbar)**2 for row in public)
    assert math.isclose(sum(least.coef_[0]), slope, abs_tol=2e-14)
    rank_domain = dp.moments_domain([(2, 2.**19), (1, 1.)], max_rows=2)
    rank_fit = compile_fit(rank_domain, models=[LinearModel("y ~ 0 + x1 + x2", columns=roles)]).make_measurement(scale=0.)
    for shift, expected_rank in ((25, 1), (20, 2)):
        for scale in (2.**-10, 2.**18):
            state, = rank_fit([[[scale, 0.], [1.]], [[0., scale*2.**-shift], [1.]]])
            assert state.rank_ == expected_rank

    # The native plan and the independent workload describe the same statistics.
    requests = fit_moment_requests(domain, models=[ols])
    other = fit_moment_requests(domain, models=[ridge])
    assert requests == other == fit_moment_requests(domain, models=[explicit])
    shared, _ = dp.t.compile_moment_views(domain, metric, consumers={"ols": requests, "ridge": other})
    assert shared.output_domain.size == plan.transformation.output_domain.size == 17
    assert [shared.map(d) for d in range(3)] == [plan.transformation.map(d) for d in range(3)]
    assert tuple(float(shared.map(d)) for d in range(3)) == (5.198661249786566e-13,)*2 + (79.14543574963804,)
    expanded = fit_moment_requests(domain, models=[ols], response_gram=True)
    weighted_cross = {"coordinates": [[(1., [(3, 0), (2, 0), (4, 0)])]]}
    repeat, _ = dp.t.compile_moment_views(domain, metric, consumers={
        "base": requests, "expanded": expanded, "repeat": expanded, "covered": [weighted_cross],
    })
    assert repeat.output_domain.size == enriched.transformation.output_domain.size == 20
    assert [repeat.map(d) for d in range(3)] == [enriched.transformation.map(d) for d in range(3)]
    assert float(repeat.map(2)) > float(shared.map(2))
    combined, views = dp.t.compile_moment_views(domain, metric, consumers={
        "ols": expanded, "ridge": other, "repeat": expanded,
        "extra": [{"coordinates": [*weighted_cross["coordinates"], [(1., [(5, 0)])]]}],
    })
    assert combined.output_domain.size == 21
    # A small noise scale on the public fixture keeps the positive mass far
    # from the failure boundary. Use an explicit allowance for that scale.
    sigma = 1/128
    budget = dp.PrivacyBudget(zCDP=(2.**32, 0.))
    base = combined >> dp.m.then_gaussian(scale=sigma)
    bound = bind_fit(combined, models=models, response_gram=True)
    fit = bound.make_measurement(scale=sigma, retain_moments=True)
    release_only = bound.make_moment_measurement(scale=sigma)
    assert base.check(2, budget)
    probes = [0., 1., 2., .5*(float(combined.map(2))/sigma)**2]
    for d in range(3):
        assert fit.map(d).delta(probes) == release_only.map(d).delta(probes) == base.map(d).delta(probes)
    _, retained = fit(rows)
    assert retained.noise == release_only(rows).noise
    draw = base(rows)
    assert views["ols"].exact(draw) == views["repeat"].exact(draw)
    tagged = bound.moments_from_release(draw)
    assert views["extra"].rows[0] == tagged.noise.view.rows[-2]
    assert views["extra"](draw)[0] == tagged.summary.response_gram[0][1]
    assert tagged.noise.scale is None
    rejected(lambda: tagged.noise.ideal_covariance([], []))
    assert bound.moments_from_release(draw, scale=sigma).noise == retained.noise
    assert bound.fit_from_moments(tagged)[:2] == tagged.fit(0., .125)
    for wrong_roles in (
        LinearModel("u + y2 ~ x1 * x2", columns=columns, weight="w"),
        LinearModel("y1 + y2 ~ x1 * x2", columns=columns, weight="u"),
    ):
        wrong = compile_fit(domain, models=[wrong_roles])
        assert wrong.transformation.output_domain.size == shared.output_domain.size
        rejected(lambda: bind_fit(combined, models=[wrong_roles]))
        rejected(lambda: wrong.fit_from_moments(tagged))

    # First physical coordinate for y*x uses scale 2^-10. The fitter must
    # bind the scale-one x*y coordinate with the lower ideal variance.
    simple = dp.moments_domain([(1, 2.), (1, 3.)], max_rows=2)
    model = LinearModel("y ~ x", columns=["x", "y"])
    tx, aliases = dp.t.compile_moment_views(simple, metric, consumers={
        "model": fit_moment_requests(simple, models=[Ridge()], response=1),
        "strong": [{"blocks": [(1., [0, 1])]}], "weak": [{"blocks": [(2.**-10, [1, 0])]}],
    })
    assert tx.output_domain.size == 5
    strong, weak = aliases["strong"], aliases["weak"]
    i, j = strong.rows[0][0][0], weak.rows[0][0][0]
    assert i != j
    synthetic = [0.]*tx.output_domain.size
    synthetic[i], synthetic[j] = 1., 9*2.**-10
    original = [tx.map(d) for d in range(3)]
    model_plan = bind_fit(tx, models=[model])
    assert [model_plan.transformation.map(d) for d in range(3)] == original
    assert model_plan.moments_from_release(synthetic).statistics[-1] == 1.
    assert weak.ideal_covariance([1024], weak, [1024], scale=1.) == 2**20 * strong.ideal_covariance(
        [1], strong, [1], scale=1.)

    # The fitted decoder preserves the exact inverse of an actual 3/4 scale.
    scaled, scale_views = dp.t.compile_moment_views(simple, metric, consumers={
        "features": [{"blocks": [(1., [0]), (1., [1]), (1., [0], 1.)]}],
        "xy": [{"blocks": [(3/4, [0, 1])]}],
        "alias": [{"blocks": [(3/4, [0, 1])]}],
    })
    scaled_plan = bind_fit(scaled, models=[model])
    raw = scaled([[[1.], [2.]], [[-1.], [-2.]]])
    first = scaled_plan.moments_from_release(raw, scale=1.)
    second = scaled_plan.moments_from_release(raw, scale=1.)
    contrast = [0., 0., 0., 1.]
    assert first.noise.view.rows[-1] == ((scale_views["xy"].rows[0][0][0], Fraction(4, 3)),)
    assert first.noise.ideal_covariance(contrast, contrast) == Fraction(16, 9)
    rejected(lambda: first.noise.view.ideal_covariance(contrast, second.noise.view, contrast, scale=1.))
    xy, alias = scale_views["xy"], scale_views["alias"]
    u = [Fraction(4, 3)]
    assert xy.ideal_covariance(u, xy, u, scale=1.) + alias.ideal_covariance(u, alias, u, scale=1.) == (
        2 * xy.ideal_covariance(u, alias, u, scale=1.))


test_linear_models()


def test_formula_design_rows():
    import csv
    from opendp.fitting import LinearModel, bind_fit, compile_fit, fit_moment_requests

    def rejects(operation):
        try:
            operation()
        except (ValueError, dp.OpenDPException):
            return
        raise AssertionError("accepted an invalid formula design")

    with (Path(__file__).parent / "fixtures/design_rows.csv").open() as f:
        reader = csv.reader(f)
        columns = next(reader)
        rows = [[[float(x)] for x in row] for row in reader]
    fields = [(1, 3.), (1, 2.), (1, 7.), (1, 2., True)]
    metric = dp.symmetric_distance()
    clip = {"radius": 1.5, "center": [1., 0., 2.], "scale": [2., 1., 2.]}

    def model(alpha=0., design_clip=clip):
        return LinearModel("y ~ x1*x2", columns=columns, weight="w", alpha=alpha, design_clip=design_clip)

    models = [model(), model(.5)]
    expected_t = [[0., 1., -.5], [.5, 1., 0.], [0., .5, -.75], [-.5, 1., -1.], [.5, 1., 1.]]
    expected = [(2., 2., -3., 1.), (5/18, 283/159, -140/159, 479/477)]
    for fixed in (True, False):
        domain = dp.moments_domain(fields, max_rows=5, fixed=fixed)
        plan = compile_fit(domain, models=models)
        assert plan.design_terms == (((0, 0),), ((1, 0),), ((0, 0), (1, 0)))
        design_rows = plan.design_rows
        mapped = design_rows(rows)
        assert [row[:-1] for row in mapped] == rows
        assert [row[-1] for row in mapped] == expected_t
        assert design_rows.output_domain.member(mapped)
        assert [design_rows.map(d) for d in (0, 1, 2)] == [0, 1, 2]
        explicit = LinearModel(responses=[2], terms=[[(4, j)] for j in range(3)], weight=3)
        baseline = compile_fit(design_rows.output_domain, models=[explicit])
        assert plan.transformation.output_domain.size == baseline.transformation.output_domain.size == 14
        assert [plan.transformation.map(d) for d in range(3)] == [
            baseline.transformation.map(d) for d in range(3)]
        assert plan.transformation(rows) == baseline.transformation(mapped)
        states, moments = plan.make_measurement(scale=0., retain_moments=True)(rows)
        assert moments.coordinate_system == "mapped"
        assert moments.summary == baseline.make_moment_measurement(scale=0.)(mapped).summary
        assert moments.fit(0., .5) == states == plan.fit_from_moments(moments)
        for fitted, coefficients, prediction in zip(states, expected, [8., 9427/954], strict=True):
            assert all(math.isclose(a, b, rel_tol=0, abs_tol=3e-13)
                       for a, b in zip((*fitted.intercept_, *fitted.coef_[0]), coefficients, strict=True))
            assert math.isclose(fitted.predict([rows[-1]])[0], prediction, rel_tol=0, abs_tol=3e-13)

    if "np" in globals():
        effective = np.array(expected_t)*clip["scale"] + clip["center"]
        design = np.column_stack((np.ones(len(rows)), effective))
        weights = np.array([row[3][0] for row in rows])
        response = np.array([row[2][0] for row in rows])
        gram = design.T @ (weights[:, None]*design)
        assert math.isclose(np.linalg.det(gram), 20., rel_tol=0, abs_tol=1e-11)
        assert math.isclose(design[-1] @ expected[0], 7.)
        for penalty, coefficients in zip((0., .5), expected, strict=True):
            independent = np.linalg.solve(gram + penalty*np.diag([0, 1, 1, 1]), design.T @ (weights*response))
            np.testing.assert_allclose(independent, coefficients, rtol=0, atol=3e-13)

    # The extra weighted Gram entry aliases the same noisy coordinate. A
    # raw interaction remains an independent statistic on the source fields.
    gram = {"coordinates": [[(1., [(3, 0), (4, 0), (4, 1)])]]}
    raw = {"coordinates": [[(1., [(0, 0), (1, 0)])]]}
    mapped_space = design_rows.output_space
    covered, _ = dp.t.compile_moment_views(*mapped_space, consumers={"fit": plan.mapped_requests, "gram": [gram]})
    tx, views = dp.t.compile_moment_views(*mapped_space, consumers={
        "fit": plan.mapped_requests, "gram": [gram], "raw": [raw]})
    bound = bind_fit(tx, models=models, design_rows=design_rows)
    assert covered.output_domain.size == 14 and tx.output_domain.size == 15
    assert [covered.map(d) for d in range(3)] == [plan.transformation.map(d) for d in range(3)]
    finite = bound.transformation(rows)
    assert views["raw"](finite) == [9.5]
    assert views["gram"](finite) == [0.5]
    gaussian = bound.transformation >> dp.m.then_gaussian(scale=.125)
    measurement = bound.make_measurement(scale=.125, retain_moments=True)
    for d in range(3):
        probes = [0., 1., .5*(float(bound.transformation.map(d))/.125)**2]
        assert gaussian.map(d).delta(probes) == measurement.map(d).delta(probes)
    noisy_states, retained = measurement(rows)
    assert noisy_states == retained.fit(0., .5)
    draw = gaussian(rows)
    noisy = bound.moments_from_release(draw, scale=.125)
    assert noisy.noise == retained.noise
    assert bound.fit_from_moments(noisy) == plan.fit_from_moments(noisy)
    # Weight, three sums, response sum, then the feature upper triangle.
    off_diagonal = 6
    assert views["gram"].rows[0] == noisy.noise.view.rows[off_diagonal]
    assert views["gram"](draw)[0] == noisy.summary.feature_gram[0][1]
    assert noisy.noise.view.rows[off_diagonal][0][1] == 1 / Fraction(math.nextafter(math.sqrt(2.), 0.))

    different = model(design_clip={**clip, "center": [1., 0., 1.]})
    other_plan = compile_fit(domain, models=[different])
    rejects(lambda: other_plan.fit_from_moments(noisy))
    rejects(lambda: baseline.fit_from_moments(noisy))
    rejects(lambda: bind_fit(tx, models=[different], design_rows=design_rows))
    rejects(lambda: bind_fit(tx, models=models, design_rows=dp.t.make_identity(*mapped_space)))
    rejects(lambda: bind_fit(tx, models=models))
    rejects(lambda: fit_moment_requests(domain, models=models))
    for bad in ({"radius": 0.}, {"radius": float("inf")}, {**clip, "center": [1.]},
                {**clip, "scale": [1., 0., 1.]}, {**clip, "center": [0., float("nan"), 0.]}):
        rejects(lambda: compile_fit(domain, models=[model(design_clip=bad)]))
    ordinary = compile_fit(domain, models=[model(design_clip=None)])
    assert ordinary.design_rows is None
    rejects(lambda: ordinary.fit_from_moments(noisy))
    intercept_only = LinearModel("y ~ 1", columns=columns, design_clip=clip)
    rejects(lambda: compile_fit(domain, models=[intercept_only]))

    multi_domain = dp.moments_domain([*fields, (1, 7.)], max_rows=5)
    multi = LinearModel("y + other ~ x1*x2", columns=[*columns, "other"], weight="w", design_clip=clip)
    multi_rows = [row + [[-row[2][0]]] for row in rows]
    multi_plan = compile_fit(multi_domain, models=[multi], response_gram=True)
    (multi_state,), multi_release = multi_plan.make_measurement(scale=0., retain_moments=True)(multi_rows)
    assert multi_release.summary.response_gram == ((114., -114.), (-114., 114.))
    assert multi_state.coef_[0] == tuple(-v for v in multi_state.coef_[1])
    assert multi_release.fit(0.) == (multi_state,)
    multi_base = compile_fit(multi_domain, models=[multi])
    assert multi_base.fit_from_moments(multi_release) == (multi_state,)
    rejects(lambda: multi_plan.fit_from_moments(multi_base.make_moment_measurement(scale=0.)(multi_rows)))
    response_subset = LinearModel("other ~ x1*x2", columns=[*columns, "other"], weight="w", design_clip=clip)
    subset_plan = compile_fit(multi_domain, models=[response_subset], response_gram=True)
    projected = subset_plan.project_moments(multi_release)
    assert projected.coordinate_system == "mapped"
    assert projected.summary.feature_response == multi_release.summary.feature_response[1:]
    assert projected.fit(0.)[0].coef_ == multi_state.coef_[1:]
    smaller_clip = LinearModel("y ~ x1", columns=[*columns, "other"], weight="w",
                               design_clip={"radius": clip["radius"]})
    rejects(lambda: compile_fit(multi_domain, models=[smaller_clip]).project_moments(multi_release))
    multi_blocks = compile_fit(multi_domain, models=[smaller_clip, multi], response_gram=True)
    block_states = multi_blocks.make_measurement(scale=0.)(multi_rows)
    assert block_states[1] == multi_state

    through_origin = LinearModel("y ~ x1 - 1", columns=columns, design_clip={"radius": 1.5, "scale": [2.]})
    state, = compile_fit(domain, models=[through_origin]).make_measurement(scale=0.)(rows)
    assert state.intercept_ == (0.,)
    through_origin.design_clip = {"radius": 1.5, "center": [1.]}
    rejects(lambda: compile_fit(domain, models=[through_origin]))

    huge = math.ldexp(1., 600)
    extreme = dp.moments_domain([(1, huge), (1, 1.)], max_rows=2)
    squared = LinearModel(columns=["x", "y"], responses=["y"], terms=[["x", "x"]],
                          design_clip={"radius": 1.})
    extreme_plan = compile_fit(extreme, models=[squared])
    extreme_rows = extreme_plan.design_rows([[[0.], [0.]], [[huge], [1.]]])
    assert [row[-1] for row in extreme_rows] == [[0.], [1.]]

    # Protected rowwise prediction uses the original inference schema with
    # no appended design field and needs no response or weight values.
    inference_domain = dp.moments_domain(fields[:2], max_rows=1)
    record = [rows[-1][:2]]
    train = dp.Context.compositor(rows, dp.unit_of(changes=1), dp.loss_of(rho=2.**32),
                                  domain=domain, split_evenly_over=1)
    private_fit = train.query().sklearn(models[0]).release()
    assert private_fit is not models[0] and math.isfinite(private_fit.intercept_)
    models[0]._ingest_release(states[0])
    rowwise = models[0]._rowwise_transformation(inference_domain, metric, "predict")
    assert math.isclose(rowwise(record)[0][-1][0], 8., rel_tol=0, abs_tol=3e-13)
    context = dp.Context.compositor(record, dp.unit_of(changes=1), dp.loss_of(rho=.5),
                                    domain=inference_domain, split_evenly_over=1)
    query = context.query().sklearn(models[0], method="predict")
    count = dp.t.make_moments(*query.output_space, requests=[{"blocks": [(1., [])]}])
    assert len((query >> (count >> dp.m.then_gaussian(scale=2.))).release()) == 1


test_formula_design_rows()


def test_formula_factor_rows():
    import csv
    import math
    from fractions import Fraction
    from opendp.fitting import bind_fit, compile_fit

    def rejects(operation):
        try:
            operation()
        except (ValueError, dp.OpenDPException):
            return
        raise AssertionError("invalid factor schema or role accepted")

    with (Path(__file__).parent / "fixtures/factor_rows.csv").open() as file:
        rows = [dict(g=r["g"], **{k: float(r[k]) for k in ("x", "y", "w")}) for r in csv.DictReader(file)]

    levels = ("B", "C", "A")
    schema = {"g": {"levels": levels, "reference": "A", "other": "C"}}
    bounds = {"g": None, "x": 2., "y": 4., "w": 2.}

    def domain_for(*, fixed=False, vocabulary=schema):
        return dp.moments_domain(bounds, schema=vocabulary, max_rows=len(rows) if fixed else 8,
                                 fixed=fixed, nonnegative=("w",))

    def model(formula="y ~ x * factor(g)", alpha=0., **kwargs):
        return dp.LinearModel(formula, weight=kwargs.pop("weight", "w"), alpha=alpha, **kwargs)

    names = ("(Intercept)", "x", "factor(g)[B]", "factor(g)[C]", "x:factor(g)[B]", "x:factor(g)[C]")
    full_solutions = ((1, 2, -2, 3, -1, -3), tuple(
        Fraction(n, d) for n, d in [(314,271), (683,542), (-411,271), (679,542), (-126,271), (-91,271)]))
    metric = dp.symmetric_distance()
    off = 1.414213562373095
    partition = {"blocks": [(1., [4, 3]), (1., [4, 3, 1]), (1., [4, 3, 1], off),
                            (1., [4, 3, 2]), (1., [4, 3, 1, 2])]}
    for fixed in (False, True):
        domain = domain_for(fixed=fixed)
        plan = compile_fit(domain, models=[model(), model(alpha=1.)])
        mapped = plan.design_rows
        baseline, explicit = dp.t.compile_moment_views(*mapped.output_space, consumers={"partition": [partition]})
        assert plan.transformation.output_domain.size == baseline.output_domain.size == 15
        assert [plan.transformation.map(d) for d in range(3)] == [baseline.map(d) for d in range(3)]
        physical = plan.transformation(rows)
        assert explicit["partition"](baseline(mapped(rows))) == [3., 2., 3., 2., 1., 1., 4., 1., 3.,
                                                                  -1., 7., 5., 2., 3., 7.]
        moments = plan.moments_from_release(physical)
        assert not moments.summary.mass_is_public and moments.summary.mass == 8.
        states = moments.fit(0., 1.)
        assert states == plan.fit_from_moments(moments)
        ols = compile_fit(domain, models=[model()])
        assert [ols.transformation.map(d) for d in range(3)] == [plan.transformation.map(d) for d in range(3)]
        for state, expected, prediction in zip(states, full_solutions, [2., 2309/542], strict=True):
            coefficients = state.named_coefficients["y"]
            assert tuple(coefficients) == names
            assert all(math.isclose(a, b, abs_tol=3e-13) for a, b in zip(coefficients.values(), expected, strict=True))
            predictions = state.predict([{"x": 2., "g": g} for g in ("C", "unseen", None)])
            assert all(math.isclose(value, prediction, abs_tol=3e-13) for value in predictions)

    domain = domain_for()
    plan = compile_fit(domain, models=[model()])
    response = compile_fit(domain, models=[model()], response_gram=True)
    assert response.transformation.output_domain.size == 16
    assert response.moments_from_release(response.transformation(rows)).summary.response_gram == ((47.,),)
    weight = (3, 0)
    indicator = (4, 0)
    # The extra consumer explicitly knows the primitive alias for e_B^2.
    duplicate = {"coordinates": [[(1., [weight, indicator])]]}
    tx, views = dp.t.compile_moment_views(*plan.design_rows.output_space, consumers={
        "fit": plan.mapped_requests, "repeat": [duplicate]})
    bound = bind_fit(tx, models=[model()], design_rows=plan.design_rows)
    assert tx.output_domain.size == 15
    assert [tx.map(d) for d in range(3)] == [plan.transformation.map(d) for d in range(3)]
    gaussian = bound.transformation >> dp.m.then_gaussian(scale=.125)
    fitter = bound.make_measurement(scale=.125, retain_moments=True)
    for d in range(3):
        assert gaussian.map(d).delta([0., 1., 512.]) == fitter.map(d).delta([0., 1., 512.])
    draw = gaussian(rows)
    noisy = bound.moments_from_release(draw, scale=.125)
    fit, retained = fitter(rows)
    assert fit == retained.fit(0.)
    assert noisy.noise == retained.noise
    noise_rows = noisy.noise.view.rows
    # Mass, five feature sums, response sum, then the upper triangle.
    assert noise_rows[2] == noise_rows[12] and noise_rows[13] == ()
    assert noisy.summary.feature_sums[1] == noisy.summary.feature_gram[1][1] == views["repeat"](draw)[0]
    assert noisy.summary.feature_gram[1][2] == 0.
    directions = [[int(j == i) for j in range(len(noise_rows))] for i in (0, 2, 12, 13)]
    adjoints = [noisy.noise.view.adjoint(v) for v in directions]
    assert len(noise_rows[0]) == 3
    difference = [a-b for a,b in zip(directions[1], directions[2], strict=True)]
    assert adjoints[1] == adjoints[2] and not any(adjoints[3])
    for direction in (difference, directions[3]):
        assert noisy.noise.ideal_covariance(direction, direction) == 0
    assert noisy.noise.ideal_covariance(directions[0], directions[1]) == .125**2 * sum(
        a*b for a,b in zip(adjoints[0], adjoints[1], strict=True))

    formulas = ("y ~ 1", "y ~ x", "y ~ factor(g)", "y ~ x + factor(g)", "y ~ x * factor(g)")
    models = [model(formula) for formula in formulas]
    targets = [compile_fit(domain, models=[m]) for m in models]
    joint = compile_fit(domain, models=models)
    reverse = compile_fit(domain, models=models[::-1])
    assert joint.transformation.output_domain.size == reverse.transformation.output_domain.size == 15
    for d in range(3):
        assert joint.transformation.map(d) == reverse.transformation.map(d) == plan.transformation.map(d)
    states, full = joint.make_measurement(scale=0., retain_moments=True)(rows)
    expected = [
        [(11/8,), (11/8,)],
        [(5/6,13/12), (51/56,13/14)],
        [(5/3,-2,11/6), (85/53,-77/53,67/53)],
        [(26/21,9/7,-17/7,34/21), (214/183,383/366,-302/183,147/122)],
        full_solutions,
    ]
    predictors = ((), (0,), (1,2), (0,1,2), (0,1,2,3,4))
    for target, state, pair, selected in zip(targets, states, expected, predictors, strict=True):
        fitted = target.fit_from_moments(full, penalties=(0., 1.))
        assert fitted[:1] == target.fit_from_moments(full) == (state,)
        for actual, solution in zip(fitted, pair, strict=True):
            coefficients = actual.named_coefficients["y"]
            assert tuple(coefficients) == ("(Intercept)", *(names[i+1] for i in selected))
            assert all(math.isclose(a, b, abs_tol=3e-13)
                       for a,b in zip(coefficients.values(), solution, strict=True))
    only_mass = targets[0].project_moments(full).summary
    assert only_mass.feature_sums == only_mass.feature_gram == () and only_mass.feature_response == ((),)
    no_intercept = compile_fit(domain, models=[model("y ~ 0 + x")])
    assert no_intercept.fit_from_moments(full)[0].coef_ == ((1.5,),)
    assert math.isclose(states[1].predict([{"x": 2.}])[0], 3., abs_tol=3e-13)
    assert full.fit(0.) == (states[-1],) and tuple(full.fit(1.)[0].named_coefficients["y"]) == names

    sigma = 1/64
    joint_measurement = joint.make_measurement(scale=sigma, retain_moments=True)
    baseline = plan.transformation >> dp.m.then_gaussian(scale=sigma)
    for d in range(3):
        probes = [0., 1., .5*(float(plan.transformation.map(d))/sigma)**2]
        assert joint_measurement.map(d).delta(probes) == baseline.map(d).delta(probes)
    joint_states, same_draw = joint_measurement(rows)
    assert reverse.fit_from_moments(same_draw) == joint_states[::-1]
    for target, state in zip(targets, joint_states, strict=True):
        assert target.fit_from_moments(same_draw) == (state,)
        if "np" in globals():
            s = target.project_moments(same_draw).summary
            p = len(s.feature_sums)
            gram = np.empty((p+1, p+1))
            gram[0,0] = s.mass
            gram[0,1:] = gram[1:,0] = s.feature_sums
            gram[1:,1:] = np.array(s.feature_gram).reshape(p, p)
            rhs = [s.response_sums[0], *s.feature_response[0]]
            for alpha in (0., 1.):
                independent = np.linalg.solve(gram + alpha*np.diag([0., *[1.]*p]), rhs)
                refit, = target.fit_from_moments(same_draw, penalties=[alpha])
                np.testing.assert_allclose((*refit.intercept_, *refit.coef_[0]), independent, rtol=0, atol=2e-12)

    from dataclasses import replace
    x_plan = targets[1]
    projected = x_plan.project_moments(same_draw)
    chained = x_plan.project_moments(targets[3].project_moments(same_draw))
    source_view, target_view = same_draw.noise.view, projected.noise.view
    indices = (0,1,6,7,22)
    assert projected.statistics == tuple(same_draw.statistics[i] for i in indices) == chained.statistics
    assert len(target_view) == 5 and target_view.size == 15
    assert projected.noise == chained.noise and projected.noise.scale == sigma
    assert projected.noise.scale_source == 'measurement' and same_draw.noise.shares_draw(chained.noise)
    def bits(xs):
        return tuple(struct.pack('>d', x) for x in xs)
    physical = same_draw.noise._draw
    assert chained.noise._draw is physical
    assert bits(target_view(physical)) == bits(projected.statistics)
    assert bits(source_view(physical)) == bits(same_draw.statistics)
    imported = x_plan.project_moments(plan.moments_from_release(draw, scale=sigma))
    duplicate = x_plan.project_moments(plan.moments_from_release(draw, scale=sigma))
    assert imported.statistics == duplicate.statistics and imported.noise == duplicate.noise
    assert imported.noise.scale_source == 'external' and not imported.noise.shares_draw(duplicate.noise)
    assert not projected.noise.shares_draw(imported.noise)
    assert bits(imported.noise._draw) == bits(duplicate.noise._draw) == bits(draw)
    moment_only = plan.make_moment_measurement(scale=0.)(rows)
    assert bits(moment_only.noise._draw) == bits((plan.transformation >> dp.m.then_gaussian(scale=0.))(rows))
    assert bits(moment_only.noise.view(moment_only.noise._draw)) == bits(moment_only.statistics)
    assert target_view.rows == tuple(source_view.rows[i] for i in indices)
    a = [j == 7 for j in range(len(source_view))]
    b = [0, 0, 0, 1, 0]
    rejects(lambda: imported.noise.view.ideal_covariance(b, duplicate.noise.view, b, scale=sigma))
    assert source_view.adjoint(a) == target_view.adjoint(b)
    cross = source_view.ideal_covariance(a, chained.noise.view, b, scale=sigma)
    assert same_draw.noise.ideal_covariance(a, a) + projected.noise.ideal_covariance(b, b) - 2*cross == 0
    assert x_plan.project_moments(replace(same_draw, noise=None)).noise is None
    assert x_plan.project_moments(plan.moments_from_release(draw)).noise.scale is None
    assert projected.fit(0.) == (joint_states[1],)
    rejects(lambda: plan.fit_from_moments(projected))
    for target in (
        compile_fit(domain, models=[model("y ~ 0 + factor(g)")]),
        compile_fit(domain, models=[model("y ~ x", weight=None)]),
        compile_fit(domain, models=[model("y ~ x")], response_gram=True),
    ):
        rejects(lambda: target.project_moments(full))
    separate = compile_fit(domain, models=[models[1], models[2]])
    separate_states = separate.fit_from_moments(separate.moments_from_release(separate.transformation(rows)))
    assert separate_states == (states[1], states[2])
    separate_reverse = compile_fit(domain, models=[models[2], models[1], models[1]])
    assert separate.transformation(rows) == separate_reverse.transformation(rows)
    assert separate.transformation.map(1) == separate_reverse.transformation.map(1)

    def check_summary(formula, basis, data, width, public=False):
        current = compile_fit(domain_for(fixed=public), models=[model(formula, weight=None if public else "w")])
        assert current.transformation.output_domain.size == width
        s = current.moments_from_release(current.transformation(data)).summary
        design = [basis(r["x"], r["g"]) for r in data]
        w = [1. if public else r["w"] for r in data]
        y = [r["y"] for r in data]
        columns = tuple(zip(*design))
        product_sum = lambda a, b: sum(n*u*v for n, u, v in zip(w, a, b, strict=True))
        assert s.feature_gram == tuple(tuple(product_sum(a, b) for b in columns) for a in columns)
        assert s.feature_response == (tuple(product_sum(a, y) for a in columns),)
        if s.mass is not None:
            assert s.mass == sum(w) and s.mass_is_public == public
            assert s.response_sums == (product_sum([1.]*len(w), y),)
            assert s.feature_sums == tuple(product_sum(a, [1.]*len(w)) for a in columns)
        return current

    def separate(x, g):
        e = tuple(float(g == level) for level in levels)
        return (*e, *(x*v for v in e))

    def main_effects(x, g):
        return x, float(g == "B"), float(g != "A" and g != "B")

    check_summary("y ~ 0 + factor(g) + x:factor(g)", separate, rows, 15)
    absent = [dict(r, g=None if r["g"] == "B" else r["g"]) for r in rows]
    main = check_summary("y ~ x + factor(g)", main_effects, absent, 11)
    assert main.fit_from_moments(main.moments_from_release(main.transformation(absent)))[0].rank_ == 2
    fixed_unweighted = check_summary("y ~ x + factor(g)", main_effects, rows, 11, public=True)
    mass = fixed_unweighted.moments_from_release(fixed_unweighted.transformation(rows), scale=.125)
    assert mass.summary.mass_is_public and len(mass.statistics) == 13
    order = compile_fit(domain, models=[model("y ~ x:factor(g) + factor(g) + x")])
    assert order.design_terms[:2] == plan.design_terms[3:]
    for k in (2, 5, 9):
        labels = [str(j) for j in range(k)]
        large = domain_for(vocabulary={"g": {"levels": labels, "other": labels[-1]}})
        assert compile_fit(large, models=[model()]).transformation.output_domain.size == 5*k

    for invalid in ({"levels": ["B", "B"], "other": "B"}, {"levels": ["B"], "other": "C"},
                    {"levels": ["B", None], "other": "B"}, {"levels": ["B"]}):
        rejects(lambda: domain_for(vocabulary={"g": invalid}))
    other = domain_for(vocabulary={"g": {"levels": ("C", "B", "A"), "reference": "A", "other": "C"}})
    incompatible = compile_fit(other, models=[model()])
    rejects(lambda: incompatible.fit_from_moments(noisy))
    uncertified = plan.design_rows >> dp.t.make_identity(*plan.design_rows.output_space)
    assert uncertified.output_space == plan.design_rows.output_space
    rejects(lambda: bind_fit(tx, models=[model()], design_rows=uncertified))
    rejects(lambda: bind_fit(tx, models=[model(bounds=bounds, max_rows=8, schema=schema)],
                            design_rows=incompatible.design_rows))
    for invalid in (model("g ~ x"), model("y ~ g"), model("y ~ factor(g) + factor(x)"),
                    model("y ~ factor(g)", weight="g")):
        rejects(lambda: compile_fit(domain, models=[invalid]))
    raw_rows = [[[.5], [0.], [0.], [1.]], [[0.], [0.], [0.], [1.]]]
    assert [r[-1] for r in plan.design_rows(raw_rows)] == [[0., 1., 0.], [1., 0., 0.]]

    generic = dp.moments_domain([(2,1.,True), (1,4.)], max_rows=1)
    explicit = dp.LinearModel(terms=[[(0,0)],[(0,1)]], responses=[1])
    raw = compile_fit(generic, models=[explicit])
    assert raw.moments_from_release(raw.transformation([[[.5,.5], [1.]]])).summary.feature_gram[0][1] == .25

    clip = {"radius": 1., "center": [1., .25, -.25, .5, -.5]}
    clipped = compile_fit(domain, models=[model(design_clip=clip)])
    mapped = clipped.design_rows(rows)
    dense = dp.LinearModel(terms=[[(5,j)] for j in range(5)], responses=[2], weight=3)
    plain = compile_fit(clipped.design_rows.output_domain, models=[dense])
    training = clipped.moments_from_release(clipped.transformation(rows))
    assert training.coordinate_system == "mapped"
    assert training.summary == plain.moments_from_release(plain.transformation(mapped)).summary
    refit = training.fit(1.)[0]
    assert math.isclose(refit.predict([{"g": "C", "x": 2.}])[0],
                        refit.intercept_[0] + sum(a*b for a,b in zip(refit.coef_[0], (2,0,1,0,2), strict=True)),
                        abs_tol=3e-13)
    for raw_row, encoded in zip(rows, mapped, strict=True):
        x, g = raw_row["x"], raw_row["g"]
        expanded = [x, g == "B", g == "C", x*(g == "B"), x*(g == "C")]
        centered = [v-c for v, c in zip(expanded, clip["center"], strict=True)]
        norm = max(1, math.hypot(*centered))
        assert all(math.isclose(a, b/norm, abs_tol=2e-15) for a, b in zip(encoded[5], centered, strict=True))

    vector_domain = dp.moments_domain({"g": None, "v": (2, 3.), "y": 4., "z": 4.},
                                      max_rows=8, fixed=False, schema=schema)
    mult = dp.LinearModel("y + z ~ (a:b) * factor(g)", columns={"g": 0, "a": (1,0), "b": (1,1), "y": 2, "z": 3})
    vector = compile_fit(vector_domain, models=[mult], response_gram=True)
    vec_rows = [dict(r, v=[r["x"], 1.], z=-r["y"]) for r in rows]
    vec = vector.moments_from_release(vector.transformation(vec_rows)).summary
    assert vector.transformation.output_domain.size == 3*7+3
    assert vec.feature_response[1] == tuple(-v for v in vec.feature_response[0])

    fitted = model(bounds=bounds, max_rows=8, schema=schema).fit(
        rows, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=2.**32))
    assert math.isfinite(fitted.predict([{"g": "C", "x": 2.}])[0])
    train = dp.Context.compositor(rows, dp.unit_of(contributions=1), dp.loss_of(rho=2.**32),
                                  domain=domain, split_evenly_over=1)
    trained = train.query().sklearn(model()).release()
    assert math.isfinite(trained.predict([{"g": "C", "x": 2.}])[0])
    refitted = plan.moments_from_release(plan.transformation(rows)).fit(0.)[0]
    # A prediction-only schema can omit responses and weights.
    inference = dp.moments_domain({"g": None, "x": 2.}, max_rows=8, fixed=False, schema=schema)
    record = [{"g": None, "x": 2.}]
    # The private map uses the source feature positions and the same vocabulary.
    assert math.isclose(refitted._rowwise_transformation(inference, metric, "predict")(record)[0][-1][0], 2.,
                        abs_tol=3e-13)
    context = dp.Context.compositor(record, dp.unit_of(contributions=1), dp.loss_of(rho=.5),
                                    domain=inference, split_evenly_over=1)
    query = context.query().sklearn(refitted, method="predict")
    assert len(query.field_moments(blocks=[(1., [2])]).gaussian(scale=32.).release()) == 1

    try:
        import pandas as pd
    except ImportError:
        return
    frame = pd.DataFrame(rows)
    frame["g"] = pd.Categorical(frame["g"], categories=["unused", "C", "A", "B"])
    assert plan.transformation(frame) == plan.transformation(rows)
    assert refitted.predict(pd.DataFrame({"x": [2., 2.], "g": pd.Categorical(["C", None], categories=["C"])})) == (
        refitted.predict([{"g": "C", "x": 2.}]) * 2)


test_formula_factor_rows()


def test_estimator_api():
    from dataclasses import replace
    from unittest.mock import patch
    from opendp._privacy import calibrate
    from opendp.fitting import compile_fit

    def rejected(fn, error=(ValueError, TypeError, dp.OpenDPException)):
        try:
            fn()
        except error:
            return
        raise AssertionError("invalid estimator operation accepted")

    class Unreadable:
        def __iter__(self):
            raise AssertionError("a public validation forced private records")

    unit = dp.unit_of(contributions=1)
    loss = dp.loss_of(epsilon=1., delta=1e-6)
    zloss = dp.loss_of(rho=1.)
    assert dp.loss_of(epsilon=1.) == dp.loss_of(epsilon=1., delta=0.)
    assert dp.unit_of(absolute=1.) == (dp.absolute_distance(T=float), 1.)
    assert dp.unit_of(l1=2.) == (dp.l1_distance(T=float), 2.)
    assert dp.unit_of(l2=3.) == (dp.l2_distance(T=float), 3.)
    assert dp.unit_of(local=True) == (dp.discrete_distance(), 1)
    rejected(lambda: dp.loss_of(epsilon=1., rho=.5, delta=1e-6))
    rejected(lambda: dp.unit_of(contributions=1, changes=1))
    assert dp.unit_of(changes=1)[1] == 2

    # Only public matrix shape is needed to construct the variable-size domain.
    X = [[3., 4.], [6., 8.], [0., -1.], [1., 0.]]
    y = [2., 120., -1., 40.]
    matrix = np.array(X) if "np" in globals() else X
    model = dp.LinearRegression(clip_norm=5., y_bounds=(0., 100.), max_rows=10_000,
                                **({} if "np" in globals() else {"n_features": 2}))
    raw_domain = model._default_domain(matrix)
    domain, clipping, offsets = model._bounded_space(raw_domain, unit[0])
    assert not raw_domain.fixed and raw_domain.max_rows == 10_000
    assert domain.fields == ((2, 5., False), (1, 50., False)) and offsets == (50.,)
    assert clipping.map(1) == 1 and clipping.map(2) == 2
    clipped = clipping(model._records(X, y, raw_domain))
    assert clipped == [[[3., 4.], [-48.]], [[3., 4.], [50.]], [[0., -1.], [-50.]], [[1., 0.], [-10.]]]
    from opendp._backend import _Code, _moment_batch_space, _space

    _, packed_clip, _ = model._bounded_space(_moment_batch_space(_space(raw_domain, unit[0])))
    packed_output = packed_clip._output_space
    assert packed_output._carrier == _Code.MOMENT_BATCH
    assert [packed_clip.map(d) for d in range(3)] == [clipping.map(d) for d in range(3)]
    packed_output._declared_domain = domain
    packed_plan = model._fit_plan(packed_output)
    logical_plan = model._fit_plan(clipping._output_space)
    packed_fold = packed_clip >> packed_plan.transformation
    logical_fold = clipping >> logical_plan.transformation
    records = list(model._records(X, y, raw_domain))
    edge_rows = [[[-0., math.ulp(0.)], [50.]], [[sys.float_info.max]*2, [sys.float_info.max]]]
    for rows in ([], records, records + edge_rows):
        assert tuple(map(float.hex, packed_fold(rows))) == tuple(map(float.hex, logical_fold(rows)))
    assert [packed_fold.map(d) for d in range(3)] == [logical_fold.map(d) for d in range(3)]
    packed_fit = packed_clip >> packed_plan.make_measurement(scale=0.)
    logical_fit = clipping >> logical_plan.make_measurement(scale=0.)
    assert packed_fit(records) == logical_fit(records)
    assert domain.member(clipped)
    extreme = clipping([[[sys.float_info.max]*2, [sys.float_info.max]]])[0]
    assert math.isclose(math.hypot(*extreme[0]), 5.) and extreme[1] == [50.]
    calibrated = model.make_measurement(raw_domain, unit[0], loss[0], 1, loss[1])
    assert calibrated.check(1, loss[1]) and calibrated.input_domain == raw_domain
    direct = model._make_direct_measurement(raw_domain, unit[0], loss[0], 1, loss[1])
    assert direct._input_space._carrier == _Code.MOMENT_BATCH and direct.input_domain == raw_domain
    probes = [0., 1., 2.]
    context = dp.Context.compositor(records, unit, loss, domain=raw_domain, split_evenly_over=1)
    query = context.query().sklearn(model)
    resolved = query.resolve()
    assert resolved._input_space._carrier == _Code.MOMENT_ROWS
    for d in range(3):
        assert direct.map(d).delta(probes) == calibrated.map(d).delta(probes) == resolved.map(d).delta(probes)
    assert not context.current_privacy_loss() and len(context.remaining_privacy_loss()) == 1
    fitted = query.release()
    assert len(fitted.coef_) == 2 and fitted.y_bounds == model.y_bounds
    assert not model.__sklearn_is_fitted__()
    assert len(context.current_privacy_loss()) == 1 and not context.remaining_privacy_loss()
    rejected(query.release, dp.OpenDPException)

    # Compare the same intercept workload, changing only the response coordinates.
    unshifted = model.__sklearn_clone__().set_params(fit_intercept=False)
    old_domain, old_clip, old_offsets = unshifted._bounded_space(raw_domain, unit[0])
    assert old_domain.fields[-1] == (1, 100., True) and not old_offsets

    def utility(estimator, target, preprocess):
        plan = estimator._fit_plan(target, unit[0])
        candidates = {}

        def make(scale):
            measurement = preprocess >> plan.make_measurement(scale=scale)
            candidates[measurement] = scale
            return measurement

        passing = calibrate(make, 1, zloss[1])
        assert passing.check(1, zloss[1])
        return (preprocess >> plan.transformation).map(1), candidates[passing]

    old_map, old_scale = utility(model, old_domain, old_clip)
    new_map, new_scale = utility(model, domain, clipping)
    assert 0 < new_map < old_map and 0 < new_scale < old_scale
    assert model.fit(matrix, y, privacy_unit=unit, privacy_loss=loss) is model
    assert len(model.coef_) == 2 and len(model.predict(X[:2])) == 2
    previous = model.state_
    assert model.fit(matrix, y, privacy_unit=unit, privacy_loss=loss) is model
    assert model.state_ is not previous
    previous = model.state_
    rejected(lambda: model.fit(Unreadable(), domain=raw_domain, privacy_unit=unit,
                               privacy_loss=dp.loss_of(rho=0.)))
    assert model.state_ is previous
    rejected(lambda: model.fit_predict(matrix, y, privacy_unit=unit, privacy_loss=loss), NotImplementedError)

    # Exercise the real release finish on public fixtures, using the existing
    # scale-zero measurement constructor without claiming a privacy allowance.
    def public_measurement(estimator, source):
        with patch("opendp.fitting.calibrate", lambda make, *_: make(0.)):
            return estimator.make_measurement(source, unit[0], zloss[0], 1, zloss[1])

    features, response = [[-1.], [0.], [1.]], [40., 50., 60.]
    design = dict(n_features=1, clip_norm=5., max_rows=3, y_bounds=(0., 100.))
    ols = dp.LinearRegression(**design)
    source = ols._default_domain(features)
    rows_ols = list(ols._records(features, response, source))
    frozen_ols = public_measurement(ols, source)
    translated = dp.LinearRegression(**(design | {"y_bounds": (32., 132.)}))
    translated_rows = list(translated._records(features, [v+32. for v in response], source))
    target, center, _ = ols._bounded_space(source, unit[0])
    translated_target, translated_center, _ = translated._bounded_space(source, unit[0])
    assert target == translated_target and center(rows_ols) == translated_center(translated_rows)
    assert utility(ols, target, center) == utility(translated, translated_target, translated_center)
    ols.set_params(y_bounds=(-100., 0.), fit_intercept=False)
    state = frozen_ols(rows_ols)
    assert state.coef_ == ((10.,),) and state.intercept_ == (50.,)
    translated_state = public_measurement(translated, source)(translated_rows)
    assert translated_state.coef_ == state.coef_
    assert translated_state.predict([[[2.]]]) == [state.predict([[[2.]]])[0] + 32.]

    multiple = dp.LinearRegression(**(design | {"y_bounds": [(0., 100.), (-40., 0.)]}))
    multiple_source = multiple._default_domain(features)
    rejected(lambda: dp.Ridge(y_bounds=multiple.y_bounds).fit(
        Unreadable(), domain=multiple_source, privacy_unit=unit, privacy_loss=zloss))
    multiple_rows = list(multiple._records(features, zip(response, [-26., -20., -14.]), multiple_source))
    multi_state = public_measurement(multiple, multiple_source)(multiple_rows)
    assert multi_state.intercept_ == (50., -20.) and multi_state.coef_ == ((10.,), (6.,))
    assert [c["(Intercept)"] for c in multi_state.named_coefficients.values()] == [50., -20.]
    assert multi_state.predict([[[6.]]]) == [[110., 16.]]  # predictions are not clipped
    multiple._ingest_release(multi_state)
    inference_domain = dp.moments_domain([(1, 6.), (1, 100.), (1, 40.)], max_rows=3, fixed=False)
    rowwise = multiple._rowwise_transformation(inference_domain, unit[0], "predict")
    assert rowwise([[[6.], [50.], [-20.]]])[0][-1] == [110., 16.]

    shifted_features = [[x+2.] for (x,) in features]
    for standardized, expected_coef, expected_intercept, predictors in (
            (False, 20/3, 50., features), (True, 7.5, 35., shifted_features)):
        ridge = dp.Ridge(1., standardized=standardized, **design)
        ridge_state = public_measurement(ridge, source)(ridge._records(predictors, response, source))
        assert math.isclose(ridge_state.coef_[0], expected_coef)
        assert math.isclose(ridge_state.intercept_, expected_intercept)
    through_origin = dp.LinearRegression(fit_intercept=False, **design)
    origin_state = public_measurement(through_origin, source)(
        through_origin._records(shifted_features, response, source))
    assert origin_state.intercept_ == (0.,) and math.isclose(origin_state.coef_[0][0], 160/7)
    constant = dp.LinearRegression(**(design | {"y_bounds": (3., 3.)}))
    constant_state = public_measurement(constant, source)(rows_ols)
    assert constant_state.intercept_ == (3.,) and constant_state.coef_ == ((0.,),)

    # Use endpoints of the clipped public range, not the declared box or observed rows.
    wide = math.ldexp(1., 1021)
    for source_field, box, y0, offset, extent, image in (
            ((1, 10., True), (0., 100.), 8., 5., 5., 3.),
            ((1, 5., False), (7., 8.), 4., 7., 0., 0.),
            ((1, 5., False), (-8., -7.), -4., -7., 0., 0.),
            ((1, 5., False), (3., 3.), 2., 3., 0., 0.),
            ((1, 2., False), (1., math.nextafter(1., 2.)), 2., 1., math.ulp(1.), math.ulp(1.)),
            ((1, sys.float_info.max, False), (4*wide, 6*wide), 6*wide, 5*wide, wide, wide)):
        explicit = dp.moments_domain([(1, 5.), source_field], max_rows=1)
        test = dp.LinearRegression(y_bounds=box)
        target, transform, offsets = test._bounded_space(explicit, unit[0])
        assert target.fixed and target.max_rows == 1 and offsets == (offset,)
        assert target.fields[-1][1] == extent and transform.map(2) == 2
        assert transform([[[2.], [y0]]]) == [[[2.], [image]]]
    # A plain clipping operation may change data without changing the descriptors.
    explicit = dp.moments_domain([(1, 5.), (1, 5.)], max_rows=1)
    no_shift = dp.LinearRegression(fit_intercept=False, y_bounds=(-2., 5.))
    target, transform, offsets = no_shift._bounded_space(explicit, unit[0])
    assert target == explicit and not offsets and transform([[[2.], [-5.]]]) == [[[2.], [-2.]]]

    try:
        import pandas as pd
        from sklearn.base import clone
    except ImportError:
        pd = None
    if pd is not None:
        frame = pd.DataFrame({"y": [2., 3., 1.], "x2": [1., 2., -1.], "x1": [0., 1., 2.]})
        config = dp.LinearModel("y ~ x1 * x2", bounds={"x1": 2., "x2": 3., "y": 10.}, max_rows=10_000)
        assert config.fit(frame, privacy_unit=unit, privacy_loss=loss) is config
        assert len(config.coef_) == 3 and math.isfinite(config.intercept_)
        assert len(config.predict(frame[["x2", "x1"]])) == 3
        copy = clone(config)
        assert copy.get_params() == config.get_params() and not copy.__sklearn_is_fitted__()
        copy.bounds["x1"] = 7.
        assert config.bounds["x1"] == 2.

    fixed = dp.moments_domain([(2, 5.), (1, 5.)], max_rows=2)
    rows = [[[1., 2.], [3.]], [[0., 1.], [1.]]]
    rejected(lambda: dp.Ridge().fit(Unreadable(), privacy_unit=unit, privacy_loss=zloss, domain=fixed))
    rejected(lambda: dp.Ridge(alpha=-1.).fit(Unreadable(), privacy_unit=dp.unit_of(changes=1),
                                             privacy_loss=zloss, domain=fixed))
    prototype = dp.PCA(1)
    assert hasattr(prototype, "fit_transform") and not hasattr(prototype, "fit_predict")
    assert hasattr(dp.Ridge(), "fit_predict") and not hasattr(dp.Ridge(), "fit_transform")
    frozen = prototype.make_measurement(fixed, unit[0], zloss[0], 2, zloss[1])
    prototype.set_params(n_components=2)
    assert frozen.check(2, zloss[1]) and len(frozen(rows).components_) == 1
    assert prototype.fit(rows, domain=fixed, privacy_unit=dp.unit_of(changes=1), privacy_loss=zloss) is prototype
    assert len(prototype.components_) == 2 and len(prototype.transform(X[:1])[0]) == 2
    transformed = prototype._rowwise_transformation(fixed, unit[0], "transform")(rows)
    assert [row[1] for row in transformed] == [row[1] for row in rows]
    assert [row[0] for row in transformed] == prototype.transform([row[0] for row in rows])

    # A grouped calendar pack has a 2*d stability map and a fixed-size
    # output. Calibrating at the untransformed distance would fail here.
    calendar = dp.moment_calendar_domain([(1, 5.), (1, 5.)], slots=1, groups=2, max_rows=4)
    calendar_rows = [(0, (0, [[1.], [3.]])), (1, (0, [[2.], [1.]]))]
    pack = dp.t.make_calendar_pack(calendar, unit[0])
    assert pack.map(1) == 2 and pack.output_domain.fixed
    context = dp.Context.compositor(calendar_rows, unit, loss, domain=calendar, split_evenly_over=3)
    prototype = dp.LinearRegression(y_bounds=(0., 100.))
    transform_query = context.query() >> pack
    assert transform_query.resolve(allow_transformations=True) is pack
    rejected(transform_query.resolve)
    query = transform_query.sklearn(prototype)
    assert query.resolve() is query._chain
    assert query.param() == getattr(query._chain, "param", None)
    allowance = context.remaining_privacy_loss()[0]
    logical = prototype.make_measurement(pack.output_domain, unit[0], loss[0], pack.map(1), allowance)
    packed = prototype._make_direct_measurement(pack.output_domain, unit[0], loss[0], pack.map(1), allowance)
    assert logical._input_space._carrier == _Code.MOMENT_ROWS
    assert packed._input_space._carrier == _Code.MOMENT_BATCH
    rejected(lambda: pack >> packed, dp.OpenDPException)
    assert query.resolve().check(1, allowance)
    for d in range(3):
        expected = logical.map(pack.map(d)).delta(probes)
        assert packed.map(pack.map(d)).delta(probes) == query.resolve().map(d).delta(probes) == expected
    assert not context.current_privacy_loss() and len(context.remaining_privacy_loss()) == 3
    # Resolution and parameter inspection do not consume a query allocation.
    prototype.set_params(fit_intercept=False, y_bounds=None)
    first, second = query.release(), query.release()
    assert len(context.current_privacy_loss()) == 2 and len(context.remaining_privacy_loss()) == 1
    assert first is not second and first.state_ is not second.state_
    assert not prototype.__sklearn_is_fitted__() and first.fit_intercept and second.fit_intercept
    assert first.y_bounds == second.y_bounds == (0., 100.)

    inference = (context.query() >> pack).sklearn(first, method="predict")
    rejected(inference.release)
    check_rows = pack(calendar_rows)
    rowwise = first._rowwise_transformation(pack.output_domain, unit[0], "predict")
    calculated = rowwise(check_rows)
    assert [row[:-1] for row in calculated] == check_rows
    assert [row[-1][0] for row in calculated] == first.predict([row[0] for row in check_rows])
    assert first.rowwise_output_domain(pack.output_domain, method="predict") == rowwise.output_domain
    assert rowwise.output_domain.member(calculated) and rowwise.map(2) == 2
    count = dp.t.make_moments(*inference.output_space, requests=[{"blocks": [(1., [])]}])
    protected = count >> dp.m.then_gaussian(scale=100.)
    assert len((inference >> protected).release()) == 1
    rejected(query.release)
    huge = dp.Ridge()
    huge._ingest_release(replace(compile_fit(fixed, models=[huge], response=1)
                                 .make_measurement(scale=0.)(rows)[0],
                                 coef_=(sys.float_info.max, 0.)))
    rejected(lambda: huge.rowwise_output_domain(fixed, method="predict"))

    class FailedIngest(dp.StandardScaler):
        def _ingest_release(self, state):
            raise RuntimeError("released state could not be installed")

    context = dp.Context.compositor(rows, dp.unit_of(changes=1), zloss, domain=fixed, split_evenly_over=1)
    failed = context.query().sklearn(FailedIngest())
    rejected(failed.release, RuntimeError)
    assert len(context.current_privacy_loss()) == 1 and not context.remaining_privacy_loss()
    rejected(failed.release, dp.OpenDPException)


test_estimator_api()

# Zero-extended temporal IV with two lags, one instrument per lag,
# and no intercept. Each trajectory is one privacy unit. Missing
# times remain zero, not an expanded complete-case regression.
iv_calendar = dp.moment_calendar_domain([(1, 1.)]*3, slots=3, max_rows=2)
iv_pack = (iv_calendar, dp.symmetric_distance()) >> dp.t.then_calendar_pack()
# The fields at each slot are X, instrument, target.
# Z'X and Z'y are oriented products of the lagged/current fields.
eye = [tuple(int(i == j) for i in range(9)) for j in range(9)]
pairs = [[(1,0),(4,3)], [(4,0)], [(1,3)], [(1,0)], [(1,5),(4,8)], [(1,8)]]
iv_modes = [[(1,eye[i],eye[j]) for i,j in ps] +
            [(0,eye[0])]*(2-len(ps)) for ps in pairs]
iv = iv_pack >> dp.t.then_moments(requests=[{
    "fields": tuple(range(9)), "partition": 4, "modes": iv_modes,
}])
iv_units = [
    [(0,[[1.],[1.],[0.]]), (1,[[0.],[0.],[.5]]), (2,[[0.],[0.],[.25]])],
    [(1,[[1.],[1.],[0.]]), (2,[[0.],[0.],[.5]])],
]
iv_stats = iv(iv_units)
assert iv_stats == [2.,0.,0.,1.,1.,.25]
# Centering and lagged products use one calendar workload, not a
# separate measurement. Occupied counts differ across units.
joint_iv = dp.t.make_moments(
    iv_calendar, dp.symmetric_distance(),
    requests=[{"centered": 0}, {"blocks": [(1., (0, 5))]}],
)
# Within: 2/3 + 1/2; between: 1/3 + 1/2.
joint_stats = joint_iv(iv_units)
assert math.isclose(joint_stats[0], 7/6)
assert math.isclose(joint_stats[1], 5/6)
assert joint_stats[2] == .5
assert joint_iv.map(1) < Fraction(4)
# Joint centered X and instrument moments include their covariance.
cross = dp.t.make_moments(iv_calendar, dp.symmetric_distance(),
    requests=[{"centered": (0, 1)}])
cross_stats = cross(iv_units)
assert len(cross_stats) == 8
assert all(math.isclose(x, 7/6) for x in cross_stats[:4])
assert all(math.isclose(x, 5/6) for x in cross_stats[4:])
assert cross.map(1) < Fraction(601, 100)
# The direct lag kernel retains the same estimand and count bound as
# the expanded aligned-product workload without its polynomial terms.
direct_lag = dp.t.make_moments(iv_calendar, dp.symmetric_distance(),
    requests=[{"lag": (0, 2, 1)}])
expanded_lag = iv_pack >> dp.t.then_moments(
    requests=[{"groups": [(1, [(1., (0, 5)), (1., (3, 8))])]}])
assert direct_lag(iv_units) == expanded_lag(iv_units) == [1.]
assert direct_lag.map(1) < Fraction(201, 100)

# Signed lag aliases share a single rectangular physical matrix, including
# its noise. The logical transpose must also transpose contrast coefficients.
alias_calendar = dp.moment_calendar_domain([(2, 4.), (3, 8.)], slots=2, max_rows=1)
forward = {"lag": (0, 1, 1)}
reverse = {"lag": (1, 0, -1)}
single, _ = _compile_moment_views(alias_calendar, dp.symmetric_distance(),
    consumers={"forward": [forward]})
aliased, lag_views = dp.t.compile_moment_views(alias_calendar, dp.symmetric_distance(),
    consumers={"forward": [forward], "reverse": [reverse]})
alias_data = [[(0, [[1., 2.], [0., 0., 0.]]),
               (1, [[0., 0.], [3., 4., 5.]])]]
encoded = aliased(alias_data)
assert encoded == single(alias_data) == [3., 4., 5., 6., 8., 10.]
assert aliased.output_domain.size == 6 and aliased.map(1) == single.map(1)
assert lag_views["reverse"](encoded) == [3., 6., 4., 8., 5., 10.]
assert lag_views["reverse"].adjoint([1, 2, 3, 4, 5, 6]) == [1, 3, 5, 2, 4, 6]
# The original signed logical request is independent of the canonical
# physical request. A host axis error must not become a different estimand.
from unittest.mock import patch
from opendp import _backend
original_request = _backend._moment_request_args
def wrong_lag_axis(request):
    left, right, lag = request["lag"]
    return original_request({"lag": (right, left, lag)})
with patch.object(_backend, "_moment_request_args", wrong_lag_axis):
    try:
        _compile_moment_views(alias_calendar, dp.symmetric_distance(),
            consumers={"forward": [forward], "reverse": [reverse]})
    except dp.OpenDPException as exc:
        assert exc.variant == "FFI"
    else:
        raise AssertionError("incorrect physical lag orientation accepted")

# Total scatter on exactly the occupied support is a linear view of the
# joint centered release, including its covariance, not a third noisy block.
centered = {"centered": 0}
total = {"centered": [0], "view": "total"}
centered_only, _ = _compile_moment_views(alias_calendar, dp.symmetric_distance(),
    consumers={"centered": [centered]})
shared_centered, cv = _compile_moment_views(alias_calendar, dp.symmetric_distance(),
    consumers={"total": [total], "centered": [centered]})
assert shared_centered.output_domain.size == centered_only.output_domain.size == 6
assert shared_centered.map(1) == centered_only.map(1)
off = Fraction(math.nextafter(math.sqrt(2.), 0.))
encoded = shared_centered(alias_data)
assert cv["total"](encoded) == [1., 2., 2., 4.]
assert cv["centered"](encoded) == [.5, 1., 1., 2.]*2
assert cv["total"].adjoint([1, 2, 3, 4]) == [1, 5/off, 4]*2
assert cv["centered"].adjoint(range(1, 9)) == [1, 5/off, 4, 5, 13/off, 8]
# The sum of two finite encoded off-diagonals can overflow before
# division by the compact scale, even when the decoded result is finite.
large = float.fromhex("0x1.fffffffffffffp1023") * .6
synthetic = [0., large, 0., 0., large, 0.]
ideal = [0, 2*Fraction(large)/off, 2*Fraction(large)/off, 0]
decoded = cv["total"](synthetic)
assert cv["total"].exact(synthetic) == ideal
assert decoded == list(map(float, ideal))
assert all(abs(Fraction(v)-q) <= e for v,q,e in
           zip(decoded, ideal, cv["total"].rounding_error_bounds(synthetic), strict=True))

# A local row toggle touches at most two lag products, even for long calendars.
long_calendar = dp.moment_calendar_domain([(1, 1.)], slots=32, groups=2, max_rows=64)
local_lag = dp.t.make_moments(long_calendar, dp.symmetric_distance(),
    requests=[{"lag": (0, 0, 1)}])
local_rows = [(0, (0, [[1.]])), (0, (1, [[1.]])), (0, (2, [[1.]]))]
assert local_lag(local_rows) == [2.]
assert local_lag(local_rows + [(0, (1, [[-1.]]))]) == [0.]
assert local_lag.map(1) < Fraction(201, 100)

# A large public span spends a small numerical allowance on both the
# within-calendar contraction and the outer sum. Calibrate without rows.
large_calendar = dp.moment_calendar_domain([(1, 1.)], slots=1_000_001, groups=100,
                                           max_rows=100_000_100)
large_lag = dp.t.make_moments(large_calendar, dp.symmetric_distance(),
    requests=[{"lag": (0, 0, 1)}])
assert large_lag.map(1) - large_lag.map(0) == 2
assert 0 < large_lag.map(0) < Fraction(1, 500_000)

# Zero lag is a single incident cross-product, including duplicate suppression.
lag_zero = dp.t.make_moments(long_calendar, dp.symmetric_distance(),
    requests=[{"lag": (0, 0, 0)}])
assert lag_zero(local_rows) == [3.]
assert lag_zero(local_rows + [(0, (1, [[-1.]]))]) == [2.]
assert lag_zero.map(1) < Fraction(101, 100)

# Centered scatter also has a length-independent row-edit map, including
# when an inserted duplicate suppresses a previously occupied slot.
local_centered = dp.t.make_moments(long_calendar, dp.symmetric_distance(),
    requests=[{"centered": 0}])
center_rows = [(0, (0, [[-1.]])), (0, (1, [[1.]])), (0, (2, [[1.]]))]
assert all(math.isclose(x, y) for x, y in zip(local_centered(center_rows), [8/3, 1/3], strict=True))
assert local_centered(center_rows + [(0, (0, [[1.]]))]) == [0., 2.]
assert local_centered.map(1) < Fraction(501, 100)

# With one public slot only the between Gram changes on an occupied toggle.
single_slot = dp.moment_calendar_domain([(1, 1.)], slots=1, groups=2, max_rows=2)
single_center = dp.t.make_moments(single_slot, dp.symmetric_distance(), requests=[{"centered": 0}])
assert single_center([(0, (0, [[1.]]))]) == [0., 1.]
assert single_center.map(1) < Fraction(101, 100)

# Compact centered scatter retains the joint row-edit certificate and
# emits one representative per symmetric pair with public scaling.
compact_domain = dp.moment_calendar_domain([(2, 3.)], slots=32, groups=2, max_rows=64)
full_centered = dp.t.make_moments(compact_domain, dp.symmetric_distance(),
    requests=[{"centered": 0}])
off = math.nextafter(math.sqrt(2.), 0.)
compact_centered = dp.t.make_moments(compact_domain, dp.symmetric_distance(),
    requests=[{"centered": 0, "off_scale": off}])
compact_data = [(0, (0, [[1., 2.]])), (0, (1, [[-1., 0.]]))]
assert full_centered(compact_data) == [2., 2., 2., 2., 0., 0., 0., 2.]
assert compact_centered(compact_data) == [2., 2.*off, 2., 0., 0., 2.]
assert compact_centered.output_domain.size == 6
assert compact_centered.map(1) < Fraction(451, 10)
try:
    dp.t.make_moments(compact_domain, dp.symmetric_distance(),
        requests=[{"centered": 0, "off_scale": 0.}])
except dp.OpenDPException:
    pass
else:
    raise AssertionError("zero legacy off-diagonal scale was accepted")

# Select a single mode or allocate precision unequally on the same joint statistic.
within_only = dp.t.make_moments(compact_domain, dp.symmetric_distance(),
    requests=[{"centered": 0, "scales": ((1., off), (0., 0.))}])
assert within_only(compact_data) == [2., 2.*off, 2.]
assert within_only.output_domain.size == 3
assert within_only.map(1) < Fraction(361, 10)
weighted_center = dp.t.make_moments(compact_domain, dp.symmetric_distance(),
    requests=[{"centered": 0, "scales": ((1., off), (2., 2.*off))}])
assert weighted_center(compact_data) == [2., 2.*off, 2., 0., 0., 4.]
assert weighted_center.map(1) < 65

# Logical consumers select a mode without paying for or disclosing the other.
within = {"centered": 0, "view": "within"}
between = {"centered": 0, "view": "between"}
selected, sv = _compile_moment_views(compact_domain, dp.symmetric_distance(),
    consumers={"within": [within]})
assert selected(compact_data) == within_only(compact_data)
assert selected.map(1) == within_only.map(1)
assert sv["within"](selected(compact_data)) == [2., 2., 2., 2.]
shared, sv = _compile_moment_views(compact_domain, dp.symmetric_distance(),
    consumers={"within": [within], "between": [between], "total": [total]})
assert shared(compact_data) == compact_centered(compact_data)
assert shared.map(1) == compact_centered.map(1)
assert sv["between"](shared(compact_data)) == [0., 0., 0., 2.]
assert sv["between"].adjoint([1, 2, 3, 4]) == [0, 0, 0, 1, 5/Fraction(off), 4]

# The same native checker handles lag/scatter aliases on legacy calendars,
# without changing a literal request's explicit precision encoding.
literal = {"centered": 0, "scales": ((2., 2.*off), (0., 0.))}
legacy, lv = _compile_moment_views(alias_calendar, dp.symmetric_distance(), consumers={
    "reverse": [reverse], "scatter": [centered], "literal": [literal],
})
z = legacy(alias_data)
assert lv["reverse"](z) == [3., 6., 4., 8., 5., 10.]
assert lv["scatter"](z) == [.5, 1., 1., 2.]*2
assert lv["literal"](z) == dp.t.make_moments(alias_calendar, dp.symmetric_distance(),
                                             requests=[literal])(alias_data)


def reconstruct_iv(stats):
    a,b,c,d,u,v = stats
    det = a*d-b*c
    return ((d*u-b*v)/det, (a*v-c*u)/det) if abs(det) >= .25 else (0.,0.)
assert reconstruct_iv(iv_stats) == (.5,.25)
iv_scale = math.nextafter(float(iv.map(1)), math.inf)
iv_measurement = iv >> dp.m.then_gaussian(scale=iv_scale)
assert iv_measurement.map(1).allows_zcdp(.5)
assert all(map(math.isfinite, iv_measurement.postprocess(reconstruct_iv)(iv_units)))

# Couple two scalar scatter modes at a specified public precision.
# The trace budget is per complete calendar/person, not per raw row edit.
coupled_domain = dp.moment_calendar_domain([(1, 1.)], slots=2, max_rows=1)
coupled_data = [[(0, [[1.]]), (1, [[-.5]])]]
s = math.nextafter(math.sqrt(3.)/2, 0.)
t = .5
separate = dp.t.make_moments(coupled_domain, dp.symmetric_distance(),
    requests=[{"centered": 0}])
coupled = dp.t.make_moments(coupled_domain, dp.symmetric_distance(),
    requests=[{"centered": 0, "coupled": (s,t)}])
w, b = separate(coupled_data)
e0, e1 = coupled(coupled_data)
assert (w, b) == (1.125, .125)
assert math.isclose(e0/s, w+b) and math.isclose(e1/t, w-b)
assert coupled.output_domain.size == 2 and 2 <= coupled.map(1) < Fraction(201,100)
assert 2 <= separate.map(1) < Fraction(201,100)
# Exact decoder coefficients and ideal contrast variances use the actual
# binary64 scales. Equal weights on the three variances preserve their sum
# up to the dyadic approximation; the worst variance falls.
a, c = 1/(2*Fraction(s)), 1/(2*Fraction(t))
variance = (a*a+c*c, a*a+c*c, 4*a*a)
assert 1 < variance[0] < Fraction(667,500) and max(variance) < Fraction(667,500)
assert 4 <= sum(variance) < Fraction(4001,1000)
assert max(variance)*coupled.map(1)**2 < 2*separate.map(1)**2
for bad in [(1., .5), (s, 0.)]:
    try:
        dp.t.make_moments(coupled_domain, dp.symmetric_distance(),
            requests=[{"centered": 0, "coupled": bad}])
    except dp.OpenDPException:
        pass
    else:
        raise AssertionError("invalid coupled precision accepted")

# Both exact and rounded precision fusion use the actual encoded scale.
# The logical adjoint describes the ideal covariance of that experiment.
a = {"blocks": [(3., (0,)), (1., (1,))]}
b = {"blocks": [(-4., (0,)), (1., (1,))]}
fused, fv = dp.t.compile_moment_views(domain, dp.symmetric_distance(),
    consumers={"a": [a], "b": [b]})
encoded = fused([[[.5], [-1.]]])
assert encoded[0] == 2.5 and -1.415 < encoded[1] < -1.414
assert fv["a"](encoded) == [1.5, -1.]
assert fv["b"](encoded) == [-2., -1.]
assert fv["a"].adjoint([1, 0]) == [Fraction(3, 5), 0]
assert fv["b"].adjoint([1, 0]) == [Fraction(-4, 5), 0]
assert fv["a"].adjoint([0, 1]) == [0, -1 / Fraction(encoded[1])]
assert fv["a"].adjoint([0, 1]) == fv["b"].adjoint([0, 1])
assert fused.output_domain.size == 2
assert fused.map(1) < Fraction(521, 100)
for scale, radius, width in ((float.fromhex("0x1.fffffffffffffp1023"), 2.**-600, 2),
                             (float.fromhex("0x0.0000000000001p-1022"), 1., 1)):
    extreme = dp.moments_domain([(1, radius)], max_rows=1, fixed=False)
    tx, extreme_views = dp.t.compile_moment_views(extreme, dp.symmetric_distance(), consumers={
        "positive": [{"blocks": [(scale, [0])]}], "negative": [{"blocks": [(-scale, [0])]}],
    })
    z = tx([[[radius]]])
    assert tx.output_domain.size == width
    assert extreme_views["positive"](z) == [scale*radius]
    assert extreme_views["negative"](z) == [-scale*radius]

# The omitted between-unit mode completes the energy certificate without
# appearing in the release or being charged as a separate transformation.
selected = dp.t.make_moments(domain, dp.symmetric_distance(),
    requests=[requests[0], {**requests[1], "selected": [0]}, *requests[2:]])
assert selected([[[1.], [-1.]]]) == [1., 4., -1., 1.]
assert selected([[[1.], [1.]]]) == [1., 0., 1., 1.]
assert selected.map(1) <= joint.map(1)
# An incomplete scatter family need not supply an unused completion.
# Only the first slot contributes to the matrix trace bound.
partial = dp.t.make_moments(domain, dp.symmetric_distance(), requests=[
    {"fields": (0, 1), "modes": [[(1, (1, 0))]], "partition": 1}])
assert partial([[[.5], [-1.]]]) == [.25]
assert partial.map(1) < Fraction(101, 100)

# A scatter and oriented lag share one factored workload. Distinct
# left/right factors must not accidentally symmetrize the cross-product.
domain = dp.moments_domain([(2, 1.), (2, 1.)], max_rows=1, fixed=False)
joint_lag = dp.t.make_moments(domain, dp.symmetric_distance(), requests=[{
    "fields": (0, 1), "partition": 2,
    "modes": [[(1, (1, 0))], [(1, (1, 0), (0, 1))]],
}])
assert joint_lag([[[1., 0.], [0., 1.]]]) == [1., 0., 0., 0., 0., 1., 0., 0.]
assert joint_lag.map(1) < Fraction(201, 100)
# On a fixed roster a replacement (distance two) uses the PSD part
# without paying the general bilinear factor for its entire trace budget.
fixed = dp.moments_domain([(2, 1.), (2, 1.)], max_rows=1)
joint_fixed = dp.t.make_moments(fixed, dp.symmetric_distance(), requests=[{
    "fields": (0, 1), "partition": 2,
    "modes": [[(1, (1, 0))], [(1, (1, 0), (0, 1))]],
}])
assert joint_fixed.map(2) < Fraction(317, 100)
# A VAR(1) experiment requests lag-zero scatter and oriented lag-one
# covariance together. Their mode caps are 3 and 2, while the shared
# trace cap is 5; the direct sum of squared caps is strictly better.
var_domain = dp.moments_domain([(2, 1.)]*3, max_rows=1, fixed=False)
eye = [(1,0,0), (0,1,0), (0,0,1)]
var_request = {"fields": (0,1,2), "partition": 2, "modes": [
    [(1, e) for e in eye],
    [(1, eye[0], eye[1]), (1, eye[1], eye[2]), (0, eye[2])],
]}
var = dp.t.make_moments(var_domain, dp.symmetric_distance(), requests=[var_request])
assert var([[[1.,0.], [0.,1.], [1.,0.]]]) == [2.,0.,0.,1.,0.,1.,1.,0.]
assert var.map(1) < Fraction(361, 100)
# Shared public random-effects design: normalized intercept and slope
# contrasts, their oriented cross moment, and a rank-two residual mode.
# The latter needs two factors while the first three need only one.
half = Fraction(1, 2)
u = (half, half, half, half)
v = (-half, -half, half, half)
r1 = (half, -half, 0, 0)
r2 = (0, 0, half, -half)
slope_domain = dp.moments_domain([(1, 1.)]*4, max_rows=1, fixed=False)
slope = dp.t.make_moments(slope_domain, dp.symmetric_distance(), requests=[{
    "fields": (0, 1, 2, 3), "partition": Fraction(3, 2),
    "modes": [[(1, u)], [(1, v)], [(1, u, v)], [(2, r1), (2, r2)]],
}])
assert slope([[[1.], [1.], [1.], [-1.]]]) == [1., 1., -1., 2.]
assert slope.map(1) < Fraction(601, 100)

# Correlated random effects share the trace of the two distinct
# channels, including the cross block. Compose through the same
# physical request and public linear view used by other consumers.
channel_request = {
    "fields": (0, 1, 2, 3), "channels": [(u,), (v,)], "weights": [1],
    "partition": 1, "selected": [(0, 0), (0, 1), (1, 1)],
}
channel, views = _compile_moment_views(slope_domain, dp.symmetric_distance(),
                                      consumers={"fit": [channel_request]})
out = channel([[[1.], [1.], [1.], [-1.]]])
assert views["fit"](out) == [1., -1., 1.]
assert channel.map(1) < Fraction(401, 100)
assert channel.map(2) < Fraction(801, 100)

# Different channel selections share one physical Gram. In particular,
# an oriented cross block and its transpose must not receive independent
# noise. Use two features to distinguish a transpose from an identity.
channel_domain = dp.moments_domain([(2, 1.)]*4, max_rows=1, fixed=False)
channel_base = {k: val for k, val in channel_request.items() if k != "selected"}
cross_views = {"forward": [{**channel_base, "selected": [(0, 1)]}],
               "reverse": [{**channel_base, "selected": [(1, 0)]}],
               "full": [channel_base]}
shared, views = _compile_moment_views(channel_domain, dp.symmetric_distance(),
                                      consumers=cross_views)
channel_data = [[[1., 0.], [1., 0.], [0., 1.], [0., 1.]]]
out = shared(channel_data)
assert shared.output_domain.size == 10
assert views["forward"](out) == [-1., 1., -1., 1.]
assert views["reverse"](out) == [-1., -1., 1., 1.]
assert views["full"](out) == [1., 1., 1., 1., -1., 1., -1., 1.,
                              -1., -1., 1., 1., 1., -1., -1., 1.]
assert views["reverse"].adjoint([0, 1, 0, 0]) == views["forward"].adjoint([0, 0, 1, 0])
# Both orientations and within-channel symmetric entries share one noise
# coordinate; its decoded variance is half that of a diagonal entry.
diag = views["full"].adjoint([1] + [0]*15)
offdiag = views["full"].adjoint([0, 1] + [0]*14)
assert offdiag == views["full"].adjoint([0, 0, 1] + [0]*13)
assert sum(v*v for v in offdiag) < Fraction(501, 1000)*sum(v*v for v in diag)
assert sum(v*v for v in views["forward"].adjoint([1, 0, 0, 0])) == sum(v*v for v in offdiag)
assert shared.map(1) < Fraction(401, 100)
# Consumer order and repetition do not change the experiment.
reordered, repeated_views = _compile_moment_views(
    channel_domain, dp.symmetric_distance(), consumers={
        "full": cross_views["full"], "reverse": cross_views["reverse"],
        "twice": cross_views["forward"] * 2})
assert reordered(channel_data) == out and reordered.output_domain.size == shared.output_domain.size
assert reordered.map(1) == shared.map(1) and reordered.map(2) == shared.map(2)
assert repeated_views["twice"](out) == views["forward"](out) * 2
assert repeated_views["twice"].adjoint([1, 0, 0, 0] * 2) == [
    2*v for v in views["forward"].adjoint([1, 0, 0, 0])]
count = {"blocks": [(1., ())]}
mixed, mixed_views = _compile_moment_views(channel_domain, dp.symmetric_distance(),
    consumers={"cross_and_count": [cross_views["reverse"][0], count], "full": cross_views["full"]})
assert mixed(channel_data) == [1.] + out
assert mixed_views["cross_and_count"](mixed(channel_data)) == views["reverse"](out) + [1.]
assert mixed_views["cross_and_count"].adjoint([1, 0, 0, 0, 2]) == [
    2] + views["reverse"].adjoint([1, 0, 0, 0])
# The explicit sparse proposal boundary still checks channel orientation
# and coefficients against both actual workloads before accessing rows.
from opendp._backend import _compile_sparse_row_moment_views
for bad in ([(0, 1), (1, 1), (2, 1), (3, 1)],
            [(0, 2), (2, 1), (1, 1), (3, 1)]):
    try:
        _compile_sparse_row_moment_views(
            channel_domain, dp.symmetric_distance(), physical=cross_views["forward"],
            consumers={"reverse": [(cross_views["reverse"][0], [[entry] for entry in bad])]})
    except dp.OpenDPException as exc:
        assert exc.variant == "FFI"
    else:
        raise AssertionError("invalid channel moment view accepted")

# A proposed sparse quotient is checked against the original polynomial
# workload. Two coupled coordinates reconstruct three distinct consumers
# and the identically zero polynomial, with a non-dyadic decoder coefficient.
sparse_domain = dp.moments_domain([(1, 1.), (1, 1.)], max_rows=2, fixed=False)
xx, yy = [(0, 0)]*2, [(1, 0)]*2
physical = [{"coordinates": [[(3., xx), (3., yy)], [(1., xx), (-1., yy)]]}]
original = {"coordinates": [[(1., xx)], [(1., yy)], [(1., xx), (2., yy)],
                             [(1., xx), (-1., xx)]]}
rows = [[(0, Fraction(1, 6)), (1, Fraction(1, 2))],
        [(0, Fraction(1, 6)), (1, Fraction(-1, 2))],
        [(0, Fraction(1, 2)), (1, Fraction(-1, 2))], []]
sparse, sparse_views = _compile_sparse_row_moment_views(
    sparse_domain, dp.symmetric_distance(), physical=physical,
    consumers={"logical": [(original, rows)],
               "scaled": [({"coordinates": [[(3., xx)]]},
                           [[(0, Fraction(1, 2)), (1, Fraction(3, 2))]])]})
data = [[[1.], [.5]], [[.5], [0.]]]
z = sparse(data)
reference = dp.t.make_moments(sparse_domain, dp.symmetric_distance(), requests=[original])
view = sparse_views["logical"]
assert sparse.output_domain.size == 2 and z == [4.5, 1.]
assert view(z) == reference(data) == [1.25, .25, 1.75, 0.]
assert view.adjoint([1, 2, 3, 4]) == [2, -2]
assert sum(x*y for x, y in zip(view.adjoint([1, 2, 3, 4]), z)) == 7.
# A sparse decoder rounds only the final exact rational, even near
# underflow. Its certified error depends on the actual finite release.
for noisy in ([1., 1.], [float.fromhex("0x1.fffffffffffffp1023")]*2,
              [float.fromhex("0x0.0000000000001p-1022"), 0.]):
    ideal = view.exact(noisy)
    decoded = view(noisy)
    assert all(abs(Fraction(v)-q) <= e for v, q, e in
               zip(decoded, ideal, view.rounding_error_bounds(noisy), strict=True))
    assert decoded == list(map(float, ideal))
assert view.exact([1., 1.]) == [Fraction(2, 3), Fraction(-1, 3), 0, 0]
assert sparse_views["scaled"](z) == [3.75]
for bad_release in ([float("inf"), 0.], [float.fromhex("0x1.fffffffffffffp1023")]*2):
    try:
        sparse_views["scaled"](bad_release)
    except dp.OpenDPException as exc:
        assert exc.variant == "FFI"
    else:
        raise AssertionError("nonfinite input or overflowing decoded moment accepted")
for bad in ([[(0, Fraction(1, 6)), (1, Fraction(-1, 2))], *rows[1:]],
            [[(2, Fraction(1, 6)), (1, Fraction(1, 2))], *rows[1:]]):
    try:
        _compile_sparse_row_moment_views(sparse_domain, dp.symmetric_distance(),
            physical=physical, consumers={"logical": [(original, bad)]})
    except dp.OpenDPException as exc:
        assert exc.variant == "FFI"
    else:
        raise AssertionError("invalid sparse moment reconstruction accepted")

# Bind ordinary and vector consumers to a certified workload with
# half-scaled coordinates for the intercept-only fit and the full Gram.
def check_bound_fit_overflow():
    from unittest import TestCase
    from opendp.fitting import PCA, StandardScaler, bind_fit

    domain = dp.moments_domain([(2, 3.), (1, 5.), (1, 5.)], max_rows=2, fixed=True)
    columns = {'x': (0, 0), 'y': 1, 'u': 2}
    x, v, y, u = [[ref] for ref in ((0, 0), (0, 1), (1, 0), (2, 0))]
    terms = [x, y, u, x+x, x+y, v, v+v, x+v]
    halved = (2, 7)

    def coordinates(coefficients):
        return {'coordinates': [[(q, t)] for q, t in zip(coefficients, terms, strict=True)]}

    workload, _ = _compile_sparse_row_moment_views(domain, dp.symmetric_distance(),
        physical=[coordinates([.5 if i in halved else 1. for i in range(len(terms))])],
        consumers={'logical': [(coordinates([1.]*len(terms)),
            [[(i, Fraction(2 if i in halved else 1))] for i in range(len(terms))])]})
    mean, linear = [dp.LinearModel(formula, columns=columns) for formula in ('u ~ 1', 'y ~ x')]
    plan = bind_fit(workload, models=[PCA(1), StandardScaler(), mean, linear])
    data = [[[-1., 0.], [1.], [2.]], [[1., 2.], [5.], [4.]]]
    draw = workload(data)
    states, clean = plan.make_measurement(scale=0., retain_moments=True)(data)
    assert states == plan.fit_from_moments(clean)
    assert all(s is not None for s in states) and states[-1].coef_ == ((2.,),)
    for i in halved:
        draw[i] = float.fromhex('0x1.fffffffffffffp+1023')
    release = plan.moments_from_release(draw)
    assert sum(map(math.isnan, release.statistics)) == 2
    assert plan.fit_from_moments(release) == (None, states[1], None, states[3])
    # The same failure stays local in a vector-only bound plan.
    vectors = bind_fit(workload, models=[PCA(1), StandardScaler()])
    assert vectors.fit_from_moments(vectors.moments_from_release(draw)) == (None, states[1])
    target = linear.plan(domain)
    projected = target.project_moments(release)
    assert projected.statistics == target.project_moments(clean).statistics
    assert projected.noise.shares_draw(release.noise)
    assert target.fit_from_moments(projected) == target.fit_from_moments(release) == (states[-1],)
    with TestCase().assertRaises(dp.OpenDPException):
        mean.plan(domain).project_moments(release)
    draw[2] = math.inf
    with TestCase().assertRaises(dp.OpenDPException):
        plan.moments_from_release(draw)


check_bound_fit_overflow()


def check_formula_fit_availability():
    from unittest import TestCase
    from opendp.fitting import compile_fit

    domain = dp.moments_domain({'x': 2., 'y': 5., 'w': 1.}, max_rows=3, fixed=True,
                               nonnegative=('w',))
    weighted = dp.LinearModel('y ~ x', weight='w')
    plain = dp.LinearModel('y ~ x')
    zero_weights = [[[-1.], [1.], [0.]], [[0.], [3.], [0.]], [[1.], [5.], [0.]]]
    single = weighted.plan(domain)
    (failed,), retained = single.make_measurement(scale=0., retain_moments=True)(zero_weights)
    moments = single.make_moment_measurement(scale=0.)(zero_weights)
    assert failed is None and retained.statistics == moments.statistics and retained.noise.scale_source == 'measurement'
    assert retained.summary.mass == 0.
    with TestCase().assertRaises(dp.OpenDPException):
        single.make_measurement(scale=0.)(zero_weights)
    estimator = dp.LinearModel('y ~ x', weight='w', retain_moments=True)
    estimator._ingest_release((failed, retained))
    assert estimator.state_ is None and estimator.moments_ is retained

    for models in ([weighted, plain], [weighted, weighted]):
        plan = compile_fit(domain, models=models)
        fit, retained = plan.make_measurement(scale=0., retain_moments=True)(zero_weights)
        assert fit == plan.fit_from_moments(retained) and fit[0] is None
        assert fit == plan.make_measurement(scale=0.)(zero_weights)
        visible = weighted.plan(domain).project_moments(retained)
        assert visible.summary.mass == 0. and visible.noise.shares_draw(retained.noise)
        if models[1] is plain:
            assert fit[1].coef_ == ((2.,),)
        else:
            assert fit[1] is None
        fitted = plan.make_measurement(scale=100., retain_moments=True)
        moments = plan.make_moment_measurement(scale=100.)
        for k in range(3):
            assert fitted.map(k).delta([0., 1., 2.]) == moments.map(k).delta([0., 1., 2.])


check_formula_fit_availability()


def check_penalty_path_availability():
    from unittest import TestCase

    bounds = {'x': 1., 'y': 2.}
    row = [[1.], [2.]]
    for grouped in (False, True):
        domain = (dp.grouped_moments_domain(bounds, max_units=1, max_rows_per_unit=1, shared_inner=True)
                  if grouped else dp.moments_domain(bounds, max_rows=1))
        plan = dp.LinearModel('y ~ 0 + x', person='id' if grouped else None).plan(domain)
        assert plan.transformation([[((), row)]] if grouped else [row]) == [1., 2.]
        # Positive one-dimensional scatter: the unpenalized coefficient
        # exceeds binary64, while ridge has a finite independent result.
        release = plan.moments_from_release([1e-100, 1e250])
        ridge, failed, repeat = release.fit(1., 0., 1.)
        assert failed is None and ridge == repeat == release.fit(1.)[0]
        assert ridge.coef_ == ((1e250,),) and ridge.rank_ == 1
        with TestCase().assertRaises(dp.OpenDPException):
            release.fit(0.)


check_penalty_path_availability()

# A noncontiguous subset of channels should charge only its incident
# channels, and retain the original consumer's orientation and order.
active_domain = dp.moments_domain([(2, 1.)]*3, max_rows=1, fixed=False)
active_request = {"fields": (0, 1, 2), "channels": [(e,) for e in eye],
                  "weights": [1], "partition": 1}
data = [[[1., 0.], [0., -1.], [0., 1.]]]
direct = dp.t.make_moments(active_domain, dp.symmetric_distance(),
    requests=[{**active_request, "selected": [(2, 2)]}])
assert direct(data) == [0., 0., 0., 1.]
assert direct.map(1) < Fraction(101, 100)
active, active_views = _compile_moment_views(active_domain, dp.symmetric_distance(),
    consumers={"cross": [{**active_request, "selected": [(2, 0)]}],
               "diag": [{**active_request, "selected": [(2, 2)]}]})
out = active(data)
assert active.output_domain.size == 7
assert active_views["cross"](out) == [0., 0., 1., 0.]
assert active_views["diag"](out) == direct(data)
assert active.map(1) < Fraction(201, 100)

# A two-edge cut on three channels has half the full Gram energy.
cut, cut_views = _compile_moment_views(active_domain, dp.symmetric_distance(),
    consumers={"cross": [{**active_request, "selected": [(0, 1), (2, 0)]}]})
assert cut_views["cross"](cut(data)) == [0., -1., 0., 0., 0., 0., 1., 0.]
assert cut.map(1) < Fraction(213, 100)

# A three-cell crossed layout: the two mean projections overlap on
# slot zero and do not commute. This is a public layout within one
# complete privacy unit, not a claim about edits across shared groups.
cross_domain = dp.moments_domain([(1, 1.)]*3, max_rows=1, fixed=False)
crossed = dp.t.make_moments(cross_domain, dp.symmetric_distance(), requests=[{
    "fields": (0, 1, 2), "partition": 2,
    "modes": [[(2, (half, half, 0)), (1, (0, 0, 1))],
              [(2, (half, 0, half)), (1, (0, 1, 0))]],
}])
assert crossed([[[1.], [-1.], [1.]]]) == [1., 3.]
assert crossed.map(1) < Fraction(425, 100)

# Opposite off-diagonal entries cancel before taking absolute values.
# The oriented contrast has trace budget 2 rather than 4.
domain = dp.moments_domain([(1, 1.), (1, 1.)], max_rows=1, fixed=False)
contrast = dp.t.make_moments(domain, dp.symmetric_distance(), requests=[{
    "fields": (0, 1), "partition": 1,
    "modes": [[(1, (1, 1), (1, -1))]],
}])
assert contrast([[[1.], [0.]]]) == [1.]
assert contrast.map(1) < Fraction(201, 100)
try:
    dp.t.make_moments(domain, dp.symmetric_distance(),
        requests=[requests[0], {**requests[1], "partition": 1}])
except dp.OpenDPException:
    pass
else:
    raise AssertionError("invalid certificate accepted in joint workload")

# Variable-occupancy units compose with the same native workload compiler.
calendar = dp.moment_calendar_domain([(1, 1.)], slots=3, max_rows=2)
units = [[(0, [[1.]]), (0, [[-1.]]), (1, [[.5]]), (2, [[1.]])], []]
assert calendar.member(units)
assert not calendar.member([[(3, [[1.]])]])
pack = (calendar, dp.symmetric_distance()) >> dp.t.then_calendar_pack()
assert pack.input_domain == calendar
assert pack(units) == [[[0.], [.5], [1.]], [[0.], [0.], [0.]]]
assert pack.map(1) == 1
occupied = (calendar, dp.symmetric_distance()) >> dp.t.then_calendar_pack(occupancy=True)
assert occupied([[(0, [[0.]]), (2, [[.5]]), (2, [[1.]])], []]) == [
    [[0.], [0.], [0.], [1.], [0.], [0.]], [[0.]]*6]
assert occupied.map(1) == 1
from opendp._backend import _construct, Transformation
try:
    _construct(Transformation, "make_calendar_pack", calendar, dp.symmetric_distance(), 2)
except dp.OpenDPException:
    pass
else:
    raise AssertionError("invalid calendar packing mode accepted")
lag = pack >> dp.t.then_moments(requests=[{"groups": [(1, [(1., (0, 1)), (1., (1, 2))])]}])
assert lag(units) == [.5]
assert lag.map(1) < Fraction(201, 100)

# The same calendar packing and moment constructors accept a public
# roster under raw-row adjacency. Duplicate slots invalidate just one bucket.
calendar = dp.moment_calendar_domain([(1, 1.)], slots=2, groups=2, max_rows=4)
rows = [(0, (0, [[1.]])), (0, (1, [[.5]])), (1, (1, [[1.]]))]
assert calendar.member(rows)
assert not calendar.member([(2, (0, [[1.]]))])
pack = (calendar, dp.symmetric_distance()) >> dp.t.then_calendar_pack()
assert pack.input_domain == calendar
assert pack.output_domain == dp.moments_domain([(1, 1.)]*2, max_rows=2)
assert pack.map(1) == 2
occupied = (calendar, dp.symmetric_distance()) >> dp.t.then_calendar_pack(occupancy=True)
assert occupied(rows) == [[[1.], [.5], [1.], [1.]], [[0.], [1.], [0.], [1.]]]
assert occupied([(0, (0, [[-1.]]))] + rows)[0] == [[0.], [.5], [0.], [1.]]
assert occupied(list(reversed(rows))) == occupied(rows)
assert occupied.map(1) == 2
lag = pack >> dp.t.then_moments(requests=[{"groups": [(1, [(1., (0, 1))])]}])
assert lag(rows) == [.5]
assert lag([(0, (0, [[-1.]]))] + rows) == [0.]
assert lag(list(reversed(rows))) == [.5]
assert lag.map(1) < Fraction(201, 100)
joint = (calendar, dp.symmetric_distance()) >> dp.t.then_moments(
    requests=[{"centered": 0}, {"groups": [(1, [(1., (0, 1))])]}])
assert joint(rows) == [.125, 2.125, .5]
# Removing a duplicated slot also changes its group's occupied mean.
assert joint([(0, (0, [[-1.]]))] + rows) == [0., 1.25, 0.]
assert joint(list(reversed(rows))) == joint(rows)
assert joint.map(1) < Fraction(4)


# Shared outer groups: the inner key is either the protected record
# itself or an explicit key that may coincide across records. The oracle
# enumerates observation pairs independently of the grouping executor.
units = [
    [(7, [[1., 0.], [1.]]), (7, [[0., 1.], [.5]]), (10**12, [[.5, .5], [1.]])],
    [(7, [[.5, 0.], [1.]]), (10**12, [[0., 1.], [.5]])],
    [(10**12, [[0., .5], [1.]]), (99, [[1., 0.], [.25]])],
    [],
]
# A shared inner key, a distinct sibling bucket, and a newly occupied outer group.
inner_keys = [[2**63, 8, 2**63], [2**63, 2**63], [2**63, 8], []]
shared_units = [[((g, h), row) for (g, row), h in zip(unit, keys)]
                for unit, keys in zip(units, inner_keys)]

def grouped_oracle(units, i, j, shared_inner):
    observations = []
    counts = {}
    for person, unit in enumerate(units):
        for key, (x, a) in unit:
            g, h = key if shared_inner else (key, person)
            counts[g] = counts.get(g, 0) + 1
            observations.append((g, h, x, a))
    return sum(
        Fraction(x[i]) * Fraction(a[0]) * Fraction(y[j]) * Fraction(b[0]) / counts[g]
        for g, h, x, a in observations for g2, h2, y, b in observations if (g, h) == (g2, h2))

pairs = [(1, 1), (0, 1), (0, 0)]
# Row absolute sums are 2, column absolute sums at most 1. Use
# repeated indices and exact rational, signed coefficients.
weights = [
    [(0, Fraction(1, 3)), (0, Fraction(2, 3)), (1, Fraction(-1, 2)), (2, Fraction(-1, 2))],
    [(1, Fraction(1, 2)), (2, Fraction(1, 2)), (3, 1)],
    [],
]
for shared_inner, records in [(False, units), (True, shared_units)]:
    grouped = dp.grouped_moments_domain([(2, 1.), (1, 1.)], max_units=4,
                                        max_rows_per_unit=3, shared_inner=shared_inner)
    assert grouped.member(records) and not grouped.member([records[0] * 2])
    full = (grouped, dp.symmetric_distance()) >> dp.t.then_moments(requests=[{"grouped": [0, 1]}])
    contracted = dp.t.make_moments(grouped, dp.symmetric_distance(),
                                   requests=[{"grouped": [0, 1], "selected": pairs}])
    weighted = (grouped, dp.symmetric_distance()) >> dp.t.then_moments(
        requests=[{"grouped": [0, 1], "contractions": weights}])
    assert full.input_domain == contracted.input_domain == weighted.input_domain == grouped
    for data in [records, [list(reversed(unit)) for unit in reversed(records)],
                 *[records[:i] + records[i+1:] for i in range(len(records))], []]:
        ideal = [grouped_oracle(data, i, j, shared_inner) for i in range(2) for j in range(2)]
        assert full(data) == list(map(float, ideal))
        assert contracted(data) == [float(ideal[2*i+j]) for i, j in pairs]
        assert weighted(data) == [float(sum(q*ideal[j] for j, q in row)) for row in weights]
    # Mix the existing product and polynomial requests with a shared-group
    # contraction and its transpose. The native quotient is shared across
    # consumers, not materialized as separately calibrated transformations.
    requests = [
        {"blocks": [(1., [])]},
        {"coordinates": [[(1., [(0, 0), (1, 0)])]]},
        {"grouped": [0, 1], "selected": [(0, 1)]},
        {"reduce": [(0, 1 if shared_inner else "unit", [1, 2], [0, 2], 1)]},
    ]
    joint = dp.t.make_moments(grouped, dp.symmetric_distance(), requests=requests)
    encoded, views = _compile_moment_views(grouped, dp.symmetric_distance(),
        consumers={"fixed": requests[:2], "grouped": requests[2:3], "transpose": requests[3:]})
    assert joint.output_domain.size == 4 and encoded.output_domain.size == 3
    assert encoded.input_domain == joint.input_domain == grouped
    reordered, reordered_views = _compile_moment_views(grouped, dp.symmetric_distance(),
        consumers={"transpose": requests[3:], "grouped": requests[2:3],
                   "fixed": requests[:2], "fixed_alias": requests[:2]})
    assert reordered.output_domain == encoded.output_domain
    assert reordered.map(0) == encoded.map(0) and reordered.map(1) == encoded.map(1)
    for data in [records, list(reversed(records)), records[1:], []]:
        expected = [
            sum(map(len, data)),
            sum(Fraction(row[0][0])*Fraction(row[1][0]) for unit in data for _, row in unit),
            grouped_oracle(data, 0, 1, shared_inner),
        ]
        assert joint(data) == list(map(float, expected + expected[2:]))
        release = encoded(data)
        assert reordered(data) == release
        assert reordered_views["fixed_alias"](release) == reordered_views["fixed"](release) == views["fixed"](release)
        assert reordered_views["transpose"](release) == reordered_views["grouped"](release) == views["grouped"](release)
        assert views["fixed"](release) == list(map(float, expected[:2]))
        assert views["grouped"](release) == views["transpose"](release) == [float(expected[2])]
    assert views["fixed"].size == views["grouped"].size == encoded.output_domain.size
    assert encoded.map(1) < joint.map(1)
    # Both syntaxes compile the same sparse workload, sharing the joint
    # contraction certificate across compatible coordinates.
    generic_requests = [*requests[:2], {"reduce": [(0, 1 if shared_inner else "unit",
                                                    [0, 2], [1, 2], 1)]}, requests[3]]
    generic = dp.t.make_moments(grouped, dp.symmetric_distance(), requests=generic_requests)
    assert generic(records) == joint(records)
    assert generic.map(0) == joint.map(0) and generic.map(1) == joint.map(1)
    order = [2, 0, 3, 1]
    interleaved = dp.t.make_moments(grouped, dp.symmetric_distance(),
        requests=[generic_requests[i] for i in order])
    assert interleaved(records) == [generic(records)[i] for i in order]
    assert interleaved.map(0) == generic.map(0) and interleaved.map(1) == generic.map(1)
    C = 9 if shared_inner else 3
    compressed, gram_views = _compile_moment_views(grouped, dp.symmetric_distance(),
        consumers={"gram": [{"grouped": [0, 1]}]})
    assert compressed.output_domain.size == 3
    assert gram_views["gram"](compressed(records)) == full(records)
    assert C <= compressed.map(1) - compressed.map(0) < C + Fraction(1, 1000)
    # The complete outer group is also a protected unit, regardless of
    # its statistical keys. The joint radius must not grow with width.
    local, local_views = _compile_moment_views(grouped, dp.symmetric_distance(), consumers={
        "gram": [{"grouped": [0, 1], "grouping": ("unit", "all")}],
        "alias": [{"grouped": [0, 1], "grouping": ("unit", "unit")}],
    })
    local_expected = [float(sum(
        sum(Fraction(row[0][i])*Fraction(row[1][0]) for _, row in unit) *
        sum(Fraction(row[0][j])*Fraction(row[1][0]) for _, row in unit) / len(unit)
        for unit in records if unit)) for i in range(2) for j in range(2)]
    assert local.output_domain.size == 3
    assert local_views["gram"](local(records)) == local_views["alias"](local(records)) == local_expected
    assert local.map(1)-local.map(0) == 3
    assert C <= contracted.map(1) <= full.map(1) < C + Fraction(1, 1000)
    assert C*Fraction(1414, 1000) <= weighted.map(1) < C*Fraction(1415, 1000)
    zero = {"grouped": [0, 1], "scale": 0.}
    zero_tx = dp.t.make_moments(grouped, dp.symmetric_distance(), requests=[zero])
    assert zero_tx(records) == [0.]*4 and zero_tx.map(1) == zero_tx.map(0)
    zero_encoded, zero_views = _compile_moment_views(grouped, dp.symmetric_distance(),
        consumers={"gram": [{"grouped": [0, 1]}], "zero": [zero]})
    assert zero_encoded.output_domain == compressed.output_domain
    assert zero_views["zero"](zero_encoded(records)) == [0.]*4
    invalid = [{"selected": [(0, 0), (0, 0)]}, {"selected": [(2, 0)]},
               {"contractions": [[(4, 1)]]}]
    if not shared_inner:
        invalid.append({"grouping": (1, "unit"), "scale": 0.})
    for kwargs in invalid:
        try:
            dp.t.make_moments(grouped, dp.symmetric_distance(), requests=[{"grouped": [0, 1], **kwargs}])
        except (ValueError, dp.OpenDPException):
            pass
        else:
            raise AssertionError("invalid grouped contraction accepted")

# A shared-existing inner bucket can actually exceed b R² under insertion.
positive = [((7, 8), [[1., 0.], [1.]])] * 3
negative = [((7, 8), [[-1., 0.], [1.]])] * 3
assert full([positive]*3) == [9., 0., 0., 0.]
assert full([positive]*3 + [negative]) == [3., 0., 0., 0.]
assert full.map(1) >= 6 > 3


# More than two grouping keys can coexist on one protected-unit domain.
three_keys = [[((g, h, int(g == 7)), row) for (g,h), row in unit] for unit in shared_units]
tx = dp.t.make_moments(grouped, dp.symmetric_distance(), requests=[
    {"reduce": [(2, "unit", [], [], 1)]},
    {"reduce": [(2, "all", [], [], 1)]},
    {"blocks": [(1., [])]},
])
assert tx(three_keys) == [float(Fraction(5, 3) + Fraction(6, 4)), 7., 7.]

optimized = dp.t.make_moments(grouped, dp.symmetric_distance(), requests=[
    {"grouped": [], "grouping": (2, "unit")},
    {"grouped": [], "grouping": (2, "all")},
    {"blocks": [(1., [])]},
])
assert optimized(three_keys) == tx(three_keys)
assert optimized.map(1) == tx.map(1) and optimized.map(0) == tx.map(0)

# Singleton outer groups are additive row Grams. Singleton inner groups
# preserve the outer denominator and receive the fresh-bucket bound.
flat = [row for unit in shared_units for row in unit]
sites = [[row for row in flat if row[0][0] == site] for site in {row[0][0] for row in flat}]
for outer, inner, groups in [
    ("row", "all", [[row] for row in flat]),
    ("all", "row", [flat]),
    (0, "row", sites),
    ("unit", "row", shared_units),
]:
    singleton, singleton_views = _compile_moment_views(grouped, dp.symmetric_distance(),
        consumers={"gram": [{"grouped": [0, 1], "grouping": (outer, inner)}]})
    expected = [float(sum(
        Fraction(row[0][i])*Fraction(row[0][j])*Fraction(row[1][0])**2 / len(group)
        for group in groups for _, row in group)) for i in range(2) for j in range(2)]
    assert singleton.output_domain.size == 3
    assert singleton_views["gram"](singleton(shared_units)) == expected
    assert singleton.map(1)-singleton.map(0) == 3

# Only two monomials are needed, even though the complete eighth-degree
# feature tensor would have 32**8 coordinates.
# The proved additive representative is independent of which alias was requested.
alias_grouped = dp.grouped_moments_domain([(1, 4.)], max_units=4, max_rows_per_unit=3)
alias_units = [[(7, [[2.]]), (8, [[3.]])], [(7, [[1.]])]]
count = {"blocks": [(1., [])]}
count_alias = {"reduce": [(0, "all", [], [], 1)]}
for plain, alias, expected in (
    (count, count_alias, 3.),
    ({"blocks": [(1., [0, 0])]}, {"reduce": [(0, "all", [], [0, 0], 1)]}, 14.),
):
    baseline, av = _compile_moment_views(alias_grouped, dp.symmetric_distance(), consumers={"a": [plain]})
    if expected == 3.:
        assert baseline.map(1) - baseline.map(0) == 3
    for consumers in ({"b": [alias]}, {"a": [plain], "b": [alias]}, {"b": [alias], "a": [plain]}):
        tx, views = _compile_moment_views(alias_grouped, dp.symmetric_distance(), consumers=consumers)
        assert tx.output_domain.size == 1 and tx(alias_units) == [expected]
        assert [tx.map(i) for i in range(3)] == [baseline.map(i) for i in range(3)]
        assert all(v == av["a"] for v in views.values())

# Pair support retains duplicate times; lag and scatter use unique occupancy.
person_domain = dp.grouped_moments_domain([(2, 4.), (3, 8.)], max_units=4,
    max_rows_per_unit=3, shared_inner=True, time_key=1, slots=2)
people = [
    [([0, 0], [[1., 2.], [0., 0., 0.]]), ([1, 1], [[0., 0.], [3., 4., 5.]])],
    [([0, 0], [[2., 0.], [0., 0., 0.]]), ([0, 0], [[1., 0.], [0., 0., 0.]]),
     ([1, 1], [[3., 0.], [0., 0., 0.]])],
]
squares = {"coordinates": [[(1., [(0, 0), (0, 0)])]]}
slope = {"reduce": [("unit", "all", [0, 0], [0, 0], 1)]}
site = {"reduce": [(0, "all", [0], [0], 1)]}
pair_consumers = {"raw": [count, squares], "effects": [slope, site]}
calendar_consumers = {"lag": [forward], "within": [within], "between": [between]}
person_consumers = {**pair_consumers, **calendar_consumers}
metric = dp.symmetric_distance()
person_tx, pv = _compile_moment_views(person_domain, metric, consumers=person_consumers)
combined, cv = _compile_moment_views(person_domain, metric, consumers={
    "reverse": [reverse], "alias": [count_alias], "total": [total], "repeat": [forward, count],
    **dict(reversed(tuple(person_consumers.items()))),
})
assert combined.output_domain.size == person_tx.output_domain.size == 16
assert [combined.map(d) for d in range(3)] == [person_tx.map(d) for d in range(3)]
assert combined.map(2) - combined.map(1) == combined.map(1) - combined.map(0)
assert combined.input_domain == person_domain
assert not person_domain.member([[([0], people[0][0][1])]])  # absent, not time zero
assert not person_domain.member([[([0, 2], people[0][0][1])]])
for bad in ({"slots": 2}, {"time_key": 1}, {"slots": 0, "time_key": 1}):
    try:
        dp.grouped_moments_domain([(1, 1.)], max_units=4, max_rows_per_unit=3,
                                  shared_inner=True, **bad)
    except ValueError:
        pass
    else:
        raise AssertionError("invalid time declaration accepted")

def person_reference(units):
    from collections import defaultdict
    sites = defaultdict(list)
    raw, effects = [0, 0], [Fraction(0), Fraction(0)]
    lag, w, b = [0]*6, [0]*4, [0]*4
    for person in units:
        buckets, xs = defaultdict(list), []
        for (g, t), (x, y) in person:
            x, y = tuple(map(Fraction, x)), tuple(map(Fraction, y))
            sites[g].append(x[0])
            xs.append(x[0]**2)
            buckets[t].append((x, y))
        raw[0] += len(xs)
        raw[1] += sum(xs)
        if xs:
            effects[0] += sum(xs)**2 / len(xs)
        slots = {t: rows[0] for t, rows in buckets.items() if len(rows) == 1}
        if 0 in slots and 1 in slots:
            lag = [z + a*c for z, (a,c) in zip(lag, product(slots[0][0], slots[1][1]), strict=True)]
        occupied = [x for x, _ in slots.values()]
        if occupied:
            mu = [sum(x[j] for x in occupied)/len(occupied) for j in range(2)]
            for i, j in product(range(2), repeat=2):
                w[2*i+j] += sum((x[i]-mu[i])*(x[j]-mu[j]) for x in occupied)
                b[2*i+j] += len(occupied)*mu[i]*mu[j]
    effects[1] = sum(sum(xs)**2 / len(xs) for xs in sites.values())
    return {"raw": raw, "effects": effects, "lag": lag, "within": w, "between": b,
            "reverse": [lag[3*i+j] for j in range(3) for i in range(2)], "repeat": [*lag, raw[0]],
            "alias": raw[:1], "total": [a+c for a,c in zip(w,b,strict=True)]}

assert person_reference(people) == {
    "raw": [5, 15], "effects": [Fraction(1, 2)+Fraction(196, 3), Fraction(59, 6)],
    "lag": [3,4,5,6,8,10], "reverse": [3,6,4,8,5,10], "repeat": [3,4,5,6,8,10,5],
    "within": [Fraction(1,2),1,1,2], "between": [Fraction(19,2),1,1,2],
    "total": [10,2,2,4], "alias": [5],
}
assert person_reference(people[:1])["effects"][1] == 1
assert person_reference(people[1:])["effects"][1] == Fraction(27, 2)
for units in (people, people[:1], people[1:], [p[::-1] for p in people[::-1]], []):
    encoded = combined(units)
    assert encoded == person_tx(units)
    expected = person_reference(units)
    for name, view in cv.items():
        exact, decoded = view.exact(encoded), view(encoded)
        assert all(abs(a-b) < Fraction(1, 10**12) for a,b in zip(exact, expected[name], strict=True))
        assert all(abs(Fraction(v)-q) <= e for v,q,e in
                   zip(decoded, exact, view.rounding_error_bounds(encoded), strict=True))

direct = (person_domain, metric) >> dp.t.then_moments(requests=[reverse, site, centered, count, forward])
ref = person_reference(people)
assert direct(people) == list(map(float, [*ref["reverse"], ref["effects"][1], *ref["within"],
                                        *ref["between"], 5, *ref["lag"]]))
with patch.object(_backend, "_moment_request_args", lambda r: wrong_lag_axis(r)
                  if set(r) == {"lag"} else original_request(r)):
    try:
        _compile_moment_views(person_domain, metric, consumers=person_consumers)
    except dp.OpenDPException as exc:
        assert exc.variant == "FFI"
    else:
        raise AssertionError("incorrect physical lag orientation accepted in a mixed plan")
try:
    _backend._SparseMomentView((((combined.output_domain.size, Fraction(1)),),),
                               combined.output_domain.size)(combined(people))
except dp.OpenDPException as exc:
    assert exc.variant == "FFI"
else:
    raise AssertionError("invalid native decoder index accepted")

parts = [_compile_moment_views(person_domain, metric, consumers=c)[0]
         for c in (pair_consumers, calendar_consumers)]
for d in (0, 1):
    actual = combined.map(d) - (combined.map(0) if d else 0)
    energies = sum((tx.map(d) - (tx.map(0) if d else 0))**2 for tx in parts)
    assert math.isclose(float(actual**2), float(energies), rel_tol=1e-14)

# A nonsymmetric contrast is transposed by the adjoint, not independently noised.
z = combined(people)
u, v = [1,2,3,4,5,6], [1,4,2,5,3,6]
a, b = cv["lag"].adjoint(u), cv["reverse"].adjoint(v)
assert a == b
assert sum(w*Fraction(q) for w,q in zip(a,z,strict=True)) == sum(
    w*q for w,q in zip(v,cv["reverse"].exact(z),strict=True))
scale = math.nextafter(float(combined.map(1)), math.inf)
private = combined >> dp.m.then_gaussian(scale=scale)
assert private.check(1, dp.PrivacyBudget(zCDP=(.5, 0.)))
noisy = private(people)
answers = {k: view(noisy) for k, view in cv.items()}
assert {k: view(noisy) for k, view in pv.items()} == {k: answers[k] for k in pv}
assert answers["alias"] == answers["raw"][:1]
assert answers["repeat"] == answers["lag"] + answers["alias"]
assert answers["reverse"] == [answers["lag"][3*i+j] for j in range(3) for i in range(2)]
assert cv["total"].exact(noisy) == [x+y for x,y in zip(cv["within"].exact(noisy),
                                                      cv["between"].exact(noisy), strict=True)]
assert Fraction(scale)**2 * sum(x*y for x,y in zip(a,b,strict=True)) == Fraction(scale)**2 * sum(x*x for x in u)

# The covariance basis expands in Lean in T-then-D order.
cov_design = [[], [0], [1], [2]]
cov_components = [
    ("unit", [(1, [], [])]),
    ("unit", [(1, [1], []), (1, [], [1])]),
    ("unit", [(1, [1], [1])]),
    (0, [(1, [], [])]),
    ("row", [(1, [], [])]),
    ("lag_one", [(1, [], [])]),
]
covariance = {"covariance": (cov_design, cov_components)}
count_site = {"lag_reduce": [(0, None, [], [], 2)]}
average_site = {"lag_reduce": [(0, "key", [], [], 2)]}
yy_forward = {"lag": (2, 2, 1)}


def covariance_reference(units):
    from collections import Counter

    rows = [(p, keys[0], keys[1], (1, *[Fraction(f[0]) for f in fields]))
            for p, unit in enumerate(units) for keys, fields in unit]
    people = Counter(row[0] for row in rows)
    sites = Counter(row[1] for row in rows)
    times = Counter((row[0], row[2]) for row in rows)
    pairs = []
    for i, (p, s, slot, wi) in enumerate(rows):
        for j, (q, v, time, wj) in enumerate(rows):
            P, S = int(p == q), int(s == v)
            L = int(P and abs(slot-time) == 1 and times[p, slot] == times[q, time] == 1)
            k = (P, P*(wi[2]+wj[2]), P*wi[2]*wj[2], S, int(i == j), L)
            divisors = (people[p], people[p], people[p], sites[s], 1, 1)
            pairs.append((wi, wj, k, tuple(Fraction(x)/d for x, d in zip(k, divisors, strict=True))))
    t = [sum(wi[l]*q[a]*wj[r] for wi, wj, _, q in pairs)
         for a, l, r in product(range(6), range(4), range(4))]
    d = [sum(q[a]*k[b] for _, _, k, q in pairs) for a, b in product(range(6), repeat=2)]
    return t+d


def cov_domain(b, slots):
    return dp.grouped_moments_domain([(1, 3.), (1, 4.), (1, 4.)], max_units=3,
        max_rows_per_unit=b, shared_inner=True, time_key=1, slots=slots)


def cov_row(site, slot, x, t, y):
    return ([site, slot], [[float(x)], [float(t)], [float(y)]])


layouts = [
    [[cov_row(int(s), j, x, j, y)
      for j, (s, x, y) in enumerate(zip(site, [1, 2, 0, 3, 1], [1, -2, 4, 0, 2], strict=True))]
     for site in sites]
    for sites in (("00110", "11001"), ("01001", "10110"))
]
ragged = [
    [cov_row(0, 0, 2, -1, 1), cov_row(1, 1, 1, 0, 2), cov_row(0, 2, 2, 1, 4)],
    [cov_row(0, 0, 0, -1, 3), cov_row(1, 3, 1, 2, 1)],
    [cov_row(1, 2, 1, 1, 2), cov_row(0, 3, 0, 2, -2), cov_row(1, 1, 3, 0, 1)],
]
duplicate = [[cov_row(0, 1, 2, -1, 1), *ragged[0][1:]], *ragged[1:]]
ragged_domain = cov_domain(3, 4)
d46, d64, d66, d61, d65, d56 = (96+6*a+b for a, b in [(3, 5), (5, 3), (5, 5), (5, 0), (5, 4), (4, 5)])
a, b = map(covariance_reference, layouts)
assert [i for i, (u, v) in enumerate(zip(a, b, strict=True)) if u != v] == [d46, d64]
assert (a[d46], b[d46], a[d64], b[d64]) == (Fraction(8, 5), Fraction(4, 5), 8, 4)

def check_mixed_covariance():
    from unittest import TestCase
    from opendp._backend import _compile_shared_pair_views
    from opendp._privacy import calibrate

    formula = "y ~ x + t + (1+t | id) + (1 | site)"
    config = dict(columns=("x","t","y"), person="id", retain_moments=True)
    calendar = dict(time="slot", slots=4, residual_covariance="lag_one")
    timed = dp.LinearModel(formula, **calendar, **config)
    plain = dp.LinearModel(formula, **config)
    untimed = dp.grouped_moments_domain([(1,3.),(1,4.),(1,4.)],max_units=3,max_rows_per_unit=3,shared_inner=True)
    low, views = dp.t.compile_moment_views(ragged_domain, metric, consumers={"covariance": [covariance]})
    for model, domain, q in ((timed,ragged_domain,6),(plain,untimed,5)):
        triangle = [i*4+j for i in range(4) for j in range(i,4)]
        pack_t = [a*16+ij for a in range(q) for ij in triangle] + list(range(16*q,16*q+q*q))
        plan = model.plan(domain)
        if q == 6:
            assert plan.transformation.output_domain.size == low.output_domain.size
            assert [plan.transformation.map(i) for i in range(3)] == [low.map(i) for i in range(3)]
            budget = dp.PrivacyBudget(zCDP=(1.,0.))
            high_m = calibrate(lambda s: plan.make_measurement(scale=s, retain_moments=True),1,budget)
            scale = high_m(ragged)[1].noise.scale
            raw_at = lambda s: low >> dp.m.then_gaussian(scale=s)
            prev = math.nextafter(scale, 0.)
            assert raw_at(scale).check(1, budget)
            assert not raw_at(prev).check(1, budget)
            assert not plan.make_measurement(scale=prev).check(1, budget)
            release_only = plan.make_moment_measurement(scale=scale)
            assert release_only.check(1, budget)
            assert not plan.make_moment_measurement(scale=prev).check(1, budget)
            measured = release_only(ragged)
            assert measured.noise.scale == scale and len(measured.statistics) == low.output_domain.size
        for units in (ragged, ragged[1:], [[ragged[0][0]],*ragged[1:]], duplicate):
            carrier = units if q == 6 else [[([key[0]], row) for key,row in unit] for unit in units]
            draw = plan.transformation(carrier)
            release = plan.moments_from_release(draw, scale=0.)
            expected = covariance_reference(units)
            if q == 5:
                expected = expected[:80] + [expected[96+6*i+j] for i,j in product(range(5), repeat=2)]
            else:
                assert draw == low(carrier)
                assert release.noise.view.rows == tuple(views["covariance"].rows[i] for i in pack_t)
            np.testing.assert_allclose(release.noise.view(draw), [float(expected[i]) for i in pack_t], rtol=1e-14, atol=1e-14)
        data = ragged if q == 6 else [[([k[0]], r) for k,r in unit] for unit in ragged]
        draw = plan.transformation(data)
        initial = covariance_reference(ragged)
        assert initial[96+3] == Fraction(13,3) and initial[96+18] == 3
        assert np.linalg.matrix_rank(np.array(initial[96:], dtype=float).reshape(6,6)[:q,:q]) == q
        delta = [(i+1)/8192 for i in range(len(draw))]
        release = plan.moments_from_release([z+e for z,e in zip(draw,delta,strict=True)],scale=1e-6)
        state, = plan.fit_from_moments(release)
        model._ingest_release((state,release))
        assert model.refit() == state and model.contrast([1,0,0])["unavailable"]
        clean, = plan.make_measurement(scale=0.)(data)
        detached = dp.LinearModel(formula, **dict(config, retain_moments=False), **(calendar if q == 6 else {}))
        detached._ingest_release(clean)
        summary = detached.summary()
        rows = np.array([[v[0] for v in row] for unit in data for _, row in unit])
        X = np.c_[np.ones(len(rows)),rows[:,:2]]
        residual = rows[:,2] - X @ np.r_[clean.intercept_,clean.coef_[0]]
        assert summary["condition_number"] is not None
        assert summary["variance_components"] == clean.variance_components
        np.testing.assert_allclose(summary["residual_crossproducts"], [[residual @ residual]], atol=1e-12)
        np.testing.assert_allclose(summary["r_squared"]["y"],
                                   1 - (residual @ residual) / np.sum((rows[:,2] - rows[:,2].mean())**2))
        sub = model.refit("y ~ t + (1 | site)")
        selected = model.project("y ~ t + (1 | site)")
        assert selected.noise.view.size == release.noise.view.size and model.refit("y ~ t").variance_components is None
        selected_components = 3 if q == 6 else 2
        assert len(selected.noise.view.rows) == selected_components * 6 + selected_components**2
        assert selected.statistics is release.statistics
        assert selected._plan.fit_from_moments(selected) == (sub,)
        with TestCase().assertRaises(dp.OpenDPException):
            plan.project_moments(selected)
        with TestCase().assertRaises(dp.OpenDPException):
            plan.fit_from_moments(selected)
        with TestCase().assertRaises(ValueError):
            selected.panel_moments("within")
        assert sub.rank_ == 1 and state.variance_components.rank == q
        if q == 6:
            v = state.variance_components
            np.testing.assert_allclose([*v.blocks["id"].values(),v.residual,v.lag_one],
                [.1034290419483711,.111270174075199,.119705755806047,1.72136814875228,-.860684074376138],atol=1e-8,rtol=0)
            np.testing.assert_allclose(state.predict([{"x":1.,"t":1.}]),[1.1620516427607817],atol=1e-8,rtol=0)
            assert abs(sub.variance_components.residual - 2.177897999455957) < 1e-8
        assert model.refit(panel=("pooled","within"))["pooled"].coef_ == state.coef_
        reorder = dp.LinearModel("y ~ t+x+(1 | site)+(0+t+1 | id)",
                                 **(calendar if q == 6 else {}), **config).plan(domain)
        assert reorder.transformation(data) == draw
        assert reorder.transformation.map(1) == plan.transformation.map(1)
        swapped, = reorder.fit_from_moments(release)
        assert swapped.named_coefficients["y"].keys() == state.named_coefficients["y"].keys()
        np.testing.assert_allclose(swapped.coef_[0],state.coef_[0][::-1],atol=1e-12)
        assert len(release.panel_moments("within")[0]) == 6
        with TestCase().assertRaises(ValueError):
            model.refit("y ~ x + (1 | unknown)")
        noisy = plan.moments_from_release(draw,scale=1e6)
        assert plan.fit_from_moments(noisy)[0].variance_components.status == "noise_dominated"
        # Match the low-level checked encoder and use the old decoder to
        # independently identify every scaled physical coordinate and alias.
        options = (calendar if q == 6 else {}) | config
        precise = dp.LinearModel(formula,pooled_gain=8.,**options)
        weighted = precise.plan(domain)
        residual = q-1-int(q == 6)
        g = residual*16
        packed_g = residual*10
        req = covariance if q == 6 else {"covariance": (cov_design,cov_components[:-1])}
        tx, (view,), audit = _compile_shared_pair_views(domain,[req],priority=(range(g,g+15),8.),profile=True)
        assert sorted(i for ids,*_ in audit for i in ids) == list(range(len(draw)))
        p = {i for row in release.noise.view.rows[packed_g:packed_g+9] for i,_ in row}
        assert any(i in p for row in release.noise.view.rows[10*q:] for i,_ in row)
        gains = np.array([8. if i in p else 1. for i in range(len(draw))])
        weighted_raw = weighted.transformation(data)
        assert weighted_raw == tx(data) == list(gains*draw)
        assert [weighted.transformation.map(i) for i in range(3)] == [tx.map(i) for i in range(3)]
        assert tx.map(1) > plan.transformation.map(1)
        budget = dp.PrivacyBudget(zCDP=(1.,0.))
        fresh, measured = calibrate(lambda s: weighted.make_measurement(scale=s,retain_moments=True),1,budget)(data)
        assert fresh == weighted.fit_from_moments(measured)
        assert (tx >> dp.m.then_gaussian(scale=measured.noise.scale)).check(1,budget)
        assert not (tx >> dp.m.then_gaussian(scale=math.nextafter(measured.noise.scale,0.))).check(1,budget)
        check = weighted.moments_from_release(np.array(release.statistics)*gains,scale=1e-6)
        assert check.noise.view.rows == tuple(view.rows[i] for i in pack_t)
        assert check.noise.view(check.statistics) == release.noise.view(release.statistics)
        weighted_state, = weighted.fit_from_moments(check)
        assert weighted_state.coef_ == state.coef_
        assert weighted_state.variance_components.blocks == state.variance_components.blocks
        if q == 6:
            # The pooled x² must round 2*MAX, but between reads the person x².
            half = dp.LinearModel(formula, pooled_gain=.5, **options).plan(domain)
            physical = half.transformation(data)
            original = half.moments_from_release(physical)
            (j, weight), = original.noise.view.rows[packed_g+4]
            assert weight == 2
            physical[j] = float.fromhex('0x1.fffffffffffffp+1023')
            extreme = half.moments_from_release(physical)
            pooled, between = extreme._panel(('pooled', 'between'), fit=True)
            assert pooled is None and between is not None
            assert between == original._panel(('between',), fit=True)[0]
            with TestCase().assertRaises(dp.OpenDPException):
                extreme.panel_moments('pooled')
            stats, noise = extreme.panel_moments('between')
            expected_stats, expected_noise = original.panel_moments('between')
            assert stats == expected_stats and noise.view.rows == expected_noise.view.rows
        dense = np.zeros((16*q+q*q,len(draw)))
        for j, row in enumerate(view.rows):
            for i, w in row:
                dense[j,i] += float(w)
        direction = np.linspace(1,-1,len(dense))
        np.testing.assert_allclose(list(map(float, view.adjoint(direction))), direction@dense, atol=1e-14)
        d = (dense@check.statistics)[16*q:].reshape(q,q)
        norms = np.linalg.norm(d,axis=0)
        _, singular, vt = np.linalg.svd(d/norms)
        projected = np.einsum("abj,b->aj",dense[16*q:].reshape(q,q,-1),vt[-1]/norms)
        np.testing.assert_allclose(weighted_state.variance_components.noise_ratio,
                                   1e-6*np.linalg.norm(projected)/singular[-1],rtol=1e-9)
        np.testing.assert_allclose(reorder.fit_from_moments(check)[0].coef_[0], weighted_state.coef_[0][::-1], atol=1e-12)
        precise._ingest_release((weighted_state,check))
        assert precise.refit("y ~ t + (1 | site)").coef_ == sub.coef_
        assert precise.refit(panel=("pooled","within")) == model.refit(panel=("pooled","within"))
        bad = np.array(weighted_raw)
        for i, w in view.rows[g]:
            bad[i] = -abs(bad[i]) if w > 0 else abs(bad[i])
        fallback, = weighted.fit_from_moments(weighted.moments_from_release(bad))
        assert "invalid_mass" in fallback.fixed_status and fallback.variance_components.status == "invalid_mass"
        with TestCase().assertRaises((ValueError,dp.OpenDPException)):
            dp.LinearModel(formula,pooled_gain=float.fromhex("0x1.fffffffffffffp1023"),**options).plan(domain)
    for gain in (0.,-1.,math.nan,math.inf):
        with TestCase().assertRaises(ValueError):
            dp.LinearModel(formula,pooled_gain=gain,**config).plan(untimed)
    nested = dp.LinearModel("y ~ x+t+(1 | site)+(1 | site:team)", **config).plan(untimed)
    import pandas as pd
    df = pd.DataFrame(dict(id=[0,0,1],site=[2**53,2**53,2**53+1],team=[-1,2,-1],
                                            x=[0.,1.,1.],t=[1.,2.,3.],y=[1.,2.,3.]))
    model = dp.LinearModel("y ~ x+t+(1 | site)+(1 | site:team)", **config)
    encoded = list(model._records(df,None,untimed))
    inserted = pd.concat([df.iloc[[0]].assign(id=2, site=17, team=5), df], ignore_index=True)
    assert list(model._records(inserted,None,untimed))[1:] == encoded
    assert [key for unit in encoded for key, _ in unit] == [(2**53,-1),(2**53,2),(2**53+1,-1)]
    nested.transformation(encoded)
    mapped_domain = dp.grouped_moments_domain(dict(x=3.,t=4.,y=4.,g=None),max_units=3,max_rows_per_unit=3,
        shared_inner=True,schema={"g":dict(levels=("A","B"),reference="A",other="B")})
    carrier = [[([k[0]],r+[[i%2]]) for i,(k,r) in enumerate(unit)] for unit in ragged]
    mapped = [dp.LinearModel("y ~ x+t+factor(g)+(1+t | id)+(1 | site)",person="id",pooled_gain=g).plan(mapped_domain)
              for g in (1.,8.)]
    assert mapped[0].make_measurement(scale=0.)(carrier) == mapped[1].make_measurement(scale=0.)(carrier)
    dp.LinearModel("y ~ x+t+(1 | id)+(0+t | id)",**config).plan(untimed)
    with TestCase().assertRaises(dp.OpenDPException):
        dp.LinearModel("y ~ x+t+(1+t | id)+(1 | id)",**config).plan(untimed)
    intercept_plan = dp.LinearModel("y ~ x+t+(1 | id)", **config).plan(untimed)
    ordinary, = intercept_plan.make_measurement(scale=0.)([[([], row) for _, row in unit] for unit in data])
    plain._ingest_release(plain.plan(untimed).make_measurement(scale=0., retain_moments=True)(data))
    reduced = plain.refit("y ~ x+t+(1 | id)").variance_components
    np.testing.assert_allclose([reduced.blocks["id"]["(Intercept)","(Intercept)"], reduced.residual],
                              [ordinary.variance_components.blocks['id']['(Intercept)', '(Intercept)'],
                               ordinary.variance_components.residual])
    timed.slots = 5
    with TestCase().assertRaises(ValueError):
        timed.refit()
    timed.slots = 4
    constant = [[(k, [r[0],[1.],r[2]]) for k,r in unit] for unit in ragged]
    constant_model = dp.LinearModel("y ~ x+(1+t | id)+(1 | site)", pooled_gain=8., **calendar, **config)
    constant_plan = constant_model.plan(ragged_domain)
    state, = constant_plan.make_measurement(scale=0.)(constant)
    assert state.variance_components.status == "component_rank"
    unit, loss = dp.unit_of(contributions=1), dp.loss_of(rho=1e20)
    context = dp.Context.compositor(constant,unit,loss,domain=ragged_domain,split_evenly_over=1)
    fitted = context.query().sklearn(constant_model).release()
    assert fitted.refit("y ~ x").rank_ == 1
    with TestCase().assertRaises((ValueError, dp.OpenDPException)):
        context.query().sklearn(timed).release()


check_mixed_covariance()


def check_mixed_panel_union():
    from unittest import TestCase
    from unittest.mock import patch
    from opendp._privacy import calibrate

    settings = dict(bounds={"x": 4., "y": 16.}, person="id", max_units=3, max_rows_per_unit=2,
                    retain_moments=True)
    formula = "y ~ x + (1 | site)"
    effects = ("pooled", "within", "between")
    mixed = dp.LinearModel(formula, **settings).plan()
    model = dp.LinearModel(formula, **settings, panel=effects[::-1])
    joint = model.plan()
    full_formula = "y ~ x + (1 + x | id)"
    full = dp.LinearModel(full_formula, **settings).plan()
    full_joint = dp.LinearModel(full_formula, **settings, panel=effects).plan()
    pooled = dp.LinearModel(formula, **settings, panel="pooled").plan()
    rows = [([site], [[x], [y]]) for x,y,site in [(0.,0.,0),(1.,1.,1),(2.,4.,1),(4.,16.,0)]]
    two = ([rows[:2], rows[2:]], [rows[::2], rows[1::2]])
    site_draw = mixed.transformation(two[0])
    assert mixed.transformation(two[1]) == site_draw and len(site_draw) == 10
    with TestCase().assertRaises(dp.OpenDPException):
        mixed.moments_from_release(site_draw).panel_moments("within")
    assert pooled.transformation(two[0]) == site_draw
    assert all(pooled.transformation.map(d) == mixed.transformation.map(d) for d in range(3))
    site, = mixed.fit_from_moments(mixed.moments_from_release(site_draw, scale=0.))
    assert set(site.variance_components.blocks) == {"site"}
    zero = joint.make_measurement(scale=0., retain_moments=True)
    for data, products, slopes in zip(two, ((18.5,60.5,200.5), (14.5,46.5,152.5)),
                                       ((5.,19/5), (53/13,13/3)), strict=True):
        states, root = zero(data)
        _, independent = zero(data)
        assert root.statistics == independent.statistics and root.noise == independent.noise
        assert not root.noise.shares_draw(independent.noise)
        assert len(root.statistics) == 13
        with patch.object(type(root), '_panel', side_effect=AssertionError('separate panel refit')):
            assert states == joint.fit_from_moments(root)
        assert joint.make_measurement(scale=0.)(data) == states
        assert states[0] == site and states[1].coef_ == site.coef_
        assert tuple(s.coef_[0][0] for s in states[2:]) == slopes
        assert joint.project_moments(root) is root
        between, view = root.panel_moments("between")
        assert between[-3:] == products
        # The only new physical coordinates are the three person products.
        selected = mixed.project_moments(root)
        assert root.noise.shares_draw(selected.noise) and view.shares_draw(selected.noise)
        assert selected.noise.view(root.statistics) == mixed.moments_from_release(site_draw).noise.view(site_draw)
        used = {i for row in selected.noise.view.rows for i,_ in row}
        assert set(range(13)) - used == {i for row in view.view.rows[-3:] for i,_ in row}
        _, pooled_noise = root.panel_moments("pooled")
        pooled_view = pooled_noise.view
        pooled_xx = [0,0,0,1,0,0]
        mixed_xx = [int(i == 9) for i in range(len(selected.noise.view.rows))]  # T_residual[x,x]
        assert pooled_view.adjoint(pooled_xx) == selected.noise.view.adjoint(mixed_xx)
        assert pooled_view.ideal_covariance(pooled_xx, selected.noise.view, mixed_xx, scale=2) == 4
        with TestCase().assertRaises(ValueError):
            selected.panel_moments("between")
        no_keys = [[([], fields) for _, fields in person] for person in data]
        assert full.transformation(no_keys) == full_joint.transformation(no_keys)
        assert full.make_moment_measurement(scale=0.)(no_keys).noise == full_joint.make_moment_measurement(scale=0.)(no_keys).noise
        assert all(full.transformation.map(d) == full_joint.transformation.map(d) for d in range(3))

        # Make the component normal equations rank deficient without
        # touching any pooled or panel statistic on this same finite draw.
        draw = list(root.statistics)
        (i, q), = selected.noise.view.rows[13]  # D_site,residual, originally 2
        draw[i] = float(4 / q)
        bad = joint.moments_from_release(draw, scale=.125)
        failed = joint.fit_from_moments(bad)
        assert failed[0].variance_components.status == "component_rank"
        assert failed[0].variance_components.blocks is None and failed[1:] == states[1:]
        model._ingest_release((dict(zip(("mixed",*effects),failed,strict=True)),bad))
        assert model.refit() == model.state_ and model.variance_components_.status == "component_rank"
        diagnostics = model.summary("within")
        assert diagnostics["residual_crossproducts"] is not None
        assert math.isclose(diagnostics["gram_noise_ratio"], .125 * math.sqrt(2) / (21 - products[0]))

    budget = dp.PrivacyBudget(zCDP=(1.,0.))
    measured = calibrate(lambda s: joint.make_measurement(scale=s, retain_moments=True),1,budget)(two[0])[1]
    scale = measured.noise.scale
    gaussian = joint.transformation >> dp.m.then_gaussian(scale=scale)
    assert gaussian.check(1,budget) and not joint.make_moment_measurement(scale=math.nextafter(scale,0.)).check(1,budget)
    for distance in range(3):
        epsilons = [0., 1., 2.]
        assert gaussian.map(distance).delta(epsilons) == joint.make_measurement(scale=scale).map(distance).delta(epsilons)
    import pandas as pd
    # Interleave people and use adjacent IDs that a mixed binary64 matrix would merge.
    lo, hi = 2**53, 2**53 + 1
    frame = pd.DataFrame(dict(id=[lo,hi,lo,hi],site=[lo,hi,hi,lo],x=[0.,2.,1.,4.],y=[0.,4.,1.,16.]))
    from opendp._backend import _Code
    assert joint.transformation._input_space._carrier == _Code.MOMENT_BATCH
    frame_rows = list(model._records(frame, None, joint.transformation.input_domain))
    assert frame_rows[0][0][0] == (lo,) and frame_rows[0][1][0] == (hi,)
    assert joint.transformation(frame_rows) == joint.transformation(two[0])
    model.fit(frame, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e30))
    assert tuple(model.state_) == ("mixed", *effects) and model.refit() == model.state_


check_mixed_panel_union()


def check_packed_moment_batch():
    from dataclasses import replace
    from struct import pack
    from unittest import TestCase
    from opendp._backend import (
        Space, Transformation, _Code, _Value, _call, _decode, _encode,
        _moment_batch_space, _moment_batch_value, _pack_moment_words, _result, _space,
    )
    from opendp.fitting import _fit_space, _linear_terms_value, _mixed_fit_plan

    words = _pack_moment_words
    case = TestCase()
    metric = dp.symmetric_distance()
    effects = ("pooled", "within", "between")
    xys = ((0.,0.), (1.,1.), (2.,4.), (4.,16.))
    sites = (2**53,2**53+1,2**53+1,2**53)
    # Interleaved encounter order, then a common stable grouping permutation.
    order = (0,2,1,3)
    grouped = {}
    for i in order:
        grouped.setdefault((-2**63,2**63-1)[i//2], []).append(i)
    perm = [i for unit in grouped.values() for i in unit]
    assert perm == [0,1,2,3]
    auxiliary = (257,2,19,9)

    def fixture_batch(indices, offsets=None):
        indices = tuple(indices)
        numeric = [x for i in indices for x in xys[i]]
        lanes = words([lane[i] for lane in (sites, auxiliary) for i in indices])
        return _moment_batch_value(len(indices), [1,1], [0,1], numeric, lanes, offsets)

    raw = [x for i in perm for x in xys[i]]
    keys = words([*sites, *auxiliary])
    offsets = words([0,2,4])

    def space(domain, roles):
        source = _space(domain, metric)
        codes = _encode(_Code.NAT_LIST, roles)
        new = _call("domain_moment_batch", _call("space_domain", source._h), codes._h)
        return Space(_call("space_new", new, metric))

    def invoke(comp, batch):
        return _decode(_Value(_result(comp._prefix + "_invoke", comp._h, batch._h)))

    def member(space, value):
        return bool(_result("space_member", space._h, value._h))

    def bind_packed(plan, domain, roles):
        packed_space = space(domain, roles)
        schema = _Value(_call("value_first", _call("moment_views", plan._bound._h)))
        extra = _linear_terms_value(())
        return packed_space, Transformation(_call("make_fit_layout",packed_space._h,schema._h,extra._h))

    ordinary = dp.moments_domain([(1, 4.), (1, 16.)], max_rows=6, fixed=False)
    ordinary_batch = _moment_batch_space(_space(ordinary, metric))
    ordinary_rows = [([x], [y]) for x, y in xys]
    requests = [{"blocks": [(1., [0, 1])]}]
    direct_rows = dp.t.make_moments(ordinary, metric, requests=requests)
    direct_batch = dp.t.make_moments(ordinary_batch, requests=requests)
    assert direct_batch(ordinary_rows) == direct_rows(ordinary_rows)
    for edge_rows in ([], [([-0.], [1.]), ([2.**-1074], [1.])]):
        scalar_buffer = [x for row in edge_rows for field in row for x in field]
        reference = _moment_batch_value(len(edge_rows), [1, 1], [], scalar_buffer, bytearray())
        assert pack('>d', *direct_batch(edge_rows)) == pack('>d', *direct_batch(reference))
    with case.assertRaisesRegex(ValueError, 'not exactly representable in binary64'):
        direct_batch([([2**53 + 1], [1.])])
    assert [direct_batch.map(d) for d in range(3)] == [direct_rows.map(d) for d in range(3)]
    planned_rows, row_views = dp.t.compile_moment_views(ordinary, metric, consumers={"xy": requests})
    planned_batch, batch_views = dp.t.compile_moment_views(ordinary_batch, consumers={"xy": requests})
    assert planned_batch(ordinary_rows) == planned_rows(ordinary_rows)
    assert batch_views["xy"](planned_batch(ordinary_rows)) == row_views["xy"](planned_rows(ordinary_rows))

    batch = fixture_batch(perm, offsets)
    model = dp.LinearModel("y ~ x + (1 | site)", person="id", panel=effects, retain_moments=True)
    domain = dp.grouped_moments_domain({"x":4., "y":16.},max_units=3,max_rows_per_unit=2,shared_inner=True)
    legacy = model._fit_plan(_fit_space(domain, metric))
    packed = _mixed_fit_plan(model, domain, metric, model._random_blocks(), batch_roles=(0,1))
    packed_space = packed.transformation._input_space
    assert member(packed_space,batch)
    records = [[([0 if sites[i] == sites[0] else 1], [[xys[i][0]],[xys[i][1]]]) for i in unit]
               for unit in grouped.values()]
    expected = legacy.transformation(records)
    assert invoke(packed.transformation,batch) == expected

    # Insert a new person before an interleaved frame. Surviving units retain
    # their exact keys and numeric rows even though every offset moves.
    import pandas as pd
    frame = pd.DataFrame({"id": [(-2**63,2**63-1)[i//2] for i in order],
                          "site": [sites[i] for i in order],
                          "x": [xys[i][0] for i in order], "y": [xys[i][1] for i in order]})
    inserted = pd.concat([pd.DataFrame({"id": [-1], "site": [19], "x": [1.], "y": [1.]}),
                          frame], ignore_index=True)
    before = list(model._records(frame,None,domain))
    after = list(model._records(inserted,None,domain))
    assert after[0] == [((19,), [[1.],[1.]])] and after[1:] == before
    assert [key[0] for unit in before for key, _ in unit] == list(sites)
    auto = model.plan(domain)
    assert auto.transformation(before) == expected
    added = _moment_batch_value(5,[1,1],[0,1],[1.,1.,*raw],
                               words([19,*sites,0,*auxiliary]),words([0,1,3,5]))
    assert member(packed_space,added)
    assert auto.transformation(after) == invoke(packed.transformation,added)

    for d in (0,1,2):
        assert packed.transformation.map(d) == legacy.transformation.map(d)
    release_measure = packed.make_measurement(scale=0., retain_moments=True)
    states, retained = release_measure._finish(invoke(release_measure,batch))
    assert retained.statistics == tuple(expected) and retained.panel_moments("between")[0][-3:] == (18.5,60.5,200.5)
    assert states == packed.fit_from_moments(retained) == legacy.fit_from_moments(legacy.moments_from_release(expected,scale=0.))
    assert retained.panel_moments("within")[1].view.size == len(expected)
    interleaved = fixture_batch(order, offsets)
    assert member(packed_space, interleaved)
    interleaved_records = [
        [([int(sites[i] != sites[0])], [[xys[i][0]],[xys[i][1]]]) for i in order[start:start+2]]
        for start in (0,2)
    ]
    interleaved_draw = invoke(packed.transformation, interleaved)
    assert interleaved_draw == legacy.transformation(interleaved_records)
    interleaved_states, root = release_measure._finish(invoke(release_measure, interleaved))
    assert root.statistics == tuple(interleaved_draw)
    (within, w), (between, b) = (root.panel_moments(e) for e in effects[1:])
    assert between[-3:] == (14.5,46.5,152.5) and within == (6.5,26.5,120.5)
    assert root.noise.shares_draw(w) and w.shares_draw(b)
    assert tuple(s.coef_[0][0] for s in interleaved_states[-2:]) == (53/13,13/3)
    noisy = packed.make_measurement(scale=2**-12,retain_moments=True)
    assert noisy.check(1,dp.PrivacyBudget(zCDP=(1e14,0.)))
    noisy_states, noisy_root = noisy._finish(invoke(noisy,batch))
    assert packed.fit_from_moments(noisy_root) == noisy_states
    assert noisy_root.panel_moments("between")[1].view.rows == retained.panel_moments("between")[1].view.rows
    with case.assertRaises(dp.OpenDPException):
        _mixed_fit_plan(model,domain,metric,model._random_blocks(),batch_roles=())
    for slots, samples in [(300, [(257,257,2,2), (258,257,2,4)]),
                           (3, [(1,1,0,0), (2,1,0,2)])]:
        timed_model = dp.LinearModel("y ~ x + (1 | site)", person="id", time="slot",
                                     slots=slots, residual_covariance="lag_one", panel=effects,
                                     pooled_gain=8 if slots == 3 else 1)
        timed_domain = dp.grouped_moments_domain({"x":4.,"y":16.},max_units=3,max_rows_per_unit=2,
                                                 shared_inner=True,time_key=0,slots=slots)
        with case.assertRaises(dp.OpenDPException):
            _mixed_fit_plan(timed_model,timed_domain,metric,timed_model._random_blocks(),batch_roles=(1,))
        timed = _mixed_fit_plan(timed_model,timed_domain,metric,timed_model._random_blocks(),batch_roles=(1,0))
        timed_legacy = timed_model._fit_plan(_fit_space(timed_domain, metric))
        timed_old = timed_legacy.transformation
        assert all(timed.transformation.map(d) == timed_old.map(d) for d in (0,1,2))
        draws = []
        for ts in samples:
            # Exercise unsorted slots, gaps, duplicate slots, and an empty person.
            timed_batch = _moment_batch_value(4,[1,1],[1,0],raw,words([*ts,*sites]),words([0,2,2,4]))
            timed_records = [[([ts[i],int(sites[i] != sites[0])],[[xys[i][0]],[xys[i][1]]]) for i in unit]
                             for unit in grouped.values()]
            timed_records.insert(1, [])
            assert member(timed.transformation._input_space,timed_batch)
            actual = invoke(timed.transformation,timed_batch)
            expected_timed = timed_old(timed_records)
            assert [pack('>d', v) for v in actual] == [pack('>d', v) for v in expected_timed]
            draws.append(actual)
        assert draws[0] != draws[1]
        if slots == 3:  # Whole-calendar lag planner, not the sparse rational lag path.
            from opendp._privacy import calibrate
            budget = dp.PrivacyBudget(zCDP=(1.,0.))
            measured = calibrate(lambda s: timed.make_moment_measurement(scale=s),1,budget)
            release = measured._finish(invoke(measured,timed_batch))
            scale = release.noise.scale
            for plan in (timed,timed_legacy):
                assert plan.make_moment_measurement(scale=scale).check(1,budget)
                assert not plan.make_moment_measurement(scale=math.nextafter(scale,0.)).check(1,budget)
            # Compare retained readers and diagnostics on one finite perturbed draw.
            perturbed = [v+(i+1)*2**-10 for i,v in enumerate(draws[0])]
            a = timed.moments_from_release(perturbed,scale=2**-10)
            b = timed_legacy.moments_from_release(perturbed,scale=2**-10)
            assert a.noise.view.rows == b.noise.view.rows
            assert timed.fit_from_moments(a) == timed_legacy.fit_from_moments(b)
        invalid_time = _moment_batch_value(4,[1,1],[1,0],raw,words([slots,*ts[1:],*sites]),offsets)
        assert not member(timed.transformation._input_space,invalid_time)
    wrong = _moment_batch_value(4,[2],[0,1],raw,keys,offsets)
    assert not member(packed_space,wrong)
    assert not member(packed_space,_moment_batch_value(4,[1,1],[0,1],raw,keys,words([0,3,4])))
    assert member(packed_space,_moment_batch_value(4,[1,1],[0,1],raw,keys,words([0,0,2,4])))
    inserted = _moment_batch_value(5,[1,1],[0,1],[3.,9.,*raw],
                                   words([-7,*sites,0,257,2,257,2]),words([0,1,3,5]))
    assert member(packed_space,inserted)
    assert invoke(packed.transformation,inserted) == legacy.transformation([[([2],[[3.],[9.]])],*records])
    for os in (b'', offsets[:-1], words([1,2,4]), words([0,3,2,4]), words([0,2,3]), words([0,-1,4])):
        with case.assertRaises(dp.OpenDPException):
            _moment_batch_value(4,[1,1],[0,1],raw,keys,os)
    for ks in (keys[:-1], keys+b'\x00', words([-2**63,2**63-1,0,-1,-1,2,3,4])):
        with case.assertRaises(dp.OpenDPException):
            _moment_batch_value(4,[1,1],[0,1],raw,ks,offsets)
    with case.assertRaises(OverflowError):
        words([2**63])
    with case.assertRaises(dp.OpenDPException):
        _moment_batch_value(2**64-1,[1,1],[0,1],[],b'')
    # The actual n survives zero-width buffers.
    empty = dp.moments_domain([], max_rows=4)
    empty_space = space(empty,[])
    assert member(empty_space,_moment_batch_value(4,[],[],[],b''))
    assert not member(empty_space,_moment_batch_value(2**64-1,[],[],[],b''))
    assert member(packed_space,_moment_batch_value(0,[1,1],[0,1],[],b'',words([0])))
    for fixed in (False,True):
        rows = dp.moments_domain({"x":4.,"y":16.},max_rows=4,fixed=fixed)
        ordinary = dp.LinearModel("y ~ x",response_gram=True).plan(rows)
        old = ordinary.transformation
        new_space, new = bind_packed(ordinary,rows,[0,1])
        assert all(new.map(d) == old.map(d) for d in (0,1,2))
        assert not member(new_space,batch)
        bound = replace(ordinary,_bound=new)
        measurement = bound.make_measurement(scale=0.,retain_moments=True)
        intercept = dp.LinearModel("y ~ 1", response_gram=True).plan(rows)
        for indices in (perm, order):
            rs = fixture_batch(indices)
            records = [[[xys[i][0]],[xys[i][1]]] for i in indices]
            expected = old(records)
            assert member(new_space,rs) and invoke(new,rs) == expected
            states, root = measurement._finish(invoke(measurement,rs))
            full, narrowed = bound.project_moments(root), intercept.project_moments(root)
            assert full.statistics == root.statistics
            # Fixed-size plans omit their public count coordinate.
            assert tuple(full.statistics)[-5:] == (7.,21.,21.,73.,273.)
            assert tuple(narrowed.statistics)[-2:] == (21.,273.)
            assert root.noise.shares_draw(full.noise) and full.noise.shares_draw(narrowed.noise)
            assert states == bound.fit_from_moments(full) == ordinary.fit_from_moments(
                ordinary.moments_from_release(expected, scale=0.))
            assert intercept.fit_from_moments(narrowed)[0].intercept_[0] == 21/4

    # Multiple lanes per field and cross products, with cancellation
    # across the pairwise tree. Compare bits, not just Float equality.
    cols = {**{f"x{i}": (0,i) for i in range(8)}, "y": (1,0), "z": (1,1)}
    domain = dp.moments_domain([(8,2.**55),(2,2.)],max_rows=9,fixed=False)
    plan = dp.LinearModel("y + z ~ " + " + ".join(f"x{i}" for i in range(8)),columns=cols).plan(domain)
    packed_space, transform = bind_packed(plan,domain,[])
    rows = [[[a,1.,-0.,2.**-1074,1.,-1.,.5,-.5],[.5,-.5]]
            for a in (2.**53,1.,-2.**53,1.,.25,-.5,0.,1.,-1.)]
    for records in (rows, rows[::-1], []):
        payload = [x for row in records for field in row for x in field]
        batch = _moment_batch_value(len(records),[8,2],[],payload,b'')
        assert member(packed_space,batch)
        expected = plan.transformation(records)
        assert pack(f"{len(expected)}d",*expected) == pack(f"{len(expected)}d",*invoke(transform,batch))
    assert all(transform.map(k) == plan.transformation.map(k) for k in range(3))


check_packed_moment_batch()

# Heterogeneous grouped product: both coordinates reuse one occupied inner
# bucket, while the other outer groups must contribute no change.
product_domain = dp.grouped_moments_domain(
    [(1, 1.), (1, 3.)], max_units=100, max_rows_per_unit=1, shared_inner=True)
product_tx = dp.t.make_moments(product_domain, metric, requests=[
    {"reduce": [(0, 1, [0], [1], 1)]}])
positive, negative = [([0, 0], [[1.], [3.]])], [([0, 0], [[-1.], [-3.]])]
old = [positive]*63 + [[([1, 0], [[1.], [-3.]])]]
assert product_tx.map(1) - product_tx.map(0) == 9
assert product_tx.map(2) - product_tx.map(1) == 9
assert product_tx([negative])[0] == 3.
assert product_tx(old + [negative])[0] - product_tx(old)[0] == -8.8125
assert abs(product_tx([*old, [([0, 1], [[-1.], [3.]])]])[0] - product_tx(old)[0]) <= 9
scale = float(product_tx.map(1))
if Fraction(scale) < product_tx.map(1):
    scale = math.nextafter(scale, math.inf)
product_budget = dp.PrivacyBudget(zCDP=(.5, 0.))
assert (product_tx >> dp.m.then_gaussian(scale=scale)).check(1, product_budget)
assert not (product_tx >> dp.m.then_gaussian(scale=math.nextafter(scale, 0.))).check(1, product_budget)


# Equivalent spellings use the same evaluator on either side of the
# public row-cap / calendar-span crossover.
forward_reduce = {"lag_reduce": [(None, None, [0], [0], 1)]}
ordinary_forward = {"lag": (0, 0, 1)}
forward_fixtures = [
    ([([0], [[.5]]), ([1], [[.75]]), ([3], [[-1.]])], Fraction(3, 8)),
    ([([0], [[.5]]), ([1], [[.75]]), ([1], [[-.5]])], 0),
    ([([0], [[.5]]), ([2], [[.5]]), ([3], [[-.5]])], Fraction(-1, 4)),
]
for cap, slots in ((3, 32), (40, 4)):
    domain = dp.grouped_moments_domain(
        [(1, 1.)], max_units=4, max_rows_per_unit=cap, shared_inner=True, time_key=0, slots=slots)
    a, b = {"reduction": [forward_reduce]}, {"calendar": [ordinary_forward]}
    plans = [dp.t.compile_moment_views(domain, metric, consumers=uses)
             for uses in (a, b, {**a, **b}, {**b, **a})]
    baseline, _ = plans[0]
    assert baseline.map(1)-baseline.map(0) <= 3
    for tx, views in plans:
        assert tx.output_domain.size == 1
        assert [tx.map(d) for d in range(3)] == [baseline.map(d) for d in range(3)]
        for unit, expected in [([], 0), *forward_fixtures]:
            z = tx([unit])
            assert z == baseline([unit])
            for view in views.values():
                assert isinstance(view, dp.t.MomentView) and view.size == len(view) == 1
                assert view.exact(z) == [expected] and view(z) == [float(expected)]
                assert view.adjoint([2]) == [2]

# The executable upper-triangle encoding uses the joint field norm.
for width in (3, 5):
    domain = dp.grouped_moments_domain(
        [(width, 1.)], max_units=4, max_rows_per_unit=3, shared_inner=True, time_key=1, slots=32)
    coords = [(i, j) for i in range(width) for j in range(i, width)]
    rows = [
        [[.5] + [0.]*(width-1), [0., .5] + [0.]*(width-3) + [.5], [.5] + [0.]*(width-2) + [-.5]],
        [[0., .5] + [0.]*(width-2), [.5] + [0.]*(width-1)],
    ]
    sites, times = [[0, 0, 1], [0, 0]], [[0, 1, 2], [2, 3]]
    units = [[([site, time], [x]) for site, time, x in zip(ss, ts, zs, strict=True)]
             for ss, ts, zs in zip(sites, times, rows, strict=True)]
    site_tx, _ = dp.t.compile_moment_views(domain, metric, consumers={"site": [average_site]})
    assert site_tx.map(1)-site_tx.map(0) == 3
    for divisor, limit in ((None, 6), ("unit", 2)):
        triangle = [
            {"lag_reduce": [(0, divisor, [i], [j], 1), (0, divisor, [j], [i], 1)]}
            for i, j in coords
        ]
        asymmetric = {"lag_reduce": [(0, divisor, [0], [1], 1)]}
        tx, views = dp.t.compile_moment_views(domain, metric, consumers={"triangle": triangle})
        mixed, mv = dp.t.compile_moment_views(domain, metric, consumers={
            "triangle": triangle, "other": [asymmetric, average_site]})
        assert tx.output_domain.size == len(coords)
        assert mixed.output_domain.size == len(coords) + 2
        for transform, bound_sq in ((tx, limit**2), (mixed, limit**2+9+(limit//2)**2)):
            radius = transform.map(1)-transform.map(0)
            assert bound_sq <= radius**2 <= bound_sq + Fraction(1, 10**12)
        target = [
            sum(Fraction(x[i])*Fraction(y[j]) / (len(unit) if divisor else 1)
                for unit in units
                for (ki, (x,)), (kj, (y,)) in product(unit, repeat=2)
                if ki[0] == kj[0] and abs(ki[1]-kj[1]) == 1)
            for i, j in coords
        ]
        for transform, view in ((tx, views["triangle"]), (mixed, mv["triangle"])):
            assert all(abs(x-y) <= transform.map(0)/2
                       for x, y in zip(view.exact(transform(units)), target, strict=True))

for domain, bound, fixtures in [
    (cov_domain(5, 5), 5, layouts),
    (ragged_domain, 3, [ragged, [], duplicate, [p[::-1] for p in ragged[::-1]],
        *(ragged[:i] + ragged[i+1:] for i in range(len(ragged)))]),
]:
    consumers = {"covariance": [covariance], "forward": [yy_forward]}
    transform, views = dp.t.compile_moment_views(domain, metric, consumers=consumers)
    repeated, new_views = dp.t.compile_moment_views(domain, metric, consumers={
        "traces": [average_site, count_site], "repeat": [covariance, yy_forward],
        **dict(reversed(tuple(consumers.items()))),
    })
    assert transform.output_domain.size == repeated.output_domain.size
    assert [transform.map(d) for d in range(3)] == [repeated.map(d) for d in range(3)]
    assert views["covariance"] == new_views["covariance"]
    isolated = dp.t.make_moments(domain, metric, requests=[average_site])
    assert isolated.map(1)-isolated.map(0) == bound
    assert transform.map(2)-transform.map(1) == transform.map(1)-transform.map(0)
    direct_cov = (domain, metric) >> dp.t.then_moments(requests=[count_site, covariance, yy_forward, average_site])
    for units in fixtures:
        expected = covariance_reference(units)
        z = transform(units)
        assert z == repeated(units)
        view = views["covariance"]
        exact = view.exact(z)
        decoded = view(z)
        assert len(decoded) == 132
        E = transform.map(0)/2
        for i, (e, v, native, rounding) in enumerate(zip(expected, exact, decoded,
                view.rounding_error_bounds(z), strict=True)):
            loading = view.adjoint([int(i == j) for j in range(len(view))])
            assert abs(v-e) <= E * sum(map(abs, loading))
            assert abs(Fraction(native)-v) <= rounding
        direct_z = direct_cov(units)
        target = [expected[d64], *expected, expected[95]/2, expected[d46]]
        assert len(direct_z) == len(target)
        assert all(abs(Fraction(x)-y) <= direct_cov.map(0)/2
                   for x, y in zip(direct_z, target, strict=True))

    assert views["covariance"].size == transform.output_domain.size
    assert len(views["covariance"]) == 132
    contrast = [0]*132
    contrast[95], contrast[d66], contrast[d46], contrast[d64] = 1, 2, 3, -4
    adjoint = views["covariance"].adjoint(contrast)
    z = transform(fixtures[0])
    assert sum(Fraction(v)*w for v,w in zip(z, adjoint, strict=True)) == sum(
        q*w for q,w in zip(views["covariance"].exact(z), contrast, strict=True))
    scale = math.nextafter(float(transform.map(1)), math.inf)
    release = transform >> dp.m.then_gaussian(scale=scale)
    assert release.check(1, dp.PrivacyBudget(zCDP=(.5, 0.)))
    noisy = release(fixtures[0])
    answer = new_views["covariance"].exact(noisy)
    for view in new_views.values():
        assert all(abs(Fraction(v)-q) <= e for v, q, e in
                   zip(view(noisy), view.exact(noisy), view.rounding_error_bounds(noisy), strict=True))
    decoded = new_views["covariance"](noisy)
    assert new_views["traces"](noisy) == [decoded[d46], decoded[d64]]
    assert answer[80] == answer[d66] == answer[d61]
    assert answer[95] == 2*new_views["forward"].exact(noisy)[0]
    assert answer[d56] == answer[d65] == 0
    assert new_views["traces"].exact(noisy) == [answer[d46], answer[d64]]
    assert new_views["repeat"].exact(noisy) == answer + new_views["forward"].exact(noisy)


    cv, fv, tv = (new_views[name] for name in ("covariance", "forward", "traces"))
    yy = [int(i == 95) for i in range(len(cv))]
    site_average = [int(i == d46) for i in range(len(cv))]
    cov = cv.ideal_covariance(yy, fv, [1], scale=scale)
    assert cov > 0
    assert (cv.ideal_covariance(yy, cv, yy, scale=scale)
            + fv.ideal_covariance([2], fv, [2], scale=scale) - 4*cov) == 0
    assert cv.ideal_covariance(site_average, tv, [1, 0], scale=scale) > 0
    cross = cv.ideal_covariance(contrast, fv, [1], scale=scale)
    assert 0 < cross**2 < (cv.ideal_covariance(contrast, cv, contrast, scale=scale)
                            * fv.ideal_covariance([1], fv, [1], scale=scale))
    for decode in (cv, cv.exact, cv.rounding_error_bounds):
        try:
            decode([])
        except ValueError:
            pass
        else:
            raise AssertionError("incorrect encoded width accepted")
    try:
        cv.ideal_covariance(yy, views["forward"], [1], scale=scale)
    except ValueError:
        pass
    else:
        raise AssertionError("ideal covariance combined separate plans")

for invalid in (
    {"lag_reduce": [(None, "key", [], [], 1)]},
    {"lag_reduce": [(None, None, [3], [], 1)]},
    {"covariance": (cov_design, [("all", [(1, [], [])]), cov_components[-1]])},
):
    try:
        dp.t.make_moments(ragged_domain, metric, requests=[invalid])
    except dp.OpenDPException as exc:
        assert exc.variant == "FFI"
    else:
        raise AssertionError("invalid lag operation accepted")

wide = dp.grouped_moments_domain([(32, 1.)], max_units=2, max_rows_per_unit=2)
sparse_data = [[(0, [[1.] + [0.]*31]), (0, [[0.]*31 + [1.]])]]
for outer, inner, radius in [("unit", "all", 2), (0, "unit", 2), (0, "all", 6)]:
    sparse_request = {"reduce": [(outer, inner, [0]*8, [31]*8, 1)]}
    sparse = dp.t.make_moments(wide, dp.symmetric_distance(), requests=[sparse_request])
    assert sparse(sparse_data) == [0.5]
    assert sparse.map(1)-sparse.map(0) == radius
    sparse_grouped_request = {"grouped": [0]*8, "grouping": (outer, inner),
                              "selected": [(0, 32**8-1)]}
    sparse_direct = dp.t.make_moments(wide, dp.symmetric_distance(), requests=[sparse_grouped_request])
    assert sparse_direct(sparse_data) == sparse(sparse_data) and sparse_direct.map(1) == sparse.map(1)
    sparse_grouped, sparse_views = _compile_moment_views(wide, dp.symmetric_distance(), consumers={
        "grouped": [sparse_grouped_request], "pair": [sparse_request],
    })
    assert sparse_grouped.output_domain.size == 1
    assert sparse_grouped(sparse_data) == sparse_views["grouped"](sparse_grouped(sparse_data)) == sparse(sparse_data)
    assert sparse_grouped.map(1) == sparse.map(1)


def check_joint_second_moments():
    from itertools import combinations
    from math import isclose, sqrt
    from opendp.fitting import bind_fit, compile_fit

    def polynomial(terms):
        return {"coordinates": [[(1., t)] for t in terms]}

    def records(z):
        return [[v] for v in z]

    def assert_rounding(tx, view, rows, terms):
        physical = tx(rows)
        exact = view.exact(physical)
        rounded = view(physical)
        for t, weights, a, b, r in zip(terms, view.rows, exact, rounded,
                                        view.rounding_error_bounds(physical), strict=True):
            reference = sum((math.prod(Fraction(row[i][j]) for i, j in t) for row in rows), Fraction())
            assert (a-reference)**2 <= (tx.map(0)/2)**2 * sum(w*w for _, w in weights)
            assert abs(Fraction(b)-a) <= r

    for q in (3, 4, 17):
        names = ("y", *(f"x{i}" for i in range(1, q)))
        indices = [(i, 0) for i in range(q)]
        sums = [(i,) for i in indices]
        squares = [(i, i) for i in indices]
        pairs = list(combinations(indices, 2))
        model = dp.LinearModel("y ~ " + " + ".join(names[1:]), alpha=1.)
        for fixed in (True, False):
            cap = 2 if fixed else 10**8
            domain = dp.moments_domain(dict.fromkeys(names, 1.), fixed=fixed, max_rows=cap)
            # Put the response square in a separate compact Gram and reverse
            # both the logical request list and the order of each pair.
            terms = [*(() if fixed else ((),)), *sums, *pairs, *squares]
            body = polynomial([t[::-1] for t in reversed(terms[:-q] + squares[1:])])
            gram = {"blocks": [(1., (0,), 1.414213562373095)]}
            tx, views = dp.t.compile_moment_views(domain, dp.symmetric_distance(), consumers={
                "all": [polynomial(terms)], "reordered": [gram, body, gram],
            })
            plan = compile_fit(domain, models=[model], response_gram=True)
            baseline = plan.transformation
            assert tx.output_domain.size == baseline.output_domain.size == len(terms)
            assert [tx.map(d) for d in range(3)] == [baseline.map(d) for d in range(3)]
            v = views["all"]
            assert views["reordered"].rows == (v.rows[-q], *v.rows[-1:-q:-1],
                                                  *v.rows[:-q][::-1], v.rows[-q])
            a = records([1.] * q)
            b = records([-1.] * ((q+1)//2) + [1.] * (q-(q+1)//2))
            interior = records([.3, -.25, .75] + [0.]*(q-3))
            inputs = [a, interior]
            assert baseline(inputs) == tx(inputs)
            assert_rounding(tx, v, inputs, terms)
            if fixed:
                old, new = tx([a, a]), tx([a, b])
                dist_sq = sum((Fraction(l)-Fraction(r))**2 for l, r in zip(old, new, strict=True))
                expected = 4 * ((q+1)**2//4)
                assert dist_sq == expected
                assert tx.map(1) == tx.map(0)
                assert isclose(float(tx.map(2)-tx.map(0)), sqrt(expected), rel_tol=1e-15)
                k = 1 / v.rows[-1][0][1]**2
                limit = Fraction(q+3, 2) - Fraction(int(q % 2 == 0), q)
                assert 0 <= limit-k <= Fraction(1, 10**13)
                continue

            offset = q*(q+1)//2
            at_zero = tx([records([0.]*q)])
            at_axis = tx([records([1.] + [0.]*(q-1))])
            alpha = (Fraction(at_zero[offset])-1)/q**2
            B = Fraction(at_axis[offset+1])-Fraction(at_axis[offset+2])
            A = 1+q*(q+1)*alpha
            assert 0 < alpha and 1 < B and A*A <= 1+Fraction((q+1)*(q+3),2)
            assert B*B <= q+Fraction(5,2)
            assert sum(map(Fraction, at_axis[offset:])) == 2
            assert sum(map(Fraction, at_axis[offset+1:])) - q*Fraction(at_axis[offset]) == A*(1-q)
            radius_sq = (q+1)*(q+2)//2
            assert isclose(float(tx.map(1)-tx.map(0)), sqrt(radius_sq), rel_tol=1e-15)
            assert sum(Fraction(j)**2 for j in tx([a])) == radius_sq
            assert all(v.rows[j] == ((j-1, Fraction(1)),) for j in range(1, offset+1))
            e = lambda i: [int(j == i) for j in range(len(terms))]
            mass, square = e(0), e(len(terms)-q)
            contrast = [a-b for a, b in zip(square, e(len(terms)-q+1), strict=True)]
            covariance = lambda l, r: v.ideal_covariance(l, v, r, scale=1.)
            assert covariance(mass, mass) == Fraction(1,q+1) * (1+q/A**2)
            assert covariance(square, square) == Fraction(1,q+1)*(1+1/(q*A**2)) + Fraction(q-1,q)/B**2
            assert covariance(contrast, contrast)/2 == 1/B**2
            assert covariance(mass, square) == Fraction(1,q+1)*(1-1/A**2)
            if q != 3:
                continue
            for corner in product((0., 1., -1.), repeat=q):
                assert sum(Fraction(vv)**2 for vv in tx([records(corner)])) <= radius_sq

            # Both full and projected fits use one nonzero draw. Decode it
            # independently with the inverse on the mass and square totals.
            rows = [records(z) for z in product((-.75, .75), repeat=q)]
            sigma = 1/64
            release = (tx >> dp.m.then_gaussian(scale=sigma))(rows)
            retained = plan.moments_from_release(release, scale=sigma)
            named = dp.LinearModel("y ~ x1 + x2", alpha=1., columns=dict(zip(names, range(q), strict=True)))
            bound = bind_fit(tx, models=[named], response_gram=True)
            assert bound.moments_from_release(release, scale=sigma).statistics == retained.statistics
            m, *squares_release = map(Fraction, release[offset:])
            T = sum(squares_release)
            L = T-q*m
            m_original = m+q*alpha/A*L
            beta = (B-1)/q
            s0, s1, s2 = [s-alpha/A*L-beta/B*(q*s-T) for s in squares_release]
            sy, sx1, sx2, xy1, xy2, x12 = map(Fraction, release[:offset])
            assert v.exact(release) == [m_original, sy, sx1, sx2, xy1, xy2, x12, s0, s1, s2]
            target = compile_fit(domain, models=[dp.LinearModel("y ~ x1", alpha=1.)])
            projected = target.project_moments(retained)
            assert projected.noise.view.size == retained.noise.view.size == 10
            assert projected.noise.view.adjoint([1,0,0,0,0]) == v.adjoint(mass)
            if "np" in globals():
                gram = np.array([[m_original,sx1,sx2],[sx1,s1+1,x12],[sx2,x12,s2+1]], dtype=float)
                rhs = np.array([sy,xy1,xy2], dtype=float)
                for use, moments, width in ((plan,retained,3),(target,projected,2)):
                    state, = use.fit_from_moments(moments)
                    independent = np.linalg.solve(gram[:width,:width], rhs[:width])
                    np.testing.assert_allclose((*state.intercept_, *state.coef_[0]), independent,
                                               rtol=0, atol=2e-12)

    # Structural exclusions and a large rounding allowance keep alias reads.
    domain = dp.moments_domain({"y":1., "x1":1., "x2":1.}, fixed=False, max_rows=8)
    terms = [(), *[(i,) for i in indices[:3]], *[(i,i) for i in indices[:3]],
             *combinations(indices[:3], 2)]
    ordinary = polynomial(terms)
    scaled = {"coordinates": [[(2. if j == 0 else 1., t)] for j, t in enumerate(terms)]}
    incompatible = dp.moments_domain({"y":1., "x1":1., "x2":2.}, fixed=False, max_rows=8)
    large_cap = dp.moments_domain([(1,1.)]*3, fixed=False, max_rows=10**11)
    for d, request in ((domain, polynomial(terms[:-1])), (domain, scaled), (incompatible, ordinary),
                       (large_cap, ordinary)):
        transformation, views = dp.t.compile_moment_views(d, dp.symmetric_distance(), consumers={"raw": [request]})
        view = views["raw"]
        assert len(view) == transformation.output_domain.size
        assert all(len(row) == 1 for row in view.rows)


check_joint_second_moments()


def check_grouped_formula_fits():
    from unittest import TestCase

    raises = TestCase().assertRaises
    bounds = {"x": 1., "y": 2.}
    settings = dict(person="person", max_units=12, max_rows_per_unit=4, bounds=bounds)
    model = dp.LinearModel("y ~ x + (1 | person)", **settings)
    plan = model.plan()

    def rows(shifts, x=(-1., 1.), groups="ABCC"):
        units = {}
        for person, u, v in zip(groups, shifts, (.25, -.25, .25, -.25), strict=True):
            units.setdefault(person, []).extend(([], [[t], [.25 + .5*t + u + v*t]]) for t in x)
        return list(units.values())

    records = rows((-.5, -.5, .5, .5))
    physical = plan.transformation(records)
    moments = plan.moments_from_release(physical, scale=0)
    state, = plan.fit_from_moments(moments)
    assert (state.intercept_, state.coef_) == ((.25,), ((.5,),))
    assert state.variance_components.status == 'interior'
    assert state.variance_components.blocks['person']['(Intercept)', '(Intercept)'] == 17/80
    assert state.variance_components.residual == 1/10
    high_scale, = plan.fit_from_moments(plan.moments_from_release(physical, scale=64))
    assert high_scale.variance_components.status == 'noise_dominated'
    assert high_scale.variance_components.blocks is None
    assert high_scale.coef_ == state.coef_
    noisy_states, retained = plan.make_measurement(scale=2.**-12, retain_moments=True)(records)
    assert noisy_states == plan.fit_from_moments(retained)
    assert retained.noise.scale_source == 'measurement'
    model.moments_ = moments
    fixed = model.refit('y ~ x')
    assert fixed.coef_ == state.coef_ and fixed.variance_components is None
    selected = model.project('y ~ 1 + (1 | person)')
    assert selected.noise.shares_draw(moments.noise)
    assert selected._plan.fit_from_moments(selected) == (model.refit('y ~ 1 + (1 | person)'),)
    deficient = rows((-.5, -.5, .5, .5), x=(0., 0.))
    for fixture, status in [
        (rows((0., 0., 0., 0.)), 'boundary'),
        ([[row] for unit in records for row in unit], 'unavailable_counts'),
        (deficient, 'fixed_rank'),
        ([[row] for unit in deficient for row in unit], 'fixed_rank'),
    ]:
        fitted, = plan.fit_from_moments(plan.moments_from_release(plan.transformation(fixture), scale=0))
        assert fitted.variance_components.status == status and math.isfinite(fitted.intercept_[0])
    from opendp._backend import _Code
    from opendp.fitting import _fit_space
    scalar_domain = dp.grouped_moments_domain(bounds, max_units=12, max_rows_per_unit=4)
    fixed_model = dp.LinearModel('y ~ x', **settings)
    packed_person = fixed_model.plan(scalar_domain)
    logical_person = fixed_model._fit_plan(_fit_space(scalar_domain, packed_person.transformation.input_metric))
    # Scalar record keys are not equality keys. Keep a wide key and an empty
    # unit in the fixture while both representations use protected-unit boundaries.
    scalar_records = [[((1 << 64) - 1 if j % 2 == 0 else j, fields)
                       for j, (_, fields) in enumerate(unit)] for unit in records] + [[]]
    assert packed_person.transformation._input_space._carrier == _Code.MOMENT_BATCH
    assert logical_person.transformation._input_space._carrier != _Code.MOMENT_BATCH
    pack = lambda xs: tuple(struct.pack('=d', x) for x in xs)
    physical = packed_person.transformation(scalar_records)
    assert pack(physical) == pack(logical_person.transformation(scalar_records))
    for d in (0, 1, 2):
        assert packed_person.transformation.map(d) == logical_person.transformation.map(d)
    for scale in (0., 64.):
        measured = packed_person.make_measurement(scale=scale, retain_moments=True)
        reference = logical_person.make_measurement(scale=scale, retain_moments=True)
        for d in (0, 1, 2):
            assert measured.map(d).delta([0., 1., 512.]) == reference.map(d).delta([0., 1., 512.])
    state, retained = packed_person.make_measurement(scale=0., retain_moments=True)(scalar_records)
    reference_state, reference_draw = logical_person.make_measurement(scale=0., retain_moments=True)(scalar_records)
    assert state == reference_state == logical_person.fit_from_moments(retained)
    assert pack(retained.statistics) == pack(reference_draw.statistics)
    assert logical_person.project_moments(retained).noise.shares_draw(retained.noise)
    with raises(OverflowError):
        packed_person.transformation([[(-1, scalar_records[0][0][1])]])

    for wrong in [
        dp.LinearModel("y ~ x + (1 | x)", **settings),
        dp.LinearModel("y ~ x + (1 | person)", **settings, alpha=1),
    ]:
        with raises((ValueError, dp.OpenDPException)):
            wrong.plan()

    try:
        import pandas as pd
    except ImportError:
        return
    table = pd.DataFrame([
        (name, level, x, .25+.5*x+u+v*x)
        for name, level, u, v in zip("ABCC", "ABAB", (-.5,-.5,.5,.5), (.25,-.25,.25,-.25), strict=True)
        for x in (-1., 1.)], columns=["person", "g", "x", "y"])
    unit, loss = dp.unit_of(contributions=1), dp.loss_of(rho=1e8)
    factor_fit = dp.LinearModel("y ~ x * factor(g) + (1 | person)", person="person",
        bounds={"x":1., "g":None, "y":2.}, schema={"g":{"levels":["A","B"],"other":"B"}},
        max_units=12, max_rows_per_unit=4, retain_moments=True)
    factor_fit.fit(table, privacy_unit=unit, privacy_loss=loss)
    assert factor_fit.refit("y ~ x + (1 | person)").variance_components.status == "interior"
    assert factor_fit.refit("y ~ 1 + (1 | person)").rank_ == 0
    assert factor_fit.refit("y ~ 0 + x + (1 | person)").intercept_ == (0.,)
    assert factor_fit.refit("y ~ x").variance_components is None
    assert all(math.isfinite(v) for v in factor_fit.predict(table[["x","g"]]))
    with raises(ValueError):
        factor_fit.fit(table.drop(columns="person"), privacy_unit=unit, privacy_loss=loss)


def check_formula_residual_crossproducts():
    from unittest import TestCase

    domain = dp.moments_domain({"x": 1., "z": 1., "y": 3.}, fixed=False, max_rows=4)
    make = lambda formula, gram=True: dp.LinearModel(formula, response_gram=gram).plan(domain)
    source = make("y ~ x + z")
    rows = [[[x], [z], [x+2*z]] for x, z in product((-1., 1.), repeat=2)]
    release = source.moments_from_release(source.transformation(rows))
    xplan, zplan = make("y ~ x"), make("y ~ z")
    xm, zm = xplan.project_moments(release), zplan.project_moments(release)
    zfit, = zm.fit(0.)
    assert zfit.coef_ == ((2.,),) and zm.residual_crossproducts(zfit) == ((4.,),)
    s = xm.summary
    assert s.response_gram[0][0] - 4*s.feature_response[0][0] + 4*s.feature_gram[0][0] == 20
    with TestCase().assertRaisesRegex(ValueError, "incompatible design"):
        xm.residual_crossproducts(zfit)
    swapped_domain = dp.moments_domain({"z": 1., "x": 1., "y": 3.}, fixed=False, max_rows=4)
    swapped = dp.LinearModel("y ~ z", response_gram=True).plan(swapped_domain)
    swapped_rows = [[[z], [x], [x+2*z]] for x, z in product((-1., 1.), repeat=2)]
    swapped_moments = swapped.moments_from_release(swapped.transformation(swapped_rows))
    swapped_fit, = swapped_moments.fit(0.)
    assert xm._payload[0] == swapped_moments._payload[0]
    assert swapped_moments.residual_crossproducts(swapped_fit) == ((4.,),)
    with TestCase().assertRaisesRegex(ValueError, "incompatible design"):
        xm.residual_crossproducts(swapped_fit)
    with TestCase().assertRaisesRegex(ValueError, "Incompatible named columns"):
        swapped.project_moments(xm)
    with TestCase().assertRaisesRegex(ValueError, "Incompatible named columns"):
        swapped.fit_from_moments(xm)
    independent = make("y ~ x", False)
    ridge, = independent.fit_from_moments(release)
    assert xm.residual_crossproducts(ridge) == ((16.,),)
    ridge, = xm.fit(2.)
    assert abs(xm.residual_crossproducts(ridge)[0][0] - (16 + 4/9)) < 1e-12
    if "np" not in globals():
        return
    try:
        import pandas as pd
    except ImportError:
        return
    rows = pd.DataFrame([(x,z, 1+x+2*z+.25*x*z, 2-x+z, 1+(x>0))
                         for x,z in product((-1.,1.), repeat=2)], columns=["x","z","a","b","w"])
    estimator = dp.LinearModel("a + b ~ x * z", bounds=dict(x=1.,z=1.,a=5.,b=5.,w=2.),
                               max_rows=8, weight="w", response_gram=True, retain_moments=True)
    estimator.fit(rows, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e8))
    retained = estimator.moments_
    s = retained.summary
    g = np.block([[np.array([[s.mass]]), np.array([s.feature_sums])],
                  [np.array([s.feature_sums]).T, np.array(s.feature_gram)]])
    cross = np.vstack((s.response_sums, np.array(s.feature_response).T))
    for fit in estimator.refit(penalties=(.25,2.)):
        b = np.vstack((fit.intercept_, np.array(fit.coef_).T))
        expected = np.array(s.response_gram) - b.T@cross - cross.T@b + b.T@g@b
        np.testing.assert_allclose(retained.residual_crossproducts(fit), expected, atol=1e-12)
    from unittest.mock import patch
    with patch("opendp.fitting._compile_fit", side_effect=AssertionError("projection compiled a workload")):
        projected = estimator.project("b ~ x * z", response_gram=True)
    assert projected.noise.shares_draw(retained.noise)
    np.testing.assert_allclose(projected.residual_crossproducts(projected.fit(2.)[0]),
                               [[retained.residual_crossproducts(retained.fit(2.)[0])[1][1]]], atol=1e-12)


check_grouped_formula_fits()


def check_grouped_factor_set():
    from opendp.fitting import _fit_space
    from itertools import product
    from unittest import TestCase
    from unittest.mock import patch
    import numpy as np

    bounds = dict(x=1, g=None, h=None, y=16)
    schema = {name: dict(levels=['A','B'], other='B') for name in ('g','h')}
    args = dict(max_units=5, max_rows_per_unit=8, schema=schema)
    model = dp.LinearModel('y ~ x * factor(g) * factor(h)', person='id', panel=('pooled','within'))
    cases = list(product((-1,1), (0,1), (0,1)))
    units, designs, responses = [], [], []
    names = ('x','factor(g)[B]','x:factor(g)[B]','factor(h)[B]',
             'x:factor(h)[B]','factor(g)[B]:factor(h)[B]','x:factor(g)[B]:factor(h)[B]')
    for person in range(4):
        unit, design, response = [], [], []
        for j, (x,g,h) in enumerate(cases):
            if j == person:
                continue
            y = x + 2*g - 3*h + 4*x*g*h + person
            unit.append(((1 << 64)-1 if j%2 else j, [[x],[g],[h],[y]]))
            design.append([x,g,x*g,h,x*h,g*h,x*g*h]); response.append(y)
        units.append(unit); designs.append(np.array(design)); responses.append(np.array(response))
    units.append([])
    X, Y = np.concatenate(designs), np.concatenate(responses)
    Xw = np.concatenate([x-x.mean(axis=0) for x in designs])
    Yw = np.concatenate([y-y.mean() for y in responses])
    pooled = np.linalg.lstsq(np.c_[np.ones(len(Y)),X],Y,rcond=None)[0]
    within = np.linalg.lstsq(Xw,Yw,rcond=None)[0]

    for shared_inner in (False, True):
        domain = dp.grouped_moments_domain(bounds, shared_inner=shared_inner, **args)
        data = [[([key],row) for key,row in unit] for unit in units] if shared_inner else units
        plan = model.plan(domain)
        logical = model._fit_plan(_fit_space(domain, plan.transformation.input_metric))
        raw = plan.transformation(data)
        assert tuple(map(float.hex,raw)) == tuple(map(float.hex,logical.transformation(data)))
        measured = plan.make_measurement(scale=0., retain_moments=True)
        reference = logical.make_measurement(scale=0., retain_moments=True)
        fits, retained = measured(data)
        assert fits == reference(data)[0] == logical.fit_from_moments(retained)
        noisy = plan.make_measurement(scale=64.)
        noisy_reference = logical.make_measurement(scale=64.)
        for d in (0,1,2):
            assert plan.transformation.map(d) == logical.transformation.map(d)
            assert noisy.map(d).delta([0.,1.]) == noisy_reference.map(d).delta([0.,1.])
        assert fits[0].feature_names_ == fits[1].feature_names_ == names
        np.testing.assert_allclose((*fits[0].intercept_,*fits[0].coef_[0]),pooled,atol=1e-12)
        np.testing.assert_allclose(fits[1].coef_[0],within,atol=1e-12)
        model.moments_ = retained
        with patch('opendp.fitting._grouped_linear_plan', side_effect=AssertionError('replanned grouped release')):
            view = model.project('y ~ factor(g) * factor(h) + x')
            assert view.noise.shares_draw(retained.noise)
        changed = dp.grouped_moments_domain(bounds, shared_inner=shared_inner, **dict(
            args, schema=dict(schema, h=dict(levels=['B','A'],other='B'))))
        with TestCase().assertRaises(dp.OpenDPException):
            model.plan(changed).project_moments(retained)
        invalid = dp.LinearModel('y ~ factor(g):factor(h)', person='id')
        with TestCase().assertRaises(dp.OpenDPException):
            invalid.plan(domain)

    mixed_formula = model.formula + ' + (1 | id) + (1 | site)'
    mixed = dp.LinearModel(mixed_formula, person='id', panel=('pooled','within'))
    plan = mixed.plan(domain)
    logical = mixed._fit_plan(_fit_space(domain, plan.transformation.input_metric))
    data = [[([key if key < 2**63 else 2**53+1],row) for key,row in unit] for unit in units]
    raw = plan.transformation(data)
    assert tuple(map(float.hex,raw)) == tuple(map(float.hex,logical.transformation(data)))
    fits, retained = plan.make_measurement(scale=0., retain_moments=True)(data)
    assert fits == plan.fit_from_moments(retained) == logical.make_measurement(scale=0.)(data)
    assert fits[0].variance_components is not None and fits[0].feature_names_ == names
    # The treatment-coded columns here are literally the two numeric 0/1 markers.
    indicators = dp.grouped_moments_domain(dict(bounds,g=1,h=1),shared_inner=True,
                                          max_units=5,max_rows_per_unit=8)
    direct = dp.LinearModel('y ~ x * g * h + (1 | id) + (1 | site)',person='id').plan(indicators)
    explicit, = direct.make_measurement(scale=0.)(data)
    assert explicit.variance_components == fits[0].variance_components
    np.testing.assert_allclose((*fits[0].intercept_,*fits[0].coef_[0]),pooled,atol=1e-12)
    np.testing.assert_allclose(fits[2].coef_[0],within,atol=1e-12)
    for d in (0,1,2):
        assert plan.transformation.map(d) == logical.transformation.map(d)
        assert (plan.make_measurement(scale=64.).map(d).delta([0.,1.]) ==
                logical.make_measurement(scale=64.).map(d).delta([0.,1.]))
    mixed.moments_ = retained
    _, panel_noise = retained.panel_moments('within')
    assert panel_noise.shares_draw(retained.noise)
    from opendp.fitting import _call

    def no_constructor(name, *args):
        assert name != 'make_mixed_fit_layout', 'compiled a workload for a retained mixed draw'
        return _call(name, *args)

    subformula = 'y ~ x + factor(g) * factor(h) + (1 | id)'
    with patch('opendp.fitting._call', side_effect=no_constructor):
        view = mixed.project(subformula)
        assert view.noise.shares_draw(retained.noise)
        assert mixed.refit(subformula) == view._plan.fit_from_moments(view)[0]
        root_covariance = mixed.project(mixed_formula)
        with TestCase().assertRaises(dp.OpenDPException):
            root_covariance._plan.project_moments(view)
    with TestCase().assertRaises(ValueError):
        dp.LinearModel(model.formula + ' + (1 + h | site)', person='id').plan(domain)


check_grouped_factor_set()
check_formula_residual_crossproducts()


def check_joint_formula_fits():
    from unittest import TestCase
    from opendp.fitting import compile_fit

    bounds = dict(x=1., z=1., w=1., y=4., u=4.)
    domain = dp.moments_domain(bounds, max_rows=8, fixed=False)
    models = [dp.LinearModel("y ~ x + z"), dp.LinearModel("u ~ x + w")]
    plan = compile_fit(domain, models=models)
    reorder = compile_fit(domain, models=[models[1], models[0], models[0]])
    rows = [[[x], [z], [w], [x+z], [x+w]] for x, z, w in product((-1., 1.), repeat=3)]
    physical = plan.transformation(rows)
    assert len(physical) == 15 and reorder.transformation(rows) == physical
    assert plan.transformation.map(1) == reorder.transformation.map(1)
    # Both reverse regressions cover the same six moments, but in different
    # formula order. The physical draw and calibration must not follow that order.
    mutual = [dp.LinearModel("y ~ x"), dp.LinearModel("x ~ y")]
    forward = compile_fit(domain, models=mutual, response_gram=True)
    backward = compile_fit(domain, models=mutual[::-1], response_gram=True)
    forward_draw = forward.transformation(rows)
    assert len(forward_draw) == 6 and forward_draw == backward.transformation(rows)
    for d in (0, 1, 2):
        assert forward.transformation.map(d) == backward.transformation.map(d)
    shared = forward.moments_from_release(forward_draw, scale=.25)
    assert forward.fit_from_moments(shared) == backward.fit_from_moments(shared)[::-1]
    dense = compile_fit(domain, models=[dp.LinearModel("y + u ~ x + z + w")])
    assert len(dense.transformation(rows)) == 18
    draw = [v+(i+1)/1024 for i, v in enumerate(physical)]
    release = plan.moments_from_release(draw, scale=.25)
    assert len(release.statistics) == 15
    fitted = plan.fit_from_moments(release)
    assert reorder.fit_from_moments(release) == (fitted[1], fitted[0], fitted[0])
    path_models = [models[0], models[1], dp.LinearModel("y ~ x + z", alpha=2.), models[0]]
    path = compile_fit(domain, models=path_models)
    assert path.transformation(rows) == physical
    path_states = path.fit_from_moments(release)
    projected = compile_fit(domain, models=[models[0]]).project_moments(release)
    assert path_states == (fitted[0], fitted[1], projected.fit(2.)[0], fitted[0])
    selected_views = []
    for model, state in zip(models, fitted, strict=True):
        target = compile_fit(domain, models=[model])
        selected = target.project_moments(release)
        assert selected.noise.view.size == release.noise.view.size == 15
        assert target.fit_from_moments(selected)[0] == state
        assert selected.fit(0., 2.)[0] == state
        selected_views.append(selected.noise.view)
    a, b = selected_views
    av, bv = [1]+[0]*(len(a.rows)-1), [1]+[0]*(len(b.rows)-1)
    expected = Fraction(1, 16) * sum(x*y for x,y in zip(a.adjoint(av), b.adjoint(bv), strict=True))
    assert a.ideal_covariance(av, b, bv, scale=.25) == expected
    with TestCase().assertRaises(dp.OpenDPException):
        compile_fit(domain, models=[dp.LinearModel("y ~ w")]).project_moments(release)

    import pandas as pd
    data = pd.DataFrame([(x,z,w,x+z,x+w) for x,z,w in product((-1.,1.), repeat=3)], columns=bounds)
    model = dp.LinearModel({"first": "y ~ x + z", "second": "u ~ x + w"},
                           bounds=bounds, max_rows=8, retain_moments=True)
    model.fit(data, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e8))
    assert set(model.named_coefficients) == {"first", "second"}
    assert set(model.predict(data)) == {"first", "second"}
    assert set(model.refit()) == {"first", "second"}
    original = model.refit()
    model.set_params(formula={"second": "u ~ x + w", "first": "y ~ x + z"})
    from opendp.fitting import _call as call
    def logical_only(name, *args):
        assert name not in ('fit_plan_info', 'make_fit_layout', 'make_design_rows', 'make_grouped_linear_layout')
        return call(name, *args)
    with patch('opendp.fitting._call', side_effect=logical_only):
        reordered = model.refit()
        with patch('opendp.fitting._call', side_effect=logical_only) as native:
            path = model.refit(penalties=(0., 1.))
        assert sum(args[0] == 'refit_retained_fit' for args, _ in native.call_args_list) == 1
        assert path == (reordered, model.refit(alpha=1.))
    assert list(reordered) == ["second", "first"]
    assert reordered == {name: original[name] for name in reordered}
    names = {"A": "y ~ x + z", "B": "u ~ x + w"}
    snapshot_model = dp.LinearModel(names)
    metric, distance = dp.unit_of(contributions=1)
    measure, allowance = dp.loss_of(rho=1e8)
    measurement = snapshot_model.make_measurement(domain, metric, measure, distance, allowance)
    names.clear()
    names.update({"B": "u ~ x + w", "A": "y ~ x + z"})
    snapped = measurement(rows)
    assert list(snapped) == ["A", "B"]
    assert snapped["A"].response_names_ == ("y",) and snapped["B"].response_names_ == ("u",)
    with patch('opendp.fitting._call', side_effect=logical_only):
        expected = model.refit("y ~ x", alpha=2)
        projected = model.project("y ~ x").fit(0., 2., 2.)
        with patch('opendp.fitting._call', side_effect=logical_only) as native:
            assert model.refit("y ~ x", penalties=(0., 2., 2.)) == projected
        assert [args[0] for args, _ in native.call_args_list].count('refit_retained_fit') == 1
        assert all(args[0] != 'fit_projection_target' for args, _ in native.call_args_list)
        matrix = model.refit("y ~ x", penalty_matrix=[[2.]])
        assert matrix.coef_ == expected.coef_
        model.set_params(formula="y ~ x", alpha=2)
        assert model.refit() == expected == model.refit(penalties=(2.,))[0]
    model.set_params(formula="y ~ w")
    with TestCase().assertRaises(dp.OpenDPException):
        model.refit()


check_joint_formula_fits()


def check_joint_compact_vector_sensitivity():
    from opendp.fitting import compile_fit, fit_moment_requests

    columns = {**{f"x{i}": (0, i) for i in range(8)}, "y": (1, 0), "u": (2, 0)}
    domain = dp.moments_domain([(8, 1.), (1, 1.), (1, 1.)], max_rows=20, fixed=False)
    models = [dp.LinearModel("y ~ " + " + ".join(f"x{i}" for i in range(8)), columns=columns),
              dp.LinearModel("u ~ x0", columns=columns)]
    requests = fit_moment_requests(domain, models=models)
    assert any("blocks" in request and request["blocks"][0][2:] for request in requests)
    joint = compile_fit(domain, models=models)
    reordered = compile_fit(domain, models=[models[1], models[0], models[0]])
    scalar = dp.t.make_moments(domain, dp.symmetric_distance(), requests=[requests[-1]])
    assert joint.transformation.output_domain.size == scalar.output_domain.size == 56
    assert joint.transformation.map(1) < scalar.map(1) / 2
    assert joint.transformation.map(1) == reordered.transformation.map(1)
    rows = [[[0.5 * float(i == j or i == (j+1) % 8) for i in range(8)], [0.25], [-0.5]]
            for j in range(8)]
    physical = joint.transformation(rows)
    assert physical == reordered.transformation(rows)
    release = joint.moments_from_release(physical, scale=.25)
    for model in models:
        target = compile_fit(domain, models=[model])
        projected = target.project_moments(release)
        selected = projected.summary
        direct = target.moments_from_release(target.transformation(rows)).summary
        np.testing.assert_allclose(selected.feature_gram, direct.feature_gram, rtol=1e-14, atol=1e-14)
        np.testing.assert_allclose(selected.feature_response, direct.feature_response, rtol=1e-14, atol=1e-14)
        np.testing.assert_allclose(projected.noise.view(physical), projected.statistics, rtol=1e-14, atol=1e-14)
    full = compile_fit(domain, models=[models[0]]).project_moments(release).summary
    x = np.array([row[0] for row in rows])
    np.testing.assert_allclose(full.feature_gram, x.T @ x, rtol=1e-14, atol=1e-14)
    rebound, _ = dp.t.compile_moment_views(domain, dp.symmetric_distance(), consumers={"fit": requests})
    assert rebound(rows) == physical and rebound.map(1) == joint.transformation.map(1)


check_joint_compact_vector_sensitivity()


def check_instrumental_variables():
    from dataclasses import replace
    from unittest import TestCase
    from opendp.fitting import bind_fit, compile_fit, fit_moment_requests

    bounds = dict(x=1., z1=1., z2=1., d=5., y=21.)
    domain = dp.moments_domain(bounds, max_rows=16, fixed=False)
    rows = []
    for x, z1, z2, v in product((-1., 1.), repeat=4):
        d = x+z1+2*z2+v
        y = 1+2*x+3*d+2*v+2*z1-z2
        rows.append([[x], [z1], [z2], [d], [y]])
    formulas = {"iv": "y ~ x + iv(d, z1 + z2)", "first": "d ~ x + z1 + z2",
                "reduced": "y ~ x + z1 + z2", "ols": "y ~ x + d"}
    one = dp.LinearModel(formulas["iv"]).plan(domain)
    explicit = compile_fit(domain, models=[dp.LinearModel(formulas["iv"])])
    rebound = bind_fit(one.transformation, models=[dp.LinearModel(formulas["iv"])])
    redundant = dp.LinearModel({k:v for k,v in formulas.items() if k != "ols"}).plan(domain)
    plan = dp.LinearModel(formulas).plan(domain)
    physical = plan.transformation(rows)
    assert len(one.transformation(rows)) == 18 and len(physical) == 20
    assert one.transformation(rows) == redundant.transformation(rows)
    assert explicit.transformation(rows) == rebound.transformation(rows) == one.transformation(rows)
    assert fit_moment_requests(domain, models=[dp.LinearModel(formulas["iv"])])
    assert one.transformation.map(1) == redundant.transformation.map(1)
    assert one.make_measurement(scale=1.).map(1).delta([0., 1., 2.]) == \
           redundant.make_measurement(scale=1.).map(1).delta([0., 1., 2.])
    release = plan.moments_from_release(physical)
    fitted = plan.fit_from_moments(release)
    assert plan.make_measurement(scale=0.)(rows) == fitted
    retained_states, retained_moments = plan.make_measurement(scale=0., retain_moments=True)(rows)
    assert retained_states == fitted == plan.fit_from_moments(retained_moments)
    assert one.make_measurement(scale=0.)(rows) == one.fit_from_moments(
        one.moments_from_release(one.transformation(rows)))
    assert explicit.fit_from_moments(release) == rebound.fit_from_moments(release) == (fitted[0],)
    with TestCase().assertRaisesRegex(ValueError, "IV does not support penalties"):
        one.fit_from_moments(release, penalties=(0.,))
    assert np.allclose((fitted[0].intercept_[0], *fitted[0].coef_[0]), (1,2,3), rtol=0, atol=1e-12)
    assert np.allclose((fitted[3].intercept_[0], *fitted[3].coef_[0]), (1,5/3,10/3), rtol=0, atol=1e-12)
    single = dp.LinearModel("y ~ x + iv(d, z1)").plan(domain)
    assert np.allclose((single.fit_from_moments(release)[0].intercept_[0],
                        *single.fit_from_moments(release)[0].coef_[0]), (1,0,5), rtol=0, atol=1e-12)
    no_intercept = dp.LinearModel("y ~ 0 + x + iv(d, z1 + z2)").plan(domain)
    state = no_intercept.fit_from_moments(release)[0]
    assert state.intercept_ == (0.,) and np.allclose(state.coef_[0], (2,3), rtol=0, atol=1e-12)
    no_controls = dp.LinearModel("y ~ 0 + iv(d, z1 + z2)").plan(domain)
    assert no_controls.fit_from_moments(release)[0].intercept_ == (0.,)

    draw = [v+(i+1)/1024 for i,v in enumerate(physical)]
    noisy = plan.moments_from_release(draw, scale=.25)
    state = plan.fit_from_moments(noisy)[0]
    reduced = dp.LinearModel("d + y ~ x + z1 + z2").plan(domain).project_moments(noisy).summary
    a = np.block([[np.array([[reduced.mass]]), np.array([reduced.feature_sums])],
                  [np.array([reduced.feature_sums]).T, np.array(reduced.feature_gram)]])
    h = np.array([reduced.response_sums[0], *reduced.feature_response[0]])
    q = np.array([reduced.response_sums[1], *reduced.feature_response[1]])
    b = np.column_stack((a[:, :2], h))
    expected = np.linalg.solve(b.T @ np.linalg.solve(a, b), b.T @ np.linalg.solve(a, q))
    np.testing.assert_allclose((state.intercept_[0], *state.coef_[0]), expected, rtol=0, atol=2e-12)

    raw = one.moments_from_release(one.transformation(rows))
    invalid = list(raw.statistics)
    invalid[6] = -16.
    assert one.fit_from_moments(replace(raw, _payload=(raw._payload[0], invalid))) == (None,)
    collinear = [[[x], [z1], [z1], [x+z1+2*z1+v], [1+2*x+3*(x+z1+2*z1+v)+2*v+z1]]
                 for x,z1,v in product((-1.,1.), repeat=3)]
    assert one.fit_from_moments(one.moments_from_release(one.transformation(collinear))) == (None,)
    mixed_failure = plan.fit_from_moments(plan.moments_from_release(plan.transformation(collinear)))
    assert mixed_failure[0] is None and all(state is not None for state in mixed_failure[1:])
    assert plan.make_measurement(scale=0.)(collinear) == mixed_failure
    unidentified = [[[x], [z1], [z2], [x], [1+2*x]]
                    for x,z1,z2 in product((-1.,1.), repeat=3)]
    assert one.fit_from_moments(one.moments_from_release(one.transformation(unidentified))) == (None,)
    for formula in ("y ~ iv(d, z1 + z1)", "y ~ z1 + iv(d, z1)",
                    "y ~ iv(d, z1) + iv(d, z2)", "y ~ iv(d, missing)"):
        with TestCase().assertRaises((ValueError, dp.OpenDPException)):
            dp.LinearModel(formula).plan(domain)
    aliases = {"x": 0, "x_alias": 0, "z1": 1, "z_alias": 1, "z2": 2,
               "d": 3, "d_alias": 3, "y": 4}
    for formula in ("y ~ x + iv(d, z1 + z_alias)", "y ~ x + iv(d, x_alias)",
                    "y ~ x + iv(d, z1 + d_alias)"):
        with TestCase().assertRaises((ValueError, dp.OpenDPException)):
            dp.LinearModel(formula, columns=aliases).plan(domain)
    for options in (dict(alpha=1), dict(weight="x"), dict(design_clip={"radius":1.})):
        with TestCase().assertRaises((ValueError, dp.OpenDPException)):
            dp.LinearModel(formulas["iv"], **options).plan(domain)

    gram_model = dp.LinearModel(formulas, response_gram=True)
    gram_plan = gram_model.plan(domain)
    gram_release = gram_plan.moments_from_release(gram_plan.transformation(rows))
    iv_state = gram_plan.fit_from_moments(gram_release)[0]
    structural = dp.LinearModel("y ~ x + d", response_gram=True).plan(domain).project_moments(gram_release)
    assert np.allclose(structural.residual_crossproducts(iv_state), ((144.,),), rtol=0, atol=1e-11)
    import pandas as pd
    data = pd.DataFrame([[field[0] for field in row] for row in rows], columns=bounds)
    model = dp.LinearModel(formulas, bounds=bounds, max_rows=16, retain_moments=True, response_gram=True)
    from unittest.mock import patch
    from opendp.fitting import _parse_formula
    with patch("opendp.fitting._parse_formula", wraps=_parse_formula) as parse:
        model.fit(data, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e12))
        assert parse.call_count == len(formulas)
    assert set(model.predict(data)) == set(formulas)
    assert set(model.refit()) == set(formulas)
    with patch.object(dp.LinearModel, "plan", side_effect=AssertionError("unchanged refit replanned")):
        assert model.refit() == model.state_
    with TestCase().assertRaisesRegex(ValueError, "single formula"):
        model.refit(formula=formulas)
    with TestCase().assertRaisesRegex(ValueError, "IV does not support penalties"):
        model.refit(penalties=(0.,))
    with TestCase().assertRaisesRegex(ValueError, "IV does not support penalties"):
        model.refit(alpha=1.)
    with patch.object(dp.LinearModel, 'plan', side_effect=AssertionError('IV refit replanned')):
        assert len(model.refit("y ~ x + iv(d, z1)").coef_[0]) == 2
    assert math.isfinite(model.residual_crossproducts("iv")[0][0])
    standalone = dp.LinearModel(formulas["iv"], bounds=bounds, max_rows=16,
                                retain_moments=True, response_gram=True)
    standalone.fit(data, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e12))
    assert standalone.refit() == standalone.state_
    assert standalone.refit(alpha=0) == standalone.state_
    standalone.formula = "y ~ x + iv(d, z1)"
    assert len(standalone.refit().coef_[0]) == 2
    standalone.formula = formulas["iv"]
    for options in (dict(alpha=1), dict(penalties=(0,)), dict(penalties=(1,))):
        with TestCase().assertRaisesRegex(ValueError, "IV does not support penalties"):
            standalone.refit(**options)
    gram_single = dp.LinearModel(formulas["iv"], response_gram=True).plan(domain)
    unavailable = gram_single.moments_from_release(gram_single.transformation(collinear))
    standalone._ingest_release((None, unavailable))
    assert standalone.state_ is None and standalone.refit() is None
    data["g"] = ["A" if row[3][0] - row[0][0] - row[1][0] - 2*row[2][0] < 0 else "B" for row in rows]
    factor_bounds = {**bounds, "g": None}
    factor_model = dp.LinearModel("y ~ x + factor(g) + iv(d, z1 + z2)", bounds=factor_bounds,
                                  schema={"g": {"levels": ["A", "B"], "other": "B"}}, max_rows=16)
    factor_model.fit(data, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e12))
    assert np.allclose((factor_model.intercept_, *factor_model.coef_), (-1,2,4,3), atol=.01)
    factor_domain = dp.moments_domain(factor_bounds, max_rows=16, fixed=False,
                                      schema={"g": {"levels": ["A", "B"], "other": "B"}})
    mixed = compile_fit(factor_domain, models=[dp.LinearModel("y ~ x"),
                         dp.LinearModel("y ~ x + factor(g) + iv(d, z1 + z2)")])
    mixed_release = mixed.moments_from_release(mixed.transformation(data))
    reduced_state, = mixed_release.fit(0.)
    assert "factor(g)[B]" in reduced_state.feature_names_


check_instrumental_variables()


def check_configured_equations():
    from itertools import product
    from unittest import TestCase
    import pandas as pd

    base = np.array(list(product((-1., 1.), repeat=4)))
    x, z1, z2, z3 = base.T
    d1, d2 = z1 + z3 + x*z1, z2 - z3 + x*z2
    y = 1 + x + 2*d1 - 3*d2 + x*z1*z2
    data = pd.DataFrame(dict(x=x, z1=z1, z2=z2, z3=z3, d1=d1, d2=d2, y=y, u=2*y+1,
                             g=np.where(z3 < 0, "lo", "hi")))
    bounds = dict(x=1., z1=1., z2=1., z3=1., d1=3., d2=3., y=18., u=37., g=None)
    schema = {"g": {"levels": ["lo", "hi"], "other": "lo"}}
    domain = dp.moments_domain(bounds, max_rows=16, fixed=False, schema=schema)
    ridge = dp.LinearModel("y ~ x+d1", alpha=2.)
    equations = {"base": "y ~ x", "adjusted": dp.LinearModel("y ~ x+d1", response_gram=True),
                 "ridge": ridge, "iv": "y ~ x+iv(d1+d2,z1+z2+z3)", "second": "u ~ x*factor(g)"}
    model = dp.LinearModel(equations, retain_moments=True)
    plan = model.plan(domain)
    records = data.to_dict("records")
    states, release = plan.make_measurement(scale=0., retain_moments=True)(records)
    coef = lambda state: (state.intercept_[0], *state.coef_[0])
    Q, _ = np.linalg.qr(np.column_stack((np.ones(16), base)))
    X = np.column_stack((np.ones(16), x, d1, d2))
    expected = np.linalg.lstsq(Q.T @ X, Q.T @ y, rcond=None)[0]
    np.testing.assert_allclose(coef(states[3]), expected, atol=1e-12)
    assert states[3].feature_names_ == ("x", "d1", "d2")
    assert plan.fit_from_moments(release) == states
    ridge.alpha = 3.
    reordered = dp.LinearModel(dict(reversed(tuple(equations.items())))).plan(domain)
    assert reordered.transformation(records) == plan.transformation(records)
    assert reordered.transformation.map(1) == plan.transformation.map(1)
    assert reordered.fit_from_moments(release)[-1] == states[0]
    assert reordered.fit_from_moments(release)[2] != states[2]
    physical = plan.transformation(records)
    noisy = plan.moments_from_release([v + (i+1)/8192 for i,v in enumerate(physical)], scale=.125)
    assert reordered.fit_from_moments(noisy)[-1] == plan.fit_from_moments(noisy)[0]
    requested = dp.LinearModel(equations["iv"], response_gram=True, retain_moments=True)
    checked = requested.plan(domain)
    full = checked.moments_from_release(checked.transformation(records),scale=0.)
    checked_state, = checked.fit_from_moments(full)
    requested._ingest_release((checked_state,full))
    np.testing.assert_allclose(requested.summary()["residual_crossproducts"], [[np.sum((y-X@expected)**2)]], atol=1e-10)
    with TestCase().assertRaises(dp.OpenDPException):
        dp.LinearModel("y ~ x+d1+d2",response_gram=True).plan(domain).project_moments(noisy)
    with TestCase().assertRaisesRegex(ValueError, "at least as many instruments"):
        dp.LinearModel("y ~ iv(d1+d2,z1)").plan(domain)
    with TestCase().assertRaisesRegex(ValueError, "shared model"):
        dp.LinearModel({"bad": dp.LinearModel("y ~ x", retain_moments=True)}).plan(domain)


check_configured_equations()


def check_equation_weight_union():
    from unittest import TestCase
    from math import isclose

    rows = [dict(x=x, y=y, w=w, v=v) for x, y, w, v in
            [(-2., 1., 1., 4.), (-1., -1., 2., 1.), (1., 2., 4., 2.), (2., 5., 1., 3.)]]
    bounds = dict(x=2., y=5., w=4., v=4.)
    domain = dp.moments_domain(bounds, max_rows=4, nonnegative=('w', 'v'))
    equations = dict(w='y ~ x', v=dp.LinearModel('y ~ x', weight='v'),
                     plain=dp.LinearModel('y ~ x', weight=False, response_gram=True))
    plan = dp.LinearModel(equations, weight='w').plan(domain)
    records = [[[r[field]] for field in bounds] for r in rows]
    raw = plan.transformation(records)
    assert len(raw) == 15  # Five per weighted fit and five for the fixed-row fit with y².
    release = plan.make_moment_measurement(scale=0.)(records)
    states = plan.fit_from_moments(release)
    assert plan.make_measurement(scale=0.)(records) == states
    reordered = dp.LinearModel(dict(reversed(tuple(equations.items()))), weight='w').plan(domain)
    duplicated = dp.LinearModel(dict(equations, again=equations['w']), weight='w').plan(domain)
    assert reordered.transformation(records) == duplicated.transformation(records) == raw
    assert reordered.fit_from_moments(release) == states[::-1]
    assert duplicated.fit_from_moments(release) == (*states, states[0])
    assert duplicated.make_measurement(scale=0.)(records) == (*states, states[0])
    for distance in (0, 1, 2):
        assert reordered.transformation.map(distance) == duplicated.transformation.map(distance) == (
            plan.transformation.map(distance))
    budgets = [0., 1., 2.]
    assert duplicated.make_moment_measurement(scale=100.).map(1).delta(budgets) == (
        plan.make_measurement(scale=100.).map(1).delta(budgets))
    perturbed = plan.moments_from_release([x + (i % 3 - 1) / 8 for i, x in enumerate(raw)], scale=.125)
    noisy = plan.fit_from_moments(perturbed)
    for state, noisy_state, weight in zip(states, noisy, ('w', 'v', None)):
        weights = [row[weight] if weight else 1. for row in rows]
        mass = sum(weights)
        mx, my = [sum(w * r[key] for w, r in zip(weights, rows)) / mass for key in ('x', 'y')]
        slope = (sum(w * (r['x'] - mx) * (r['y'] - my) for w, r in zip(weights, rows)) /
                 sum(w * (r['x'] - mx)**2 for w, r in zip(weights, rows)))
        assert isclose(state.coef_[0][0], slope) and isclose(state.intercept_[0], my - slope * mx)
        selected = dp.LinearModel('y ~ x', weight=weight).plan(domain).project_moments(release)
        assert selected.summary.mass_is_public == (weight is None) and selected.summary.mass == mass
        s = dp.LinearModel('y ~ x', weight=weight).plan(domain).project_moments(perturbed).summary
        mx, my = s.feature_sums[0] / s.mass, s.response_sums[0] / s.mass
        slope = ((s.feature_response[0][0] - s.mass * mx * my) /
                 (s.feature_gram[0][0] - s.mass * mx**2))
        assert isclose(noisy_state.coef_[0][0], slope) and isclose(noisy_state.intercept_[0], my - slope * mx)
    w_plan = dp.LinearModel('y ~ x', weight='w').plan(domain)
    w_view = w_plan.project_moments(release)
    (j, q), = w_view.noise.view.rows[0]
    raw[j] = -1. / float(q)
    bad_mass = plan.moments_from_release(raw)
    unavailable, v, plain = plan.fit_from_moments(bad_mass)
    assert unavailable is None and (v, plain) == states[1:]
    # Coverage does not depend on whether the selected consumer can solve.
    assert w_plan.project_moments(bad_mass).summary.mass == -1.
    reverse = dp.LinearModel('x ~ y').plan(domain)
    actual, = reverse.fit_from_moments(release)
    expected, = reverse.make_measurement(scale=0.)(records)
    assert actual == expected
    short = dp.LinearModel('y ~ x').plan(domain).make_moment_measurement(scale=0.)(records)
    with TestCase().assertRaises(dp.OpenDPException):
        reverse.project_moments(short)
    with TestCase().assertRaises(dp.OpenDPException):
        reverse.fit_from_moments(short)
    # The weighted view covers one equation, but cannot reopen the others.
    assert w_plan.fit_from_moments(w_view) == (states[0],)
    with TestCase().assertRaises(dp.OpenDPException):
        plan.fit_from_moments(w_view)
    with TestCase().assertRaises(dp.OpenDPException):
        dp.LinearModel(equations, weight='w').plan(dp.moments_domain(bounds, max_rows=4, nonnegative=('w',)))
    assert dp.LinearModel(equations, weight='w', bounds=bounds, max_rows=4).plan()


check_equation_weight_union()


def check_offset_column_layout():
    import pandas as pd
    from unittest import TestCase

    domain = dp.moments_domain(dict.fromkeys(("x", "o", "z", "y"), 4.), max_rows=3, fixed=True)
    formula = "y ~ x + offset(o)"
    rows = pd.DataFrame({"x": [-1., 0., 1.], "o": [-1., 0., 1.],
                         "z": [-3., 0., 3.], "y": [-2., 1., 4.]})
    model = dp.LinearModel(formula, columns=("x", "z", "o", "y"), alpha=2.,
                           response_gram=True, retain_moments=True)
    plan = model.plan(domain)
    (state,), moments = plan.make_measurement(scale=0., retain_moments=True)(list(model._records(rows, None, domain)))
    model._ingest_release((state, moments))
    assert state.coef_ == ((1.,),) and model.refit() == state
    selected = moments.offset_moments(state)[0]
    assert selected[-1] == 11.
    assert model.residual_crossproducts() == ((2.,),)
    zero = model.refit(formula)
    assert zero.coef_ == ((2.,),) and model.refit(formula, alpha=2.) == state
    np.testing.assert_array_equal(zero.predict(rows.to_dict("records")), rows.y)
    ambiguous = dp.moments_domain([(1, 4.), (2, 4.), (1, 4.)], max_rows=3, fixed=True)
    with TestCase().assertRaisesRegex(ValueError, "unambiguous"):
        dp.LinearModel(formula, columns={"x": 0, "o": 1, "y": 2}).plan(ambiguous)
    dp.LinearModel(formula, columns={"x": 0, "o": (1, 1), "y": 2}).plan(ambiguous)


check_offset_column_layout()


def check_regression_views():
    from unittest import TestCase

    x = np.array([-2., -1., 0., 1., 2., 3.])
    z = np.array([1., -1., 2., 0., 1., -1.])
    o = z + 1
    y = 1 + 2*x - z + o + np.array([0., 1., -.25, .5, -.5, 1.])
    w = np.arange(1., 7.)
    bounds = {"x": 3., "z": 2., "o": 3., "y": 12., "w": 6.}
    records = [dict(zip(bounds, map(float,r))) for r in zip(x,z,o,y,w)]
    encoded = [[[v] for v in row.values()] for row in records]
    domain = dp.moments_domain(bounds, max_rows=6, fixed=True, nonnegative=["w"])
    penalty = np.array([[2., 1.], [1., 2.]])
    for intercept in (True, False):
        formula = "y ~ x+z+offset(o)" + ("" if intercept else " - 1")
        model = dp.LinearModel({"offset": dp.LinearModel(formula, penalty_matrix=penalty, response_gram=True),
                                "base": "y ~ x+z"}, weight="w", retain_moments=True)
        plan = model.plan(domain)
        states, release = plan.make_measurement(scale=0., retain_moments=True)(encoded)
        model._ingest_release((dict(zip(model.formula,states)),release))
        X = np.column_stack((np.ones(6),x,z)) if intercept else np.column_stack((x,z))
        L = np.linalg.cholesky(penalty).T
        L = np.column_stack((np.zeros(2),L)) if intercept else L
        expected = np.linalg.lstsq(np.vstack((X*np.sqrt(w[:,None]),L)),
                                   np.r_[(y-o)*np.sqrt(w),0.,0.], rcond=None)[0]
        pred = states[0].predict(records)
        np.testing.assert_allclose(pred,X@expected+o,atol=1e-12)
        np.testing.assert_allclose(model.residual_crossproducts("offset"),[[np.dot(w,(y-pred)**2)]],atol=1e-12)
        stats, noise = release.offset_moments(states[0])
        assert math.isclose(stats[-1],np.dot(w,(y-o)**2))
        assert noise.view.size == release.noise.view.size and len(noise.view.rows[-1]) == 3
        np.testing.assert_allclose(model.refit(formula,penalty_matrix=penalty).predict(records),pred,atol=1e-12)
    ridge = dp.LinearModel("y ~ x+z", alpha=2).plan(domain)
    matrix_ridge = dp.LinearModel("y ~ x+z", penalty_matrix=2*np.eye(2)).plan(domain)
    release = ridge.moments_from_release(ridge.transformation(encoded))
    assert ridge.fit_from_moments(release) == matrix_ridge.fit_from_moments(release)
    for bad in ([[1.,2.],[2.,1.]], [[2.,0.],[1.,2.]], [[2.]]):
        with TestCase().assertRaises(dp.OpenDPException):
            dp.LinearModel("y ~ x+z",penalty_matrix=bad).plan(domain)

    X = np.column_stack((np.ones(6),x,z))
    beta = np.linalg.lstsq(X,y,rcond=None)[0]
    a = np.array([.25,1.,-.5])
    for fixed in (True,False):
        checked = dp.moments_domain(bounds,max_rows=6,fixed=fixed)
        model = dp.LinearModel("y ~ x+z",response_gram=True,retain_moments=True)
        plan = model.plan(checked)
        physical = np.array(plan.transformation(encoded))
        def contrast(draw, scale, weights=a):
            retained = plan.moments_from_release(draw,scale=scale)
            model._ingest_release((plan.fit_from_moments(retained)[0],retained))
            return model.contrast(weights)
        out = contrast(physical,0.)
        assert out["mass_kind"] == ("public" if fixed else "released")
        assert out["df"] == 3 and out["noise_se"] == 0.
        ref = np.sqrt(np.sum((y-X@beta)**2)/3 * (a@np.linalg.solve(X.T@X,a)))
        np.testing.assert_allclose((out["estimate"],out["sampling_se"]),(a@beta,ref),atol=1e-12)
        g = dict(out["physical_gradient"])
        for j in range(physical.size):
            step = np.zeros_like(physical)
            step[j] = 1e-4
            numeric = (contrast(physical+step,None)["estimate"]-contrast(physical-step,None)["estimate"])/2e-4
            np.testing.assert_allclose(numeric,float(g.get(j,0.)),atol=1e-7)
        assert contrast(physical,.001,a-a)["physical_gradient"] == ()
        assert contrast(physical,100.)["interval"] is None

    settings = dict(bounds={"x": 3., "z": 3., "y": 12.}, person="id",max_units=4,max_rows_per_unit=3)
    groups = [np.array([[-1.,0.,1.],[1.,0.,5.],[2.,0.,7.]]),
              np.array([[0.,1.,6.],[2.,1.,10.]]), np.array([[3.,2.,12.]])]
    units = [[([],[[float(v)] for v in row]) for row in group] for group in groups]
    model = dp.LinearModel("y ~ x+z",panel=("pooled","within","between"),response_gram=True,retain_moments=True,**settings)
    plan = model.plan()
    mixed_model = dp.LinearModel("y ~ x+z+(1 | id)",**settings)
    mixed = mixed_model.plan()
    release = mixed.moments_from_release(mixed.transformation(units),scale=0.)
    mixed_model.moments_ = release
    panels = mixed_model.refit(panel=('pooled','within','between'))
    within, between = panels['within'], panels['between']
    assert within.rank_ == 1 and not within._intercept
    np.testing.assert_allclose(within.coef_, ((2.,0.),), atol=1e-12)
    np.testing.assert_allclose(within.predict_change([{"x":2.,"z":0.}],[{"x":1.,"z":0.}]), [2.])
    with TestCase().assertRaisesRegex(ValueError,"predict_change"):
        within.predict([{"x":2.,"z":0.}])
    means = [group.mean(axis=0) for group in groups]
    np.testing.assert_allclose(between.predict_group_means([r[:2] for r in means]),[r[2] for r in means],atol=1e-12)
    stats, noise = release.panel_moments("within")
    assert noise.shares_draw(release.noise)
    assert noise.view.size == release.noise.view.size and noise.scale == 0
    assert stats == plan.moments_from_release(plan.transformation(units)).panel_moments("within")[0]
    no_person = dp.LinearModel("y ~ x+z",response_gram=True,**settings).plan()
    with TestCase().assertRaises(dp.OpenDPException):
        plan.fit_from_moments(no_person.moments_from_release(no_person.transformation(units)))
    within_only = dp.LinearModel("y ~ x",panel="within",response_gram=True,retain_moments=True,**settings)
    target = within_only.plan()
    m = target.moments_from_release(target.transformation(units),scale=2.)
    within_only._ingest_release(({"within":target.fit_from_moments(m)[0]},m))
    desc = within_only.summary("within")
    assert m.summary.mass is None and desc["gram_noise_ratio"] > .1
    assert "noise dominated" in desc["rank_warning"]


check_regression_views()


def check_multiple_factor_interaction():
    from unittest import TestCase
    from opendp._backend import Transformation, _Value, _call, _encode_moment_batch, _moment_batch_space, _space
    from opendp.fitting import _compile_fit, _linear_terms_value

    bounds = {"g": None, "h": None, "y": 10.}
    schema = {"g": {"levels": ["A", "B"], "other": "B"},
              "h": {"levels": ["C", "D"], "other": "D"}}
    domain = dp.moments_domain(bounds, max_rows=8, fixed=False, schema=schema)
    rows = [{"g": g, "h": h, "y": y} for g, h, y in
            (("A", "C", 1.), ("B", "C", 2.), ("A", "D", 3.), ("B", "D", 5.))]
    model = dp.LinearModel("y ~ factor(g) * factor(h)", response_gram=True)
    plan = model.plan(domain)
    legacy = _compile_fit(_space(domain, dp.symmetric_distance()), None, [model], response_gram=True)
    for records in (rows, rows + [{"g": None, "h": "unknown", "y": 7.}], []):
        assert plan.transformation(records) == legacy.transformation(records)
    assert [plan.transformation.map(d) for d in range(3)] == [legacy.transformation.map(d) for d in range(3)]
    reversed_lanes = _moment_batch_space(_space(domain, dp.symmetric_distance()), factors=(1, 0))
    other_layout = _encode_moment_batch(reversed_lanes, rows)
    with TestCase().assertRaises(dp.OpenDPException):
        plan.transformation(other_layout)
    tag = _Value(_call("value_first", _call("moment_views", plan._bound._h)))
    extra = _linear_terms_value(())
    reordered = Transformation(_call("make_fit_layout", reversed_lanes._h, tag._h, extra._h))
    assert reordered(other_layout) == plan.transformation(rows)
    release = plan.moments_from_release(plan.transformation(rows), scale=.25)
    state, = plan.fit_from_moments(release)
    np.testing.assert_allclose((state.intercept_[0], *state.coef_[0]), (1., 1., 2., 1.), atol=1e-12)
    assert state.feature_names_ == ("factor(g)[B]", "factor(h)[D]", "factor(g)[B]:factor(h)[D]")
    np.testing.assert_allclose(state.predict(rows), [1., 2., 3., 5.], atol=1e-12)
    np.testing.assert_allclose(state.predict([{"g": None, "h": "unknown"}]), [5.], atol=1e-12)
    np.testing.assert_allclose(release.residual_crossproducts(state), [[0.]], atol=1e-12)
    projected = plan.project_moments(release)
    assert projected.fit(0.)[0] == state
    tx = state._rowwise_transformation(domain, dp.symmetric_distance(), "predict")
    np.testing.assert_allclose([row[-1][0] for row in tx(rows)], [1., 2., 3., 5.], atol=1e-12)
    weighted_bounds = {**bounds, "w": 2.}
    weighted_domain = dp.moments_domain(weighted_bounds, max_rows=8, fixed=False, schema=schema,
                                         nonnegative=["w"])
    weighted_rows = [{**row, "w": 1.} for row in rows]
    for options in ({"weight": "w"}, {"design_clip": {"radius": 2.}}):
        configured = dp.LinearModel(model.formula, response_gram=True, **options)
        checked = configured.plan(weighted_domain)
        reference = _compile_fit(_space(weighted_domain, dp.symmetric_distance()), None, [configured],
                                 response_gram=True)
        assert checked.transformation(weighted_rows) == reference.transformation(weighted_rows)
        checked_release = checked.moments_from_release(checked.transformation(weighted_rows))
        checked_state, = checked.fit_from_moments(checked_release)
        np.testing.assert_allclose(checked_state.predict(weighted_rows), [1., 2., 3., 5.], atol=1e-12)
        np.testing.assert_allclose(checked_release.residual_crossproducts(checked_state), [[0.]], atol=1e-12)
    reversed_schema = {"h": schema["h"], "g": schema["g"]}
    same = dp.LinearModel(model.formula, response_gram=True).plan(
        dp.moments_domain(bounds, max_rows=8, fixed=False, schema=reversed_schema))
    assert same.fit_from_moments(release)[0] == state
    changed = {**schema, "h": {"levels": ["D", "C"], "other": "D"}}
    wrong = dp.LinearModel(model.formula, response_gram=True).plan(
        dp.moments_domain(bounds, max_rows=8, fixed=False, schema=changed))
    with TestCase().assertRaises(dp.OpenDPException):
        wrong.fit_from_moments(release)
    for formula in ("y ~ 0 + factor(g) + factor(h)", "y ~ factor(g):factor(h)"):
        with TestCase().assertRaisesRegex(ValueError, "hierarchical"):
            dp.LinearModel(formula).plan(domain)
    import pandas as pd
    data = pd.DataFrame(rows)
    private = dp.LinearModel(model.formula, bounds=bounds, schema=schema, max_rows=8,
                             response_gram=True, retain_moments=True)
    private.fit(data, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e12))
    assert private.refit() == private.state_
    np.testing.assert_allclose(private.predict(data), data.y, atol=.01)
    three_bounds = {"g": None, "h": None, "k": None, "y": 40.}
    three_schema = {**schema, "k": {"levels": ["E", "F"], "other": "F"}}
    three_domain = dp.moments_domain(three_bounds, max_rows=8, fixed=False, schema=three_schema)
    with TestCase().assertRaisesRegex(ValueError, "hierarchical"):
        dp.LinearModel("y ~ factor(g)*factor(h) + factor(k) + factor(g):factor(h):factor(k)").plan(three_domain)
    triple = []
    for g, h, k in product((0, 1), repeat=3):
        y = 1+2*g+3*h+4*k+5*g*h+6*g*k+7*h*k+8*g*h*k
        triple.append({"g": ("A", "B")[g], "h": ("C", "D")[h], "k": ("E", "F")[k], "y": float(y)})
    formula = "y ~ factor(g)+factor(h)+factor(k)+factor(g):factor(h)+factor(g):factor(k)+factor(h):factor(k)+factor(g):factor(h):factor(k)"
    triple_plan = dp.LinearModel(formula).plan(three_domain)
    triple_state, = triple_plan.fit_from_moments(triple_plan.moments_from_release(triple_plan.transformation(triple)))
    np.testing.assert_allclose((triple_state.intercept_[0], *triple_state.coef_[0]), range(1, 9), atol=1e-10)
    stars = dp.LinearModel("y ~ factor(g)*factor(h)*factor(k)").plan(three_domain)
    star_state, = stars.fit_from_moments(stars.moments_from_release(stars.transformation(triple)))
    np.testing.assert_allclose(star_state.predict(triple), [row["y"] for row in triple], atol=1e-10)


def check_factor_submodel_projection():
    from fractions import Fraction
    from unittest import TestCase
    from opendp.fitting import bind_fit, compile_fit

    bounds = {"g": None, "h": None, "y": 12.}
    schema = {"g": {"levels": ["g0", "g1"], "other": "g0"},
              "h": {"levels": ["h0", "h1", "h2"], "other": "h0"}}
    domain = dp.moments_domain(bounds, max_rows=6, fixed=False, schema=schema)
    rows = [{"g": g, "h": h, "y": y} for g, values in (("g0", (1.,4.,6.)), ("g1", (3.,12.,4.)))
            for h, y in zip(("h0", "h1", "h2"), values, strict=True)]
    full = dp.LinearModel("y ~ factor(g)*factor(h)").plan(domain)
    release = full.moments_from_release(full.transformation(rows), scale=.25)
    enriched = compile_fit(domain, models=[dp.LinearModel("y ~ factor(g)*factor(h)"),
                                           dp.LinearModel("y ~ factor(h)")])
    assert enriched.transformation(rows) == full.transformation(rows)
    assert enriched.transformation.map(1) == full.transformation.map(1)
    for formula, coefficients, regularized, names, predictions in (
        ("y ~ factor(h)", (2.,6.,3.), (3.8,2.8,.8), ("factor(h)[h1]", "factor(h)[h2]"), (2,8,5,2,8,5)),
        ("y ~ factor(g)", (11/3,8/3), (4.2,1.6), ("factor(g)[g1]",), (11/3,11/3,11/3,19/3,19/3,19/3))):
        target = dp.LinearModel(formula).plan(domain)
        projected = target.project_moments(release)
        state, ridge = projected.fit(0., 1.)
        np.testing.assert_allclose((state.intercept_[0], *state.coef_[0]), coefficients, atol=1e-12)
        assert state.feature_names_ == names and state.response_names_ == ("y",)
        np.testing.assert_allclose(state.predict(rows), predictions, atol=1e-12)
        np.testing.assert_allclose((ridge.intercept_[0], *ridge.coef_[0]), regularized, atol=1e-12)
        assert ridge.feature_names_ == state.feature_names_
        assert projected.noise.view.size == release.noise.view.size
    for formula, coefficients in (("y ~ factor(g)+factor(h)", (2/3,8/3,6,3)), ("y ~ 1", (5.,))):
        state, = dp.LinearModel(formula).plan(domain).project_moments(release).fit(0.)
        np.testing.assert_allclose((state.intercept_[0], *state.coef_[0]), coefficients, atol=1e-12)
    for changes in ({"levels": ["h1", "h0", "h2"]}, {"reference": "h1"}, {"other": "h1"}):
        changed = {**schema, "h": {**schema["h"], **changes}}
        other = dp.moments_domain(bounds, max_rows=6, fixed=False, schema=changed)
        with TestCase().assertRaises(dp.OpenDPException):
            dp.LinearModel("y ~ factor(h)").plan(other).project_moments(release)
    renamed = dp.moments_domain({"other": None, "h": None, "y": 12.}, max_rows=6, fixed=False,
                                 schema={"other": schema["g"], "h": schema["h"]})
    with TestCase().assertRaisesRegex(ValueError, "named columns"):
        dp.LinearModel("y ~ factor(h)").plan(renamed).project_moments(release)
    extended = dp.moments_domain({"x": 2., **bounds}, max_rows=6, fixed=False, schema=schema)
    with TestCase().assertRaisesRegex(ValueError, "hierarchical"):
        dp.LinearModel("y ~ 0+x+x:factor(g)+x:factor(h)").plan(extended)
    dp.LinearModel("y ~ x+x:factor(g)+x:factor(h)").plan(extended)
    dp.LinearModel("y ~ 0+x+x:factor(g)").plan(extended)
    compile_fit(extended, models=[dp.LinearModel("y ~ 0+x:factor(g)"),
                                  dp.LinearModel("y ~ 0+x:factor(h)")])

    joint_bounds = {**bounds, "u": 25.}
    joint_domain = dp.moments_domain(joint_bounds, max_rows=6, fixed=False, schema=schema)
    joint_rows = [{**row, "u": 2*row["y"]+1} for row in rows]
    models = [dp.LinearModel("y ~ factor(g)"), dp.LinearModel("u ~ factor(h)")]
    joint = compile_fit(joint_domain, models=models)
    reorder = compile_fit(joint_domain, models=[models[1], models[0], models[0]])
    physical = joint.transformation(joint_rows)
    assert joint.design_rows is not None and joint.mapped_requests
    assert reorder.transformation(joint_rows) == physical
    assert reorder.transformation.map(1) == joint.transformation.map(1)
    states, clean = joint.make_measurement(scale=0., retain_moments=True)(joint_rows)
    assert states == joint.fit_from_moments(clean)
    assert clean.statistics == joint.moments_from_release(physical).statistics
    probabilities = [0., 1., 2.]
    assert (joint.make_measurement(scale=100.).map(1).delta(probabilities) ==
            joint.make_moment_measurement(scale=100.).map(1).delta(probabilities))
    workload, _ = dp.t.compile_moment_views(*joint.design_rows.output_space,
                                             consumers={"fit": joint.mapped_requests})
    bound = bind_fit(workload, models=models, design_rows=joint.design_rows)
    assert bound.transformation(joint_rows) == physical
    assert bound.transformation.map(1) == joint.transformation.map(1)
    with TestCase().assertRaises(dp.OpenDPException):
        bind_fit(workload, models=models, design_rows=models[0].plan(joint_domain).design_rows)
    draw = [v + (i+1)/1024 for i, v in enumerate(physical)]
    retained = joint.moments_from_release(draw, scale=.25)
    states = joint.fit_from_moments(retained)
    selected_views = []
    # The joint partitions are g counts, h counts, y by g, and u by h.
    # Both estimators use the same pooled count from the smaller partition.
    decoder_indices = (((0, 1), (1,), (5, 6), (1,), (6,)),
                       ((0, 1), (3,), (4,), (7, 8, 9), (3,), (), (4,), (8,), (9,)))
    for model, state, indices in zip(models, states, decoder_indices, strict=True):
        target = model.plan(joint_domain)
        selected = target.project_moments(retained)
        assert selected.fit(0.)[0] == state
        assert selected.noise.view.size == len(physical) == 10
        assert selected.noise.view.rows == tuple(tuple((i, 1) for i in row) for row in indices)
        assert selected.statistics == tuple(float(sum(Fraction(draw[i]) for i in row)) for row in indices)
        summary = selected.summary
        gram = np.block([[np.array([[summary.mass]]), np.array([summary.feature_sums])],
                         [np.array([summary.feature_sums]).T, np.array(summary.feature_gram)]])
        rhs = np.array([summary.response_sums[0], *summary.feature_response[0]])
        np.testing.assert_allclose((state.intercept_[0], *state.coef_[0]), np.linalg.solve(gram, rhs), atol=1e-12)
        selected_views.append(selected.noise.view)
    a, b = selected_views
    ca, cb = [1]+[0]*(len(a.rows)-1), [1]+[0]*(len(b.rows)-1)
    covariance = a.ideal_covariance(ca, b, cb, scale=.25)
    assert covariance == Fraction(1, 8)
    with TestCase().assertRaises(dp.OpenDPException):
        dp.LinearModel("y ~ factor(h)").plan(joint_domain).project_moments(retained)

    iv_domain = dp.moments_domain({"g": None, "h": None, "z": 2., "d": 3., "y": 12., "u": 25.},
                                  max_rows=6, fixed=False, schema=schema)
    iv_rows = []
    for row, z in zip(rows, (0., 1., 2., 2., 0., 1.), strict=True):
        g = float(row["g"] == "g1")
        d = z+g
        y = 1+2*g+3*d
        iv_rows.append({"g": row["g"], "h": row["h"], "z": z, "d": d, "y": y, "u": 2*y+1})
    iv_models = [dp.LinearModel("y ~ factor(g)+iv(d,z)"), dp.LinearModel("u ~ factor(h)")]
    iv_joint = compile_fit(iv_domain, models=iv_models, response_gram=True)
    iv_release = iv_joint.moments_from_release(iv_joint.transformation(iv_rows))
    iv_state, _ = iv_joint.fit_from_moments(iv_release)
    np.testing.assert_allclose((iv_state.intercept_[0], *iv_state.coef_[0]), (1., 2., 3.), atol=1e-10)
    structural = dp.LinearModel("y ~ factor(g)+d", response_gram=True).plan(iv_domain).project_moments(iv_release)
    np.testing.assert_allclose(structural.residual_crossproducts(iv_state), [[0.]], atol=1e-9)

    # Different maps still accept one packed row carrier with both factor lanes.
    block_factors = [models[0], dp.LinearModel("u ~ factor(h)", design_clip={"radius": .75})]
    factor_blocks = compile_fit(joint_domain, models=block_factors)
    factor_states, factor_draw = factor_blocks.make_measurement(scale=0., retain_moments=True)(joint_rows)
    assert factor_draw.coordinate_system == "blockwise"
    for model, state in zip(block_factors, factor_states, strict=True):
        part = model.plan(joint_domain)
        assert part.fit_from_moments(factor_draw) == (state,)
        assert part.project_moments(factor_draw).statistics == part.make_moment_measurement(scale=0.)(joint_rows).statistics

    clip_domain = dp.moments_domain({"x": 3., "y": 12., "u": 25., "v": 25.}, max_rows=6, fixed=False)
    clip_rows = [[[float(i-3)], [row["y"]], [2*row["y"]+1], [row["y"]-1]] for i, row in enumerate(rows)]
    clip = {"radius": 1.}
    clipped_models = [dp.LinearModel("y ~ x", design_clip=clip), dp.LinearModel("u ~ x", design_clip=clip)]
    clipped = compile_fit(clip_domain, models=clipped_models)
    clipped_release = clipped.moments_from_release(clipped.transformation(clip_rows))
    clipped_workload, _ = dp.t.compile_moment_views(*clipped.design_rows.output_space,
                                                     consumers={"fit": clipped.mapped_requests})
    clipped_reversed = bind_fit(clipped_workload, models=clipped_models[::-1], design_rows=clipped.design_rows)
    clipped_states = clipped.fit_from_moments(clipped_release)
    assert clipped_release.coordinate_system == "mapped"
    assert clipped_reversed.fit_from_moments(clipped_release) == clipped_states[::-1]
    # The row map is independent of the responses in the originating plan.
    origin = compile_fit(clip_domain, models=[clipped_models[1], dp.LinearModel("v ~ x", design_clip=clip)])
    rebound = bind_fit(clipped_workload, models=clipped_models, design_rows=origin.design_rows)
    assert rebound.transformation(clip_rows) == clipped.transformation(clip_rows)
    assert rebound.transformation.map(1) == clipped_reversed.transformation.map(1)
    shifted = {"radius": 1., "center": [0.5]}
    wrong_origin = compile_fit(clip_domain, models=[dp.LinearModel(f"{y} ~ x", design_clip=shifted) for y in ("u", "v")])
    with TestCase().assertRaises(dp.OpenDPException):
        bind_fit(clipped_workload, models=clipped_models, design_rows=wrong_origin.design_rows)
    for model, state in zip(clipped_models, clipped_states, strict=True):
        assert model.plan(clip_domain).project_moments(clipped_release).fit(0.) == (state,)
    with TestCase().assertRaises(dp.OpenDPException):
        dp.LinearModel("y ~ x", design_clip={"radius": 2.}).plan(clip_domain).project_moments(clipped_release)
    changed_basis = dp.LinearModel("y ~ x+x:x", design_clip=clip)
    with TestCase().assertRaises(dp.OpenDPException):
        changed_basis.plan(clip_domain).project_moments(clipped_release)
    block_models = [changed_basis, clipped_models[1],
                    dp.LinearModel("y ~ x", design_clip={"radius": 2.}), dp.LinearModel("y ~ x")]
    plan = compile_fit(clip_domain, models=block_models)
    reverse = compile_fit(clip_domain, models=block_models[::-1])
    physical = plan.transformation(clip_rows)
    assert reverse.transformation(clip_rows) == physical
    assert reverse.transformation.map(1) == plan.transformation.map(1)
    states, retained = plan.make_measurement(scale=0., retain_moments=True)(clip_rows)
    assert retained.coordinate_system == "blockwise" and states == plan.fit_from_moments(retained)
    assert reverse.fit_from_moments(retained) == states[::-1]
    noisy = plan.moments_from_release([v + (i+1)/1024 for i, v in enumerate(physical)], scale=.125)
    for i, (model, state) in enumerate(zip(block_models, plan.fit_from_moments(noisy), strict=True)):
        target = model.plan(clip_domain)
        selected = target.project_moments(noisy)
        assert selected.noise.shares_draw(noisy.noise)
        assert target.fit_from_moments(selected) == (state,)
        expected = target.make_moment_measurement(scale=0.)(clip_rows)
        assert target.project_moments(retained).statistics == expected.statistics
        with TestCase().assertRaises(dp.OpenDPException):
            block_models[(i+1) % len(block_models)].plan(clip_domain).project_moments(selected)
    probabilities = [0., .5, 1.]
    gaussian = plan.transformation >> dp.m.then_gaussian(scale=100.)
    for d in range(3):
        expected = gaussian.map(d).delta(probabilities)
        assert plan.make_measurement(scale=100.).map(d).delta(probabilities) == expected
        assert plan.make_moment_measurement(scale=100.).map(d).delta(probabilities) == expected


check_factor_submodel_projection()


check_multiple_factor_interaction()

from temporal_regression import check_lagged_covariance, check_temporal_regression

check_temporal_regression()
check_lagged_covariance()
