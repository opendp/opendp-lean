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

