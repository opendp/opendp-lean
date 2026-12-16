"""Public privacy declarations for the Lean estimator and Context adapters."""

import struct
import sys
from operator import index

from ._backend import Measurement, PrivacyBudget, _bits, _budget_float, _call, symmetric_distance


def unit_of(*, contributions=None, changes=None):
    """Declare the number of row edits a privacy unit can cause.

    A contribution is one insertion or removal. A change is a replacement
    and costs two symmetric edits.
    """
    if (contributions is None) == (changes is None):
        raise ValueError("Specify exactly one of contributions and changes")
    value = contributions if changes is None else changes
    if isinstance(value, bool) or index(value) < 0:
        raise ValueError("Expected a nonnegative row count")
    distance = index(value) * (1 if changes is None else 2)
    return symmetric_distance(), distance


def loss_of(*, epsilon=None, delta=None, rho=None):
    """Declare approximate DP or zCDP using the backend's certified budget."""
    if (epsilon is None) == (rho is None):
        raise ValueError("Specify exactly one of epsilon and rho")
    if epsilon is not None:
        if delta is None or delta == 0:
            raise ValueError("Gaussian fitting requires positive delta for epsilon-DP")
        return "approx_dp", PrivacyBudget(approx_dp=(epsilon, delta))
    return "zCDP", PrivacyBudget(zCDP=(rho, 0 if delta is None else delta))


def privacy_budget(measure, allowance):
    if measure not in ("approx_dp", "zCDP"):
        raise ValueError("Expected approximate DP or zCDP")
    budget = allowance if isinstance(allowance, PrivacyBudget) else PrivacyBudget(**{measure: allowance})
    if budget._kind != measure:
        raise ValueError("Privacy measure and allowance disagree")
    if measure == "approx_dp" and budget._parameters[1] == 0:
        raise ValueError("Gaussian fitting requires positive delta for epsilon-DP")
    return budget


def input_distance(domain, metric, distance):
    if metric != symmetric_distance() or isinstance(distance, bool) or index(distance) < 0:
        raise ValueError("Expected a nonnegative symmetric edit distance")
    distance = index(distance)
    if getattr(domain, "fixed", False) and distance % 2:
        raise ValueError("Fixed-size row replacement requires an even edit distance")
    return distance


def record_budget_certificate(measurement, budget):
    if budget._kind != "approx_dp":
        return measurement
    e, delta = map(_budget_float, budget._parameters)
    return Measurement(_call("measure_record_approx_dp", measurement._h,
                             _bits(e), _bits(delta)), measurement._finish)


def calibrate(make, distance, budget):
    """Search only executable privacy checks and return a passing measurement."""
    low = make(0.)
    if low.check(distance, budget):
        return low
    if not any(budget._parameters):
        raise ValueError("The declared allowance cannot cover this fitting measurement")
    lo, hi = 0., 1.
    while True:
        passing = make(hi)
        if passing.check(distance, budget):
            break
        if hi == sys.float_info.max:
            raise ValueError("No finite Gaussian scale passes the declared allowance")
        lo, hi = hi, min(hi * 2, sys.float_info.max)
    # Positive finite binary64 values are ordered by their bit patterns.
    # Bisect that order so even a subnormal passing scale is found.
    lo, hi = (struct.unpack("=Q", struct.pack("=d", x))[0] for x in (lo, hi))
    while hi - lo > 1:
        mid = (lo + hi) // 2
        candidate = make(struct.unpack("=d", struct.pack("=Q", mid))[0])
        if candidate.check(distance, budget):
            hi, passing = mid, candidate
        else:
            lo = mid
    if not passing.check(distance, budget):
        raise ValueError("Calibrated measurement exceeds the privacy allowance")
    return passing
