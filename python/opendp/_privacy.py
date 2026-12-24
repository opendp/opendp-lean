"""Public privacy declarations for the Lean estimator and Context adapters."""

import math
import struct
import sys
from operator import index
from numbers import Real

from ._backend import (Measurement, Metric, OpenDPException, PrivacyBudget, _bits, _budget_float, _call, _with_domain,
                       absolute_distance, discrete_distance, l1_distance, l2_distance,
                       symmetric_distance)


def unit_of(*, contributions=None, changes=None, absolute=None, l1=None, l2=None,
            local=None, identifier=None, ordered=False, U=None, bounds=None):
    """Declare a metric and maximum influence of one privacy unit.

    Contributions are insertions or removals. Changes are represented as two
    symmetric edits per replacement. Numeric aggregate distances and local
    privacy are also supported. Identifier and ordered row metrics are not yet
    supported by this backend.
    """
    values = (contributions, changes, absolute, l1, l2, local, bounds)
    if sum(value is not None for value in values) != 1:
        raise ValueError("Specify exactly one distance")
    if bounds is not None:
        # Contribution bounds of a moment table: (grouping, L0, L∞) pairs by key lane.
        if U is not None or identifier is not None or ordered:
            raise ValueError("bounds must be the only parameter")
        return Metric.MOMENT_BOUNDS, [dict(bound) for bound in bounds]
    if identifier is not None or ordered:
        raise NotImplementedError("Identifier and ordered metrics are not supported")
    if contributions is not None or changes is not None:
        if U is not None:
            raise ValueError("U is only supported for numeric distances")
        value = contributions if contributions is not None else changes
        if isinstance(value, bool) or index(value) < 0:
            raise ValueError("Expected a nonnegative row count")
        return symmetric_distance(), index(value) * (1 if changes is None else 2)
    if local is not None:
        if not isinstance(local, bool) or U is not None:
            raise ValueError("local must be a Boolean and the only parameter")
        return discrete_distance(), int(local)
    value = next(value for value in (absolute, l1, l2) if value is not None)
    if isinstance(value, bool) or not math.isfinite(value) or value < 0:
        raise ValueError("Expected a finite nonnegative distance")
    constructor = absolute_distance if absolute is not None else l1_distance if l1 is not None else l2_distance
    return constructor(T=U if U is not None else type(value)), value


def loss_of(*, epsilon=None, delta=None, rho=None):
    """Declare a privacy measure and certified budget.

    Specify exactly one of ``epsilon`` and ``rho``. ``epsilon`` selects
    approximate DP (pure DP if ``delta`` is omitted or zero); ``rho`` selects
    zCDP, with optional common-mixture slack ``delta``. Gaussian fitting may
    require positive delta when using an epsilon budget.
    """
    if (epsilon is None) == (rho is None):
        raise ValueError("Specify exactly one of epsilon and rho")
    if epsilon is not None:
        if epsilon == math.inf and (delta is None or delta == 0):
            return "approx_dp", math.inf
        return "approx_dp", PrivacyBudget(approx_dp=(epsilon, 0 if delta is None else delta))
    if rho == math.inf and (delta is None or delta == 0):
        return "zCDP", math.inf
    return "zCDP", PrivacyBudget(zCDP=(rho, 0 if delta is None else delta))


def privacy_budget(measure, allowance):
    if measure not in ("approx_dp", "zCDP"):
        raise ValueError("Expected approximate DP or zCDP")
    if not isinstance(allowance, PrivacyBudget) and isinstance(allowance, Real):
        allowance = (allowance, 0)
    budget = allowance if isinstance(allowance, PrivacyBudget) else PrivacyBudget(**{measure: allowance})
    if budget._kind != measure:
        raise ValueError("Privacy measure and allowance disagree")
    return budget


def input_distance(domain, metric, distance):
    if metric == Metric.MOMENT_BOUNDS:
        # Contribution bounds of a moment table, checked natively when read.
        return [dict(bound) for bound in distance]
    if isinstance(distance, bool) or not math.isfinite(distance) or distance < 0:
        raise ValueError("Expected a finite nonnegative input distance")
    if metric == symmetric_distance():
        distance = index(distance)
        if (getattr(domain, "fixed", False) or getattr(domain, "size", None) is not None) and distance % 2:
            raise ValueError("Fixed-size row replacement requires an even edit distance")
    return distance


def record_budget_certificate(measurement, budget):
    if budget._kind != "approx_dp":
        return measurement
    e, delta = map(_budget_float, budget._parameters)
    try:
        return _with_domain(Measurement(_call("measure_record_approx_dp", measurement._h,
                                               _bits(e), _bits(delta)), measurement._finish),
                            getattr(measurement, "_declared_domain", None))
    except OpenDPException as error:
        # Some interactive measurements cannot carry this certificate wrapper.
        # The native accountant still independently checks the original child.
        if error.variant != "FFI":
            raise
        return measurement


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
