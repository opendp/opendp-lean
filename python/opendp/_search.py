"""Public-parameter searches; predicates must not inspect private data.

These utilities follow the range-aware search in OpenDP. A predicate must be
monotone on a contiguous interval on which it can be evaluated.
"""
import math
import struct
import sys

from ._backend import OpenDPException


def _infer_type(predicate):
    for T in (float, int):
        try:
            predicate(T(0))
        except KeyboardInterrupt as error:
            raise OpenDPException("Interrupted", str(error)) from error
        except OpenDPException as error:
            if error.variant == "Interrupted":
                raise
            if error.variant == "Type":
                if T is int:
                    raise
                continue
        except TypeError:
            if T is int:
                raise
            continue
        except Exception:
            pass
        return T


def _midpoint(a, b, T):
    lo, hi = sorted((a, b))
    if T is int:
        return (lo + hi) // 2
    # Bisect binary64 ranks, not values, as upstream does. This takes at
    # most 64 steps even across zero, and treats the two signed zeros alike.
    sign = 1 << 63

    def rank(value):
        bits = struct.unpack(">Q", struct.pack(">d", value))[0]
        return sign - (bits ^ sign) if bits & sign else sign + bits

    mid = (rank(lo) + rank(hi)) // 2
    bits = sign | (sign - mid) if mid < sign else mid - sign
    return struct.unpack(">d", struct.pack(">Q", bits))[0]


def _bands(center, direction, T):
    limit = sys.float_info.max if T is float else 2**63 - 1
    low = -limit if T is float else -2**63
    offsets = ([0.5] + [2.0**(k*k) for k in range(32)] if T is float
               else [16**k for k in range(16)])
    points = [center]
    for offset in offsets:
        candidate = center + direction * offset
        if low <= candidate <= limit and direction * candidate > direction * points[-1]:
            points.append(candidate)
    extreme = limit if direction > 0 else low
    if points[-1] != extreme:
        points.append(extreme)
    return points


def _is_range_error(error):
    return isinstance(error, OpenDPException) and error.variant == "Overflow"


def _recover(test, anchor, at_anchor, unavailable, T, recoverable):
    while True:
        mid = _midpoint(anchor, unavailable, T)
        if mid == anchor or mid == unavailable:
            return None
        try:
            value = test(mid)
        except OpenDPException as error:
            if error.variant == "Interrupted" or not recoverable(error):
                raise
            unavailable = mid
        else:
            if value != at_anchor:
                return (anchor, mid) if at_anchor else (mid, anchor)
            anchor = mid


def _band_search(test, points, at_center, T):
    for previous, point in zip(points, points[1:]):
        try:
            value = test(point)
        except OpenDPException as error:
            if not _is_range_error(error):
                raise
            result = _recover(test, previous, at_center, point, T, _is_range_error)
            if result is None:
                raise error
            return result
        if value != at_center:
            return (previous, point) if at_center else (point, previous)
    return None


def _infer_bounds(test, center, directions, T):
    bands = [_bands(center, direction, T) for direction in directions]
    try:
        at_center = test(center)
    except OpenDPException as initial:
        if initial.variant == "Interrupted":
            raise
        for i in range(1, max(map(len, bands))):
            for band in bands:
                if i >= len(band):
                    continue
                try:
                    value = test(band[i])
                except OpenDPException as error:
                    if error.variant == "Interrupted":
                        raise
                    continue
                result = _recover(test, band[i], value, band[i-1], T, lambda _: True)
                return result or _band_search(test, band[i:], value, T)
        raise initial
    range_error = None
    for band in bands:
        try:
            result = _band_search(test, band, at_center, T)
        except OpenDPException as error:
            if not _is_range_error(error):
                raise
            range_error = error
            continue
        if result is not None:
            return result
    if range_error is not None:
        raise range_error
    return None


def _prepare(predicate, bounds, T):
    if bounds is None:
        bounds = (None, None)
    if len(bounds) != 2:
        raise ValueError("bounds must contain exactly two elements; use (lower, None) or (None, upper) for a one-sided search")
    lower, upper = bounds
    if lower is not None and upper is not None and type(lower) is not type(upper):
        raise TypeError("bounds must share the same type")
    if T is None:
        T = type(lower) if lower is not None else type(upper) if upper is not None else _infer_type(predicate)
    if T not in (int, float):
        raise OpenDPException("Type", "search type must be int or float")
    for value in (lower, upper):
        if value is None:
            continue
        if type(value) is not T or not (math.isfinite(value) if T is float else -2**63 <= value < 2**63):
            raise OpenDPException("Search", "search bounds must be finite and of the search type")

    def test(value):
        try:
            result = predicate(value)
            if type(result) is not bool:
                raise TypeError("predicate must return a boolean")
            return result
        except OpenDPException:
            raise
        except KeyboardInterrupt as error:
            raise OpenDPException("Interrupted", str(error)) from error
        except Exception as error:
            raise OpenDPException("FFI", str(error)) from error
    return test, lower, upper, T


def binary_search(predicate, bounds=(None, None), T=None, return_sign=False):
    """Find the closest passing value to a monotone predicate's decision boundary.

    Missing endpoints are inferred by exponential search. ``T`` is ``int`` or
    ``float``; it is inferred from bounds or the predicate when omitted. If
    ``return_sign`` is true, also return the direction away from the boundary.
    Predicates must be deterministic and must not inspect private data.

    :param predicate: monotone unary function returning a Boolean
    :param bounds: pair of optional lower and upper bounds
    :param T: argument type, ``float`` or ``int``
    :param return_sign: also return the direction away from the boundary
    :return: nearest passing value, optionally paired with its direction

    >>> binary_search(lambda x: x >= 5.)
    5.0
    >>> binary_search(lambda x: x > 5, T=int)
    6
    >>> binary_search(lambda x: x <= 5, bounds=(0, None))
    5
    """
    test, lower, upper, T = _prepare(predicate, bounds, T)
    if lower is None or upper is None:
        center = lower if lower is not None else upper if upper is not None else T(0)
        directions = (1,) if lower is not None else (-1,) if upper is not None else (1, -1)
        bracket = _infer_bounds(test, center, directions, T)
        if bracket is None:
            message = ("decision boundary is below the lower bound" if lower is not None else
                       "decision boundary is above the upper bound" if upper is not None else "unable to infer bounds")
            raise OpenDPException("Search", message)
        passing, failing = bracket
    else:
        lower, upper = sorted((lower, upper))
        try:
            left = test(lower)
        except OpenDPException as error:
            if not _is_range_error(error):
                raise
            right = test(upper)
            bracket = _recover(test, upper, right, lower, T, _is_range_error)
            if bracket is None:
                raise error
        else:
            try:
                right = test(upper)
            except OpenDPException as error:
                if not _is_range_error(error):
                    raise
                bracket = _recover(test, lower, left, upper, T, _is_range_error)
                if bracket is None:
                    raise error
            else:
                if left == right:
                    raise OpenDPException("Search", "the decision boundary of the predicate is outside the bounds")
                bracket = (lower, upper) if left else (upper, lower)
        passing, failing = bracket
    while True:
        mid = _midpoint(passing, failing, T)
        if mid == passing or mid == failing:
            break
        if test(mid):
            passing = mid
        else:
            failing = mid
    return (passing, 1 if passing > failing else -1) if return_sign else passing


def binary_search_param(make_chain, d_in, d_out, bounds=(None, None), T=None):
    """Find the nearest passing constructor parameter for a public relation.

    ``make_chain`` constructs a transformation or measurement for each
    candidate. Its ``check(d_in, d_out)`` determines whether that candidate
    passes. Bounds and type have the same meaning as in :func:`binary_search`.
    """
    return binary_search(lambda param: make_chain(param).check(d_in, d_out), bounds, T)


def binary_search_chain(make_chain, d_in, d_out, bounds=(None, None), T=None):
    """Construct the chain at the nearest passing parameter.

    See :func:`binary_search_param` to obtain the parameter rather than the
    resulting transformation or measurement.
    """
    return make_chain(binary_search_param(make_chain, d_in, d_out, bounds, T))


def exponential_bounds_search(predicate, T=None):
    """Find a bracket for a public monotone predicate, or return None."""
    test, _, _, T = _prepare(predicate, None, T)
    bracket = _infer_bounds(test, T(0), (1, -1), T)
    return tuple(sorted(bracket)) if bracket is not None else None
