"""Experimental built-in privacy filters. Accounting is entirely native.

Use serialized calls per handle. Separate child handles can be interleaved.
This pilot supports integer inputs, natural-number radii and discrete Laplace,
under pure DP or approximate zCDP.
"""

import ctypes as c
from dataclasses import dataclass
from enum import IntEnum
from fractions import Fraction
from functools import lru_cache
from operator import index

from ._backend import _Owned, _rt


class Tag(IntEnum):
    RELEASED = 0
    DENIED = 1
    CHARGED_FAILURE = 2
    INFRASTRUCTURE_FAILURE = 3
    BUSY = 4


@dataclass(frozen=True)
class Outcome:
    tag: Tag
    value: object = None


@lru_cache(maxsize=1)
def _runtime():
    rt = _rt()
    ptr, word, byte = c.c_void_p, c.c_uint64, c.c_uint8
    for name, result, args in (
        ("open", ptr, (word, word, c.c_char_p, c.c_char_p)),
        ("submit", ptr, (ptr, word, byte)),
        ("report", ptr, (ptr, word)),
        ("tag", byte, (ptr,)),
        ("child", ptr, (ptr,)),
        ("text", c.c_char_p, (ptr,)),
        ("free", None, (ptr,)),
        ("reply_free", None, (ptr,)),
    ):
        fn = getattr(rt.lib, "odp_pure_" + name)
        fn.restype = result
        fn.argtypes = args
    return rt


def _word(value):
    value = index(value)
    if not 0 <= value < (1 << 64):
        raise OverflowError("expected an unsigned 64-bit integer")
    return value


class _Reply(_Owned):
    _prefix = "pure_reply"

    def outcome(self, decode):
        try:
            tag = Tag(_runtime().call("pure_tag", self._h))
            return Outcome(tag, decode(self._h) if tag == Tag.RELEASED else None)
        finally:
            self._finalizer()


def _text(handle):
    return _runtime().call("pure_text", handle).decode("ascii")


def _spent(handle):
    """Pure DP reports ε; approximate zCDP reports (ρ, δ)."""
    parts = tuple(Fraction(part) for part in _text(handle).split(","))
    return parts[0] if len(parts) == 1 else parts


def _spec(budget):
    """A number is a pure-DP ε; a pair is an approximate-zCDP (ρ, δ)."""
    if isinstance(budget, tuple):
        rho, delta = budget
        return f"zcdp:{Fraction(rho)}:{Fraction(delta)}".encode("ascii")
    return f"dp:{Fraction(budget)}".encode("ascii")


class Filter(_Owned):
    _prefix = "pure"

    def submit(self, scale, *, declared_failure=False):
        """Reserve the selected Laplace release and return a tagged outcome."""
        return _Reply(_runtime().call("pure_submit", self._h, _word(scale), bool(declared_failure))).outcome(
            lambda h: int(_text(h))
        )

    def report(self, radius):
        """Evaluate the native admitted-map ledger at this public radius."""
        return _Reply(_runtime().call("pure_report", self._h, _word(radius))).outcome(_spent)


class NestedFilter(Filter):
    def submit(self):
        """Reserve a child's cap and return a fresh filter handle."""
        return _Reply(_runtime().call("pure_submit", self._h, 0, 0)).outcome(
            lambda h: Filter(_runtime().call("pure_child", h))
        )


def open_filter(value, *, radius, budget, child_budget=None):
    """Open a filter, or a parent admitting independent capped filters.

    A budget is a pure-DP ε, or a pair (ρ, δ) for approximate zCDP.
    """
    value = index(value)
    if not -(1 << 63) <= value < (1 << 63):
        raise OverflowError("expected a signed 64-bit integer input")
    handle = _runtime().call(
        "pure_open", value % (1 << 64), _word(radius), _spec(budget),
        None if child_budget is None else _spec(child_budget),
    )
    if not handle:
        raise ValueError("invalid budget")
    return (Filter if child_budget is None else NestedFilter)(handle)
