"""Thin OpenDP framework adapters for the verified Lean backend.

The native library owns all computations and checked composition. Python owns
only handles, interchange and public constructor syntax.
"""
from array import array
from dataclasses import dataclass, field as dataclass_field, replace
from enum import IntEnum
from fractions import Fraction
from functools import cached_property
from importlib.util import module_from_spec, spec_from_file_location
from itertools import count, product
from contextlib import contextmanager
from collections.abc import Mapping, Set
from numbers import Integral, Real
from operator import index
from pathlib import Path
import ctypes as c
import math
import os
import struct
import sys
import threading
import weakref


class OpenDPException(RuntimeError):
    """Native construction, composition or execution failed."""

    def __init__(self, variant, message=None):
        self.variant = variant
        self.message = message
        super().__init__(message if message is not None else variant)


# Preserve the earlier prototype's exception spelling.
OpenDPError = OpenDPException


_KNOWN_FEATURES = frozenset({"unproven", "honest-but-curious"})
_ENABLED_FEATURES = set()


def enable_features(*features):
    """Allow the use of explicitly trusted, non-verified functionality."""
    unknown = set(features) - _KNOWN_FEATURES
    if unknown:
        raise ValueError(f"unknown OpenDP features: {', '.join(sorted(unknown))}")
    _ENABLED_FEATURES.update(features)


def disable_features(*features):
    """Disallow new uses of optional features."""
    _ENABLED_FEATURES.difference_update(features)


def assert_features(*features):
    """Require explicit opt-in before accepting an extrinsic guarantee."""
    missing = set(features) - _ENABLED_FEATURES
    if missing:
        names = ", ".join(repr(f) for f in sorted(missing))
        raise OpenDPException("Feature", f"Requires dp.enable_features({names})")


class ExtrinsicObject:
    """Release type marker for an arbitrary interpreter-local Python object."""


class Nat(int):
    """Marker for the mathematical natural-number carrier."""


_SIGNED_WIDTH = {"i8": 8, "i16": 16, "i32": 32, "i64": 64}
_UNSIGNED_WIDTH = {"u8": 8, "u16": 16, "u32": 32, "u64": 64}


def _signed_width(T):
    if T is int:
        T = "i32"
    try:
        return _SIGNED_WIDTH[T]
    except KeyError as exc:
        raise TypeError("expected a supported signed integer type") from exc


# Load generated declarations without initializing the native runtime.
_default_library = Path(__file__).resolve().parents[2] / "build" / "libopendp.so"
_library_path = Path(os.environ.get("OPENDP_LEAN_LIBRARY", _default_library)).resolve()
_spec = spec_from_file_location("_opendp_lean_bindings", _library_path.parent / "bindings.py")
_bindings = module_from_spec(_spec)
_spec.loader.exec_module(_bindings)
Metric = IntEnum("Metric", _bindings.METRIC_SELECTORS)
_Code = IntEnum("_Code", _bindings.CARRIER_TAGS)


class Domain:
    """A descriptor; membership uses the native registered domain semantics."""

    def member(self, value):
        domain = _native_domain(self)
        try:
            encoded = _encode(domain._carrier, _factor_records(self, value))
        except (TypeError, ValueError, OverflowError):
            return False
        return bool(_status("domain_member", domain._h, encoded._h))


@dataclass(frozen=True)
class IntDomain(Domain):
    T: type | str
    bounds: tuple | None = None


@dataclass(frozen=True)
class FloatDomain(Domain):
    T: type | str = float
    bounds: tuple | None = None
    nan: bool = False


@dataclass(frozen=True)
class BoolDomain(Domain):
    pass


@dataclass(frozen=True)
class MapDomain(Domain):
    key_domain: Domain
    value_domain: Domain


@dataclass(frozen=True)
class VectorDomain(Domain):
    element_domain: Domain
    size: int | None = None


@dataclass(frozen=True)
class _FactorColumn:
    column: int
    name: str
    levels: tuple
    reference: int
    other: int

    @cached_property
    def _codes(self):
        return {label: i for i, label in enumerate(self.levels)}

    def code(self, value):
        return self._codes.get(value, self.other) if isinstance(value, str) else self.other


@dataclass(frozen=True)
class MomentDatasetDomain(Domain):
    fields: tuple
    max_rows: int
    fixed: bool = True
    columns: tuple = ()
    factor: _FactorColumn | tuple[_FactorColumn, ...] | None = None


def _factor_columns(factor):
    return () if factor is None else factor if isinstance(factor, tuple) else (factor,)


def _factor_records(domain, data):
    if not isinstance(domain, MomentDatasetDomain) or domain.factor is None:
        return data
    factors = {factor.column: factor for factor in _factor_columns(domain.factor)}
    columns = domain.columns

    def records():
        if hasattr(data, "itertuples"):
            if any(width != 1 for width, _, _ in domain.fields):
                raise ValueError("Dataframe fitting requires named scalar fields")
            for row in data[list(columns)].itertuples(index=False, name=None):
                yield [[factors[i].code(value) if i in factors else value] for i, value in enumerate(row)]
        else:
            for row in data:
                if isinstance(row, Mapping):
                    yield [[factors[i].code(row[name])] if i in factors else
                           [row[name]] if domain.fields[i][0] == 1 else row[name]
                           for i, name in enumerate(columns)]
                else:
                    yield row

    return records()


@dataclass(frozen=True)
class MomentCalendarDomain(Domain):
    row_domain: MomentDatasetDomain
    slots: int
    groups: int | None = None


@dataclass(frozen=True)
class MomentGroupedDomain(Domain):
    row_domain: MomentDatasetDomain
    max_rows_per_unit: int
    shared_inner: bool = False
    time_key: int | None = None
    slots: int | None = None


def grouped_moments_domain(fields, *, max_units, max_rows_per_unit, fixed=False,
                           shared_inner=False, time_key=None, slots=None, schema=None, nonnegative=()):
    """Bound whole protected units containing (private key, fields) rows.

    By default the key is an outer key and the inner bucket is the unit.
    With shared_inner=True each row supplies a sequence of nonnegative
    integer keys, indexed by reduction expressions. The grouped-product
    shorthand uses keys 0 and 1. Missing trailing keys are zero
    (key sequences are interpreted as zero-padded). Repeated keys retain
    every observation. Adjacency counts complete protected units.

    To also request calendar statistics, declare a time_key into the key
    vector and a positive public slot count. Every row must explicitly
    supply a time in range(slots). Only unique occurrences occupy slots
    for lag and centered requests; ordinary products and reductions
    still see all observations.
    """
    if (time_key is None) != (slots is None) or (time_key is not None and not shared_inner):
        raise ValueError("A time axis requires shared keys, time_key and slots")
    if time_key is not None:
        time_key, slots = _word(time_key), _word(slots)
        if not slots:
            raise ValueError("The calendar must have at least one slot")
    return MomentGroupedDomain(moments_domain(fields, max_rows=max_units, fixed=fixed,
                                              schema=schema, nonnegative=nonnegative),
                               _word(max_rows_per_unit), bool(shared_inner), time_key, slots)


def moment_calendar_domain(fields, *, slots, max_rows, fixed=False, groups=None):
    """Complete privacy units containing (public-offset timestamp, fields) records.

    Missing and duplicate timestamps are zero-filled by calendar packing.
    The declared span is public; each timestamp lies in range(slots).
    Without groups, the outer size counts complete privacy units.
    With a public group roster, input records are (group, (time, fields)),
    max_rows bounds observations, and packing changes one group per row edit.
    All groups in range(groups), including empty groups, are retained.
    """
    if groups is not None and fixed:
        raise ValueError("row-level grouped calendars require variable input size")
    return MomentCalendarDomain(moments_domain(fields, max_rows=max_rows, fixed=fixed),
                                _word(slots), None if groups is None else _word(groups))


def moments_domain(fields, *, max_rows, fixed=True, schema=None, nonnegative=()):
    """Describe aligned bounded fields.

    Use (width, radius[, nonnegative]) tuples, or an ordered mapping of
    names to scalar radii or (width, radius) pairs. A named field with
    value None can declare a public factor in schema, with ordered
    levels, optional reference and required other (the fallback label).
    """
    columns, factor = (), None
    nonnegative = frozenset(nonnegative)
    if isinstance(fields, Mapping):
        columns = tuple(fields)
        if not columns or any(not isinstance(name, str) or not name for name in columns):
            raise ValueError("Expected public column names")
        if not nonnegative <= fields.keys():
            raise ValueError("Unknown nonnegative column")
        if schema is not None:
            if not isinstance(schema, Mapping) or not schema:
                raise ValueError("Expected public factor schemas")
            factors = []
            for name, spec in schema.items():
                if (name not in fields or fields[name] is not None or not isinstance(spec, Mapping)
                        or not {"levels", "other"} <= spec.keys() <= {"levels", "reference", "other"}):
                    raise ValueError("Declare a factor slot with levels, reference (optional) and other")
                levels = spec["levels"]
                if isinstance(levels, (str, bytes, Mapping, Set)):
                    raise ValueError("Expected an ordered sequence of distinct public string levels")
                levels = tuple(levels)
                if not levels or any(not isinstance(label, str) for label in levels) or len(set(levels)) != len(levels):
                    raise ValueError("Expected distinct public string levels")
                reference, other = spec.get("reference", levels[0]), spec["other"]
                if not isinstance(reference, str) or not isinstance(other, str) or reference not in levels or other not in levels:
                    raise ValueError("Reference and fallback must be public levels")
                factors.append(_FactorColumn(columns.index(name), name, levels, levels.index(reference), levels.index(other)))
            factors.sort(key=lambda f: f.column)
            factor = factors[0] if len(factors) == 1 else tuple(factors)
        factor_by_name = {f.name: f for f in _factor_columns(factor)}
        specs = []
        for name, bound in fields.items():
            if name in factor_by_name:
                specs.append((1, len(factor_by_name[name].levels)-1, True))
            else:
                width, radius = bound if isinstance(bound, (list, tuple)) else (1, bound)
                specs.append((width, radius, name in nonnegative))
        fields = specs
    elif schema is not None or nonnegative:
        raise ValueError("Named fields are required for a public schema")
    result = []
    for width, radius, *positive in fields:
        if len(positive) > 1 or (positive and type(positive[0]) is not bool):
            raise TypeError("nonnegative field constraint must be Boolean")
        radius = _exact_f64(radius)
        if not math.isfinite(radius) or radius < 0:
            raise ValueError("field radii must be finite and nonnegative")
        result.append((_word(width), radius, positive[0] if positive else False))
    if type(fixed) is not bool:
        raise TypeError("fixed must be Boolean")
    return MomentDatasetDomain(tuple(result), _word(max_rows), fixed, columns, factor)


def int_domain(T=int, *, bounds=None):
    if T is int:
        T = "i32"
    if T is not Nat and T not in _SIGNED_WIDTH and T not in _UNSIGNED_WIDTH:
        raise TypeError("unsupported integer carrier")
    return IntDomain(T, None if bounds is None else tuple(bounds))


def float_domain(T=float, *, bounds=None, nan=False):
    if T == "f64":
        T = float
    if T is not float and T != "f32":
        raise TypeError("unsupported floating-point carrier")
    if type(nan) is not bool:
        raise TypeError("nan must be Boolean")
    return FloatDomain(T, None if bounds is None else tuple(bounds), nan)


def bool_domain():
    return BoolDomain()


def atom_domain(T=int, *, bounds=None, nan=False):
    """Deprecated compatibility constructor; returns a canonical domain."""
    if T is float or T in ("f32", "f64"):
        return float_domain(T, bounds=bounds, nan=nan)
    if nan or (T is bool and bounds is not None):
        raise TypeError("unsupported atom parameters")
    return bool_domain() if T is bool else int_domain(T, bounds=bounds)


def vector_domain(element_domain, *, size=None):
    if not isinstance(element_domain, Domain):
        raise TypeError("expected a domain")
    return VectorDomain(element_domain, size)


def map_domain(key_domain, value_domain):
    if not isinstance(key_domain, IntDomain) or not isinstance(value_domain, (IntDomain, FloatDomain)):
        raise TypeError("map domains require integer keys and numerical values")
    return MapDomain(key_domain, value_domain)


def _integer_metric(T, geometry):
    if T == "u64":
        return (Metric.ABSOLUTE, Metric.L1, Metric.L2_NAT)[geometry]
    if T in _SIGNED_WIDTH or T in _UNSIGNED_WIDTH:
        return Metric[("ABSOLUTE", "L1", "L2")[geometry] + "_" + T.upper()]
    raise TypeError("unsupported integer distance dtype")


def absolute_distance(T=None):
    if T is float or T == "f64":
        return Metric.ABSOLUTE_FLOAT
    if T == "f32":
        return Metric.ABSOLUTE_FLOAT32
    if T is None or T is int or T is Nat:
        return Metric.ABSOLUTE
    return _integer_metric(T, 0)


def directional_distance():
    return Metric.DIRECTIONAL


def length_distance():
    return Metric.LENGTH


def symmetric_distance():
    return Metric.SYMMETRIC


def l1_distance(T=None):
    if T is float or T == "f64":
        return Metric.L1_FLOAT
    if T == "f32":
        return Metric.L1_FLOAT32
    if T is None or T is int or T is Nat:
        return Metric.L1
    return _integer_metric(T, 1)


def l2_distance(T=None):
    if T is Fraction:
        return Metric.L2_RAT
    if T is None or T is float or T == "f64":
        return Metric.L2
    if T == "f32":
        return Metric.L2_FLOAT32
    if T is int or T is Nat:
        return Metric.L2_NAT
    return _integer_metric(T, 2)


def linf_distance(T=None, *, monotonic=False):
    if T == "f32":
        return Metric.LINF_FLOAT32_MONOTONIC if monotonic else Metric.LINF_FLOAT32
    if T is float or T == "f64":
        return Metric.LINF_FLOAT_MONOTONIC if monotonic else Metric.LINF_FLOAT
    if T is None or T is int or T is Nat or T == "u64":
        return Metric.LINF_MONOTONIC if monotonic else Metric.LINF
    if T in _SIGNED_WIDTH or T in _UNSIGNED_WIDTH:
        return Metric["LINF_" + T.upper() + ("_MONOTONIC" if monotonic else "")]
    raise TypeError("unsupported LInf distance dtype")


def _partition_distance(T, prefix):
    suffix = absolute_distance(T).name.removeprefix("ABSOLUTE")
    return Metric[prefix + suffix]


def l01inf_distance(T=None):
    return _partition_distance(T, "L01INF")


def l02inf_distance(T=float):
    return _partition_distance(T, "L02INF")


def discrete_distance():
    return Metric.DISCRETE


class _Runtime:
    def __init__(self):
        module = _bindings
        self.error_variants = module.ERROR_VARIANTS
        self.lib = module.configure(c.CDLL(str(_library_path)))
        self.owner = threading.main_thread()
        self.local = threading.local()
        if self.lib.odp_init():
            self.lib.odp_thread_detach()
            raise OpenDPError("Lean runtime initialization failed")
        # Initialization may run on a short-lived worker. Only the main
        # interpreter thread keeps its attachment for the process lifetime.
        if threading.current_thread() is self.owner:
            self.local.attached = True
        else:
            self.lib.odp_thread_detach()
        self.callback_type = module.odp_callback
        self.callback_invoke = module.odp_callback_invoke(_invoke_callback)
        self.callback_retain = module.odp_callback_ref(_retain_callback)
        self.callback_release = module.odp_callback_ref(_release_callback)

    def call(self, name, *args):
        fn = getattr(self.lib, "odp_" + name)
        if getattr(self.local, "attached", False):
            return fn(*args)
        self.lib.odp_thread_attach()
        self.local.attached = True
        if threading.current_thread() is self.owner:
            return fn(*args)
        try:
            return fn(*args)
        finally:
            self.local.attached = False
            self.lib.odp_thread_detach()


_runtime = None
_init_lock = threading.Lock()


def _rt():
    global _runtime
    with _init_lock:
        if _runtime is None:
            _runtime = _Runtime()
        return _runtime


def _call(name, *args):
    return _rt().call(name, *args)


class _Owned:
    _prefix = None

    def __init__(self, handle):
        if not handle:
            raise OpenDPError("FFI", "native operation failed")
        self._h = handle
        self._finalizer = weakref.finalize(self, _rt().call, self._prefix + "_free", handle)

    def __copy__(self):
        return self

    def __deepcopy__(self, memo):
        return self


class _Value(_Owned):
    _prefix = "value"


# The native closure owns a reference to its Python context, independently
# of any particular Python guarantee or accountant wrapper.
_callbacks = {}
_callback_ids = count(1)
_callback_lock = threading.Lock()


def _retain_callback(token):
    with _callback_lock:
        _callbacks[token][1] += 1


def _release_callback(token):
    rt = _rt()
    previous = getattr(rt.local, "attached", False)
    rt.local.attached = True
    try:
        with _callback_lock:
            entry = _callbacks[token]
            entry[1] -= 1
            if not entry[1]:
                del _callbacks[token]
        del entry  # Drop user references outside the registry lock.
    finally:
        rt.local.attached = previous


def _invoke_callback(token, handle):
    rt = _rt()
    previous = getattr(rt.local, "attached", False)
    rt.local.attached = True
    try:
        with _callback_lock:
            function = _callbacks[token][0]
        value = _Value(_call("value_retain", handle))
        result = function(value)
        if result is not None:
            return _call("value_retain", result._h).value
    except BaseException:
        # No certificate is produced on callback failure.
        return None
    finally:
        # Free the temporary owned references while the caller is attached.
        value = result = function = None
        rt.local.attached = previous


@contextmanager
def _callback(function):
    rt = _rt()
    with _callback_lock:
        token = next(_callback_ids)
        _callbacks[token] = [function, 1]
    callback = rt.callback_type(token, rt.callback_invoke, rt.callback_retain, rt.callback_release)
    try:
        yield c.byref(callback)
    finally:
        with _callback_lock:
            entry = _callbacks[token]
            entry[1] -= 1
            if not entry[1]:
                del _callbacks[token]


def _with_callback(name, value, function, *args):
    with _callback(function) as callback:
        return _Value(_call(name, value._h, callback, *args))


def _raise_status(name, status):
    variant = _rt().error_variants.get(status, "FFI")
    raise OpenDPException(variant, f"{name} failed")


def _status(name, *args):
    out = c.c_uint64()
    status = _call(name, *args, c.byref(out))
    if status:
        _raise_status(name, status)
    return out.value


def _result(name, *args):
    # The generated signature supplies the owned output handle type.
    fn = getattr(_rt().lib, "odp_" + name)
    out = fn.argtypes[-1]._type_()
    status = _call(name, *args, c.byref(out))
    if status:
        _raise_status(name, status)
    return out


def _word(value, signed=False):
    n = index(value)
    if isinstance(value, bool):
        raise TypeError("expected integer, not bool")
    lo, hi = (-(1 << 63), 1 << 63) if signed else (0, 1 << 64)
    if not lo <= n < hi:
        raise OverflowError("integer outside supported 64-bit interchange range")
    return n % (1 << 64)


def _signed(word):
    return word if word < (1 << 63) else word - (1 << 64)


def _bits(x):
    return struct.unpack("=Q", struct.pack("=d", x))[0]


def _exact_f64(value):
    x = float(value)
    if not isinstance(value, float) and (not math.isfinite(x) or Fraction(x) != Fraction(value)):
        raise ValueError("value is not exactly representable in binary64")
    return x


def _f32_bits(value):
    x = _exact_f64(value)
    try:
        bits = struct.unpack("=I", struct.pack("=f", x))[0]
    except (OverflowError, struct.error) as exc:
        raise ValueError("value is not exactly representable in binary32") from exc
    y = _f32_value(bits)
    if not math.isnan(x) and x != y:
        raise ValueError("value is not exactly representable in binary32")
    return bits


def _f32_value(bits):
    return struct.unpack("=f", struct.pack("=I", bits))[0]


def _pack_moment_words(values):
    """Little-endian signed Int64 without passing through binary64."""
    buf = bytearray()
    for value in values:
        buf.extend(struct.pack("<Q", _word(value, signed=True)))
    return buf


def _moment_batch_value(n, fields, roles, numeric, keys, offsets=None, *, factors=()):
    def raw(buf):
        if not isinstance(buf, bytearray):
            buf = bytearray(buf)
        data = (c.c_uint8 * len(buf)).from_buffer(buf)
        return _Value(_call("value_bytes", data, len(buf)))

    fs, rs = (_encode(_Code.NAT_LIST, a) for a in (fields, roles))
    if factors:
        fields_by_lane = _encode(_Code.NAT_LIST, factors)
        rs = _Value(_call("value_pair", rs._h, fields_by_lane._h))
    schema = _Value(_call("value_pair", fs._h, rs._h))
    if isinstance(numeric, array) and numeric.typecode == 'd' and numeric.itemsize == c.sizeof(c.c_double):
        # The public batch encoder has already checked and converted each field.
        data = (c.c_double * len(numeric)).from_buffer(numeric)
        xs = _Value(_call("value_array", data, len(numeric)))
    else:
        xs = _encode(_Code.F64_ARRAY, numeric)
    ks = raw(keys)
    os = _encode(_Code.NAT, 0) if offsets is None else raw(offsets)
    return _Value(_call("value_moment_batch", _word(n), schema._h, xs._h, ks._h, os._h))


def _encode_moment_batch(space, data):
    schema = _optional_value("space_moment_batch_schema", space._h)
    if schema is None:
        # A moment table packs as an unsegmented batch.
        schema = _decode(_Value(_call("space_moment_table_schema", space._h)))
    segmented, (widths, (roles, factor_slots)) = schema
    data = _factor_records(space._declared_domain, data)
    factor_columns = dict(zip(factor_slots, (i for i, role in enumerate(roles) if role == 2), strict=True))
    if not segmented and hasattr(data, "itertuples"):
        declared = getattr(space._declared_domain, "columns", ())
        if any(width != 1 for width in widths) or not data.columns.is_unique:
            raise ValueError("Dataframe fitting requires distinct scalar fields")
        if declared:
            data = data[list(declared)]
        data = (([v] for v in row) for row in data.itertuples(index=False, name=None))
    numeric = array('d')
    columns = [bytearray() for _ in roles]
    key_columns = [column for column, role in zip(columns, roles, strict=True) if role != 2]
    offsets = [0] if segmented else None
    scalar_keys = (segmented and isinstance(space._declared_domain, MomentGroupedDomain)
                   and not space._declared_domain.shared_inner)
    if scalar_keys and key_columns:
        raise ValueError("Scalar-key person fits use protected-unit boundaries, not key columns")
    n = 0
    for unit in data if segmented else (data,):
        for record in unit:
            keys, fields = record if segmented else ((), record)
            if scalar_keys:
                _word(keys)  # Validate the legacy host input; the reducer does not use it.
            if key_columns and len(keys) != len(key_columns):
                raise ValueError("Expected one key per declared discrete column")
            for column, key in zip(key_columns, keys if key_columns else (), strict=True):
                column.extend(struct.pack("<Q", _word(key, signed=True)))
            for i, (width, field) in enumerate(zip(widths, fields, strict=True)):
                if i in factor_columns:
                    level, = field
                    if not isinstance(level, Integral):
                        level = int(level) if math.isfinite(level) and level == int(level) else -1
                    if not -(1 << 63) <= level < (1 << 63):
                        level = -1
                    columns[factor_columns[i]].extend(struct.pack("<Q", _word(level, signed=True)))
                    continue
                if len(field) != width:
                    raise ValueError("Inconsistent moment row layout")
                numeric.extend(_exact_f64(x) for x in field)
            n += 1
        if segmented:
            offsets.append(n)
    return _moment_batch_value(n, widths, roles, numeric, bytearray().join(columns),
                               None if offsets is None else _pack_moment_words(offsets), factors=factor_slots)


def _encode(code, value):
    if code == _Code.HOST_QUERYABLE:
        if not isinstance(value, UserQueryable):
            raise TypeError("expected UserQueryable")
        return value._value
    if code == _Code.HOST:
        with _callback(value) as reference:
            return _Value(_call("host_object", 1, reference))
    if isinstance(code, tuple):
        tag, *parts = code
        if tag == _Code.MAP:
            if not isinstance(value, dict):
                raise TypeError("expected dict")
            key_code, val_code = parts
            def entry(k, v):
                x, y = _encode(key_code, k), _encode(val_code, v)
                return _Value(_call("value_pair", x._h, y._h))
            exemplar = entry(0, 0)
            out = _Value(_call("value_map_empty", exemplar._h))
            for k, v in reversed(value.items()):
                kv = entry(k, v)
                out = _Value(_call("value_map_cons", kv._h, out._h))
            return out
        if tag == _Code.PARTITION:
            n, p, i = value
            a, b, z = (_encode(k, v) for k, v in zip((_Code.NAT, parts[0], parts[0]), (n, p, i)))
            return _Value(_call("value_partition", a._h, b._h, z._h))
        raise TypeError("unsupported compound interchange code")
    if code == _Code.MOMENT_SHARED_GROUPS:
        units = [list(unit) for unit in value]
        lengths = _encode(_Code.NAT_LIST, [len(unit) for unit in units])
        keys = [tuple(ks) for unit in units for ks, _ in unit]
        widths = _encode(_Code.NAT_LIST, list(map(len, keys)))
        flat = _encode(_Code.NAT_LIST, [k for ks in keys for k in ks])
        rows = _encode(_Code.MOMENT_ROWS, [row for unit in units for _, row in unit])
        return _Value(_call("value_moment_shared_groups", lengths._h, widths._h, flat._h, rows._h))
    if code == _Code.MOMENT_GROUPED_CALENDAR:
        records = list(value)
        groups = _encode(_Code.NAT_LIST, [g for g, _ in records])
        times = _encode(_Code.NAT_LIST, [t for _, (t, _) in records])
        rows = _encode(_Code.MOMENT_ROWS, [row for _, (_, row) in records])
        return _Value(_call("value_moment_grouped_calendar", groups._h, times._h, rows._h))
    if code == _Code.MOMENT_CALENDAR:
        units = [list(unit) for unit in value]
        lengths = _encode(_Code.NAT_LIST, [len(unit) for unit in units])
        times = _encode(_Code.NAT_LIST, [time for unit in units for time, _ in unit])
        rows = _encode(_Code.MOMENT_ROWS, [row for unit in units for _, row in unit])
        return _Value(_call("value_moment_calendar", lengths._h, times._h, rows._h))
    if code == _Code.MOMENT_ROWS:
        rows = [tuple(tuple(field) for field in row) for row in value]
        widths = tuple(map(len, rows[0])) if rows else ()
        if any(tuple(map(len, row)) != widths for row in rows):
            raise ValueError("inconsistent moment row layout")
        ws = _encode(_Code.NAT_LIST, widths)
        data = _encode(_Code.F64_ARRAY, (x for row in rows for field in row for x in field))
        return _Value(_call("value_moment_rows", ws._h, data._h, len(rows)))
    if code == _Code.FLOAT32:
        return _Value(_call("value_float32_bits", _f32_bits(value)))
    if code == _Code.F32_LIST:
        xs = [_f32_bits(x) for x in value]
        return _Value(_call("value_f32_array", (c.c_uint64 * len(xs))(*xs), len(xs)))
    if code == _Code.FLOAT:
        return _Value(_call("value_float_bits", _bits(_exact_f64(value))))
    if code == _Code.RADIUS:
        radius = Fraction(value)
        if radius < 0:
            raise ValueError("L2 radius must be nonnegative")
        def limbs(n):
            return [(n >> i) & (2**64 - 1) for i in range(0, max(1, n.bit_length()), 64)]
        num = _encode(_Code.NAT_LIST, limbs(radius.numerator))
        den = _encode(_Code.NAT_LIST, limbs(radius.denominator))
        return _Value(_call("value_radius_from_parts", num._h, den._h))
    if code == _Code.NAT:
        return _Value(_call("value_nat", _word(value)))
    if code == _Code.INT:
        return _Value(_call("value_int64_bits", _word(value, True)))
    if code == _Code.BOOL:
        if type(value) is not bool:
            raise TypeError("expected bool")
        return _Value(_call("value_bool", value))
    if code == _Code.F64_ARRAY:
        xs = [_exact_f64(x) for x in value]
        return _Value(_call("value_array", (c.c_double * len(xs))(*xs), len(xs)))
    if code in (_Code.NAT_LIST, _Code.INT_LIST):
        signed = code == _Code.INT_LIST
        xs = [_word(x, signed) for x in value]
        name = "value_int64_array" if signed else "value_nat64_array"
        return _Value(_call(name, (c.c_uint64 * len(xs))(*xs), len(xs)))
    if code == _Code.PAIR:
        # Directional distance is the only pair-valued input in this slice.
        a, b = value
        x, y = _encode(_Code.NAT, a), _encode(_Code.NAT, b)
        return _Value(_call("value_pair", x._h, y._h))
    raise TypeError("unsupported input interchange code")


def _encode_scored_candidate(value):
    # Validation of a completed release is total, including user-defined
    # sequence and numeric conversion methods. NaN encodes rejection.
    try:
        if not isinstance(value, (tuple, list)) or len(value) != 2:
            return _encode(_Code.FLOAT, float("nan"))
        raw_score, raw_candidate = value
        score = _exact_f64(raw_score)
    except Exception:
        return _encode(_Code.FLOAT, float("nan"))
    if math.isnan(score):
        return _encode(_Code.FLOAT, score)
    score = _encode(_Code.FLOAT, score)
    candidate = _encode(_Code.HOST, raw_candidate)
    return _Value(_call("value_pair", score._h, candidate._h))


def _decode(value):
    h = value._h
    code = _Code(_status("value_tag", h))
    if code == _Code.OPTIONAL:
        return _optional_value("value_option_get", h)
    if code == _Code.HOST_QUERYABLE:
        return UserQueryable(value)
    if code == _Code.HOST:
        token = _status("host_token", h, 1)
        with _callback_lock:
            return _callbacks[token][0]
    if code in (_Code.NAT, _Code.INT):
        getter = "value_as_nat" if code == _Code.NAT else "value_as_int64_bits"
        word = _status(getter, h)
        return word if code == _Code.NAT else _signed(word)
    if code == _Code.FLOAT32:
        return _f32_value(_status("value_as_float32_bits", h))
    if code == _Code.F32_LIST:
        n = _status("value_f32_array_len", h)
        buf = (c.c_uint64 * n)()
        status = _call("value_copy_f32_array", h, buf, n)
        if status:
            _raise_status("value_copy_f32_array", status)
        return [_f32_value(x) for x in buf]
    if code == _Code.RADIUS:
        num, den = _decode(_Value(_call("value_radius_parts", h)))
        def integer(words):
            return sum(word << (64 * i) for i, word in enumerate(words))
        return Fraction(integer(num), integer(den))
    if code == _Code.FLOAT:
        return struct.unpack("=d", struct.pack("=Q", _status("value_as_float_bits", h)))[0]
    if code == _Code.BOOL:
        return bool(_status("value_as_bool", h))
    if code == _Code.F64_ARRAY:
        n = _status("value_array_len", h)
        buf = (c.c_double * n)()
        if _call("value_copy_array", h, buf, n):
            raise OpenDPError("float array conversion failed")
        return list(buf)
    if code in (_Code.NAT_LIST, _Code.INT_LIST):
        n = _status("value_integer_list_len", h)
        buf = (c.c_uint64 * n)()
        signed = code == _Code.INT_LIST
        name = "value_copy_int64_array" if signed else "value_copy_nat64_array"
        status = _call(name, h, buf, n)
        if status:
            _raise_status(name, status)
        return [_signed(x) for x in buf] if signed else list(buf)
    if code == _Code.MAP:
        return dict(_decode(_Value(_call("value_map_to_list", h))))
    if code == _Code.PARTITION:
        n = _decode(_Value(_call("value_first", h)))
        p, i = _decode(_Value(_call("value_second", h)))
        return n, p, i
    if code == _Code.PAIR:
        return tuple(_decode(_Value(_call(name, h))) for name in ("value_first", "value_second"))
    if code == _Code.MOMENT_SHARED_GROUPS:
        return _decode(_Value(_call("value_as_moment_shared_groups", h)))
    if code == _Code.MOMENT_GROUPED_CALENDAR:
        return _decode(_Value(_call("value_as_moment_grouped_calendar", h)))
    if code == _Code.MOMENT_CALENDAR:
        return _decode(_Value(_call("value_as_moment_calendar", h)))
    if code == _Code.MOMENT_ROWS:
        return _decode(_Value(_call("value_as_moment_rows", h)))
    if code == _Code.QUERYABLE:
        return Queryable(value)
    if code == _Code.LIST:
        return [_decode(_Value(_call("value_list_get", h, i)))
                for i in range(_status("value_list_len", h))]
    if code == _Code.GUARANTEE:
        return PrivacyGuarantee(value)
    raise TypeError("unsupported output interchange code")


def _optional_value(name, handle):
    result = _call(name, handle)
    return _decode(_Value(result)) if result else None


class _NativeDomain(_Owned):
    _prefix = "domain"

    @property
    def _carrier(self):
        code = _Code(_status("domain_carrier_tag", self._h))
        if code == _Code.MAP:
            return (code, self._map_key._carrier, self._map_value._carrier)
        return code

    @property
    def _map_key(self):
        return _NativeDomain(_call("domain_map_key", self._h))

    @property
    def _map_value(self):
        return _NativeDomain(_call("domain_map_value", self._h))

    @property
    def _atomic_domain(self):
        code = self._carrier
        lo, hi = (_optional_value("domain_" + bound, self._h) for bound in ("lower", "upper"))
        bounds = None if lo is None and hi is None else (lo, hi)
        width = _status("domain_integer_width", self._h)
        if code == _Code.NAT:
            return int_domain(Nat if width == 0 else f"u{width}", bounds=bounds)
        if code == _Code.INT:
            return int_domain(f"i{width}", bounds=bounds)
        if code in (_Code.FLOAT, _Code.FLOAT32):
            T = "f32" if code == _Code.FLOAT32 else float
            return float_domain(T, bounds=bounds, nan=bool(_status("domain_nan", self._h)))
        raise TypeError("expected numerical atomic domain")


class UserDomain(Domain, _NativeDomain):
    @property
    def identifier(self):
        return self._descriptor[0]

    @property
    def descriptor(self):
        return self._descriptor[1]

    @property
    def _descriptor(self):
        return _decode(_Value(_call("user_domain_descriptor", self._h)))

    def __eq__(self, other):
        return isinstance(other, UserDomain) and bool(_status("domain_equal", self._h, other._h))


class UserMetric:
    def __init__(self, value):
        self._value = value

    @property
    def _descriptor(self):
        return _decode(_Value(_call("user_metric_descriptor", self._value._h)))

    @property
    def identifier(self):
        return self._descriptor[0]

    @property
    def descriptor(self):
        return self._descriptor[1]

    def __eq__(self, other):
        return isinstance(other, UserMetric) and bool(_status("user_metric_equal", self._value._h, other._value._h))


def user_domain(identifier, member, descriptor=None):
    """Trusted pure membership predicate. Reuse the same descriptor for chaining."""
    assert_features("honest-but-curious")
    if not isinstance(identifier, str) or not callable(member):
        raise TypeError("expected identifier and membership predicate")
    identity = _encode(_Code.HOST, (identifier, descriptor))
    def accepts(value):
        result = member(_decode(value))
        if type(result) is not bool:
            raise TypeError("membership predicate must return bool")
        return _encode(_Code.BOOL, result)
    with _callback(accepts) as callback:
        return UserDomain(_call("user_domain", identity._h, callback))


def user_distance(identifier, descriptor=None, *, le=None):
    """Trusted distance descriptor. le(a, b) tests adjacency weakening.

    The default uses the host distance's <= operator. Distinct constructions
    have distinct identities, even if their public descriptions match.
    """
    assert_features("honest-but-curious")
    if not isinstance(identifier, str) or (le is not None and not callable(le)):
        raise TypeError("expected identifier and optional comparison")
    identity = _encode(_Code.HOST, (identifier, descriptor))
    def compare(value):
        a, b = _decode(value)
        result = a <= b if le is None else le(a, b)
        if type(result) is not bool:
            raise TypeError("distance comparison must return bool")
        return _encode(_Code.BOOL, result)
    return UserMetric(_with_callback("user_metric", identity, compare))


class Space(_Owned):
    _prefix = "space"

    @property
    def _carrier(self):
        code = _Code(_status("space_carrier_tag", self._h))
        if code == _Code.MAP:
            return _NativeDomain(_call("space_domain", self._h))._carrier
        return code

    @property
    def _distance(self):
        code = _Code(_status("space_distance_tag", self._h))
        if code == _Code.PARTITION:
            return (code, _Code(_bindings.PARTITION_TAGS[self.metric.name]))
        return code

    @property
    def metric(self):
        if _status("space_distance_tag", self._h) == _Code.HOST:
            return UserMetric(_Value(_call("space_user_metric", self._h)))
        return Metric(_status("space_metric_tag", self._h))

    @property
    def domain(self):
        declared = getattr(self, "_declared_domain", None)
        if declared is not None:
            return declared
        code = self._carrier
        if code == _Code.HOST:
            return UserDomain(_call("space_domain", self._h))
        if isinstance(code, tuple) and code[0] == _Code.MAP:
            native = _NativeDomain(_call("space_domain", self._h))
            return map_domain(native._map_key._atomic_domain, native._map_value._atomic_domain)
        if code in (_Code.MOMENT_ROWS, _Code.MOMENT_CALENDAR, _Code.MOMENT_GROUPED_CALENDAR, _Code.MOMENT_SHARED_GROUPS):
            widths = _optional_value("space_moment_widths", self._h)
            radii = _optional_value("space_moment_radii", self._h)
            cap = _optional_value("space_moment_max_rows", self._h)
            fixed = _optional_value("space_size", self._h) is not None
            nonnegative = _optional_value("space_moment_nonnegative", self._h)
            row = MomentDatasetDomain(tuple(zip(widths, radii, map(bool, nonnegative))), cap, fixed)
            if code != _Code.MOMENT_ROWS:
                unit_cap = _optional_value("space_moment_unit_cap", self._h)
                if unit_cap is not None:
                    axis = _optional_value("space_moment_time_axis", self._h)
                    return MomentGroupedDomain(row, unit_cap, code == _Code.MOMENT_SHARED_GROUPS,
                                               *(axis if axis is not None else (None, None)))
                slots = _optional_value("space_moment_calendar_slots", self._h)
                groups = _optional_value("space_moment_calendar_groups", self._h)
                return MomentCalendarDomain(row, slots, groups)
            return row
        lo = _optional_value("space_lower", self._h)
        hi = _optional_value("space_upper", self._h)
        bounds = None if lo is None and hi is None else (lo, hi)
        if code in (_Code.INT, _Code.INT_LIST):
            width = _status("space_integer_width", self._h)
            element = int_domain(f"i{width}", bounds=bounds)
        elif code in (_Code.NAT, _Code.NAT_LIST):
            width = _status("space_integer_width", self._h)
            element = int_domain(Nat if width == 0 else f"u{width}", bounds=bounds)
        elif code in (_Code.F64_ARRAY, _Code.FLOAT, _Code.FLOAT32, _Code.F32_LIST):
            T = "f32" if code in (_Code.FLOAT32, _Code.F32_LIST) else float
            element = float_domain(T, bounds=bounds, nan=bool(_status("space_nan", self._h)))
        elif code == _Code.BOOL:
            element = bool_domain()
        else:
            raise OpenDPError("unsupported domain carrier")
        if code in (_Code.NAT_LIST, _Code.INT_LIST, _Code.F64_ARRAY, _Code.F32_LIST):
            return VectorDomain(element, _optional_value("space_size", self._h))
        return element

    def __eq__(self, other):
        if not isinstance(other, Space):
            return NotImplemented
        return bool(_status("space_equal", self._h, other._h))


def _native_domain(domain):
    if isinstance(domain, UserDomain):
        return domain
    if isinstance(domain, MapDomain):
        key, val = _native_domain(domain.key_domain), _native_domain(domain.value_domain)
        return _NativeDomain(_call("domain_map", key._h, val._h))
    if isinstance(domain, MomentGroupedDomain):
        row = _native_domain(domain.row_domain)
        name = "domain_shared_grouped_moments" if domain.shared_inner else "domain_grouped_moments"
        grouped = _NativeDomain(_call(name, row._h, _word(domain.max_rows_per_unit)))
        if domain.time_key is not None or domain.slots is not None:
            return _NativeDomain(_call("domain_moment_time_axis", grouped._h,
                                       _word(domain.time_key), _word(domain.slots)))
        return grouped
    if isinstance(domain, MomentCalendarDomain):
        row = _native_domain(domain.row_domain)
        calendar = _NativeDomain(_call("domain_moment_calendar", row._h, _word(domain.slots)))
        if domain.groups is not None:
            return _NativeDomain(_call("domain_moment_grouped_calendar", calendar._h, _word(domain.groups)))
        return calendar
    if isinstance(domain, MomentDatasetDomain):
        def field(width, radius, nonnegative):
            shape = _encode(_Code.NAT_LIST, [width, int(nonnegative)])
            bound = _encode(_Code.RADIUS, radius)
            return _Value(_call("value_pair", shape._h, bound._h))

        fields = _moment_list(field(*spec) for spec in domain.fields)
        return _NativeDomain(_call("domain_moment_fields", fields._h, _word(domain.max_rows), domain.fixed))
    if isinstance(domain, VectorDomain):
        element = _native_domain(domain.element_domain)
        size = _word(0 if domain.size is None else domain.size)
        return _NativeDomain(_call("domain_vector", element._h, domain.size is not None, size))
    if isinstance(domain, BoolDomain):
        return _NativeDomain(_call("domain_bool"))
    if not isinstance(domain, (IntDomain, FloatDomain)):
        raise OpenDPError("unsupported domain")
    lo, hi = domain.bounds if domain.bounds is not None else (None, None)
    flags = int(lo is not None) + 2 * int(hi is not None)
    if isinstance(domain, FloatDomain):
        if domain.T == "f32":
            a, b = (_f32_bits(0. if x is None else x) for x in (lo, hi))
            return _NativeDomain(_call("domain_float32", flags, domain.nan, a, b))
        if domain.T is not float:
            raise OpenDPError("unsupported floating-point carrier")
        a, b = (_bits(0. if x is None else _exact_f64(x)) for x in (lo, hi))
        return _NativeDomain(_call("domain_float", flags, domain.nan, a, b))
    if domain.T is not Nat and domain.T not in _SIGNED_WIDTH and domain.T not in _UNSIGNED_WIDTH:
        raise OpenDPError("unsupported integer carrier")
    signed = domain.T in _SIGNED_WIDTH
    width = _signed_width(domain.T) if signed else _UNSIGNED_WIDTH.get(domain.T, 0)
    a, b = (_word(0 if x is None else x, signed) for x in (lo, hi))
    family = "domain_int" if signed else "domain_nat"
    return _NativeDomain(_call(family, width, flags, a, b))


def make_space(domain, metric):
    native = _native_domain(domain)
    if isinstance(metric, UserMetric):
        return Space(_call("user_space_new", native._h, metric._value._h))
    if not isinstance(metric, Metric):
        raise TypeError("expected metric descriptor")
    space = Space(_call("space_new", native._h, metric))
    if isinstance(domain, MomentDatasetDomain) and domain.columns:
        space._declared_domain = domain
    return space

def _space(domain, metric=None):
    if isinstance(domain, Space) and metric is None:
        return domain
    if metric is None and isinstance(domain, tuple):
        return make_space(*domain)
    return make_space(domain, metric)


def _moment_batch_space(space, roles=(), *, factors=()):
    roles = (*roles, *((2,) * len(factors)))
    schema = _encode(_Code.NAT_LIST, roles)
    if factors:
        fields = _encode(_Code.NAT_LIST, factors)
        schema = _Value(_call("value_pair", schema._h, fields._h))
    domain = _call("domain_moment_batch", _call("space_domain", space._h), schema._h)
    packed = Space(_call("space_new", domain, space.metric))
    packed._declared_domain = space.domain
    return packed


def _moment_bound_words(bounds):
    """Contribution bounds as in OpenDP Polars: a set of (grouping, L0, L∞)
    pairs, each a dict with `by` (key lanes), and optional `num_groups` (L0)
    and `per_group` (L∞). The total row change is `per_group` on `by=()`.
    `exclusive=True` declares that each group holds one individual's rows
    only, as a person id does and a site does not."""
    bounds = list(bounds)
    words = [len(bounds)]
    for bound in bounds:
        lanes = list(bound.get("by", ()))
        words += [len(lanes), *lanes]
        for key in ("num_groups", "per_group"):
            value = bound.get(key)
            words += [0] if value is None else [1, value]
        words += [1 if bound.get("exclusive") else 0]
    return words


def _encode_distance(space, value):
    """A distance in a space's metric. Bounds are read against the table's key columns."""
    if space._distance != _Code.MOMENT_BOUNDS:
        return _encode(space._distance, value)
    words = _encode(_Code.NAT_LIST, _moment_bound_words(value))
    result = _call("value_moment_bounds", space._h, words._h)
    if not result:
        raise ValueError("Bounds must group by key columns of the table")
    return _Value(result)


def _moment_invariant_words(invariants):
    """Public facts about a grouping: dicts with `by`, an optional `key_range`
    (one exclusive upper bound per index lane), optional `lengths` (a mapping
    from group key to its exact row count), and an optional `max_length`
    (no group has more rows)."""
    invariants = list(invariants)
    words = [len(invariants)]
    for invariant in invariants:
        lanes = list(invariant["by"])
        words += [len(lanes), *lanes]
        key_range = invariant.get("key_range")
        words += [0] if key_range is None else [1, *key_range]
        lengths = invariant.get("lengths")
        if lengths is None:
            words.append(0)
        else:
            words += [1, len(lengths)]
            for key, count in lengths.items():
                key = key if isinstance(key, tuple) else (key,)
                words += [*(_word(k, signed=True) for k in key), count]
        max_length = invariant.get("max_length")
        words += [0] if max_length is None else [1, max_length]
    return words


def _moment_table_space(space, roles=(), *, factors=(), invariants=()):
    """A moment table over a row space's fields, with a bounds distance.
    The row domain's cap and fixed size carry over; `invariants` add more."""
    roles = (*roles, *((2,) * len(factors)))
    schema = _encode(_Code.NAT_LIST, roles)
    if factors:
        fields = _encode(_Code.NAT_LIST, factors)
        schema = _Value(_call("value_pair", schema._h, fields._h))
    declared = _encode(_Code.NAT_LIST, _moment_invariant_words(invariants))
    domain = _call("domain_moment_table", _call("space_domain", space._h), schema._h, declared._h)
    if not domain:
        raise ValueError("Inconsistent moment table roles or invariants")
    packed = Space(_call("space_new", domain, Metric.MOMENT_BOUNDS))
    packed._declared_domain = space.domain
    return packed


def _moment_table_rows(space):
    """The table as row data (an oracle bridge to the row stack)."""
    rows = Transformation(_call("make_moment_table_rows", space._h))
    rows._declared_domain = space._declared_domain
    return rows


class _Computation(_Owned):
    @property
    def _input_space(self):
        space = Space(_call(self._prefix + "_input_space", self._h))
        space._declared_domain = getattr(self, "_declared_domain", None)
        return space

    @property
    def input_space(self):
        s = self._input_space
        return s.domain, s.metric

    @property
    def input_domain(self):
        return self.input_space[0]

    @property
    def input_metric(self):
        return self._input_space.metric

    def invoke(self, data):
        space = self._input_space
        if space._carrier == _Code.MOMENT_BATCH:
            v = data if isinstance(data, _Value) else _encode_moment_batch(space, data)
        else:
            v = _encode(space._carrier, _factor_records(space._declared_domain, data))
        return _decode(_Value(_result(self._prefix + "_invoke", self._h, v._h)))

    __call__ = invoke

    def map(self, distance):
        v = _encode_distance(self._input_space, distance)
        return _decode(_Value(_result(self._prefix + "_map", self._h, v._h)))


def _with_domain(computation, domain):
    if isinstance(domain, (MomentGroupedDomain, MomentDatasetDomain)):
        computation._declared_domain = domain
    return computation


class Transformation(_Computation):
    _prefix = "dyn"

    @property
    def _output_space(self):
        return Space(_call("dyn_output_space", self._h))

    @property
    def output_space(self):
        s = self._output_space
        return s.domain, s.metric

    @property
    def output_domain(self):
        return self.output_space[0]

    @property
    def output_metric(self):
        return self._output_space.metric

    def check(self, d_in, d_out, *, debug=False):
        actual = _encode_distance(self._input_space, d_in)
        bound = _encode_distance(self._output_space, d_out)
        allowed = bool(_status("dyn_check", self._h, actual._h, bound._h))
        if debug and not allowed:
            raise OpenDPException("RelationDebug", "stability bound is not satisfied")
        return allowed

    def __rshift__(self, other):
        if isinstance(other, _Partial):
            other = other(self._output_space)
        if isinstance(other, Transformation):
            result = Transformation(_result("dyn_chain", self._h, other._h))
        elif isinstance(other, Measurement):
            result = Measurement(_result("then_measurement", self._h, other._h), other._finish)
        else:
            return NotImplemented
        return _with_domain(result, getattr(self, "_declared_domain", None))


class Measurement(_Computation):
    _prefix = "measure"

    def __init__(self, handle, finish=None):
        super().__init__(handle)
        self._finish = finish

    def invoke(self, data):
        release = super().invoke(data)
        return release if self._finish is None else self._finish(release)

    __call__ = invoke

    def postprocess(self, function):
        """Apply a function of the release and public state only."""
        if not callable(function):
            raise TypeError("expected a callable")
        previous = self._finish
        finish = function if previous is None else lambda value: function(previous(value))
        return _with_domain(Measurement(_call("measure_retain", self._h), finish),
                            getattr(self, "_declared_domain", None))

    def _materialized(self, encode=_encode_scored_candidate):
        """Move deferred postprocessing inside the native release effect."""
        if self._finish is None:
            return self
        finish = self._finish
        def scored(v):
            try:
                release = finish(_decode(v))
            except Exception:
                # A postprocessing exception of an already-private release
                # is an ineligible candidate. Interrupts still propagate.
                return encode(None)
            return encode(release)
        with _callback(scored) as callback:
            return Measurement(_result("measure_postprocess", self._h, callback))

    def __rshift__(self, function):
        if not callable(function):
            return NotImplemented
        return self.postprocess(function)

    def pair(self, other):
        if not isinstance(other, Measurement):
            raise TypeError("expected Measurement")
        left, right = self._finish, other._finish
        finish = None
        if left is not None or right is not None:
            def finish(values):
                a, b = values
                return (a if left is None else left(a), b if right is None else right(b))
        return Measurement(_result("measure_pair", self._h, other._h), finish)

    def check(self, d_in, d_out, *, debug=False):
        if not isinstance(d_out, PrivacyBudget):
            d_out = PrivacyBudget(approx_dp=d_out if isinstance(d_out, tuple) else (d_out, 0))
        allowed = self.map(d_in).allows(d_out)
        if debug and not allowed:
            raise OpenDPException("RelationDebug", "privacy bound is not certified")
        return allowed


@dataclass(frozen=True, init=False)
class PrivacyBudget:
    """A fixed bound: approximate DP, zCDP, or fixed-order Rényi DP.

    Positive slack for zCDP and Rényi DP denotes a common-weight mixture.
    """
    _kind: str
    _parameters: tuple

    def __init__(self, *, approx_dp=None, zCDP=None, renyiDP=None):
        choices = [(kind, params) for kind, params in
                   (("approx_dp", approx_dp), ("zCDP", zCDP), ("renyiDP", renyiDP))
                   if params is not None]
        if len(choices) != 1:
            raise TypeError("expected exactly one privacy budget")
        kind, params = choices[0]
        params = tuple(Fraction(x) for x in params)
        if len(params) != (3 if kind == "renyiDP" else 2):
            raise ValueError("incorrect number of budget parameters")
        if params[-2] < 0 or not 0 <= params[-1] <= 1:
            raise ValueError("invalid privacy budget")
        if kind == "renyiDP" and (params[0] <= 1 or Fraction(float(params[0])) != params[0]):
            raise ValueError("Rényi order must be a finite binary64 value greater than one")
        object.__setattr__(self, "_kind", kind)
        object.__setattr__(self, "_parameters", params)


def _budget_float(value):
    result = float(value)
    if not math.isfinite(result):
        raise ValueError("budget outside binary64 range")
    return math.nextafter(result, -math.inf) if Fraction(result) > value else result


def _asserted_bound_bits(value, *, probability=False):
    exact = Fraction(value)
    if exact < 0 or (probability and exact > 1):
        raise ValueError("invalid asserted privacy bound")
    x = float(exact)
    if not math.isfinite(x):
        raise ValueError("bound outside binary64 range")
    if Fraction(x) < exact:
        x = math.nextafter(x, math.inf)
    return _bits(x)


class PrivacyGuarantee:
    """Privacy bounds for reporting and standalone accounting.

    Builders return new guarantees and require the honest-but-curious feature.
    The caller must establish every asserted bound for the same pair of laws.
    These objects cannot certify a measurement.

    Reporting defaults to bounds valid in both ordered directions. Set
    direction="forward" or "reverse" to query an individual ordered pair.
    For beta, the first law in the selected direction is the null.
    """

    def __init__(self, value=None):
        self._value = _Value(_call("guarantee_new")) if value is None else value

    def with_approx_dp(self, epsilon, delta):
        """Assert a symmetric (epsilon, delta)-DP bound."""
        assert_features("honest-but-curious")
        return self._with_approx_dp(epsilon, delta)

    def _with_approx_dp(self, epsilon, delta):
        return PrivacyGuarantee(_Value(_call("guarantee_with_approx_dp", self._value._h,
            _asserted_bound_bits(epsilon), _asserted_bound_bits(delta, probability=True))))

    def with_zCDP(self, rho, delta=0.0):
        """Assert a symmetric zCDP bound, with common-weight mixture slack."""
        assert_features("honest-but-curious")
        return self._with_zCDP(rho, delta)

    def _with_zCDP(self, rho, delta=0.0):
        return PrivacyGuarantee(_Value(_call("guarantee_with_zcdp", self._value._h,
            _asserted_bound_bits(rho), _asserted_bound_bits(delta, probability=True))))

    def _with_curve(self, curve, delta, *, profile):
        if not callable(curve):
            raise TypeError("expected a callable curve")
        bits = _asserted_bound_bits(delta, probability=True)

        def invoke(value):
            xs = _decode(value)
            order = sorted(range(len(xs)), key=xs.__getitem__)
            ys = list(curve([xs[i] for i in order]))
            if len(ys) != len(xs):
                return None
            result = [0.] * len(xs)
            for i, y in zip(order, ys):
                if isinstance(y, Integral):
                    y = int(y)
                v = float(y)
                if v < y:
                    v = math.nextafter(v, math.inf)
                result[i] = v
            return _encode(_Code.F64_ARRAY, result)

        return PrivacyGuarantee(_with_callback("guarantee_with_curve", self._value,
                                                invoke, bits, int(profile)))

    def with_renyiDP(self, curve, delta=0.0):
        """Assert a pure, batched RDP curve on finite orders greater than one.

        Every bound must hold for the same pair of mixture components, in
        both directions. Positive delta is common-weight mixture slack.
        A failed callback contributes no certificate.
        """
        assert_features("honest-but-curious")
        return self._with_curve(curve, delta, profile=False)

    def with_log_profile(self, log_delta, delta_slack=0.0):
        """Assert a pure, batched log-delta upper bound in both directions.

        Slack is additive. Failed callbacks contribute no certificate.
        """
        assert_features("honest-but-curious")
        return self._with_curve(log_delta, delta_slack, profile=True)

    def allows(self, epsilon, delta=0):
        if isinstance(epsilon, PrivacyBudget):
            kind, params = epsilon._kind, epsilon._parameters
            if kind == "approx_dp":
                return self.allows(*params)
            name = "guarantee_allows_approx_zcdp" if kind == "zCDP" else "guarantee_allows_renyi"
            return bool(_status(name, self._value._h, *(_bits(_budget_float(x)) for x in params)))
        d = Fraction(delta)
        if not 0 <= d <= 1:
            raise ValueError("delta must be in [0, 1]")
        # Convert non-binary64 budgets conservatively, never upward.
        e = float(epsilon)
        if not isinstance(epsilon, float):
            exact = Fraction(epsilon)
            if not math.isfinite(e):
                raise ValueError("epsilon outside binary64 range")
            if Fraction(e) > exact:
                e = math.nextafter(e, -math.inf)
        if d.denominator >= 1 << 64:
            return bool(_status("guarantee_allows_f64", self._value._h, _bits(e),
                                _bits(_budget_float(d))))
        return bool(_status("guarantee_allows", self._value._h, _bits(e),
                            _word(d.numerator), _word(d.denominator)))

    def allows_zcdp(self, rho):
        r = Fraction(rho)
        if r < 0:
            raise ValueError("rho must be nonnegative")
        if max(r.numerator, r.denominator) >= 1 << 64:
            return self.allows(PrivacyBudget(zCDP=(r, 0)))
        return bool(_status("guarantee_allows_zcdp", self._value._h,
                            _word(r.numerator), _word(r.denominator)))

    def _batch(self, name, xs, *, direction, upward=False):
        try:
            tag = {"both": 0, "forward": 1, "reverse": 2}[direction]
        except KeyError as exc:
            raise ValueError("direction must be both, forward or reverse") from exc
        scalar = isinstance(xs, Real)
        values = []
        for x in [xs] if scalar else xs:
            if isinstance(x, Integral):
                x = int(x)
            value = float(x)
            # Round query parameters toward a stricter privacy requirement.
            # A beta query instead needs an upper bound on type-I error.
            if upward and value < x:
                value = math.nextafter(value, math.inf)
            elif not upward and value > x:
                value = math.nextafter(value, -math.inf)
            values.append(value)
        v = _encode(_Code.F64_ARRAY, values)
        result = _decode(_Value(_call(name, self._value._h, v._h, tag)))
        return result[0] if scalar else result

    def delta(self, epsilon, *, direction="both"):
        """Return an upper bound on delta at the given epsilon."""
        return self._batch("guarantee_delta_batch", epsilon, direction=direction)

    def log_delta(self, epsilon, *, direction="both"):
        """Return an upper bound on log(delta) at the given epsilon."""
        return self._batch("guarantee_log_delta_batch", epsilon, direction=direction)

    def epsilon(self, delta, *, direction="both"):
        """Return a sufficient epsilon at the given probability delta."""
        return self._batch("guarantee_epsilon_probability_batch", delta, direction=direction)

    def epsilon_from_log_delta(self, log_delta, *, direction="both"):
        """Return a sufficient epsilon without exponentiating log(delta)."""
        return self._batch("guarantee_epsilon_batch", log_delta, direction=direction)

    def beta(self, alpha, *, direction="both"):
        """Return a lower bound on type-II error at the given type-I error."""
        return self._batch("guarantee_tradeoff_batch", alpha, direction=direction, upward=True)


class PrivacyAccountant:
    """Independent composition on a fixed public Rényi order grid.

    Updates replace the native state; previously extracted guarantees remain
    unchanged. Concurrent and reentrant updates are rejected. Profiles not
    represented by the accountant are discarded.
    """

    def __init__(self, guarantee, *, orders):
        if not isinstance(guarantee, PrivacyGuarantee):
            raise TypeError("expected PrivacyGuarantee")
        grid = _encode(_Code.F64_ARRAY, orders)
        self._value = _Value(_call("accountant_new", guarantee._value._h, grid._h))
        self._updating = threading.Lock()

    def add(self, guarantee):
        if not isinstance(guarantee, PrivacyGuarantee):
            raise TypeError("expected PrivacyGuarantee")
        # A native update may call a foreign curve. Do not wait on a lock
        # held by that callback's caller or allow it to overwrite an update.
        if not self._updating.acquire(blocking=False):
            raise OpenDPException("FailedFunction", "accountant update already in progress")
        try:
            self._value = _Value(_call("accountant_add", self._value._h, guarantee._value._h))
        finally:
            self._updating.release()

    def guarantee(self):
        state = self._value
        return _decode(_Value(_call("accountant_guarantee", state._h)))


class _Partial:
    def __init__(self, constructor, **kwargs):
        self._constructor = constructor
        self._kwargs = kwargs

    def __call__(self, input_domain, input_metric=None):
        return self._constructor(input_domain, input_metric, **self._kwargs)

    def __rshift__(self, other):
        return _Partial(lambda domain, metric: self(domain, metric) >> other)

    def __rrshift__(self, space):
        return self(space)


def _construct(cls, name, input_domain, input_metric, *args):
    if name in ("make_laplace", "make_gaussian"):
        scale = struct.unpack("=d", struct.pack("=Q", args[0]))[0]
        if not math.isfinite(scale) or scale < 0:
            raise OpenDPException("MakeTransformation", "Noise scale must be finite and nonnegative")
    space = _space(input_domain, input_metric)
    computation = cls(_call(name, space._h, *args))
    if getattr(space, "_declared_domain", None) is not None and space._carrier == _Code.MOMENT_BATCH:
        return _with_domain(computation, space.domain)
    return computation


def _make_extrinsic_transformation(input_domain, input_metric, output_domain, output_metric,
                                   function, stability_map, *, feature):
    assert_features(feature)
    source = make_space(input_domain, input_metric)
    target = make_space(output_domain, output_metric)
    if not callable(function) or not callable(stability_map):
        raise TypeError("expected callable function and stability map")
    def adapt(f, code):
        return lambda v: _encode(code, f(_decode(v)))
    with _callback(adapt(function, target._carrier)) as evaluate, \
            _callback(adapt(stability_map, target._distance)) as mapping:
        return Transformation(_call("make_extrinsic_transformation", source._h, target._h,
                                    evaluate, mapping))


def _make_user_transformation(input_domain, input_metric, output_domain, output_metric,
                              function, stability_map):
    """Library-maintained extrinsic transformation."""
    return _make_extrinsic_transformation(input_domain, input_metric, output_domain, output_metric,
                                          function, stability_map, feature="unproven")


def make_user_transformation(input_domain, input_metric, output_domain, output_metric,
                             function, stability_map):
    """Assert a deterministic, domain-preserving function and a valid stability map.

    Both callbacks must be pure, thread-safe, and satisfy the stated spaces
    and stability relation on all valid inputs. Failure must be data-independent.
    """
    return _make_extrinsic_transformation(input_domain, input_metric, output_domain, output_metric,
                                          function, stability_map, feature="honest-but-curious")


def _make_extrinsic_measurement(input_domain, input_metric, function, privacy_map, *, TO):
    assert_features("honest-but-curious")
    space = make_space(input_domain, input_metric)
    if not callable(function) or not callable(privacy_map):
        raise TypeError("expected callable function and privacy map")
    codes = {int: _Code.INT, Nat: _Code.NAT, bool: _Code.BOOL, float: _Code.FLOAT,
             list[int]: _Code.INT_LIST, list[Nat]: _Code.NAT_LIST, list[float]: _Code.F64_ARRAY,
             "f32": _Code.FLOAT32, list["f32"]: _Code.F32_LIST,
             ExtrinsicObject: _Code.HOST, UserQueryable: _Code.HOST_QUERYABLE}
    try:
        code = codes[TO]
    except KeyError as exc:
        raise TypeError("unsupported measurement release type") from exc

    def evaluate(value):
        return _encode(code, function(_decode(value)))

    def mapping(value):
        guarantee = privacy_map(_decode(value))
        if not isinstance(guarantee, PrivacyGuarantee):
            raise TypeError("privacy map must return PrivacyGuarantee")
        return guarantee._value

    name = ("make_extrinsic_queryable_measurement" if TO is UserQueryable
            else "make_extrinsic_measurement")
    with _callback(evaluate) as ev, _callback(mapping) as mp:
        return Measurement(_call(name, space._h, ev, mp),
                           (lambda value: value) if code == _Code.HOST else None)


def _make_user_measurement(input_domain, input_metric, function, privacy_map, *, TO):
    """Internal spelling of the trusted foreign measurement constructor."""
    return make_user_measurement(input_domain, input_metric, function, privacy_map, TO=TO)


def make_user_measurement(input_domain, input_metric, function, privacy_map, *, TO):
    """Assert privacy of a foreign randomized function.

    The privacy map must be pure and return a valid MultiDP guarantee.
    Invocations must use independent randomness, have no private side effects,
    and fail only in a data-independent manner. TO selects a native release
    carrier. If TO is UserQueryable, the map must bound the entire adaptive
    transcript, not just creation or any single answer. Only zero-slack
    DP, zCDP and RDP certificates are retained for native accounting of
    foreign interactive measurements. Trusted constructors
    invoked by either callback require their own construction-time opt-in.
    """
    return _make_extrinsic_measurement(input_domain, input_metric, function, privacy_map, TO=TO)


def _moment_blocks(blocks):
    result = []
    for scale, fields, *params in blocks:
        fields = tuple(fields)
        if len(params) not in (0, 1, 3) or (params and not fields):
            raise ValueError("expected a product or a supported Gram block")
        if params == ["diagonal"] and len(fields) != 1:
            raise ValueError("expected one field for a diagonal Gram")
        if len(params) == 1 and isinstance(params[0], (tuple, list)):
            params = [tuple(params[0])]
            if len(params[0]) != 3 or params[0][0] not in fields:
                raise ValueError("expected (field, trace_scale, offset) for a participating field")
        result.append((scale, fields, *params))
    return tuple(result)


def _field_moment_request(blocks):
    """Joint field products and compact symmetric moments.

    A (scale, fields) block requests the full ordered field product.
    A (scale, (*prefix, field), off_scale) block requests the compact
    Gram of the last field, multiplied by the ordered prefix fields.
    Each prefix coordinate has one upper-triangular row-major block.
    The off-diagonal scale's square must not exceed twice the diagonal scale's square.
    A (scale, (field,), "diagonal") block requests only the diagonal.
    A (scale, (*prefix, field), off_scale, trace_scale, offset) block
    appends one trace deficit per prefix coordinate after the Gram.
    Prefix fields must be nonnegative. The exact deficit offset is
    -trace_scale * radius**2, and the trace scale's magnitude may not
    exceed the diagonal scale's. Both ideal bounds are preserved.
    A (scale, fields, (field, trace_scale, offset)) block allocates the
    radial slack of a full product to a scalar deficit of a participating
    field. The exact offset and squared scale budget are checked natively.
    Compatible star and two-field blocks keep their joint angular bound.
    An empty field sequence is a scaled count. All blocks share one L2 map.
    """
    blocks = _moment_blocks(blocks)
    scales = _encode(_Code.F64_ARRAY, [b[0] for b in blocks])
    def kind(b):
        if len(b) == 2:
            return 0
        if len(b) == 5:
            return 2
        if isinstance(b[2], tuple):
            return 3
        return {"diagonal": 4, "slice": 5}.get(b[2], 1)
    ks = [kind(b) for b in blocks]
    fields = [(b[2][0], *b[1]) if k == 3 else b[1] for b, k in zip(blocks, ks)]
    lengths = _encode(_Code.NAT_LIST, [len(fs) for fs in fields])
    indices = _encode(_Code.NAT_LIST, [i for fs in fields for i in fs])
    kinds = _encode(_Code.NAT_LIST, ks)
    off = _encode(_Code.F64_ARRAY, [b[2] if k in (1, 2) else 0. for b, k in zip(blocks, ks)])
    trace = _encode(_Code.F64_ARRAY, [b[2][1] if k == 3 else b[3] if k == 2 else 0. for b, k in zip(blocks, ks)])
    offset = _encode(_Code.F64_ARRAY, [b[2][2] if k == 3 else b[4] if k == 2 else 0. for b, k in zip(blocks, ks)])
    return (0, scales, lengths, indices, kinds, off, trace, offset)


def _polynomial_moment_request(coordinates):
    """Joint sparse polynomial moments of bounded, aligned fields.

    Each output coordinate is a sequence of (scale, factors) monomials.
    Each factor is (field_index, coordinate_index). The empty monomial
    is constant and the empty polynomial is zero. Coefficients are
    interpreted exactly as binary64; the native constructor derives
    its own conservative energy and numerical error bounds.
    """
    coordinates = tuple(tuple(poly) for poly in coordinates)
    terms = [(scale, tuple(factors)) for poly in coordinates for scale, factors in poly]
    counts = _encode(_Code.NAT_LIST, [len(poly) for poly in coordinates])
    scales = _encode(_Code.F64_ARRAY, [scale for scale, _ in terms])
    lengths = _encode(_Code.NAT_LIST, [len(factors) for _, factors in terms])
    indices = _encode(_Code.NAT_LIST, [i for _, factors in terms for a, b in factors for i in (a, b)])
    return (1, counts, scales, lengths, indices)


def _aligned_moment_request(groups):
    """Joint sums of complete, equally wide field products.

    Each group is (width, products), where products is a sequence of
    (scale, fields) pairs. Products use row-major order; their flattened
    widths must match width. An empty group is a zero vector of width
    entries. Native certificates bound the entire product vectors.
    """
    groups = tuple((width, tuple((scale, tuple(fields)) for scale, fields in products))
                   for width, products in groups)
    products = [p for _, group in groups for p in group]
    counts = _encode(_Code.NAT_LIST, [len(group) for _, group in groups])
    widths = _encode(_Code.NAT_LIST, [width for width, _ in groups])
    scales = _encode(_Code.F64_ARRAY, [scale for scale, _ in products])
    lengths = _encode(_Code.NAT_LIST, [len(fields) for _, fields in products])
    indices = _encode(_Code.NAT_LIST, [i for _, fields in products for i in fields])
    return (2, counts, widths, scales, lengths, indices)


def _scatter_moment_request(fields, modes, partition, selected=None):
    """Joint scatter modes certified by exact rational factorizations.

    Each mode is a sequence of (nonnegative weight, left coefficients,
    optional right coefficients). Omitting the right coefficients uses
    the left coefficients, producing a PSD scatter.
    The absolute row sums of the mean of the two combined trace matrices
    must not exceed partition. Native sensitivity uses this matrix
    and individual slot radii, not the supplied upper bound.
    Modes may have different factor counts. All slots have equal feature
    width. Rational proof coefficients use
    signed 64-bit numerators and unsigned 64-bit denominators.
    selected optionally names the emitted mode indices; omitted modes
    participate in the partition certificate but not the output.
    """
    fields = tuple(fields)
    def factor(w, u, v=None):
        u = tuple(map(Fraction, u))
        return Fraction(w), u, u if v is None else tuple(map(Fraction, v))
    modes = tuple(tuple(factor(*term) for term in mode) for mode in modes)
    n = len(fields)
    if not n or not modes or any(not mode for mode in modes):
        raise ValueError("Expected nonempty slots and modes")
    if any(len(u) != n or len(v) != n for mode in modes for _, u, v in mode):
        raise ValueError("Inconsistent scatter factorization shape")
    # The native proof uses a rectangular factor index. Zero-weight
    # padding is public and contributes neither coefficients nor energy.
    l = max(map(len, modes))
    zero = (Fraction(0), (Fraction(0),)*n, (Fraction(0),)*n)
    modes = tuple(mode + (zero,)*(l-len(mode)) for mode in modes)
    paired = all(u == v for mode in modes for _, u, v in mode)
    q = [Fraction(partition)]
    coefficients = []
    for mode in modes:
        for w, u, v in mode:
            q.extend((w, *u) if paired else (w, *u, *v))
        for i in range(n):
            for j in range(n):
                c = sum((w*u[i]*v[j] for w, u, v in mode), Fraction(0))
                coefficients.append(_exact_f64(c))
    selected = set(range(len(modes))) if selected is None else set(selected)
    if not selected <= set(range(len(modes))):
        raise ValueError("Invalid selected scatter mode")
    shape = _encode(_Code.NAT_LIST, [len(modes), l, *(int(k in selected) for k in range(len(modes)))])
    ids = _encode(_Code.NAT_LIST, fields)
    scales = _encode(_Code.F64_ARRAY, coefficients)
    nums = _encode(_Code.INT_LIST, [v.numerator for v in q])
    dens = _encode(_Code.NAT_LIST, [v.denominator for v in q])
    return (3, shape, ids, scales, nums, dens)


def _channel_moment_request(fields, channels, weights, partition, selected=None):
    """Blocks of one PSD Gram of shared public projected channels.

    channels[k][i] contains the slot coefficients for channel k and
    factor i. weights[i] is shared across channels. Selected pairs (k,l)
    are emitted in channel-pair row-major order, then feature-pair order.
    """
    fields = tuple(fields)
    weights = tuple(map(Fraction, weights))
    channels = tuple(tuple(tuple(map(Fraction, row)) for row in channel)
                     for channel in channels)
    m, l, n = len(channels), len(weights), len(fields)
    if not m or not l or not n or any(len(channel) != l or
        any(len(row) != n for row in channel) for channel in channels):
        raise ValueError("Inconsistent shared-channel factorization shape")
    pairs = [(k, j) for k in range(m) for j in range(m)]
    selected = set(pairs) if selected is None else set(map(tuple, selected))
    if not selected <= set(pairs):
        raise ValueError("Invalid selected channel pair")
    q = [Fraction(partition)]
    for i, w in enumerate(weights):
        q.extend((w, *(x for channel in channels for x in channel[i])))
    coefficients = [
        _exact_f64(sum((w * channels[k][t][i] * channels[j][t][a]
                        for t, w in enumerate(weights)), Fraction(0)))
        for k, j in pairs for i in range(n) for a in range(n)
    ]
    return (8, _encode(_Code.NAT_LIST, [m, l, *(int(pair in selected) for pair in pairs)]),
            _encode(_Code.NAT_LIST, fields), _encode(_Code.F64_ARRAY, coefficients),
            _encode(_Code.INT_LIST, [v.numerator for v in q]),
            _encode(_Code.NAT_LIST, [v.denominator for v in q]))


def _moment_tuple(values):
    result = _encode(_Code.NAT, 0)
    for value in reversed(values):
        result = _Value(_call("value_pair", value._h, result._h))
    return result


def _moment_group_arg(g):
    if isinstance(g, str):
        return _encode(_Code.NAT_LIST, [{"all": 0, "unit": 2, "row": 3}[g], 0])
    return _encode(_Code.NAT_LIST, [1, index(g)])


def _moment_coefficient(q):
    q = Fraction(q)
    sign, magnitude = _encode(_Code.BOOL, q < 0), _encode(_Code.RADIUS, abs(q))
    return _Value(_call("value_pair", sign._h, magnitude._h))


def _moment_list(values):
    values = tuple(values)
    return _moment_tuple((_encode(_Code.NAT, len(values)), *values))


def _moment_request_args(request):
    keys = set(request)
    if keys == {"reduce"}:
        terms = []
        for outer, inner, left, right, q in request["reduce"]:
            terms.append(_moment_tuple((_moment_group_arg(outer), _moment_group_arg(inner),
                                        _encode(_Code.NAT_LIST, left), _encode(_Code.NAT_LIST, right),
                                        _moment_coefficient(q))))
        args = (11, _moment_list(terms))
    elif keys == {"lag_reduce"}:
        terms = []
        for key, divisor, left, right, q in request["lag_reduce"]:
            code = {None: 0, "unit": 1, "key": 2}.get(divisor)
            if code is None:
                raise ValueError("invalid lag divisor")
            terms.append(_moment_tuple((_encode(_Code.NAT_LIST, [] if key is None else [index(key)]),
                                        _encode(_Code.NAT, code), _encode(_Code.NAT_LIST, left),
                                        _encode(_Code.NAT_LIST, right), _moment_coefficient(q))))
        args = (13, _moment_list(terms))
    elif keys == {"covariance"}:
        design, components = request["covariance"]
        specs = []
        for support, kernel in components:
            group = (_encode(_Code.NAT_LIST, [4, 0]) if support == "lag_one"
                     else _moment_group_arg(support))
            terms = (_moment_tuple((_moment_coefficient(q), _encode(_Code.NAT_LIST, left),
                                    _encode(_Code.NAT_LIST, right))) for q, left, right in kernel)
            specs.append(_moment_tuple((group, _moment_list(terms))))
        args = (14, _moment_list(_encode(_Code.NAT_LIST, m) for m in design), _moment_list(specs))
    elif keys == {"blocks"}:
        args = _field_moment_request(**request)
    elif keys == {"coordinates"}:
        args = _polynomial_moment_request(**request)
    elif keys == {"groups"}:
        args = _aligned_moment_request(**request)
    elif keys == {"lag"}:
        args = (5, _encode(_Code.NAT_LIST, list(request["lag"])))
    elif keys in ({"centered"}, {"centered", "off_scale"}, {"centered", "scales"},
                  {"centered", "coupled"}):
        fields = request["centered"]
        if isinstance(fields, int):
            fields = [fields]
        ids = _encode(_Code.NAT_LIST, list(fields))
        if "coupled" in request:
            s, t = request["coupled"]
            args = (10, ids, _encode(_Code.F64_ARRAY, [s, t]))
        elif "scales" in request:
            (aw, sw), (ab, sb) = request["scales"]
            args = (7, ids, _encode(_Code.F64_ARRAY, [aw, sw, ab, sb]))
        elif "off_scale" in request:
            args = (6, ids, _encode(_Code.F64_ARRAY, [request["off_scale"]]))
        else:
            args = (4, ids)
    elif keys in ({"fields", "modes", "partition"}, {"fields", "modes", "partition", "selected"}):
        args = _scatter_moment_request(**request)
    elif keys in ({"fields", "channels", "weights", "partition"},
                  {"fields", "channels", "weights", "partition", "selected"}):
        args = _channel_moment_request(**request)
    else:
        raise ValueError("Unsupported moment request")
    return args


def _prune_channel_moment_request(args):
    """Restrict the PSD certificate to channels incident to released pairs."""
    kind, shape, fields, scales, nums, dens, *extra = args
    m, l, *mask = _decode(shape)
    pairs = [divmod(k, m) for k, enabled in enumerate(mask) if enabled]
    active = sorted({i for pair in pairs for i in pair})
    if not active or len(active) == m:
        return args
    n = len(_decode(fields))
    blocks = [i*m+j for i in active for j in active]
    coefficients = _decode(scales)
    # Each factor stores its weight followed by the coefficients of each channel.
    q = [0] + [i for t in range(l) for i in (
        1+t*(1+m*n), *(2+t*(1+m*n)+k*n+j for k in active for j in range(n)))]
    new_shape = [len(active), l, *(mask[k] for k in blocks)]
    numerators, denominators = _decode(nums), _decode(dens)
    return (kind, _encode(_Code.NAT_LIST, new_shape), fields,
            _encode(_Code.F64_ARRAY, [v for k in blocks
                                     for v in coefficients[k*n*n:(k+1)*n*n]]),
            _encode(_Code.INT_LIST, [numerators[i] for i in q]),
            _encode(_Code.NAT_LIST, [denominators[i] for i in q]), *extra)


def _channel_cut(shape):
    """Find a public bipartition; the native certificate checks it."""
    m, _, *mask = _decode(shape)
    neighbors = [set() for _ in range(m)]
    for k, enabled in enumerate(mask):
        if enabled:
            i, j = divmod(k, m)
            neighbors[i].add(j)
            neighbors[j].add(i)
    colors = {}
    for i in range(m):
        if i in colors:
            continue
        colors[i] = 0
        pending = [i]
        while pending:
            j = pending.pop()
            for k in neighbors[j]:
                if k not in colors:
                    colors[k] = 1-colors[j]
                    pending.append(k)
                elif colors[k] == colors[j]:
                    return []
    return [colors[i] for i in range(m)]


def _pack_moment_requests(requests, *, prune_channels=True):
    if prune_channels:
        requests = (_prune_channel_moment_request(a) if a[0] in (8, 9) else a for a in requests)
    requests = ((*a, _encode(_Code.NAT_LIST, _channel_cut(a[1]))) if a[0] == 9 else a
                for a in requests)
    rs = tuple(_moment_tuple((_encode(_Code.NAT, a[0]), *a[1:])) for a in requests)
    return _moment_tuple((_encode(_Code.NAT, len(rs)), *rs))


def make_moments(input_domain, input_metric=None, *, requests):
    """Compile an ordered joint moment workload on bounded aligned fields.

    Requests describe complete products (blocks), sparse coordinates,
    aligned product sums (groups), or jointly factored scatter modes.
    Shared-channel requests specify fields, channels, weights, partition,
    and optionally selected (channel, channel) pairs. These are blocks
    of one PSD Gram, retaining joint trace and replacement geometry.
    Calendar domains additionally support {"centered": field_indices},
    yielding occupied within and between Gram matrices on concatenated
    fields in row-major order. An optional off_scale selects upper-triangular
    encoding with that positive scale on off-diagonals (square at most two).
    Alternatively, scales=((within_diag, within_off), (between_diag, between_off))
    selects weighted triangular encoding. Each off-diagonal scale squared
    must be at most twice its diagonal scale squared. Scales are nonnegative;
    a zero diagonal scale omits that mode entirely.
    For one scalar feature, coupled=(s, t) selects (s*(W+B), t*(W-B)).
    The actual positive binary64 scales must satisfy s**2+t**2 <= 1;
    the whole-unit insertion certificate retains the original trace radius.
    A single field index is also accepted. Ordinary calendar requests use the zero-padded slot-major
    field indices, without a separate packing transformation.
    A request {"lag": (left_field, right_field, nonnegative_lag)} computes
    one cross-product matrix over aligned slots (earlier field first).
    On nested protected-unit domains, {"reduce": terms} requests one scalar
    sum of normalized pair contractions. Each term is (outer, inner, left,
    right, coefficient); grouping expressions are "all", "unit", "row", or
    an integer private-key index. Left and right are lists of flattened
    scalar feature indices; an empty list denotes the intercept. The
    denominator is the outer group's observation count. The "row" outer
    expression gives ordinary additive polynomial moments. Complete product
    contractions can use {"grouped": fields, "grouping": (outer, inner)};
    the same grouping expressions apply. The default grouping uses key 0
    outside and the unit identity (or key 1 on shared-key domains) inside.
    Ordinary full-product blocks and polynomial coordinates can be mixed
    with reductions. With a declared time key, these requests still use
    every row and can be interleaved with occupied centered scatter and
    signed lags. A negative lag uses the first field at the later time,
    in the same row-major order as the requested axes.
    Timed shared-person domains also accept {"lag_reduce": terms}. A term
    is (same_key, divisor, left, right, coefficient) on unique adjacent
    slots in forward order. Use None for unrestricted same_key or unit
    divisor, "unit" for the original person count, or "key" for the
    original count of the specified same_key across all people.
    A request {"covariance": (design, components)} expands all WᵀQₐW
    matrices, then tr(QₐKᵦ), in row-major order. Design entries are
    endpoint monomials. Components are (support, kernel), where support
    is an equality group or "lag_one" and kernel lists (coefficient,
    left, right) terms. Lag-one support includes both orientations.
    All requests contribute to one encoded L2 transformation. Native
    certificate rules share energy within supported geometries and use
    a conservative direct sum otherwise. Output follows request order.
    """
    space = _space(input_domain, input_metric)
    requests = tuple(requests)
    if isinstance(space.domain, MomentGroupedDomain):
        requests = _lower_grouped_moment_requests(space.domain, requests)
    args = (_signed_calendar_lag_args(r) if set(r) == {"lag"} and
            isinstance(space.domain, MomentGroupedDomain) else _moment_request_args(r)
            for r in requests)
    packed = _pack_moment_requests(args)
    return _construct(Transformation, "make_moments", space, None, packed._h)


@dataclass(frozen=True)
class MomentView:
    """A checked linear view returned by :func:`compile_moment_views`.

    `size` is the physical release width. `len(view)` counts the
    consumer's logical scalars in request order. The view coefficients
    describe the ideal linear operation on the common finite vector.
    """
    rows: tuple
    size: int
    _plan: object = dataclass_field(default=None, repr=False, compare=False)

    def __len__(self):
        return len(self.rows)

    def _release_coordinates(self, release):
        z = tuple(release)
        if len(z) != self.size:
            raise ValueError("Incorrect encoded moment width")
        return tuple(map(float, z))

    @classmethod
    def from_segments(cls, segments, size):
        # The span layout is compact at the planner boundary.
        # Expand only the nonzero entries of each logical coordinate.
        return cls(tuple(tuple((i, ratio) for i in indices)
                         for spans, ratio in segments
                         for indices in zip(*(range(*s.indices(size)) for s in spans), strict=True)), size)

    def exact(self, release):
        """Evaluate the ideal view at the actual finite release values."""
        z = self._release_coordinates(release)
        if not all(map(math.isfinite, z)):
            raise ValueError("Encoded moments must be finite binary64 values")
        z = tuple(map(Fraction, z))
        return [sum((q * z[j] for j, q in row), Fraction(0)) for row in self.rows]

    def __call__(self, release):
        """Evaluate and round once using the native checked decoder."""
        z = _encode(_Code.F64_ARRAY, self._release_coordinates(release))
        rows = tuple(map(_encode_sparse_moment_row, self.rows))
        packed = _moment_tuple((_encode(_Code.NAT, len(rows)), *rows))
        return _decode(_Value(_call("decode_sparse_moment_view", z._h, packed._h)))

    def rounding_error_bounds(self, release):
        """Per-coordinate absolute error bounds for one native rounding."""
        return [abs(v) / 2**53 + Fraction(1, 2**1075) for v in self.exact(release)]

    def adjoint(self, coefficients):
        u = tuple(map(Fraction, coefficients))
        if len(u) != len(self.rows):
            raise ValueError("Incorrect moment contrast width")
        result = [Fraction(0)] * self.size
        for ui, row in zip(u, self.rows, strict=True):
            for j, q in row:
                result[j] += ui * q
        return result

    def ideal_covariance(self, coefficients, other, other_coefficients, *, scale):
        """Exact contrast covariance for common isotropic Gaussian noise.

        Both views must come from the same compilation and refer to one
        common draw. `scale` is the binary64 noise standard deviation.
        The result describes ideal noise on the encoded vector.
        """
        if not isinstance(other, MomentView) or self._plan is None or self._plan is not other._plan:
            raise ValueError("Moment views must come from the same compiled plan")
        sigma = float(scale)
        if not math.isfinite(sigma) or sigma < 0:
            raise ValueError("Gaussian scale must be finite and nonnegative")
        u = self.adjoint(coefficients)
        v = other.adjoint(other_coefficients)
        return Fraction(sigma)**2 * sum((x*y for x, y in zip(u, v, strict=True)), Fraction(0))


_SparseMomentView = MomentView


def _encode_sparse_moment_row(row):
    entries = []
    for j, q in row:
        q = Fraction(q)
        if not q:
            continue
        i = _encode(_Code.NAT, j)
        sign = _encode(_Code.BOOL, q < 0)
        magnitude = _encode(_Code.RADIUS, abs(q))
        scale = _Value(_call("value_pair", sign._h, magnitude._h))
        entries.append(_Value(_call("value_pair", i._h, scale._h)))
    return _moment_tuple((_encode(_Code.NAT, len(entries)), *entries))


def _moment_view_proposal(*args):
    header, payload = _encode(_Code.NAT_LIST, [1]), _moment_tuple(args)
    return _Value(_call("value_pair", header._h, payload._h))


def _compile_sparse_row_moment_views(input_domain, input_metric=None, *, physical, consumers):
    """Check a caller-proposed sparse quotient of a row workload.

    Each consumer is a sequence of (original request, sparse rows). A row
    is a sequence of (global physical index, exact rational coefficient).
    Native compilation checks the original ordered logical terms, not a
    host-rewritten equivalent. Selection of an encoding remains separate.
    """
    space = _space(input_domain, input_metric)
    logical = []
    proposals = []
    uses = {name: tuple(requests) for name, requests in consumers.items()}
    for requests in uses.values():
        for request, rows in requests:
            logical.append(_moment_request_args(request))
            proposals.append(_moment_tuple(tuple(map(_encode_sparse_moment_row, rows))))

    packed = _pack_moment_requests(map(_moment_request_args, physical))
    original = _pack_moment_requests(logical, prune_channels=False)
    proposed = _moment_tuple(proposals)
    envelope = _moment_view_proposal(packed, original, proposed)
    transform = _construct(Transformation, "compile_row_moment_views", space, None, envelope._h)
    checked = iter(_decode(_Value(_call("moment_views", transform._h))))
    size = transform.output_domain.size

    def view_rows(requests):
        for _ in requests:
            for row in next(checked):
                yield tuple((j, -q if negative else q) for j, (negative, q) in row)

    return transform, {name: _SparseMomentView(tuple(view_rows(requests)), size)
                       for name, requests in uses.items()}


def _signed_calendar_lag_args(request):
    left, right, lag = request["lag"]
    lag = index(lag)
    return (5, _encode(_Code.NAT_LIST, [left, right, abs(lag), int(lag < 0)]))


def _moment_args_key(args):
    return (args[0], *(tuple(_bits(v) if isinstance(v, float) else v for v in _decode(a))
                       for a in args[1:]))


def _compile_checked_calendar_views(space, consumers):
    """Propose physical blocks; Lean checks each original logical row."""
    lags, centered = set(), {}
    logical, literals, uses = [], {}, {}
    for name, requests in consumers.items():
        keys = uses[name] = []
        for r in requests:
            keys.append(len(logical))
            if set(r) == {"lag"}:
                logical.append(_signed_calendar_lag_args(r))
                left, right, lag = map(index, r["lag"])
                lags.add((right, left, -lag) if lag < 0 else (left, right, lag))
            elif set(r) in ({"centered"}, {"centered", "view"}):
                fields = r["centered"]
                fields = (fields,) if isinstance(fields, int) else tuple(fields)
                mode = {None: 0, "within": 1, "between": 2, "total": 3}.get(r.get("view"))
                if mode is None:
                    raise ValueError("Unsupported centered moment view")
                logical.append((12, _encode(_Code.NAT_LIST, [mode, *fields])))
                centered.setdefault(fields, set()).update({0: (0, 1), 1: (0,), 2: (1,), 3: ()}[mode])
            elif set(r) in ({"reduce"}, {"lag_reduce"}, {"covariance"}):
                logical.append(_moment_request_args(r))
            else:
                args = _moment_request_args(r)
                key = _moment_args_key(args)
                literals.setdefault(key, args)
                keys[-1] = key
    literal_ids = {}
    for key, args in sorted(literals.items()):
        literal_ids[key] = len(logical)
        logical.append(args)
    off = math.nextafter(math.sqrt(2.), 0.)
    physical = [{"lag": lag} for lag in sorted(lags)]
    physical.extend({"centered": fields, "scales": tuple((1., off) if m in modes else (0., 0.)
                                                        for m in (0, 1))}
                    for fields, modes in sorted(centered.items()) if modes)
    requests = _pack_moment_requests(map(_moment_request_args, physical))
    original = _pack_moment_requests(logical)
    envelope = _moment_view_proposal(requests, original)
    tx = _construct(Transformation, "make_moments", space, None, envelope._h)
    groups = _decode(_Value(_call("moment_views", tx._h)))
    size = tx.output_domain.size
    return tx, {name: _SparseMomentView(tuple(tuple((j, -q if neg else q) for j, (neg, q) in row)
                                             for key in keys for row in groups[literal_ids.get(key, key)]), size)
                for name, keys in uses.items()}


def compile_moment_views(input_domain, input_metric=None, *, consumers):
    """Compile one deterministic transformation and checked consumer views.

    Supply a mapping of names to ordered moment request sequences. On
    bounded row domains, requests use the row syntax of `make_moments`.
    Calendar domains support signed lags and occupied scatter, including
    `view="within"`, `"between"` and `"total"` aliases. Grouped domains
    support products and reductions. Timed shared-person domains also
    support calendar, lag reduction and covariance requests in one plan.
    A separate complete-window workload uses `{"window": (lags, factors)}`
    for one sum of products: `lags` are required positive offsets in
    addition to zero, and each factor is `(field, component, offset)`.
    Empty factors request the (private) complete-window mass.

    Width is `tx.output_domain.size`. A view returns logical scalars in
    its request order, using each request's ordinary output order. Names
    and registration order are retained in the returned mapping. Invalid
    syntax or unsupported domains raise ValueError, and a rejected native
    certificate raises OpenDPException before any data is evaluated.

    Compose the transformation with a checked noise measurement, then
    apply views to the same finite release. `tx.map(0) / 2` is the
    certified encoded L2 evaluation error. The view's adjoint and rounding
    bounds describe postprocessing of that vector separately.
    """
    uses = {name: tuple(requests) for name, requests in consumers.items()}
    if not any(uses.values()):
        raise ValueError("At least one moment request is required")
    tx, views = _plan_moment_views(_space(input_domain, input_metric), uses)
    plan = object()
    return tx, {name: replace(view, _plan=plan) for name, view in views.items()}


_compile_moment_views = compile_moment_views


def _compile_shared_pair_views(domain, requests, *, metric=None, priority=None, gains=None, profile=False):
    """Checked low-level equality/lag workload with optional equality-basis gains.

    Priority is (equality logical row indices, gain), or pass one gain per
    physical equality coordinate. Lag coordinates and calendar seeds are not
    rescaled. Used to compare encodings without changing the statistical fit.
    """
    if priority is not None and gains is not None:
        raise ValueError("Specify either priority rows or physical equality gains")
    scale = _encode(_Code.NAT, 0)
    if priority is not None:
        indices, gain = priority
        a, b = _encode(_Code.NAT_LIST, indices), _encode(_Code.FLOAT, gain)
        scale = _Value(_call("value_pair", a._h, b._h))
    elif gains is not None:
        scale = _encode(_Code.F64_ARRAY, gains)
    wire = _pack_moment_requests(_moment_request_args(r) for r in requests)
    space = _space(domain, symmetric_distance() if metric is None else metric)
    tx = _construct(Transformation, "compile_shared_pair_views", space, None, wire._h, scale._h, int(profile))
    groups, audit = _decode(_Value(_call("moment_views", tx._h)))
    views = tuple(_SparseMomentView(tuple(tuple((i, -q if neg else q) for i, (neg, q) in row)
                                          for row in group), tx.output_domain.size) for group in groups)
    return tx, views, audit


def _compile_window_moment_views(space, consumers):
    domain = space.domain
    if not isinstance(domain, MomentGroupedDomain) or domain.time_key is None:
        raise ValueError('Complete windows require timed protected-person records')
    groups = {}
    uses = {}
    for name, requests in consumers.items():
        uses[name] = []
        for request in requests:
            if set(request) != {'window'}:
                raise ValueError('Compile complete-window views separately from raw calendar or grouped views')
            lags, factors = request['window']
            lags = tuple(sorted({_word(h) for h in lags}))
            if any(not 0 < h < domain.slots for h in lags):
                raise ValueError('Window horizons must be positive and smaller than the public calendar')
            factors = tuple(sorted(tuple(map(_word, ref)) for ref in factors))
            if any(h and h not in lags for _, _, h in factors):
                raise ValueError('A factor must use a required window offset')
            groups.setdefault(lags, set()).add(factors)
            uses[name].append((lags, factors))

    def pair(a, b):
        return _Value(_call('value_pair', a._h, b._h))

    def nats(xs):
        return _encode(_Code.NAT_LIST, xs)

    parts, keys = [], []
    for lags, terms in sorted(groups.items()):
        refs = sorted({(i,h) for term in terms for i,_,h in term})
        def mapped(term):
            return tuple(sorted((refs.index((i,h)),j) for i,j,h in term))
        terms = sorted(terms, key=mapped)
        keys.extend((lags,term) for term in terms)
        header = pair(nats(lags), nats([x for ref in refs for x in ref]))
        parts.append(pair(header, _moment_list(nats([x for ref in mapped(term) for x in ref]) for term in terms)))
    args = _moment_list(parts)
    tx = _construct(Transformation, 'make_temporal_moment_views', space, None, args._h)
    _, rows = _decode(_Value(_call('moment_views', tx._h)))
    rows = {key: tuple((j, -q if neg else q) for j, (neg, q) in row)
            for key, row in zip(keys, rows, strict=True)}
    return tx, {name: _SparseMomentView(tuple(rows[key] for key in used), tx.output_domain.size)
                for name, used in uses.items()}


def _plan_moment_views(space, consumers):
    domain = space.domain
    if any('window' in r for requests in consumers.values() for r in requests):
        return _compile_window_moment_views(space, consumers)
    if isinstance(domain, MomentGroupedDomain):
        uses = {name: tuple(_lower_grouped_moment_requests(domain, requests))
                for name, requests in consumers.items()}
        if any(set(r) != {"reduce"} for requests in uses.values() for r in requests):
            return _compile_checked_calendar_views(space, uses)
        packed = _pack_moment_requests(_moment_request_args(r)
                                      for requests in uses.values() for r in requests)
        transform = _construct(Transformation, "compile_reduction_views", space, None, packed._h)
        rows = iter(_decode(_Value(_call("moment_views", transform._h))))
        return transform, {
            name: _SparseMomentView(tuple(tuple((j, -q if negative else q)
                                                for j, (negative, q) in next(rows))
                                          for _ in requests), transform.output_domain.size)
            for name, requests in uses.items()}
    if isinstance(domain, MomentCalendarDomain):
        return _compile_checked_calendar_views(space, consumers)
    if not isinstance(domain, MomentDatasetDomain):
        raise ValueError("Moment views require a bounded moment domain")
    def row_args(request):
        if set(request) in ({"centered", "view"}, {"lag"}):
            raise ValueError("Calendar views require a calendar domain")
        return _moment_request_args(request)

    packed = _pack_moment_requests((row_args(request) for requests in consumers.values()
                                    for request in requests), prune_channels=False)
    tx = _construct(Transformation, "compile_row_moment_views", space, None, packed._h)
    occurrence_ids, packed_views = _decode(_Value(_call("moment_views", tx._h)))
    size = tx.output_domain.size
    unique_rows = []
    for sparse, view in packed_views:
        if sparse:
            unique_rows.append(tuple(tuple((j, -q if negative else q)
                                           for j, (negative, q) in row) for row in view))
        else:
            unique_rows.append(_SparseMomentView.from_segments(
                (((slice(start, stop),), -magnitude if negative else magnitude)
                 for (start, stop), (negative, magnitude) in view), size).rows)
    occurrences = iter(occurrence_ids)
    views = {}
    for name, requests in consumers.items():
        used = tuple(unique_rows[next(occurrences)] for _ in requests)
        rows = used[0] if len(used) == 1 else tuple(row for group in used for row in group)
        views[name] = _SparseMomentView(rows, size)
    return tx, views


def _lower_grouped_moment_requests(domain, requests):
    """Lower product contractions to the common sparse grouped requests."""
    widths = [w for w, _, _ in domain.row_domain.fields]
    offsets = [sum(widths[:i]) for i in range(len(widths))]

    def field(i):
        if not 0 <= i < len(widths):
            raise ValueError("invalid field index")
        return range(offsets[i], offsets[i] + widths[i])

    def feature(i, j):
        if not 0 <= i < len(widths) or j not in range(widths[i]):
            raise ValueError("invalid feature index")
        return offsets[i] + j

    for request in requests:
        if set(request) == {"reduce"}:
            yield request
        elif set(request) in ({"lag_reduce"}, {"covariance"}):
            if domain.time_key is None or not domain.shared_inner:
                raise ValueError("covariance lag operations require timed shared person records")
            yield request
        elif ("centered" in request or set(request) == {"lag"}) and domain.time_key is not None:
            yield request
        elif set(request) == {"coordinates"}:
            for poly in request["coordinates"]:
                yield {"reduce": [("row", "all", [feature(i, j) for i, j in factors], (), float(q))
                                  for q, factors in poly]}
        elif set(request) == {"blocks"}:
            for q, fields in _moment_blocks(request["blocks"]):
                for factors in product(*(field(i) for i in fields)):
                    yield {"reduce": [("row", "all", factors, (), float(q))]}
        elif "grouped" in request and set(request) <= {"grouped", "selected", "contractions", "scale", "grouping"}:
            outer, inner = request.get("grouping", (0, 1 if domain.shared_inner else "unit"))
            axes = tuple(field(i) for i in request["grouped"])
            p = math.prod(map(len, axes))

            def feature_at(index):
                # Match itertools.product ordering without materializing
                # the full product when only a few entries are requested.
                factors = []
                for axis in reversed(axes):
                    index, offset = divmod(index, len(axis))
                    factors.append(axis[offset])
                return tuple(reversed(factors))
            selected, contractions = request.get("selected"), request.get("contractions")
            if selected is not None and contractions is not None:
                raise ValueError("select coordinates or contractions, not both")
            if contractions is None:
                pairs = list(product(range(p), repeat=2) if selected is None else map(tuple, selected))
                if not pairs or len(set(pairs)) != len(pairs) or any(
                    not (0 <= i < p and 0 <= j < p) for i, j in pairs):
                    raise ValueError("invalid selected coordinates")
                contractions = [[(i*p+j, 1)] for i, j in pairs]
            scale = Fraction(float(request.get("scale", 1.)))**2
            for row in contractions:
                row = tuple(row)
                if any(not 0 <= j < p*p for j, _ in row):
                    raise ValueError("invalid contraction index")
                yield {"reduce": [(outer, inner,
                                   feature_at(j//p), feature_at(j%p), Fraction(q)*scale) for j, q in row]}
        else:
            raise ValueError("Unsupported nested moment request")


def then_moments(*, requests):
    from copy import deepcopy
    return _Partial(make_moments, requests=tuple(deepcopy(r) for r in requests))


def make_field_moments(input_domain, input_metric=None, *, blocks):
    return make_moments(input_domain, input_metric, requests=[{"blocks": blocks}])


def then_field_moments(*, blocks):
    return then_moments(requests=[{"blocks": _moment_blocks(blocks)}])


def make_polynomial_moments(input_domain, input_metric=None, *, coordinates):
    return make_moments(input_domain, input_metric, requests=[{"coordinates": coordinates}])


def then_polynomial_moments(*, coordinates):
    return then_moments(requests=[{"coordinates": tuple(tuple((s, tuple(fs)) for s, fs in p)
                                                        for p in coordinates)}])


def make_calendar_pack(input_domain, input_metric=None, *, occupancy=False):
    """Pack bounded calendars, optionally appending one indicator per slot.

    Indicators distinguish uniquely occupied zero-valued records from
    missing and duplicate slots; the original slot-major layout is unchanged.
    """
    if type(occupancy) is not bool:
        raise TypeError("occupancy must be Boolean")
    return _construct(Transformation, "make_calendar_pack", input_domain, input_metric, int(occupancy))


def then_calendar_pack(*, occupancy=False):
    return _Partial(make_calendar_pack, occupancy=occupancy)


def _make_threshold(name, input_domain, input_metric, scale, threshold):
    space = _space(input_domain, input_metric)
    code = space._carrier
    if isinstance(code, tuple) and code[0] == _Code.MAP and code[2] in (_Code.FLOAT, _Code.FLOAT32):
        threshold_code = code[2]
    else:
        threshold_code = _Code.INT if index(threshold) < 0 else _Code.NAT
    t = _encode(threshold_code, threshold)
    return Measurement(_call(name, space._h, _bits(scale), t._h))


def _selection_algorithm(algorithm):
    algorithms = {"exponential": 0, "permute_and_flip": 1}
    if algorithm not in algorithms:
        raise ValueError("unknown selection algorithm")
    return algorithms[algorithm]


def _selection_count(k):
    if not isinstance(k, int) or not 0 <= k < 2**64:
        raise ValueError("k must be a nonnegative integer representable as u64")
    return k


def _guarantee_handle(guarantee):
    if not isinstance(guarantee, PrivacyGuarantee):
        raise TypeError("expected PrivacyGuarantee")
    return guarantee._value._h


# Load the generated public constructors only after their helpers exist.
_constructor_spec = spec_from_file_location(__package__ + "._constructors", _library_path.parent / "constructors.py")
_constructors = module_from_spec(_constructor_spec)
sys.modules[_constructor_spec.name] = _constructors
_constructor_spec.loader.exec_module(_constructors)
for _name in _constructors.MEASUREMENTS + _constructors.TRANSFORMATIONS:
    globals()[_name] = getattr(_constructors, _name)


def make_chain_tt(transformation1, transformation0):
    return transformation0 >> transformation1


def make_chain_mt(measurement1, transformation0):
    return transformation0 >> measurement1


def make_chain_pm(function, measurement):
    return measurement.postprocess(function)


def make_poisson(measurement, sampling_probability):
    """Poisson-sample a variable-size symmetric-distance population before release.

    Requires a child certificate establishing zero privacy loss at distance
    zero. The sampling probability is interpreted as an exact binary64.
    The guarantee assumes the child's privacy contract on every valid
    subsample (including empty), fresh independent randomness, and no
    data-dependent failures or side effects.
    """
    if not isinstance(measurement, Measurement):
        raise TypeError("expected Measurement")
    return Measurement(_result("make_poisson", measurement._h, _bits(sampling_probability)),
                       measurement._finish)


def _select_private_candidate(measurement, mean_repetitions, min_score, distribution, eta):
    if not isinstance(measurement, Measurement):
        raise TypeError("expected Measurement")
    mean = _exact_f64(mean_repetitions)
    if not math.isfinite(mean) or mean < 1:
        raise ValueError("expected finite mean >= 1")
    if distribution == "negative_binomial":
        dist = 0
        eta = 1.0 if eta is None else _exact_f64(eta)
        if not -1 < eta <= 1:
            raise ValueError("expected -1 < eta <= 1")
    elif distribution == "poisson":
        dist = 1
        if eta is not None:
            raise ValueError("eta must be omitted for Poisson repetitions")
        eta = 0.0
    else:
        raise ValueError("unsupported repetition distribution")
    child = measurement._materialized(_encode_scored_candidate)
    if min_score is None:
        return Measurement(_result("make_select_private_candidate_best", child._h,
                                   _bits(mean), _bits(eta), dist))
    threshold = _exact_f64(min_score)
    if not math.isfinite(threshold):
        raise ValueError("expected finite minimum score")
    return Measurement(_result("make_select_private_candidate_at_least", child._h,
                               _bits(mean), _bits(threshold), _bits(eta), dist))


def make_select_private_candidate_best(measurement, mean_repetitions,
                                     distribution="negative_binomial", eta=None):
    """Return the highest-scoring private release, keeping the latest tie.

    Each eligible release is a (binary64 score, candidate) pair.
    Malformed pairs, NaN scores and scores not exactly representable in
    binary64 are discarded. Return None if there is no eligible release.
    The expected repetition count is bounded by mean_repetitions.
    Use distribution='poisson' without eta for Poisson repetitions.
    Exceptions in deferred score postprocessing also reject that candidate.
    Child execution failures and timing are outside the selection law.
    """
    return _select_private_candidate(measurement, mean_repetitions, None, distribution, eta)


def make_select_private_candidate_at_least(measurement, mean_repetitions, min_score,
                                         distribution="negative_binomial", eta=None):
    """Return the first private release with score >= min_score, or None.

    Malformed pairs, NaN scores and scores not exactly representable in
    binary64 are discarded. The repetition budget is sampled independently
    of the data, but the number of child invocations may depend on the releases.
    Rejected releases and the actual invocation count must not be disclosed.
    Use distribution='poisson' without eta for Poisson repetitions.
    Exceptions in deferred score postprocessing reject that candidate.
    Child execution failures and timing are not accounted for.
    """
    return _select_private_candidate(measurement, mean_repetitions, _exact_f64(min_score),
                                     distribution, eta)


def make_composition(measurements):
    measurements = list(measurements)
    if not measurements or not all(isinstance(m, Measurement) for m in measurements):
        raise TypeError("expected a nonempty sequence of measurements")
    handle_type = type(measurements[0]._h)
    handles = (handle_type * len(measurements))(*(m._h for m in measurements))
    finishes = [m._finish for m in measurements]
    def finish(values):
        return [value if f is None else f(value) for f, value in zip(finishes, values)]
    return Measurement(_result("measure_compose", handles, len(handles)),
                       finish if any(f is not None for f in finishes) else None)


class UserQueryable:
    """A trusted user-defined transition; not a native privacy accountant."""
    def __init__(self, value):
        self._value = value

    def __call__(self, query):
        value = _encode(_Code.HOST, query)
        return _decode(_Value(_result("user_queryable_eval", self._value._h, value._h)))


def new_queryable(transition):
    """Construct a trusted transition(query, is_internal).

    Only external queries are exposed, so is_internal is always False.
    A measurement returning this object must assert a bound for its
    entire adaptive transcript, including failures.
    """
    assert_features("honest-but-curious")
    if not callable(transition):
        raise TypeError("expected a callable transition")
    def evaluate(value):
        return _encode(_Code.HOST, transition(_decode(value), False))
    with _callback(evaluate) as callback:
        return UserQueryable(_Value(_call("new_user_queryable", callback)))


class Queryable:
    """A stateful release of an interactive measurement."""
    def __init__(self, value):
        self._value = value

    def _eval(self, measurement):
        if not isinstance(measurement, Measurement):
            raise TypeError("expected Measurement")
        return _decode(_Value(_result("queryable_eval", self._value._h, measurement._h)))

    def __call__(self, measurement):
        release = self._eval(measurement)
        return release if measurement._finish is None else measurement._finish(release)


def make_adaptive_composition(input_domain, input_metric, d_in, d_mids):
    """Return a measurement with fixed per-query privacy allocations.

    Supports homogeneous approximate DP, approximate zCDP, or approximate RDP allocations at
    one Rényi order. An accepted interactive child spends its entire declared
    privacy cap at creation; children may subsequently be queried in any order.
    The privacy map is defined at input distances no greater than d_in.
    """
    space = _space(input_domain, input_metric)
    distance = _encode_distance(space, d_in)
    d_mids = list(d_mids)
    if not all(isinstance(budget, PrivacyBudget) for budget in d_mids):
        raise TypeError("expected PrivacyBudget")
    kind = d_mids[0]._kind if d_mids else "approx_dp"
    if any(budget._kind != kind for budget in d_mids):
        raise NotImplementedError("expected homogeneous budgets")
    budgets = _encode(_Code.F64_ARRAY, [_budget_float(budget._parameters[-2]) for budget in d_mids])
    deltas = _encode(_Code.F64_ARRAY, [_budget_float(budget._parameters[-1]) for budget in d_mids])
    if kind == "renyiDP":
        order = d_mids[0]._parameters[0]
        if any(budget._parameters[0] != order for budget in d_mids):
            raise NotImplementedError("expected a common Rényi order")
        return Measurement(_result("make_adaptive_renyi", space._h, distance._h,
                                   budgets._h, deltas._h, _bits(float(order))))
    return Measurement(_result("make_adaptive_composition", space._h, distance._h,
                               budgets._h, deltas._h, kind == "zCDP"))


class Odometer:
    """Uncapped composition constructor, not a Measurement.

    Invoking creates fresh state. No fixed privacy guarantee is asserted.
    """
    def __init__(self, space, value):
        self._space, self._value = space, value

    @property
    def input_space(self):
        return self._space.domain, self._space.metric

    @property
    def input_domain(self):
        return self._space.domain

    @property
    def input_metric(self):
        return self._space.metric

    def invoke(self, data):
        v = _encode(self._space._carrier, data)
        return OdometerQueryable(
            _Value(_result("odometer_invoke", self._value._h, v._h)), self._space)

    __call__ = invoke


class RealizedPrivacyLoss:
    """Realized accounting costs, not a privacy guarantee for a transcript law.

    Compare raw accounting parameters only. A Rényi order used in a
    compensated-moment argument must be chosen independently of the transcript.
    """
    def __init__(self, value):
        self._value = value

    def _cost(self, kind, order=0.):
        word = _status("realized_loss_cost", self._value._h, kind, _bits(order))
        return struct.unpack("=d", struct.pack("=Q", word))[0]

    def pure_dp(self):
        """Realized pure-DP cost, rounded upward; infinity if unavailable."""
        return self._cost(0)

    def approx_dp(self):
        """Realized (epsilon, delta), rounded upward; infinities if unavailable."""
        return self._cost(3), self._cost(4)

    def zcdp(self):
        """Realized zCDP cost, rounded upward; infinity if unavailable."""
        return self._cost(1)

    def approx_zcdp(self):
        """Realized (rho, delta), rounded upward; infinities if unavailable."""
        return self._cost(5), self._cost(6)

    @staticmethod
    def _renyi_order(order):
        exact = Fraction(order)
        a = float(exact)
        if exact <= 1 or not math.isfinite(a) or Fraction(a) != exact:
            raise ValueError("Rényi order must be a finite binary64 value greater than one")
        return a

    def renyi_dp(self, order):
        """Realized zero-slack RDP cost at one order, infinity if unavailable."""
        return self._cost(2, self._renyi_order(order))

    def approx_renyi_dp(self, order):
        """Realized (epsilon, delta) at one order, bounding both directions."""
        return self._cost(7, self._renyi_order(order)), self._cost(8)

    def fits(self, budget):
        """Compare accounting parameters to a budget, not transcript privacy."""
        if not isinstance(budget, PrivacyBudget):
            raise TypeError("expected PrivacyBudget")
        kind, params = budget._kind, budget._parameters
        tag = {"approx_dp": 0, "zCDP": 1, "renyiDP": 2}[kind]
        order = self._renyi_order(params[0]) if tag == 2 else 0.
        return bool(_status("realized_loss_fits", self._value._h, tag,
                            _bits(order), _bits(_budget_float(params[-2])),
                            _bits(_budget_float(params[-1]))))


class OdometerQueryable(Queryable):
    """Adaptive releases with realized privacy-loss accounting."""
    def __init__(self, value, space):
        super().__init__(value)
        self._space = space

    def privacy_loss(self, d_in):
        """Report accumulated per-query privacy certificates at d_in.

        The snapshot includes all admitted requests, including a request
        whose private execution is still running or has failed.
        These are realized accounting parameters, not a fixed privacy
        guarantee on the distribution of all adaptive transcripts.
        Missing certificates are not treated as zero. A distance used in a
        privacy-loss argument must be fixed independently of the transcript.
        """
        d = _encode_distance(self._space, d_in)
        return RealizedPrivacyLoss(_Value(_result("odometer_privacy_loss", self._value._h, d._h)))


def make_fully_adaptive_composition(input_domain, input_metric, d_in=None):
    """Construct an odometer, optionally limiting its accounting radius.

    The loss reporter accounts for approximate DP, zCDP and RDP certificates.
    Interactive children spend their entire declared cap at creation.
    Each invocation is recorded before private execution.
    """
    space = _space(input_domain, input_metric)
    if d_in is None:
        v = _Value(_call("make_odometer", space._h))
    else:
        d = _encode_distance(space, d_in)
        v = _Value(_result("make_odometer_at", space._h, d._h))
    return Odometer(space, v)


def make_privacy_filter(odometer, d_in, d_out):
    """Constrain an odometer to a public, fixed total privacy budget.

    Supports approximate DP, approximate zCDP and approximate fixed-order RDP budgets (delta < 1).
    Admission precedes private execution; rejected queries do not spend
    budget. Accepted interactive children spend their full declared cap at
    creation and may be queried independently. The resulting queryable retains
    realized loss reporting.
    """
    if not isinstance(odometer, Odometer):
        raise TypeError("expected Odometer")
    if not isinstance(d_out, PrivacyBudget):
        raise TypeError("expected PrivacyBudget")
    kind, params = d_out._kind, d_out._parameters
    space = odometer._space
    distance = _encode_distance(space, d_in)
    cap = _budget_float(params[-2])
    if kind == "renyiDP":
        grid = _encode(_Code.F64_ARRAY, [float(params[0])])
        bounds = _encode(_Code.F64_ARRAY, [cap])
        handle = _result("make_exact_rdp_filter", odometer._value._h, distance._h,
                         grid._h, bounds._h, _bits(_budget_float(params[-1])))
    else:
        handle = _result("make_scalar_privacy_filter", odometer._value._h, distance._h,
                         _bits(cap), _bits(_budget_float(params[-1])), kind == "zCDP")
    return Measurement(handle, lambda q: OdometerQueryable(q._value, space))
