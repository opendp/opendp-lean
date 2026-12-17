"""Fitting measurements built from one checked native moment release."""
import ast
import math
import sys
from collections.abc import Mapping
from copy import deepcopy
from dataclasses import dataclass, field, replace
from fractions import Fraction
from inspect import signature
from numbers import Real
from operator import index

from ._backend import (
    Measurement, MomentDatasetDomain, MomentGroupedDomain, MomentView, OpenDPException, Transformation, _Code,
    _Value, _bits, _call, _decode, _encode, _factor_columns, _factor_records, _moment_list, _space, _with_domain,
    grouped_moments_domain, moments_domain, symmetric_distance,
)
from ._privacy import calibrate, input_distance, privacy_budget, record_budget_certificate

__all__ = ["MeasurementMixin", "TransformationMixin", "StandardScaler", "Ridge",
           "PCA", "LinearModel", "LinearRegression", "compile_fit",
           "fit_moment_requests", "bind_fit"]


def _pair(left, right):
    return _Value(_call("value_pair", left._h, right._h))


def _model_args(specifications):
    values = []
    for kind, parameter, standardized in specifications:
        if kind == 1:
            values.append(_pair(_encode(_Code.NAT_LIST, [1, int(standardized)]),
                                _encode(_Code.FLOAT, parameter)))
        else:
            values.append(_encode(_Code.NAT_LIST, [0] if kind == 0 else [2, parameter]))
    return _moment_list(values)


def _specifications(models):
    specifications = []
    for model in models:
        if not isinstance(model, MeasurementMixin):
            raise TypeError("Expected a StandardScaler, Ridge or PCA")
        specifications.append(model._specification())
    return tuple(specifications)


def _state_value(kind, parts):
    # State arrays use the existing vector carrier. Only PCA nests vectors.
    values = [
        _moment_vectors(part) if kind == 2 and i == 1 else
        _encode(_Code.FLOAT if kind == 1 and i == 0 else _Code.F64_ARRAY, part)
        for i, part in enumerate(parts)
    ]
    return _pair(_encode(_Code.NAT, kind), _moment_list(values))


def _moment_vectors(rows):
    return _moment_list(_encode(_Code.F64_ARRAY, row) for row in rows)


def _apply(kind, parts, records):
    state = _state_value(kind, parts)
    data = _moment_vectors(records)
    return _decode(_Value(_call("apply_moment_fit", state._h, data._h)))


@dataclass(frozen=True)
class ScalerState:
    mean_: tuple
    var_: tuple
    scale_: tuple

    def transform(self, X):
        """Standardize public rows with the released center and scale."""
        return _apply(0, (self.mean_, self.var_, self.scale_), X)


@dataclass(frozen=True)
class RidgeState:
    intercept_: float
    coef_: tuple

    def predict(self, X):
        """Predict on public rows in their original feature units."""
        return [row[0] for row in _apply(1, (self.intercept_, self.coef_), X)]


@dataclass(frozen=True)
class PCAState:
    mean_: tuple
    components_: tuple
    explained_variance_: tuple

    def transform(self, X):
        """Project public rows onto the released principal directions."""
        return _apply(2, (self.mean_, self.components_, self.explained_variance_), X)


def _states(values):
    states = []
    for kind, parts in values:
        if kind == 0:
            states.append(ScalerState(*map(tuple, parts)))
        elif kind == 1:
            states.append(RidgeState(parts[0], tuple(parts[1])))
        else:
            mean, directions, variances = parts
            states.append(PCAState(tuple(mean), tuple(map(tuple, directions)), tuple(variances)))
    return tuple(states)


@dataclass(frozen=True)
class FitSummary:
    """Selected raw moments in transformation input units.

    Omitted blocks are None. Feature-response products are response-major.
    Both Gram matrices are symmetric, and a feature Gram supplies its diagonal.
    """
    mass: float | int | None
    mass_is_public: bool
    feature_sums: tuple | None
    feature_squares: tuple | None
    feature_gram: tuple | None
    response_sums: tuple | None
    feature_response: tuple | None
    response_gram: tuple | None


@dataclass(frozen=True)
class FitMomentNoise:
    """Physical width and exact sparse rows via view, in statistics order.

    Scale is the Gaussian standard deviation when known. A public mass and
    mirrored entries use no additional coordinates in statistics.
    """
    view: MomentView
    scale: float | None

    def ideal_covariance(self, coefficients, other_coefficients):
        """Ideal encoded Gaussian covariance for two contrasts of this draw.

        Contrasts use statistics order. Covariance excludes sampling uncertainty
        and numerical rounding.
        """
        if self.scale is None:
            raise ValueError("Gaussian scale is unknown for this release")
        return self.view.ideal_covariance(coefficients, self.view, other_coefficients, scale=self.scale)


def _fit_scale(scale):
    scale = float(scale)
    if not math.isfinite(scale) or scale < 0:
        raise ValueError("Gaussian scale must be finite and nonnegative")
    return scale


def _fit_noise(bound, scale):
    _, rows = _decode(_Value(_call("moment_views", bound._h)))
    rows = tuple(tuple((i, -q if negative else q) for i, (negative, q) in row) for row in rows)
    return FitMomentNoise(MomentView(rows, bound.output_domain.size, object()), scale)


def _fit_summary(release):
    value = release._value()
    mass, public, sx, dx, xx, sy, yx, yy = _decode(_Value(_call("fit_moment_summary", value._h)))

    def vector(v):
        return None if v is None else tuple(v)

    def matrix(m):
        return None if m is None else tuple(map(tuple, m))

    return FitSummary(mass, public, vector(sx), vector(dx), matrix(xx), vector(sy), matrix(yx), matrix(yy))


@dataclass(frozen=True)
class ReleasedMoments:
    """A tagged release of the plan's decoded logical sufficient statistics."""
    _schema: tuple
    statistics: tuple
    noise: FitMomentNoise | None = field(default=None, compare=False)
    _domain_columns: tuple = field(default=(), repr=False, compare=False)

    @property
    def summary(self):
        """Named blocks of this release, including any public count."""
        return _fit_summary(self)

    @classmethod
    def _from_value(cls, value, noise, domain_columns):
        (header, fields), statistics = value
        return cls((tuple(header), tuple((tuple(shape), radius) for shape, radius in fields)),
                   tuple(statistics), noise, domain_columns)

    def _value(self):
        header, fields = self._schema
        field_values = _moment_list(
            _pair(_encode(_Code.NAT_LIST, shape), _encode(_Code.RADIUS, r)) for shape, r in fields)
        schema = _pair(_encode(_Code.NAT_LIST, header), field_values)
        return _pair(schema, _encode(_Code.F64_ARRAY, self.statistics))

    def fit(self, *models):
        """Fit compatible models using the released statistics alone."""
        release = self._value()
        specs = _model_args(_specifications(models))
        return _states(_decode(_Value(_call("fit_released_moments", release._h, specs._h))))


def _restore_response_units(state, offsets):
    if not offsets:
        return state

    def shift(intercept, offset):
        restored = intercept + offset
        if not math.isfinite(restored):
            raise OpenDPException("MomentFit", "Restoring the response intercept overflowed")
        return restored

    if isinstance(state, RidgeState):
        offset, = offsets
        return replace(state, intercept_=shift(state.intercept_, offset))
    intercepts = tuple(shift(a, c) for a, c in zip(state.intercept_, offsets, strict=True))
    return replace(state, intercept_=intercepts)


def _completed(value):
    if value is None:
        raise OpenDPException("MomentFit", "Native reconstruction failed after the moment release")
    return value


@dataclass(frozen=True)
class FitPlan:
    """A checked row workload and its ordered fitting consumers."""
    transformation: Transformation
    _bound: Transformation
    _specifications: _Value
    _consumers: tuple
    _linear_release: tuple | None
    design_rows: Transformation | None = None
    mapped_requests: tuple = ()

    def _states(self, values):
        vector, linear = values
        vectors = iter(_states(vector))
        formulas = iter(linear)
        return tuple(next(vectors) if consumer is None else _linear_state(next(formulas), *consumer)
                     for consumer in self._consumers)

    def _released(self, value, scale):
        return self._released_with_noise(value, _fit_noise(self._bound, scale))

    def _released_with_noise(self, value, noise):
        if self._linear_release is None:
            return ReleasedMoments._from_value(value, noise, self.transformation.input_domain.columns)
        return ReleasedLinearMoments(value, self, noise)

    def make_measurement(self, *, scale, retain_moments=False):
        """Return fitted states in model order, optionally with the selected moments."""
        retain_moments = bool(retain_moments)
        scale = _fit_scale(scale)
        handle = _call("make_fit", self._bound._h, self._specifications._h,
                       _bits(scale), int(retain_moments))

        def finish(value):
            finished = _completed(value)
            if retain_moments:
                states, moments = finished
                return self._states(states), self._released(moments, scale)
            return self._states(finished)

        return _with_domain(Measurement(handle, finish), self.transformation.input_domain)

    def make_moment_measurement(self, *, scale):
        """Release the selected moments with their known Gaussian scale."""
        scale = _fit_scale(scale)
        handle = _call("make_fit_moment_release", self._bound._h, _bits(scale))
        return _with_domain(Measurement(handle, lambda value: self._released(_completed(value), scale)),
                            self.transformation.input_domain)

    def moments_from_release(self, release, *, scale=None):
        """Decode an external draw with an optional caller-supplied Gaussian scale."""
        scale = None if scale is None else _fit_scale(scale)
        vector = _encode(_Code.F64_ARRAY, release)
        decoded = _Value(_call("decode_fit_moment_release", self._bound._h, vector._h))
        return self._released(_decode(decoded), scale)

    def fit_from_moments(self, release):
        """Reconstruct this plan's fitted states from compatible released moments."""
        if not isinstance(release, (ReleasedMoments, ReleasedLinearMoments)):
            raise TypeError("Expected tagged released moments")
        self._check_linear_names(release)
        moments = release._value()
        handle = _call("fit_plan_released_moments", self._bound._h, moments._h, self._specifications._h)
        return self._states(_decode(_Value(handle)))

    def project_moments(self, release):
        """Select this plan's tagged statistics from a compatible retained draw.

        The projected release keeps the source's physical noise coordinates
        and scale. Further projections can use the statistics retained here.
        """
        if not isinstance(release, (ReleasedMoments, ReleasedLinearMoments)):
            raise TypeError("Expected tagged released moments")
        self._check_linear_names(release)
        moments = release._value()
        value, indices = _decode(_Value(_call("project_fit_moments", self._bound._h, moments._h)))
        noise = release.noise
        if noise is not None:
            view = replace(noise.view, rows=tuple(noise.view.rows[i] for i in indices))
            noise = replace(noise, view=view)
        return self._released_with_noise(value, noise)

    def _refit_linear(self, release, penalties):
        if not isinstance(release, (ReleasedMoments, ReleasedLinearMoments)):
            raise TypeError("Expected tagged linear moments")
        self._check_linear_names(release)
        moments = release._value()
        alphas = _encode(_Code.F64_ARRAY, penalties)
        values = _decode(_Value(_call("refit_linear", self._bound._h, moments._h, alphas._h)))
        return tuple(_linear_state(value, *self._linear_release) for value in values)

    def _check_linear_names(self, release):
        if self._linear_release is not None:
            columns = (release._plan._linear_release[4] if isinstance(release, ReleasedLinearMoments)
                       else release._domain_columns)
            if self._linear_release[4] != columns:
                raise ValueError("Incompatible named columns in linear moments")

    def fit(self, records, *, scale, d_in, budget, retain_moments=False):
        """Check the privacy allowance, then run one joint fit."""
        measurement = self.make_measurement(scale=scale, retain_moments=retain_moments)
        return _checked_fit(measurement, records, d_in, budget)


class LinearFitPlan(FitPlan):
    """A formula fit plan also supports refitting at caller-supplied penalties."""

    @property
    def design_terms(self):
        """Ordered normalized predictors as tuples of original field/component pairs."""
        terms = self._linear_release[0][1][1]
        return tuple(tuple(zip(term[::2], term[1::2])) for term in terms)

    def fit_from_moments(self, release, *, penalties=None):
        if penalties is None:
            return super().fit_from_moments(release)
        return self._refit_linear(release, penalties)


@dataclass(frozen=True)
class _IVFitPlan(FitPlan):
    _iv_specs: tuple = ()
    _result_count: int = 0

    def _iv_states(self, states, release):
        result = list(states[:self._result_count])
        for position, reduced, structural in self._iv_specs:
            moments = reduced.project_moments(release)
            raw = moments._value()
            value = _decode(_Value(_call("fit_iv", raw._h, structural._bound._h)))
            result[position] = None if value is None else _linear_state(value, *structural._linear_release)
        return tuple(result)

    def make_measurement(self, *, scale, retain_moments=False):
        measurement = super().make_measurement(scale=scale, retain_moments=True)

        def finish(value):
            states, moments = value
            fitted = self._iv_states(states, moments)
            return (fitted, moments) if retain_moments else fitted

        return measurement.postprocess(finish)

    def fit_from_moments(self, release):
        return self._iv_states(super().fit_from_moments(release), release)


def _fit_space(input_domain, input_metric):
    metric = symmetric_distance() if input_metric is None else input_metric
    return _space(input_domain, metric)


def _fit_info(space, models, feature, response, response_gram, *, include_requests=True):
    vectors, formulas, labels, order = [], [], [], []
    domain = space.domain
    for model in models:
        linear = isinstance(model, LinearModel)
        order.append(linear)
        if linear:
            flags, responses, terms, names, penalty, factor = model._design(domain)
            design = _linear_design_value(([*flags, 1] if response_gram else flags, (responses, terms)))
            if factor is not None:
                design = _pair(design, _factor_value(factor))
            config = _encode(_Code.FLOAT, penalty)
            if model.design_clip is not None:
                config = _pair(config, _design_clip_value(model.design_clip))
            formulas.append(_pair(design, config))
            labels.append((tuple(names.items()), (factor, domain.columns) if factor else None,
                           len(domain.fields), domain.columns))
        else:
            if getattr(domain, "factor", None) is not None:
                raise ValueError("Use a formula with factor() for the declared factor column")
            vectors.append(model)

    response_id = None if response is None else index(response)
    if response_id is not None and response_id < 0:
        raise ValueError("Expected a nonnegative response field index")
    roles = _encode(_Code.NAT_LIST, [index(feature), 0 if response_id is None else response_id + 1,
                                    int(bool(response_gram))])
    specs = _pair(roles, _pair(_model_args(_specifications(vectors)), _moment_list(formulas)))
    info = _Value(_call("fit_plan_info", space._h, specs._h, int(include_requests)))
    schema, (designs, groups) = _decode(info)
    linear_adapters = tuple((design, *adapter) for design, adapter in zip(designs, labels, strict=True))
    consumers = iter(linear_adapters)
    adapters = tuple(next(consumers) if linear else None for linear in order)
    factor_tag = schema[0][0] == 4
    base = schema[1][0] if factor_tag else schema
    clipped = base[0][0] == 3
    source = base[1][0] if clipped else base
    linear_release = None
    if source[0][0] == 6:
        linear_release = linear_adapters[0]
    elif source[0][0] == 2:
        linear_release = next(adapter for adapter in linear_adapters if adapter[0] == source[1][1])
    return (specs, _Value(_call("value_first", info._h)), adapters, linear_release,
            tuple(_fit_request(blocks, monomials) for blocks, monomials in groups), factor_tag or clipped)


def _fit_request(blocks, monomials):
    if blocks:
        return {"blocks": [(1., fields, off) if kind == 1 else
                           (1., fields, "diagonal") if kind == 4 else
                           (1., fields, "slice") if kind == 5 else (1., fields)
                           for (kind, *fields), off in blocks]}
    return {"coordinates": [[(1., list(zip(term[::2], term[1::2])))] for term in monomials]}



def fit_moment_requests(input_domain, input_metric=None, *, models, feature=0, response=None, response_gram=False):
    """Return ordinary bounded-row requests for one covering fit summary.

    Pass the requests to `dp.t.compile_moment_views` alongside other consumers.
    Field indices are zero-based. Vector ridge requires a distinct scalar
    response. Set response_gram=True to include response cross-products.
    """
    _, _, _, _, requests, mapped = _fit_info(
        _fit_space(input_domain, input_metric), models, feature, response, response_gram)
    if mapped:
        raise ValueError("Use the plan's mapped_requests on design_rows.output_space")
    return requests


def _fit_plan(transformation, bound, specifications, consumers, linear_release, design_rows=None, requests=()):
    cls = LinearFitPlan if all(c is not None for c in consumers) else FitPlan
    return cls(transformation, bound, specifications, consumers, linear_release, design_rows, requests)


def bind_fit(transformation, *, models, feature=0, response=None, response_gram=False, design_rows=None):
    """Bind fitting to sufficient checked views of an existing row transformation.

    For a configured formula, pass the plan's certified design_rows and a
    workload compiled on its output space. The bound plan accepts original rows.
    Extra physical coordinates remain available to other consumers.
    """
    if not isinstance(transformation, Transformation):
        raise TypeError("Expected a checked row moment transformation")
    if design_rows is not None and not isinstance(design_rows, Transformation):
        raise TypeError("Expected a certified design row transformation")
    space = (design_rows or transformation)._input_space
    specs, schema, consumers, linear_release, requests, mapped = _fit_info(
        space, models, feature, response, response_gram, include_requests=2)
    if mapped != (design_rows is not None):
        raise ValueError("A configured formula requires its certified design_rows for binding")
    if mapped:
        bound = _with_domain(Transformation(_call("bind_mapped_fit_layout", design_rows._h, transformation._h, schema._h)),
                             space.domain)
        return _fit_plan(bound, bound, specs, consumers, linear_release, design_rows, requests)
    bound = Transformation(_call("bind_fit_layout", transformation._h, schema._h))
    return _fit_plan(transformation, bound, specs, consumers, linear_release)


def compile_fit(input_domain, input_metric=None, *, models, feature=0, response=None, response_gram=False):
    """Plan one fit on bounded rows for compatible models in request order.

    Formula models keep their declared field roles. The zero-based feature
    and response arguments apply to vector models, and vector ridge requires
    an explicit scalar response. Noncovering ordinary formulas use the union
    of their requested entries with a common weight and no mapped design.
    For example, a plan containing `y ~ x * factor(g)` and `y ~ x` can fit
    both from one draw. Retain the moments to fit compatible submodels later
    with their own plans' `fit_from_moments` or `project_moments` methods.
    Set response_gram=True to include the response Gram in the workload.
    """
    space = _fit_space(input_domain, input_metric)
    specs, schema, consumers, linear_release, requests, mapped = _fit_info(
        space, models, feature, response, response_gram, include_requests=2)
    extra = _linear_terms_value(())
    tx = _with_domain(Transformation(_call("make_fit_layout", space._h, schema._h, extra._h)), space.domain)
    design_rows = (_with_domain(Transformation(_call("make_design_rows", space._h, schema._h)), space.domain)
                   if mapped else None)
    return _fit_plan(tx, tx, specs, consumers, linear_release, design_rows, requests)


def _checked_fit(measurement, records, d_in, budget):
    if not measurement.check(d_in, budget):
        raise ValueError("Fitting measurement exceeds the privacy allowance")
    return measurement(records)


class _AvailableIfMethod:
    """Expose a sklearn convenience method only when its inference method exists."""
    def __init__(self, method):
        self.method = method

    def __call__(self, function):
        self.function = function
        return self

    def __get__(self, instance, owner):
        if instance is None:
            if not hasattr(owner, self.method):
                raise AttributeError(self.function.__name__)
            return self.function
        if not callable(getattr(instance, self.method, None)):
            raise AttributeError(self.function.__name__)
        return self.function.__get__(instance, owner)


class MeasurementMixin:
    """A cloneable estimator that learns from one calibrated native release."""
    _state = None

    def get_params(self, deep=True):
        return {name: getattr(self, name) for name in signature(type(self)).parameters}

    def set_params(self, **parameters):
        if parameters.keys() - self.get_params().keys():
            raise ValueError("Unknown estimator parameter")
        for name, value in parameters.items():
            setattr(self, name, value)
        return self

    def __sklearn_clone__(self):
        return type(self)(**deepcopy(self.get_params(deep=False)))

    def __sklearn_is_fitted__(self):
        return self._state is not None

    @property
    def state_(self):
        if self._state is None:
            raise ValueError("Estimator has no fitted state")
        return self._state

    def _ingest_release(self, state):
        self._state = state

    def make_measurement(self, input_domain, input_metric, output_measure, d_in, d_out):
        """Snapshot the public design and calibrate against the native privacy map."""
        budget = privacy_budget(output_measure, d_out)
        if not isinstance(input_domain, MomentDatasetDomain):
            raise TypeError("Estimator fitting requires a bounded moment row domain")
        distance = input_distance(input_domain, input_metric, d_in)
        domain, preprocessing, offsets = self._bounded_space(input_domain, input_metric)
        plan = self._fit_plan(domain, input_metric)

        def make(scale):
            measurement = plan.make_measurement(scale=scale)
            if preprocessing is not None:
                measurement = preprocessing >> measurement
            return measurement

        measurement = calibrate(make, distance, budget)
        return _with_domain(record_budget_certificate(measurement, budget).postprocess(
            lambda states: _restore_response_units(states[0], offsets)), input_domain)

    def fit(self, X, y=None, *, privacy_unit, privacy_loss, domain=None):
        """Check the allowance, fit once and install the complete state on success."""
        metric, distance = privacy_unit
        measure, allowance = privacy_loss
        budget = privacy_budget(measure, allowance)
        if metric != symmetric_distance() or isinstance(distance, bool) or index(distance) < 0:
            raise ValueError("Expected a nonnegative symmetric edit distance")
        model = self.__sklearn_clone__()
        if domain is None:
            domain = model._default_domain(X)
        if y is not None and not getattr(model, "_requires_y", False):
            raise ValueError("Supply all fields together for this estimator")
        measurement = model.make_measurement(domain, metric, measure, distance, budget)
        state = _checked_fit(measurement, model._records(X, y, domain), distance, budget)
        self._ingest_release(state)
        return self

    @_AvailableIfMethod("predict")
    def fit_predict(self, *args, **kwargs):
        raise NotImplementedError("Use a separate protected release for predictions on private rows")

    @_AvailableIfMethod("transform")
    def fit_transform(self, *args, **kwargs):
        raise NotImplementedError("Use a separate protected release for transformations of private rows")


class TransformationMixin:
    """A fitted, bounded, rowwise estimator stage."""

    def rowwise_output_domain(self, input_domain, *, method):
        """Describe the checked row domain for a supported inference method."""
        return self._rowwise_transformation(input_domain, symmetric_distance(), method).output_domain

    def _rowwise_transformation(self, domain, metric, method):
        mode, state, terms = self._inference_args(method, domain)
        space = _space(domain, metric)
        return _with_domain(Transformation(
            _call("make_estimator_inference", space._h, mode._h, state._h, terms._h)), domain)


def _centered_interval(lo, hi, radius, positive):
    lo, hi, radius = map(Fraction, (lo, hi, radius))

    def clip(q):
        return max(lo, min(hi, q))

    a, b = clip(0 if positive else -radius), clip(radius)
    offset = float((a + b) / 2)
    # Budget the rounded endpoint images around the *stored* offset, not
    # around the exact midpoint. Lean checks both endpoints independently.
    lower, upper = (float(q - Fraction(offset)) for q in (a, b))
    return offset, max(abs(lower), abs(upper)), lower >= 0.


class _ArrayEstimator(MeasurementMixin, TransformationMixin):
    _requires_y = False
    _center_response = False
    y_bounds = None

    def _boxes(self):
        if self.y_bounds is None:
            return ()
        options = tuple(self.y_bounds)
        if len(options) == 2 and all(isinstance(x, Real) for x in options):
            options = (options,)
        boxes = tuple((float(lo), float(hi)) for lo, hi in options)
        if not boxes or any(not math.isfinite(lo) or not math.isfinite(hi) or lo > hi
                            for lo, hi in boxes):
            raise ValueError("Expected finite ordered response bounds")
        return boxes

    def _clip(self):
        if self.clip_norm is None:
            return None
        clip = float(self.clip_norm)
        if not math.isfinite(clip) or clip <= 0:
            raise ValueError("clip_norm must be finite and positive")
        return clip

    def _default_domain(self, X):
        clip = self._clip()
        boxes = self._boxes()
        if self.max_rows is None or clip is None or (self._requires_y and not boxes):
            raise ValueError("Supply a domain or public clip_norm, max_rows and any required y_bounds")
        width = self.n_features
        if width is None:
            shape = getattr(X, "shape", ())
            if len(shape) != 2:
                raise ValueError("Supply a public feature width or a matrix with public shape")
            width = shape[1]
        width, cap = index(width), index(self.max_rows)
        if width <= 0 or cap <= 0:
            raise ValueError("Expected positive feature width and row cap")
        largest = Fraction(sys.float_info.max)
        return MomentDatasetDomain(((width, width*largest, False),
                                    *((1, largest, False) for _ in boxes)), cap, False)

    def _bounded_space(self, domain, metric):
        clip, boxes = self._clip(), self._boxes()
        fields = list(domain.fields)
        if not fields or fields[0][0] <= 0:
            raise ValueError("Expected a nonempty feature field")
        if self.n_features is not None and fields[0][0] != index(self.n_features):
            raise ValueError("Feature width and domain disagree")
        if boxes and len(boxes) != len(fields)-1:
            raise ValueError("Response bounds and domain disagree")
        specs = [None] * len(fields)
        offsets = []
        width, radius, positive = fields[0]
        if clip is not None and clip < radius:
            fields[0] = width, clip, positive
            specs[0] = _encode(_Code.NAT, 1)
        for i, (lo, hi) in enumerate(boxes, 1):
            width, radius, positive = fields[i]
            if width != 1:
                raise ValueError("Response bounds require scalar response fields")
            if self._center_response:
                offset, extent, nonnegative = _centered_interval(lo, hi, radius, positive)
                fields[i] = 1, extent, nonnegative
                offsets.append(offset)
                specs[i] = _moment_list(_encode(_Code.FLOAT, q) for q in (lo, hi, offset))
            elif not (lo <= (0 if positive else -radius) and hi >= radius):
                fields[i] = 1, max(abs(lo), abs(hi)), lo >= 0
                specs[i] = _pair(_encode(_Code.FLOAT, lo), _encode(_Code.FLOAT, hi))
        if all(spec is None for spec in specs):
            return domain, None, ()
        bounded = MomentDatasetDomain(tuple(fields), domain.max_rows, domain.fixed)
        source, target = _space(domain, metric), _space(bounded, metric)
        clips = _moment_list(_encode(_Code.NAT, 0) if spec is None else spec for spec in specs)
        preprocessing = Transformation(_call("make_estimator_clip", source._h, target._h, clips._h))
        return bounded, preprocessing, tuple(offsets)

    def _records(self, X, y, domain):
        if y is not None:
            for x, response in zip(X, y, strict=True):
                values = [response] if isinstance(response, Real) else response
                yield [x, *([v] for v in values)]
        else:
            for row in X:
                values = tuple(row)
                if not self._requires_y and values and isinstance(values[0], Real):
                    yield [values]
                else:
                    yield values

    def _fit_plan(self, domain, metric):
        return compile_fit(domain, metric, models=[self], response=1 if self._requires_y else None)

    def _inference_args(self, method, _domain):
        state = self.state_
        empty = _encode(_Code.NAT, 0)
        if method == "transform" and isinstance(state, ScalerState):
            return (_encode(_Code.NAT_LIST, [0, 0]),
                    _state_value(0, (state.mean_, state.var_, state.scale_)), empty)
        if method == "transform" and isinstance(state, PCAState):
            return (_encode(_Code.NAT_LIST, [0, 0]),
                    _state_value(2, (state.mean_, state.components_, state.explained_variance_)), empty)
        if method == "predict" and isinstance(state, RidgeState):
            return (_encode(_Code.NAT_LIST, [1, 0]),
                    _state_value(1, (state.intercept_, state.coef_)), empty)
        raise ValueError("The fitted estimator does not support this rowwise method")


class StandardScaler(_ArrayEstimator):
    """Private first and diagonal second moments for population scaling."""

    def __init__(self, *, clip_norm=None, max_rows=None, n_features=None):
        self.clip_norm = clip_norm
        self.max_rows = max_rows
        self.n_features = n_features

    def _specification(self):
        return 0, None, False

    mean_ = property(lambda self: self.state_.mean_)
    var_ = property(lambda self: self.state_.var_)
    scale_ = property(lambda self: self.state_.scale_)

    def transform(self, X):
        return self.state_.transform(X)


class Ridge(_ArrayEstimator):
    """Private ridge with a positive penalty and an unpenalized intercept.

    A public y_bounds interval clips and recenters the scalar response
    before calibration. The fitted intercept and predictions are in the
    original response units.
    """
    _requires_y = True
    _center_response = True

    def __init__(self, alpha=1., *, standardized=False, clip_norm=None, y_bounds=None,
                 max_rows=None, n_features=None):
        self.alpha = alpha
        self.standardized = standardized
        self.clip_norm = clip_norm
        self.y_bounds = y_bounds
        self.max_rows = max_rows
        self.n_features = n_features

    def _boxes(self):
        boxes = super()._boxes()
        if len(boxes) > 1:
            raise ValueError("Ridge requires a single response interval")
        return boxes

    def _specification(self):
        return 1, float(self.alpha), bool(self.standardized)

    coef_ = property(lambda self: self.state_.coef_)
    intercept_ = property(lambda self: self.state_.intercept_)

    def predict(self, X):
        return self.state_.predict(X)


class PCA(_ArrayEstimator):
    """Private centered PCA with a public number of directions."""

    def __init__(self, n_components, *, clip_norm=None, max_rows=None, n_features=None):
        self.n_components = n_components
        self.clip_norm = clip_norm
        self.max_rows = max_rows
        self.n_features = n_features

    def _specification(self):
        return 2, index(self.n_components), False

    mean_ = property(lambda self: self.state_.mean_)
    components_ = property(lambda self: self.state_.components_)
    explained_variance_ = property(lambda self: self.state_.explained_variance_)

    def transform(self, X):
        return self.state_.transform(X)


def _linear_formula(formula):
    def parse(text):
        try:
            return ast.parse(text.strip().replace(":", "@"), mode="eval").body
        except SyntaxError as exc:
            raise ValueError("Invalid linear formula") from exc

    if formula.count("~") != 1 or "@" in formula:
        raise ValueError("Expected one response ~ predictors formula")
    left, right = map(parse, formula.split("~"))
    responses = []

    def add_responses(node):
        match node:
            case ast.Name(id=name):
                responses.append(name)
            case ast.Tuple(elts=items):
                for item in items:
                    add_responses(item)
            case ast.BinOp(left=a, op=ast.Add(), right=b):
                add_responses(a)
                add_responses(b)
            case _:
                raise ValueError("Responses must be named numeric columns")

    add_responses(left)
    terms = []
    intercept = True
    person = None

    def product(node):
        match node:
            case ast.Name(id=name):
                return (name,)
            case ast.Call(func=ast.Name(id="factor"), args=[ast.Name(id=name)], keywords=[]):
                return ((name,),)
            case ast.BinOp(left=a, op=ast.MatMult(), right=b):
                return (*product(a), *product(b))
            case _:
                raise ValueError("Expected a column, factor(column), or an explicit product")

    def star_terms(node):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
            left, right = star_terms(node.left), star_terms(node.right)
            return [*left, *right, *(a + b for a in left for b in right)]
        return [product(node)]

    def add_terms(node):
        nonlocal intercept, person
        match node:
            case ast.BinOp(left=ast.Constant(value=n), op=ast.BitOr(), right=ast.Name(id=name)) if type(n) is int and n == 1:
                if person is not None:
                    raise ValueError("Specify one protected-person random intercept")
                person = name
            case ast.Constant(value=n) if type(n) is int and n in (0, 1):
                intercept = bool(n)
            case ast.BinOp(left=a, op=ast.Add(), right=b):
                add_terms(a)
                add_terms(b)
            case ast.BinOp(left=a, op=ast.Sub(), right=ast.Constant(value=n)) if type(n) is int and n == 1:
                add_terms(a)
                intercept = False
            case ast.BinOp(left=a, op=ast.Mult(), right=b):
                terms.extend(star_terms(node))
            case _:
                terms.append(product(node))

    add_terms(right)
    return responses, terms, intercept, person


def _iv_formulas(formula):
    """Return reduced and structural formulas for a single IV term."""
    if not isinstance(formula, str) or "iv(" not in formula.replace(" ", ""):
        return None
    if formula.count("~") != 1 or "@" in formula:
        raise ValueError("Expected one response ~ predictors formula")
    left, right = formula.split("~")
    try:
        expression = ast.parse(right.strip().replace(":", "@"), mode="eval").body
    except SyntaxError as exc:
        raise ValueError("Invalid IV formula") from exc
    iv = []

    def remove(node):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
            left, right = remove(node.left), remove(node.right)
            if left is None:
                return right
            if right is None:
                return left
            return ast.copy_location(ast.BinOp(left=left, op=node.op, right=right), node)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Sub):
            left, right = remove(node.left), remove(node.right)
            if right is None:
                raise ValueError("IV must be an additive formula term")
            if left is None:
                left = ast.Constant(value=1)
            return ast.copy_location(ast.BinOp(left=left, op=node.op, right=right), node)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "iv":
            if iv or len(node.args) != 2 or node.keywords or not isinstance(node.args[0], ast.Name):
                raise ValueError("Expected one IV term with one endogenous column")
            instruments = []

            def collect(item):
                if isinstance(item, ast.Name):
                    instruments.append(item.id)
                elif isinstance(item, ast.BinOp) and isinstance(item.op, ast.Add):
                    collect(item.left)
                    collect(item.right)
                else:
                    raise ValueError("Instruments must be named numeric columns")

            collect(node.args[1])
            iv.append((node.args[0].id, instruments))
            return None
        if any(isinstance(child, ast.Call) and isinstance(child.func, ast.Name) and child.func.id == "iv"
               for child in ast.walk(node)):
            raise ValueError("IV must be an additive formula term")
        return node

    controls_expr = remove(expression)
    controls = "1" if controls_expr is None else ast.unparse(ast.fix_missing_locations(controls_expr)).replace("@", ":")
    if len(iv) != 1:
        raise ValueError("Expected one IV term")
    endogenous, instruments = iv[0]
    responses, terms, _, person = _linear_formula(f"{left} ~ {controls}")
    names = [item if isinstance(item, str) else item[0] for term in terms for item in term]
    if (len(responses) != 1 or person is not None or not instruments or
            len(set(instruments)) != len(instruments) or
            len(set([responses[0], endogenous, *instruments])) != len(instruments)+2 or
            any(name in names for name in (endogenous, *instruments))):
        raise ValueError("IV roles must be distinct numeric columns")
    reduced = f"{endogenous} + {responses[0]} ~ {controls} + {' + '.join(instruments)}"
    structural = f"{responses[0]} ~ {controls} + {endogenous}"
    return reduced, structural


def _linear_term_value(refs):
    return _encode(_Code.NAT_LIST, [part for ref in refs for part in ref])


def _linear_terms_value(terms):
    return _moment_list(_linear_term_value(term) for term in terms)


def _linear_design_value(design):
    flags, (responses, terms) = design
    return _pair(_encode(_Code.NAT_LIST, flags), _pair(
        _encode(_Code.NAT_LIST, responses),
        _moment_list(_encode(_Code.NAT_LIST, term) for term in terms)))


def _design_clip_value(clip):
    if not isinstance(clip, Mapping) or "radius" not in clip or clip.keys() - {"radius", "center", "scale"}:
        raise ValueError("design_clip needs a radius and optional ordered center and scale sequences")

    def vector(name):
        values = clip.get(name)
        if values is None:
            return _encode(_Code.NAT, 0)
        if isinstance(values, (Mapping, str, bytes)):
            raise ValueError(f"design_clip {name} must follow the normalized predictor order")
        return _encode(_Code.F64_ARRAY, values)

    return _pair(_encode(_Code.FLOAT, clip["radius"]), _pair(vector("center"), vector("scale")))


def _factor_wire_value(shape, levels):
    return _pair(_encode(_Code.NAT_LIST, shape),
                 _moment_list(_encode(_Code.NAT_LIST, label) for label in levels))


def _factor_value(factor):
    if isinstance(factor, tuple):
        return _pair(_encode(_Code.NAT_LIST, [7]), _moment_list(_factor_value(f) for f in factor))
    return _factor_wire_value((factor.column, factor.reference, factor.other),
                              (label.encode("utf-8") for label in (factor.name, *factor.levels)))


def _prediction_terms(terms, factor):
    value = _linear_terms_value(terms)
    return value if factor is None else _pair(value, _factor_value(factor))


def _linear_schema_value(schema):
    header, payload = schema
    tag = _encode(_Code.NAT_LIST, header)
    if header[0] == 6:
        return _pair(tag, _moment_list(_linear_schema_value(layout) for layout in payload))
    if header[0] == 5:
        (person, columns), source = payload
        names = _pair(_encode(_Code.NAT_LIST, person),
                      _moment_list(_encode(_Code.NAT_LIST, name) for name in columns))
        return _pair(tag, _pair(names, _linear_schema_value(source)))
    if header[0] == 4:
        source, (shape, labels) = payload
        factors = (_pair(_encode(_Code.NAT_LIST, shape),
                         _moment_list(_factor_wire_value(*f) for f in labels)) if shape == [7] else
                   _factor_wire_value(shape, labels))
        return _pair(tag, _pair(_linear_schema_value(source), factors))
    if header[0] == 3:
        source, (radius, (center, scale)) = payload
        clip = _design_clip_value({"radius": radius, "center": center, "scale": scale})
        return _pair(tag, _pair(_linear_schema_value(source), clip))
    fields, design = payload
    fields_value = _moment_list(_pair(_encode(_Code.NAT_LIST, shape), _encode(_Code.RADIUS, radius))
                                for shape, radius in fields)
    return _pair(tag, _pair(fields_value, _linear_design_value(design)))


def _linear_state(value, design, names, factor, field_count, domain_columns):
    schema, value = value
    flags, (responses, terms) = design
    response_refs = tuple(zip(responses[::2], responses[1::2]))
    predictors = tuple(tuple(zip(term[::2], term[1::2])) for term in terms)
    labels = dict(names)
    columns = None
    if factor is not None:
        factor, columns = factor
        for offset, f in enumerate(_factor_columns(factor)):
            name = columns[f.column]
            labels.update(((field_count+offset, j), f"factor({name})[{level}]") for j, level in enumerate(f.levels))

    def label(ref):
        return labels.get(ref, f"x{ref[0]}[{ref[1]}]")

    features = tuple(":".join(map(label, term)) for term in predictors)
    rank, (intercept, coefficients) = value
    return LinearState(tuple(intercept), tuple(map(tuple, coefficients)), rank, features,
                       tuple(map(label, response_refs)), predictors, names, bool(flags[0]), factor, columns, field_count,
                       _schema=schema, _domain_columns=domain_columns)


@dataclass(frozen=True)
class LinearState(TransformationMixin):
    """Native linear coefficients in response-major order."""
    intercept_: tuple
    coef_: tuple
    rank_: int
    feature_names_: tuple
    response_names_: tuple
    _terms: tuple
    _labels: tuple
    _intercept: bool
    _factor: object = None
    _columns: tuple | None = None
    _field_count: int = 0
    variance_components: object = None
    _schema: object = field(default=None, repr=False, compare=False)
    _domain_columns: tuple = field(default=(), repr=False, compare=False)

    @property
    def named_coefficients(self):
        """One mapping of coefficient names to values per response."""
        names = ("(Intercept)", *self.feature_names_) if self._intercept else self.feature_names_
        return {y: dict(zip(names, (a, *b) if self._intercept else b, strict=True))
                for y, a, b in zip(self.response_names_, self.intercept_, self.coef_, strict=True)}

    def predict(self, X):
        """Predict on public rows, as named mappings or original bounded field layout."""
        if hasattr(X, "itertuples"):
            X = X.to_dict(orient="records")
        labels = dict(self._labels)
        used = {ref for term in self._terms for ref in term}
        factor = self._factor
        if factor is not None:
            used = {ref for ref in used if ref[0] < self._field_count}
            used.update((f.column, 0) for f in _factor_columns(factor))
        by_column = {f.column: f for f in _factor_columns(factor)}

        def fields(row):
            if not isinstance(row, Mapping):
                if factor is not None and len(row) != self._field_count:
                    raise ValueError("Expected the original encoded row layout")
                return row
            count = self._field_count if factor is not None else max((i for i, _ in used), default=-1)+1
            result = [[] for _ in range(count)]
            for i, j in sorted(used):
                col = result[i]
                col.extend([0.] * (j+1-len(col)))
                col[j] = (by_column[i].code(row[self._columns[i]]) if i in by_column else
                          row[labels.get((i, j), f"x{i}[{j}]")])
            return result

        state = self._native_state()
        terms = _prediction_terms(self._terms, factor)
        data = _moment_list(_moment_vectors(fields(row)) for row in X)
        predictions = _decode(_Value(_call("apply_linear_fit", state._h, terms._h, data._h)))
        return [row[0] for row in predictions] if len(self.response_names_) == 1 else predictions

    def _inference_args(self, method, domain):
        if method != "predict":
            raise ValueError("A linear fit supports rowwise prediction")
        terms = self._terms
        if self._factor is not None:
            columns = getattr(domain, "columns", ())
            used = {i for term in terms for i, _ in term if i < self._field_count}
            declared = {f.column: f for f in _factor_columns(getattr(domain, "factor", None))}
            if (any(declared.get(f.column) != f for f in _factor_columns(self._factor)) or
                    any(i >= len(columns) or columns[i] != self._columns[i] for i in used)):
                raise ValueError("Prediction requires the fitted factor vocabulary and predictor positions")
            terms = [tuple((len(columns)+i-self._field_count if i >= self._field_count else i, j) for i, j in term)
                     for term in terms]
        return _encode(_Code.NAT_LIST, [2]), self._native_state(), _prediction_terms(terms, self._factor)

    def _native_state(self):
        return _pair(_encode(_Code.NAT, self.rank_), _pair(
            _encode(_Code.F64_ARRAY, self.intercept_), _moment_vectors(self.coef_)))


@dataclass(frozen=True)
class ReleasedLinearMoments:
    """Explicitly retained sufficient statistics with their checked design."""
    _payload: tuple
    _plan: object
    noise: FitMomentNoise | None = field(default=None, compare=False)

    @property
    def summary(self):
        """Named blocks of this release, including its optional response Gram."""
        if self._payload[0][0][0] == 6:
            raise ValueError("Project an equation before requesting its summary")
        return _fit_summary(self)

    @property
    def statistics(self):
        return tuple(self._payload[1])

    @property
    def coordinate_system(self):
        """Feature blocks use the mapped training coordinates for a clipped design."""
        schema = self._payload[0]
        if schema[0][0] == 5:
            schema = schema[1][1]
        if schema[0][0] == 4:
            schema = schema[1][0]
        return "mapped" if schema[0][0] == 3 else "original"

    def _value(self):
        schema, stats = self._payload
        return _pair(_linear_schema_value(schema), _encode(_Code.F64_ARRAY, stats))

    @property
    def nonempty_people(self):
        """Released person count for the random-intercept workload."""
        schema, stats = self._payload
        return stats[-1] if schema[0][0] == 5 and schema[0][-1] else None

    def residual_crossproducts(self, state):
        """Evaluate residual cross-products for a state with the same design and named domain."""
        if self.summary.response_gram is None:
            raise ValueError("Residual cross-products require the response Gram")
        if state._schema is None:
            raise ValueError("Fitted state has no design identity; refit it from tagged moments")
        if self._plan._linear_release[4] != state._domain_columns:
            raise ValueError("Fitted state has an incompatible design for these moments")
        raw = self._value()
        fitted = _pair(_linear_schema_value(state._schema), state._native_state())
        value = _Value(_call("fit_residual_crossproducts", raw._h, fitted._h))
        result = _decode(value)
        if result is None:
            raise ValueError("Fitted state has an incompatible design for these moments")
        return tuple(map(tuple, result))

    def fit(self, *penalties):
        """Refit at one or more sum-of-squares penalties using the same release."""
        return self._plan._refit_linear(self, penalties)


@dataclass(frozen=True)
class VarianceComponents:
    """Person and residual variance estimates, with the native fit status."""
    status: str
    person: float | None = None
    residual: float | None = None


@dataclass(frozen=True)
class _GroupedLinearPlan(FitPlan):
    _alpha: float = 0.
    _random: bool = False

    def _states(self, values):
        def state(value):
            if not self._random:
                return _linear_state(value, *self._linear_release)
            fixed, (status, components) = value
            variance = VarianceComponents(
                ("unavailable_counts", "unavailable_design", "boundary", "interior")[status],
                *(() if components is None else components))
            return replace(_linear_state(fixed, *self._linear_release), variance_components=variance)
        return tuple(map(state, values))

    def make_measurement(self, *, scale, retain_moments=False):
        scale = _fit_scale(scale)
        alpha = _encode(_Code.F64_ARRAY, [self._alpha])
        handle = _call("make_linear_fit", self._bound._h, alpha._h, _bits(scale), int(bool(retain_moments)))

        def finish(value):
            value = _completed(value)
            if retain_moments:
                states, moments = value
                return self._states(states), self._released(moments, scale)
            return self._states(value)

        return _with_domain(Measurement(handle, finish), self.transformation.input_domain)

    def fit_from_moments(self, release):
        return self._refit_linear(release, (self._alpha,))

    def _refit_linear(self, release, penalties):
        if not isinstance(release, ReleasedLinearMoments):
            raise TypeError("Expected tagged released linear moments")
        self._check_linear_names(release)
        if self._random and any(float(alpha) != 0 for alpha in penalties):
            raise ValueError("Random intercept fits require unweighted OLS")
        moments = release._value()
        alphas = _encode(_Code.F64_ARRAY, penalties)
        handle = _call("refit_linear", self._bound._h, moments._h, alphas._h)
        return self._states(_decode(_Value(handle)))


def _grouped_linear_plan(model, domain, metric, random):
    rows = domain.row_domain
    flags, responses, terms, labels, alpha, factor = model._design(rows, grouped=True)
    if len(_factor_columns(factor)) > 1:
        raise ValueError("Multiple factors require ordinary row fits")
    if random and len(responses) != 2:
        raise ValueError("Random intercept fits require one response")
    flags = (*flags, 1) if model.response_gram else flags
    design = _linear_design_value((flags, (responses, terms)))
    if factor is not None:
        design = _pair(design, _factor_value(factor))
    columns = rows.columns or tuple(model.columns or ())
    names = _pair(_encode(_Code.NAT_LIST, model.person.encode()),
                  _moment_list(_encode(_Code.NAT_LIST, name.encode()) for name in columns))
    spec = _pair(_encode(_Code.BOOL, random), names)
    space = _space(domain, metric)
    tx = _with_domain(Transformation(_call("make_grouped_linear_layout", space._h, design._h, spec._h)), domain)
    schema, _ = _decode(_Value(_call("moment_views", tx._h)))
    base = schema[1][1]
    if base[0][0] == 4:
        base = base[1][0]
    _, checked_design = base[1]
    factor_labels = None if factor is None else (factor, rows.columns)
    release = (checked_design, tuple(labels.items()), factor_labels, len(rows.fields), rows.columns)
    return _GroupedLinearPlan(tx, tx, spec, (), release, _alpha=alpha, _random=random)


class _LinearPrediction:
    coef_ = property(lambda self: self.state_.coef_[0] if len(self.state_.coef_) == 1 else self.state_.coef_)
    intercept_ = property(lambda self: self.state_.intercept_[0]
                          if len(self.state_.intercept_) == 1 else self.state_.intercept_)
    rank_ = property(lambda self: self.state_.rank_)
    named_coefficients = property(lambda self: self.state_.named_coefficients)

    def _inference_args(self, method, domain):
        return self.state_._inference_args(method, domain)


_IV_UNAVAILABLE = object()


class LinearModel(_LinearPrediction, MeasurementMixin, TransformationMixin):
    """Bounded least squares or ridge with one or more numeric responses.

    Supply a numeric formula or a mapping of equation names to formulas, and a public schema mapping names to field or
    (field, component) indices, or specify the responses and product terms
    explicitly. Indices are zero-based. A sequence of column names denotes
    scalar fields in order. Weight, when supplied, must be a separate
    nonnegative scalar field. Alpha is a sum-of-squares penalty.
    An optional design_clip maps the expanded predictors into a bounded
    training field using a radius and ordered public center and scale.
    Use factor(column) for named fields with public vocabularies declared
    in moments_domain. Multiple factors require ordinary row fits, an
    intercept, and hierarchical interactions. The convenience bounds route
    also accepts schema, with None as the bound for each factor slot. For whole-person records,
    declare person and public max_units and max_rows_per_unit, or supply a
    grouped domain. A matching (1 | person) adds moment variance components
    to pooled OLS. Set retain_moments to project or refit on the same draw.
    Grouped fits use the released positive row mass for centering, including
    after projection to a fixed-only model.
    Set response_gram to retain the block for residual cross-products.
    Use iv(d, z1 + z2) for one endogenous column and excluded instruments.
    An unavailable IV solve returns None in the named results.
    """

    def __init__(self, formula=None, *, columns=None, responses=None, terms=None,
                 intercept=None, weight=None, alpha=0., bounds=None, max_rows=None, design_clip=None, schema=None,
                 response_gram=False, retain_moments=False, person=None, max_units=None, max_rows_per_unit=None):
        self.formula = formula
        self.columns = columns
        self.responses = responses
        self.terms = terms
        self.intercept = intercept
        self.weight = weight
        self.alpha = alpha
        self.bounds = bounds
        self.max_rows = max_rows
        self.design_clip = design_clip
        self.schema = schema
        self.response_gram = response_gram
        self.retain_moments = retain_moments
        self.person = person
        self.max_units = max_units
        self.max_rows_per_unit = max_rows_per_unit

    def _random_person(self):
        is_iv = isinstance(self.formula, str) and "iv(" in self.formula.replace(" ", "")
        random = None if self.formula is None or isinstance(self.formula, Mapping) or is_iv else _linear_formula(self.formula)[3]
        if random is not None and random != self.person:
            raise ValueError("The random intercept must use the explicitly declared protected person")
        if self.person is not None and (not isinstance(self.person, str) or not self.person):
            raise ValueError("The protected person needs a nonempty column name")
        return random

    def _design(self, domain=None, *, grouped=False):
        if not grouped and self.person is not None:
            raise ValueError("Use a whole-person domain with a declared protected person")
        self._random_person()

        def coordinate(ref):
            if isinstance(ref, (list, tuple)):
                i, j = ref
                return index(i), index(j)
            return index(ref), 0

        columns = self.columns
        if columns is None:
            columns = getattr(domain, "columns", ()) or (() if self.bounds is None else self.bounds)
        if self.columns is None or not isinstance(columns, Mapping):
            columns = {name: i for i, name in enumerate(columns)}
        schema = {name: coordinate(ref) for name, ref in columns.items()}
        factor = getattr(domain, "factor", None)
        if self.schema is not None:
            declared_domain = self._default_domain(None)
            declared = getattr(declared_domain, "row_domain", declared_domain).factor
            if factor != declared:
                raise ValueError("The estimator and domain factor schemas disagree")
        factors = _factor_columns(factor)
        factor_by_name = {f.name: f for f in factors}
        factor_columns = {f.column for f in factors}
        if factor is not None and any(schema.get(name) != (i, 0)
                 for i, (name, (width, _, _)) in enumerate(zip(domain.columns, domain.fields, strict=True))
                 if width == 1):
            raise ValueError("Formula columns disagree with the declared scalar column order")

        def resolve(ref):
            if isinstance(ref, str):
                if ref not in schema:
                    raise ValueError(f"Unknown public column {ref!r}")
                return schema[ref]
            return coordinate(ref)

        responses, terms, intercept = self.responses, self.terms, self.intercept
        if self.formula is not None:
            if responses is not None or terms is not None or intercept is not None:
                raise ValueError("Supply a formula or an explicit design")
            responses, terms, intercept, _ = _linear_formula(self.formula)
        elif responses is None or terms is None:
            raise ValueError("An explicit design needs responses and predictor terms")
        if isinstance(responses, str):
            responses = [responses]
        def numeric(ref):
            result = resolve(ref)
            if result[0] in factor_columns:
                raise ValueError("The declared factor column requires factor() and cannot be a response or weight")
            return result

        def predictor(ref):
            if self.formula is not None and isinstance(ref, tuple):
                name, = ref
                if name not in factor_by_name:
                    raise ValueError("factor() requires its declared public vocabulary")
                return factor_by_name[name].column, 0
            return numeric(ref)

        ys = tuple(x for ref in responses for x in numeric(ref))
        xs = tuple(tuple(x for ref in ([term] if isinstance(term, str) else term) for x in predictor(ref))
                   for term in terms)
        weight = () if self.weight is None else numeric(self.weight)
        used = tuple(f for f in factors if any(i == f.column for term in xs for i in term[::2]))
        if len(used) > 1:
            terms_set = {tuple(sorted(zip(term[::2], term[1::2]))) for term in xs}
            for term in xs:
                refs = tuple(zip(term[::2], term[1::2]))
                for f in used:
                    if any(i == f.column for i, _ in refs):
                        lower = tuple(sorted(ref for ref in refs if ref[0] != f.column))
                        if (not lower and intercept is not None and not bool(intercept)) or (lower and lower not in terms_set):
                            raise ValueError("Multiple factors require an intercept and hierarchical factor interactions")
        factor = None if not used else used[0] if len(used) == 1 else used
        alpha = float(self.alpha)
        if not math.isfinite(alpha) or alpha < 0:
            raise ValueError("Alpha must be finite and nonnegative")
        labels = {}
        for name, ref in schema.items():
            labels.setdefault(ref, name)
        return (int(intercept is None or bool(intercept)), *weight), ys, xs, labels, alpha, factor

    def _default_domain(self, X):
        self._random_person()
        grouped = self.person is not None
        if grouped:
            if self.max_rows is not None or self.max_units is None or self.max_rows_per_unit is None:
                raise ValueError("Supply public max_units and max_rows_per_unit for protected people")
            cap = index(self.max_units)
        else:
            if self.max_units is not None or self.max_rows_per_unit is not None or self.max_rows is None:
                raise ValueError("Supply a row domain or named public bounds and max_rows")
            cap = self.max_rows
        if not isinstance(self.bounds, Mapping) or not self.bounds:
            raise ValueError("Supply a domain or named public bounds")
        if self.columns is not None and (isinstance(self.columns, Mapping) or
                                         tuple(self.columns) != tuple(self.bounds)):
            raise ValueError("Supply an explicit domain for a custom column layout")
        nonnegative = () if self.weight is None else (self.weight,)
        if self.weight is not None and not isinstance(self.weight, str):
            ref = self.weight[0] if isinstance(self.weight, (tuple, list)) else self.weight
            nonnegative = (tuple(self.bounds)[index(ref)],)
        if grouped:
            return grouped_moments_domain(self.bounds, max_units=cap, max_rows_per_unit=self.max_rows_per_unit,
                                          shared_inner=True, schema=self.schema, nonnegative=nonnegative)
        return moments_domain(self.bounds, max_rows=cap, fixed=False, schema=self.schema, nonnegative=nonnegative)

    def _bounded_space(self, domain, metric):
        return domain, None, ()

    def _fit_plan(self, domain, metric):
        random = self._random_person()
        named = isinstance(self.formula, Mapping)
        iv_single = isinstance(self.formula, str) and "iv(" in self.formula.replace(" ", "")
        if named or iv_single:
            if named and (not self.formula or any(not isinstance(name, str) or not name or not isinstance(formula, str)
                                                  for name, formula in self.formula.items())):
                raise ValueError("Expected a nonempty mapping of equation names to formulas")
            if isinstance(domain, MomentGroupedDomain) or self.person is not None:
                raise ValueError("Named formula plans require an ordinary row domain")
            models = []
            iv_specs = []
            extra = []
            formulas = tuple(self.formula.values()) if named else (self.formula,)
            for position, formula in enumerate(formulas):
                iv = _iv_formulas(formula)
                model = self.__sklearn_clone__()
                model.formula = formula if iv is None else iv[0]
                models.append(model)
                if iv is not None:
                    if self.weight is not None or self.alpha != 0 or self.design_clip is not None:
                        raise ValueError("IV requires unweighted unpenalized ordinary rows without design clipping")
                    structural = self.__sklearn_clone__()
                    structural.formula = iv[1]
                    # Formula names can alias the same physical component. Check
                    # IV roles before native design normalization removes duplicates.
                    _, ys, reduced_terms, _, _, _ = model._design(domain)
                    _, _, structural_terms, _, _, _ = structural._design(domain)
                    controls = structural_terms[:-1]
                    instruments = reduced_terms[len(controls):]
                    roles = [tuple(ys[i:i+2]) for i in range(0, len(ys), 2)]
                    roles.extend(tuple(term) for term in instruments)
                    control_refs = {tuple(term[i:i+2]) for term in controls for i in range(0, len(term), 2)}
                    if len(set(roles)) != len(roles) or any(role in control_refs for role in roles):
                        raise ValueError("IV roles must be distinct numeric columns")
                    reduced_plan = compile_fit(domain, metric, models=[model], response_gram=self.response_gram)
                    structural_plan = compile_fit(domain, metric, models=[structural], response_gram=self.response_gram)
                    iv_specs.append((position, reduced_plan, structural_plan))
                    if self.response_gram:
                        extra.append(structural)
            plan = compile_fit(domain, metric, models=[*models, *extra], response_gram=self.response_gram)
            if not iv_specs:
                return plan
            return _IVFitPlan(plan.transformation, plan._bound, plan._specifications, plan._consumers,
                              plan._linear_release, plan.design_rows, plan.mapped_requests,
                              tuple(iv_specs), len(formulas))
        if isinstance(domain, MomentGroupedDomain):
            if self.person is None:
                raise ValueError("Declare the protected person column to use a grouped domain")
            if self.design_clip is not None:
                raise ValueError("Design clipping is available for ordinary row fits")
            if random is not None and (self.weight is not None or self.alpha != 0):
                raise ValueError("Random intercept fits require unweighted OLS")
            rows = domain.row_domain
            if self.person in (rows.columns or ()) or (self.columns is not None and self.person in self.columns):
                raise ValueError("The protected person column cannot be a design field")
            if domain.time_key is not None or rows.fixed:
                raise ValueError("Grouped formulas require variable-size person records without a time axis")
            return _grouped_linear_plan(self, domain, metric, random is not None)
        if self.person is not None:
            raise ValueError("Use a whole-person domain with a declared protected person")
        return compile_fit(domain, metric, models=[self], response_gram=self.response_gram)

    def plan(self, domain=None, input_metric=None):
        """Build an explicit checked plan for the public formula and domain."""
        domain = self._default_domain(None) if domain is None else domain
        return self._fit_plan(domain, symmetric_distance() if input_metric is None else input_metric)

    def make_measurement(self, input_domain, input_metric, output_measure, d_in, d_out):
        budget = privacy_budget(output_measure, d_out)
        distance = input_distance(input_domain, input_metric, d_in)
        plan = self.plan(input_domain, input_metric)
        retain = bool(self.retain_moments)
        measurement = calibrate(lambda scale: plan.make_measurement(scale=scale, retain_moments=retain),
                                distance, budget)
        def result(states):
            if isinstance(self.formula, Mapping):
                return dict(zip(self.formula, states, strict=True))
            return states[0]

        finish = (lambda x: (result(x[0]), x[1])) if retain else result
        return _with_domain(record_budget_certificate(measurement, budget).postprocess(finish), input_domain)

    def _ingest_release(self, state):
        if self.retain_moments:
            fitted, self.moments_ = state
        else:
            fitted, self.moments_ = state, None
        self._state = _IV_UNAVAILABLE if fitted is None else fitted

    @property
    def state_(self):
        state = super().state_
        return None if state is _IV_UNAVAILABLE else state

    @property
    def variance_components_(self):
        return None if self.state_ is None else self.state_.variance_components

    @property
    def named_coefficients(self):
        if isinstance(self.state_, dict):
            return {name: None if state is None else state.named_coefficients for name, state in self.state_.items()}
        return None if self.state_ is None else self.state_.named_coefficients

    @property
    def coef_(self):
        def coefficients(state):
            return None if state is None else (state.coef_[0] if len(state.coef_) == 1 else state.coef_)
        if isinstance(self.state_, dict):
            return {name: coefficients(state) for name, state in self.state_.items()}
        return coefficients(self.state_)

    @property
    def intercept_(self):
        def intercept(state):
            return None if state is None else (state.intercept_[0] if len(state.intercept_) == 1 else state.intercept_)
        if isinstance(self.state_, dict):
            return {name: intercept(state) for name, state in self.state_.items()}
        return intercept(self.state_)

    @property
    def rank_(self):
        if isinstance(self.state_, dict):
            return {name: None if state is None else state.rank_ for name, state in self.state_.items()}
        return None if self.state_ is None else self.state_.rank_

    def project(self, formula, *, response_gram=None):
        """Select a submodel's moments on the original draw."""
        if getattr(self, "moments_", None) is None:
            raise ValueError("Fit with retain_moments=True to project a release")
        submodel = self.__sklearn_clone__()
        submodel.formula, submodel.alpha = formula, 0.
        submodel.responses = submodel.terms = submodel.intercept = None
        if response_gram is not None:
            submodel.response_gram = response_gram
        source = self.moments_._plan.transformation
        plan = submodel.plan(source.input_domain, source.input_metric)
        if isinstance(plan, _IVFitPlan):
            plan = plan._iv_specs[0][1]
        return plan.project_moments(self.moments_)

    def refit(self, formula=None, *, alpha=None, penalties=None, response_gram=None):
        """Fit a projected formula or a ridge path using this one retained draw."""
        moments = getattr(self, "moments_", None)
        if moments is None:
            raise ValueError("Fit with retain_moments=True to refit a release")
        if isinstance(formula, Mapping):
            raise ValueError("A target refit requires a single formula")
        if formula is None and isinstance(self.formula, Mapping):
            if response_gram is not None:
                raise ValueError("Supply a target formula when changing its response Gram")
            if penalties is not None and alpha is not None:
                raise ValueError("Supply alpha or penalties")
            if any(_iv_formulas(f) is not None for f in self.formula.values()) and (
                    penalties is not None or (alpha is not None and alpha != 0)):
                raise ValueError("IV does not support penalties")
            path = tuple(penalties) if penalties is not None else (self.alpha if alpha is None else alpha,)
            if not path:
                raise ValueError("Supply at least one penalty")
            source = moments._plan.transformation
            results = []
            for penalty in path:
                model = self.__sklearn_clone__()
                model.alpha = penalty
                states = model.plan(source.input_domain, source.input_metric).fit_from_moments(moments)
                results.append(dict(zip(self.formula, states, strict=True)))
            return tuple(results) if penalties is not None else results[0]
        target_formula = self.formula if formula is None else formula
        if isinstance(target_formula, str) and _iv_formulas(target_formula) is not None:
            if penalties is not None or (alpha is not None and alpha != 0):
                raise ValueError("IV does not support penalties")
            model = self.__sklearn_clone__()
            if formula is None and response_gram is not None:
                raise ValueError("Supply a target formula when changing its response Gram")
            model.formula, model.alpha = target_formula, 0.
            if response_gram is not None:
                model.response_gram = response_gram
            source = moments._plan.transformation
            return model.plan(source.input_domain, source.input_metric).fit_from_moments(moments)[0]
        if formula is not None:
            moments = self.project(formula, response_gram=response_gram)
        elif response_gram is not None:
            raise ValueError("Supply a target formula when changing its response Gram")
        if penalties is not None:
            if alpha is not None:
                raise ValueError("Supply alpha or penalties")
            return moments.fit(*penalties)
        if alpha is None:
            alpha = self.alpha if formula is None else 0.
        return moments.fit(alpha)[0]

    def residual_crossproducts(self, equation=None):
        if getattr(self, "moments_", None) is None:
            raise ValueError("Fit with retain_moments=True and response_gram=True for residual cross-products")
        if isinstance(self.state_, dict):
            if equation not in self.state_:
                raise ValueError("Select a fitted equation")
            if self.state_[equation] is None:
                raise ValueError("The selected IV fit is unavailable")
            formula = self.formula[equation]
            iv = _iv_formulas(formula)
            selected = self.project(iv[1] if iv else formula, response_gram=True)
            return selected.residual_crossproducts(self.state_[equation])
        if isinstance(self.formula, str) and _iv_formulas(self.formula):
            if self.state_ is None:
                raise ValueError("The IV fit is unavailable")
            selected = self.project(_iv_formulas(self.formula)[1], response_gram=True)
            return selected.residual_crossproducts(self.state_)
        return self.moments_.residual_crossproducts(self.state_)

    def _records(self, X, y, domain):
        if isinstance(domain, MomentGroupedDomain):
            if hasattr(X, "itertuples"):
                if self.person not in X or X[self.person].isna().any():
                    raise ValueError("Expected a nonmissing protected person column")
                if not X.columns.is_unique:
                    raise ValueError("Expected distinct column names")
                if not all(name in X for name in domain.row_domain.columns):
                    raise ValueError("Missing declared design columns")
                groups = {}
                key = [] if domain.shared_inner else 0
                for person, row in zip(X[self.person], self._records(X, y, domain.row_domain), strict=True):
                    groups.setdefault(person, []).append((key, row))
                yield from groups.values()
            else:
                yield from X
            return
        if domain.factor is not None:
            yield from _factor_records(domain, X)
            return
        if isinstance(self.formula, Mapping):
            model = self.__sklearn_clone__()
            model.formula = next(iter(self.formula.values()))
        else:
            model = self
        iv = _iv_formulas(model.formula) if isinstance(model.formula, str) else None
        if iv is not None:
            model = model.__sklearn_clone__()
            model.formula = iv[0]
        labels = model._design(domain, grouped=self.person is not None)[3]
        widths = tuple(field[0] for field in domain.fields)
        if hasattr(X, "itertuples"):
            if any(width != 1 for width in widths):
                raise ValueError("Dataframe fitting requires named scalar fields")
            names = [labels[i, 0] for i in range(len(widths))]
            for row in X[names].itertuples(index=False, name=None):
                yield [[v] for v in row]
        else:
            for row in X:
                if isinstance(row, Mapping):
                    yield [[row[labels[i, j]] for j in range(width)] for i, width in enumerate(widths)]
                else:
                    yield row

    def predict(self, X):
        if hasattr(X, "itertuples"):
            X = X.to_dict(orient="records")
        if isinstance(self.state_, dict):
            X = list(X)
            return {name: None if state is None else state.predict(X) for name, state in self.state_.items()}
        return None if self.state_ is None else self.state_.predict(X)


class LinearRegression(_LinearPrediction, _ArrayEstimator):
    """Private least squares for matrix predictors and aligned responses.

    Public clip_norm and y_bounds activate native L2 and interval clipping.
    With fit_intercept=True, each bounded response is also recentered at a
    public midpoint for calibration. The fitted state is in original units;
    predictions are not clipped. Declare max_rows for a variable-size domain
    and n_features if the matrix has no public shape attribute.
    """
    _requires_y = True

    def __init__(self, *, clip_norm=None, y_bounds=None, max_rows=None, n_features=None, fit_intercept=True):
        self.clip_norm = clip_norm
        self.y_bounds = y_bounds
        self.max_rows = max_rows
        self.n_features = n_features
        self.fit_intercept = fit_intercept

    @property
    def _center_response(self):
        return self.fit_intercept

    def _fit_plan(self, domain, metric):
        if len(domain.fields) < 2 or any(w != 1 for w, _, _ in domain.fields[1:]):
            raise ValueError("LinearRegression requires one feature field and scalar response fields")
        model = LinearModel(terms=[[(0, j)] for j in range(domain.fields[0][0])],
                            responses=range(1, len(domain.fields)), intercept=self.fit_intercept)
        return compile_fit(domain, metric, models=[model])

    def predict(self, X):
        return self.state_.predict([row] for row in X)
