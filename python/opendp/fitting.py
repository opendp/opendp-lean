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
    Measurement, MomentDatasetDomain, MomentView, OpenDPException, Transformation, _Code,
    _Value, _bits, _call, _decode, _encode, _moment_list, _space,
    compile_moment_views, moments_domain, symmetric_distance,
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

    @property
    def summary(self):
        """Named blocks of this release, including any public count."""
        return _fit_summary(self)

    @classmethod
    def _from_value(cls, value, noise):
        (header, fields), statistics = value
        return cls((tuple(header), tuple((tuple(shape), radius) for shape, radius in fields)),
                   tuple(statistics), noise)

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
    """A checked common encoding with immutable fitting requirements."""
    transformation: Transformation
    _specifications: tuple
    _bound: Transformation

    def make_measurement(self, *, scale, retain_moments=False):
        """Return fitted states in model order, optionally with the selected moments."""
        retain_moments = bool(retain_moments)
        scale = _fit_scale(scale)
        specs = _model_args(self._specifications)
        handle = _call("make_moment_fit", self._bound._h, specs._h,
                       _bits(scale), int(retain_moments))

        def finish(value):
            finished = _completed(value)
            if retain_moments:
                states, moments = finished
                return _states(states), ReleasedMoments._from_value(moments, _fit_noise(self._bound, scale))
            return _states(finished)

        return Measurement(handle, finish)

    def make_moment_measurement(self, *, scale):
        """Release the selected moments with their known Gaussian scale."""
        scale = _fit_scale(scale)
        handle = _call("make_fit_moment_release", self._bound._h, _bits(scale))
        return Measurement(handle, lambda value: ReleasedMoments._from_value(
            _completed(value), _fit_noise(self._bound, scale)))

    def moments_from_release(self, release, *, scale=None):
        """Decode an external draw with an optional caller-supplied Gaussian scale."""
        scale = None if scale is None else _fit_scale(scale)
        vector = _encode(_Code.F64_ARRAY, release)
        decoded = _Value(_call("decode_fit_moment_release", self._bound._h, vector._h))
        return ReleasedMoments._from_value(_decode(decoded), _fit_noise(self._bound, scale))

    def fit_from_moments(self, release):
        """Reconstruct this plan's fitted states from compatible released moments."""
        if not isinstance(release, (ReleasedMoments, ReleasedLinearMoments)):
            raise TypeError("Expected tagged released moments")
        moments = release._value()
        specs = _model_args(self._specifications)
        return _states(_decode(_Value(_call("fit_plan_released_moments", self._bound._h,
                                           moments._h, specs._h))))

    def fit(self, records, *, scale, d_in, budget, retain_moments=False):
        """Check the privacy allowance, then run one joint fit."""
        measurement = self.make_measurement(scale=scale, retain_moments=retain_moments)
        return _checked_fit(measurement, records, d_in, budget)


def _fit_roles(feature, response, response_gram):
    roles = [index(feature)] if response is None else [index(feature), index(response)]
    if response_gram:
        if response is None:
            raise ValueError("A response Gram requires a declared response")
        roles.append(1)
    return _encode(_Code.NAT_LIST, roles)


def _fit_space(input_domain, input_metric):
    metric = symmetric_distance() if input_metric is None else input_metric
    return _space(input_domain, metric)


def _fit_requests(space, roles, specs):
    requirements = _decode(_Value(_call("moment_fit_requests", space._h, roles._h, specs._h)))
    return tuple({"blocks": [(1., fields, off) if kind == 1 else
                             (1., fields, "diagonal") if kind == 4 else (1., fields)]}
                 for (kind, *fields), off in requirements)


def fit_moment_requests(input_domain, input_metric=None, *, models, feature=0, response=None, response_gram=False):
    """Return the ordinary bounded-row requests sufficient for these models.

    Pass the requests to `dp.t.compile_moment_views` alongside other consumers.
    Field indices are zero-based. Ridge requires a distinct scalar response.
    Set response_gram=True to include all declared response cross-products.
    """
    models = tuple(models)
    space = _fit_space(input_domain, input_metric)
    if _uses_linear_models(models, feature, response):
        return _linear_requirements(space, models, response_gram)[1]
    return _fit_requests(space, _fit_roles(feature, response, response_gram),
                         _model_args(_specifications(models)))


def _bind_fit(transformation, roles, specifications, specs):
    bound = Transformation(_call("bind_moment_fit", transformation._h, roles._h, specs._h))
    return FitPlan(transformation, specifications, bound)


def bind_fit(transformation, *, models, feature=0, response=None, response_gram=False):
    """Bind fitting to sufficient checked views of an existing row transformation.

    Use the transformation from `dp.t.compile_moment_views`. Native code checks
    the requested field roles against its encoded statistics before any release.
    With response_gram=True, the workload must also cover the response Gram.
    """
    if not isinstance(transformation, Transformation):
        raise TypeError("Expected a checked row moment transformation")
    models = tuple(models)
    if _uses_linear_models(models, feature, response):
        design, _, names, penalties = _linear_requirements(transformation._input_space, models, response_gram)
        return _bind_linear(transformation, design, names, penalties)
    specifications = _specifications(models)
    return _bind_fit(transformation, _fit_roles(feature, response, response_gram),
                     specifications, _model_args(specifications))


def compile_fit(input_domain, input_metric=None, *, models, feature=0, response=None, response_gram=False):
    """Plan a standalone or joint fit on bounded rows in request order.

    Field indices are zero-based. Supply a scalar response field when a
    ridge model is requested. The plan snapshots model configuration. Set
    response_gram=True to include the response Gram in the measured workload.
    """
    models = tuple(models)
    if _uses_linear_models(models, feature, response):
        space = _fit_space(input_domain, input_metric)
        design, requests, names, penalties = _linear_requirements(space, models, response_gram)
        tx, _ = compile_moment_views(space, consumers={"fit": requests})
        return _bind_linear(tx, design, names, penalties)
    specifications = _specifications(models)
    roles = _fit_roles(feature, response, response_gram)
    specs = _model_args(specifications)
    space = _fit_space(input_domain, input_metric)
    requests = _fit_requests(space, roles, specs)
    tx, _ = compile_moment_views(space, consumers={"fit": requests})
    return _bind_fit(tx, roles, specifications, specs)


def _checked_fit(measurement, records, d_in, budget):
    if not measurement.check(d_in, budget):
        raise ValueError("Fitting measurement exceeds the privacy allowance")
    return measurement(records)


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
        return record_budget_certificate(measurement, budget).postprocess(
            lambda states: _restore_response_units(states[0], offsets))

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

    def fit_predict(self, *args, **kwargs):
        raise NotImplementedError("Use a separate protected release for predictions on private rows")

    def fit_transform(self, *args, **kwargs):
        raise NotImplementedError("Use a separate protected release for transformations of private rows")


class TransformationMixin:
    """A fitted, bounded, rowwise estimator stage."""

    def rowwise_output_domain(self, input_domain, *, method):
        """Describe the checked row domain for a supported inference method."""
        return self._rowwise_transformation(input_domain, symmetric_distance(), method).output_domain

    def _rowwise_transformation(self, domain, metric, method):
        mode, state, terms = self._inference_args(method)
        space = _space(domain, metric)
        return Transformation(_call("make_estimator_inference", space._h, mode._h, state._h, terms._h))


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

    def _inference_args(self, method):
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
            raise ValueError("Invalid numeric linear formula") from exc

    if formula.count("~") != 1 or "@" in formula:
        raise ValueError("Expected one numeric response ~ predictors formula")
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

    def add_terms(node):
        nonlocal intercept
        match node:
            case ast.Name(id=name):
                terms.append((name,))
            case ast.Constant(value=n) if type(n) is int and n in (0, 1):
                intercept = bool(n)
            case ast.BinOp(left=a, op=ast.Add(), right=b):
                add_terms(a)
                add_terms(b)
            case ast.BinOp(left=a, op=ast.Sub(), right=ast.Constant(value=n)) if type(n) is int and n == 1:
                add_terms(a)
                intercept = False
            case ast.BinOp(left=ast.Name(id=a), op=ast.Mult(), right=ast.Name(id=b)):
                terms.extend(((a,), (b,), (a, b)))
            case ast.BinOp(left=ast.Name(id=a), op=ast.MatMult(), right=ast.Name(id=b)):
                terms.append((a, b))
            case _:
                raise ValueError("Unsupported numeric formula term")

    add_terms(right)
    return responses, terms, intercept


def _linear_term_value(refs):
    return _encode(_Code.NAT_LIST, [part for ref in refs for part in ref])


def _linear_terms_value(terms):
    return _moment_list(_linear_term_value(term) for term in terms)


def _linear_design_value(design):
    flags, (responses, terms) = design
    return _pair(_encode(_Code.NAT_LIST, flags), _pair(
        _encode(_Code.NAT_LIST, responses),
        _moment_list(_encode(_Code.NAT_LIST, term) for term in terms)))


def _uses_linear_models(models, feature, response):
    linear = any(isinstance(model, LinearModel) for model in models)
    if linear and (feature != 0 or response is not None):
        raise ValueError("Declare linear field roles in the model specification")
    return linear


def _linear_requests(blocks, monomials, *, separate=False):
    products = [(1., fields, off) if kind == 1 else (1., fields) for (kind, *fields), off in blocks]
    coordinates = [[(1., list(zip(term[::2], term[1::2])))] for term in monomials]
    requests = []
    if products:
        requests.append({"blocks": products})
    if separate:
        requests.extend({"coordinates": [coordinate]} for coordinate in coordinates)
    elif coordinates:
        requests.append({"coordinates": coordinates})
    return requests


def _linear_requirements(space, models, response_gram):
    if not all(isinstance(model, LinearModel) for model in models):
        raise TypeError("A linear fit plan requires linear models with the same design")
    descriptions = [model._design() for model in models]
    canonical = None
    for flags, responses, terms, labels, _ in descriptions:
        spec = _linear_design_value(([*flags, 1] if response_gram else flags, (responses, terms)))
        layout, info = _decode(_Value(_call("linear_fit_info", space._h, spec._h)))
        if canonical is None:
            canonical = layout
            names = labels
            if response_gram:
                base, response = info
                requests = _linear_requests(*base) + _linear_requests(*response, separate=True)
            else:
                requests = _linear_requests(*info)
        elif canonical != layout:
            raise ValueError("A joint linear fit plan requires matching designs")
    return canonical, tuple(requests), names, tuple(desc[-1] for desc in descriptions)


def _bind_linear(tx, design, names, penalties):
    spec = _linear_design_value(design)
    bound = Transformation(_call("bind_linear_fit", tx._h, spec._h))
    flags, (responses, terms) = design
    refs = tuple(zip(responses[::2], responses[1::2]))
    predictors = tuple(tuple(zip(term[::2], term[1::2])) for term in terms)
    return LinearFitPlan(tx, bound, predictors, refs, bool(flags[0]), tuple(names.items()), penalties)


@dataclass(frozen=True)
class LinearState:
    """Native linear coefficients in response-major order."""
    intercept_: tuple
    coef_: tuple
    rank_: int
    feature_names_: tuple
    response_names_: tuple
    _terms: tuple
    _labels: tuple
    _intercept: bool

    @property
    def named_coefficients(self):
        """One mapping of coefficient names to values per response."""
        names = ("(Intercept)", *self.feature_names_) if self._intercept else self.feature_names_
        return {y: dict(zip(names, (a, *b) if self._intercept else b, strict=True))
                for y, a, b in zip(self.response_names_, self.intercept_, self.coef_, strict=True)}

    def predict(self, X):
        """Predict on public rows, as named mappings or original bounded field layout."""
        labels = dict(self._labels)
        used = {ref for term in self._terms for ref in term}

        def fields(row):
            if not isinstance(row, Mapping):
                return row
            result = [[] for _ in range(max((i for i, _ in used), default=-1)+1)]
            for i, j in sorted(used):
                col = result[i]
                col.extend([0.] * (j+1-len(col)))
                col[j] = row[labels.get((i, j), f"x{i}[{j}]")]
            return result

        state = self._native_state()
        terms = _linear_terms_value(self._terms)
        data = _moment_list(_moment_vectors(fields(row)) for row in X)
        predictions = _decode(_Value(_call("apply_linear_fit", state._h, terms._h, data._h)))
        return [row[0] for row in predictions] if len(self.response_names_) == 1 else predictions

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
        return _fit_summary(self)

    @property
    def statistics(self):
        return tuple(self._payload[1])

    def _value(self):
        (header, (fields, design)), stats = self._payload
        fields_value = _moment_list(_pair(_encode(_Code.NAT_LIST, shape),
                                         _encode(_Code.RADIUS, radius))
                                    for shape, radius in fields)
        schema = _pair(_encode(_Code.NAT_LIST, header),
                       _pair(fields_value, _linear_design_value(design)))
        return _pair(schema, _encode(_Code.F64_ARRAY, stats))

    def fit(self, *penalties):
        """Refit at one or more sum-of-squares penalties using the same release."""
        return self._plan.fit_from_moments(self, penalties=penalties)


@dataclass(frozen=True)
class LinearFitPlan:
    """Linear fitting bound to the checked encoding of a row workload."""
    transformation: Transformation
    _bound: Transformation
    _terms: tuple
    _responses: tuple
    _intercept: bool
    _labels: tuple
    _penalties: tuple

    def _states(self, values):
        labels = dict(self._labels)
        def label(ref):
            return labels.get(ref, f"x{ref[0]}[{ref[1]}]")

        features = tuple(":".join(map(label, term)) for term in self._terms)
        responses = tuple(map(label, self._responses))
        return tuple(LinearState(tuple(a), tuple(map(tuple, b)), rank, features, responses,
                                 self._terms, self._labels, self._intercept)
                     for rank, (a, b) in values)

    def make_measurement(self, *, scale, retain_moments=False):
        """Release fitted states and optionally the tagged statistics."""
        retain_moments = bool(retain_moments)
        scale = _fit_scale(scale)
        penalties = _encode(_Code.F64_ARRAY, self._penalties)
        handle = _call("make_linear_fit", self._bound._h, penalties._h, _bits(scale),
                       int(retain_moments))

        def finish(value):
            completed = _completed(value)
            if retain_moments:
                states, release = completed
                return self._states(states), ReleasedLinearMoments(release, self, _fit_noise(self._bound, scale))
            return self._states(completed)

        return Measurement(handle, finish)

    def make_moment_measurement(self, *, scale):
        """Release the selected moments with their known Gaussian scale."""
        from .measurements import then_gaussian
        scale = _fit_scale(scale)
        noisy = self.transformation >> then_gaussian(scale=scale)
        return noisy.postprocess(lambda release: self.moments_from_release(release, scale=scale))

    def moments_from_release(self, release, *, scale=None):
        """Decode an external draw with an optional caller-supplied Gaussian scale."""
        scale = None if scale is None else _fit_scale(scale)
        z = _encode(_Code.F64_ARRAY, release)
        result = _decode(_Value(_call("decode_linear_release", self._bound._h, z._h)))
        return ReleasedLinearMoments(result, self, _fit_noise(self._bound, scale))

    def fit_from_moments(self, release, *, penalties=None):
        """Reconstruct fitted states from a compatible tagged release."""
        if not isinstance(release, (ReleasedMoments, ReleasedLinearMoments)):
            raise TypeError("Expected tagged linear moments")
        data = release._value()
        alphas = _encode(_Code.F64_ARRAY, self._penalties if penalties is None else penalties)
        return self._states(_decode(_Value(_call("refit_linear", self._bound._h, data._h, alphas._h))))

    def fit(self, records, *, scale, d_in, budget, retain_moments=False):
        """Check the privacy allowance before invoking the joint measurement."""
        return _checked_fit(self.make_measurement(scale=scale, retain_moments=retain_moments),
                            records, d_in, budget)


class _LinearPrediction:
    coef_ = property(lambda self: self.state_.coef_[0] if len(self.state_.coef_) == 1 else self.state_.coef_)
    intercept_ = property(lambda self: self.state_.intercept_[0]
                          if len(self.state_.intercept_) == 1 else self.state_.intercept_)
    rank_ = property(lambda self: self.state_.rank_)
    named_coefficients = property(lambda self: self.state_.named_coefficients)

    def _inference_args(self, method):
        if method != "predict":
            raise ValueError("A linear fit supports rowwise prediction")
        state = self.state_
        return _encode(_Code.NAT_LIST, [2]), state._native_state(), _linear_terms_value(state._terms)


class LinearModel(_LinearPrediction, MeasurementMixin, TransformationMixin):
    """Bounded numeric least squares or ridge with one or more responses.

    Supply a numeric formula and a public schema mapping names to field or
    (field, component) indices, or specify the responses and product terms
    explicitly. Indices are zero-based. A sequence of column names denotes
    scalar fields in order. Weight, when supplied, must be a separate
    nonnegative scalar field. Alpha is a sum-of-squares penalty.
    """

    def __init__(self, formula=None, *, columns=None, responses=None, terms=None,
                 intercept=None, weight=None, alpha=0., bounds=None, max_rows=None):
        self.formula = formula
        self.columns = columns
        self.responses = responses
        self.terms = terms
        self.intercept = intercept
        self.weight = weight
        self.alpha = alpha
        self.bounds = bounds
        self.max_rows = max_rows

    def _design(self):
        def coordinate(ref):
            if isinstance(ref, (list, tuple)):
                i, j = ref
                return index(i), index(j)
            return index(ref), 0

        columns = self.columns if self.columns is not None else (() if self.bounds is None else self.bounds)
        if self.columns is None or not isinstance(columns, Mapping):
            columns = {name: i for i, name in enumerate(columns)}
        schema = {name: coordinate(ref) for name, ref in columns.items()}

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
            responses, terms, intercept = _linear_formula(self.formula)
        elif responses is None or terms is None:
            raise ValueError("An explicit design needs responses and predictor terms")
        if isinstance(responses, str):
            responses = [responses]
        ys = tuple(x for ref in responses for x in resolve(ref))
        xs = tuple(tuple(x for ref in ([term] if isinstance(term, str) else term) for x in resolve(ref))
                   for term in terms)
        weight = () if self.weight is None else resolve(self.weight)
        alpha = float(self.alpha)
        if not math.isfinite(alpha) or alpha < 0:
            raise ValueError("Alpha must be finite and nonnegative")
        labels = {}
        for name, ref in schema.items():
            labels.setdefault(ref, name)
        return (int(intercept is None or bool(intercept)), *weight), ys, xs, labels, alpha

    def _default_domain(self, X):
        if not isinstance(self.bounds, Mapping) or not self.bounds or self.max_rows is None:
            raise ValueError("Supply a domain or named public bounds and max_rows")
        if self.columns is not None and (isinstance(self.columns, Mapping) or
                                         tuple(self.columns) != tuple(self.bounds)):
            raise ValueError("Supply an explicit domain for a custom column layout")
        flags, *_ = self._design()
        weight = flags[1] if len(flags) > 1 else None
        return moments_domain([(1, bound, i == weight) for i, bound in enumerate(self.bounds.values())],
                              max_rows=self.max_rows, fixed=False)

    def _bounded_space(self, domain, metric):
        return domain, None, ()

    def _fit_plan(self, domain, metric):
        return compile_fit(domain, metric, models=[self])

    def _records(self, X, y, domain):
        labels = self._design()[3]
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
        return self.state_.predict(X)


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
