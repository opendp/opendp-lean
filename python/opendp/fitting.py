"""Fitting measurements built from one checked native moment release."""
from dataclasses import dataclass
from operator import index

from ._backend import (
    Measurement, OpenDPException, Transformation, _Code, _Value, _bits, _call,
    _decode, _encode, _moment_list, _space, compile_moment_views, symmetric_distance,
)

__all__ = ["StandardScaler", "Ridge", "PCA", "compile_fit", "fit_moment_requests", "bind_fit"]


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
        if not isinstance(model, _Estimator):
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
class ReleasedMoments:
    """A tagged release of the plan's decoded logical sufficient statistics."""
    _schema: tuple
    statistics: tuple

    @classmethod
    def _from_value(cls, value):
        (header, fields), statistics = value
        return cls((tuple(header), tuple((tuple(shape), radius) for shape, radius in fields)),
                   tuple(statistics))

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
        """Return an ordinary fitting measurement in the model order."""
        retain_moments = bool(retain_moments)
        specs = _model_args(self._specifications)
        handle = _call("make_moment_fit", self._bound._h, specs._h,
                       _bits(scale), int(retain_moments))

        def finish(value):
            finished = _completed(value)
            if retain_moments:
                states, moments = finished
                return _states(states), ReleasedMoments._from_value(moments)
            return _states(finished)

        return Measurement(handle, finish)

    def make_moment_measurement(self, *, scale):
        """Explicitly release reusable, tagged sufficient statistics."""
        handle = _call("make_fit_moment_release", self._bound._h, _bits(scale))
        return Measurement(handle, lambda value: ReleasedMoments._from_value(_completed(value)))

    def moments_from_release(self, release):
        """Decode and tag a finite vector released by this plan's transformation."""
        vector = _encode(_Code.F64_ARRAY, release)
        decoded = _Value(_call("decode_fit_moment_release", self._bound._h, vector._h))
        return ReleasedMoments._from_value(_decode(decoded))

    def fit_from_moments(self, release):
        """Reconstruct this plan's fitted states from compatible released moments."""
        if not isinstance(release, ReleasedMoments):
            raise TypeError("Expected tagged released moments")
        moments = release._value()
        specs = _model_args(self._specifications)
        return _states(_decode(_Value(_call("fit_plan_released_moments", self._bound._h,
                                           moments._h, specs._h))))

    def fit(self, records, *, scale, d_in, budget, retain_moments=False):
        """Check the privacy allowance, then run one joint fit."""
        measurement = self.make_measurement(scale=scale, retain_moments=retain_moments)
        return _checked_fit(measurement, records, d_in, budget)


def _fit_roles(feature, response):
    roles = [index(feature)] if response is None else [index(feature), index(response)]
    return _encode(_Code.NAT_LIST, roles)


def _fit_space(input_domain, input_metric):
    metric = symmetric_distance() if input_metric is None else input_metric
    return _space(input_domain, metric)


def _fit_requests(space, roles, specs):
    requirements = _decode(_Value(_call("moment_fit_requests", space._h, roles._h, specs._h)))
    return tuple({"blocks": [(1., fields, off) if kind == 1 else
                             (1., fields, "diagonal") if kind == 4 else (1., fields)]}
                 for (kind, *fields), off in requirements)


def fit_moment_requests(input_domain, input_metric=None, *, models, feature=0, response=None):
    """Return the ordinary bounded-row requests sufficient for these models.

    Pass the requests to `dp.t.compile_moment_views` alongside other consumers.
    Field indices are zero-based. Ridge requires a distinct scalar response.
    """
    return _fit_requests(_fit_space(input_domain, input_metric), _fit_roles(feature, response),
                         _model_args(_specifications(models)))


def _bind_fit(transformation, roles, specifications, specs):
    bound = Transformation(_call("bind_moment_fit", transformation._h, roles._h, specs._h))
    return FitPlan(transformation, specifications, bound)


def bind_fit(transformation, *, models, feature=0, response=None):
    """Bind fitting to sufficient checked views of an existing row transformation.

    Use the transformation from `dp.t.compile_moment_views`. Native code checks
    the requested field roles against its encoded statistics before any release.
    """
    if not isinstance(transformation, Transformation):
        raise TypeError("Expected a checked row moment transformation")
    specifications = _specifications(models)
    return _bind_fit(transformation, _fit_roles(feature, response),
                     specifications, _model_args(specifications))


def compile_fit(input_domain, input_metric=None, *, models, feature=0, response=None):
    """Plan a standalone or joint fit on bounded rows in request order.

    Field indices are zero-based. Supply a scalar response field when a
    ridge model is requested. The plan snapshots model configuration.
    """
    specifications = _specifications(models)
    roles = _fit_roles(feature, response)
    specs = _model_args(specifications)
    space = _fit_space(input_domain, input_metric)
    requests = _fit_requests(space, roles, specs)
    tx, _ = compile_moment_views(space, consumers={"fit": requests})
    return _bind_fit(tx, roles, specifications, specs)


def _checked_fit(measurement, records, d_in, budget):
    if not measurement.check(d_in, budget):
        raise ValueError("Fitting measurement exceeds the privacy allowance")
    return measurement(records)


class _Estimator:
    _state = None

    @property
    def state_(self):
        if self._state is None:
            raise ValueError("Estimator has no fitted state")
        return self._state

    def make_measurement(self, input_domain, input_metric=None, *, scale, feature=0, response=None):
        """Snapshot configuration and construct a standalone measurement."""
        plan = compile_fit(input_domain, input_metric, models=(self,), feature=feature, response=response)
        measurement = plan.make_measurement(scale=scale)
        return measurement.postprocess(lambda states: states[0])

    def fit(self, records, *, domain, scale, d_in, budget, input_metric=None, feature=0, response=None):
        """Check the allowance, then replace the learned state on success."""
        measurement = self.make_measurement(domain, input_metric, scale=scale, feature=feature,
                                            response=response)
        state = _checked_fit(measurement, records, d_in, budget)
        self._state = state
        return state


class StandardScaler(_Estimator):
    """Private first and diagonal second moments for population scaling."""

    def _specification(self):
        return 0, None, False

    def transform(self, X):
        return self.state_.transform(X)


class Ridge(_Estimator):
    """Private ridge with an unpenalized intercept and positive penalty.

    With `standardized=True`, the penalty applies in standardized coordinates.
    The fitted coefficients, intercept and prediction inputs use original units.
    """

    def __init__(self, alpha=1., *, standardized=False):
        self.alpha = alpha
        self.standardized = standardized

    def _specification(self):
        return 1, float(self.alpha), bool(self.standardized)

    def predict(self, X):
        return self.state_.predict(X)


class PCA(_Estimator):
    """Private centered PCA with a public number of directions."""

    def __init__(self, n_components):
        self.n_components = n_components

    def _specification(self):
        return 2, index(self.n_components), False

    def transform(self, X):
        return self.state_.transform(X)
