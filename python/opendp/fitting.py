"""Fitting measurements built from one checked native moment release."""
import ast
import math
import sys
from collections.abc import Mapping
from copy import deepcopy
from dataclasses import dataclass, field, replace
from fractions import Fraction
from inspect import signature
from itertools import repeat
from numbers import Integral, Real
from operator import index

from ._backend import (
    Measurement, MomentDatasetDomain, MomentGroupedDomain, MomentView, OpenDPException, Space, Transformation, _Code,
    _Value, _bits, _call, _decode, _encode, _factor_columns, _factor_records, _moment_batch_space, _moment_list,
    _space, _with_domain,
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
    for value in values:
        if value is None:
            states.append(None)
            continue
        kind, parts = value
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


@dataclass(frozen=True, eq=False)
class _FitDraw:
    physical: tuple


@dataclass(frozen=True)
class FitMomentNoise:
    """Physical width and exact sparse rows via view, in statistics order.

    Scale is the Gaussian standard deviation when known. ``scale_source`` is
    ``'measurement'`` for a native measurement, ``'external'`` for a supplied
    scale, and ``None`` when unknown. A public mass and mirrored entries use
    no additional coordinates in statistics. Equality compares geometry and
    scale, not draw identity; use :meth:`shares_draw` for that.
    """
    view: MomentView
    scale: float | None
    scale_source: str | None = field(default=None, compare=False)

    def shares_draw(self, other):
        """Whether both views were derived from the same retained draw."""
        return (isinstance(other, FitMomentNoise) and self.view._plan is not None
                and self.view._plan is other.view._plan)

    @property
    def _draw(self):
        return self.view._plan.physical

    def _with_rows(self, rows):
        return replace(self, view=replace(self.view, rows=tuple(rows)))

    def ideal_covariance(self, coefficients, other_coefficients):
        """Ideal encoded Gaussian covariance for two contrasts of this draw.

        Contrasts use statistics order. Covariance excludes sampling uncertainty
        and numerical rounding. With an external scale this is a calculation
        under the supplied noise model, not evidence that noise was added.
        """
        if self.scale is None:
            raise ValueError("Gaussian scale is unknown for this release")
        return self.view.ideal_covariance(coefficients, self.view, other_coefficients, scale=self.scale)


def _fit_scale(scale):
    scale = float(scale)
    if not math.isfinite(scale) or scale < 0:
        raise ValueError("Gaussian scale must be finite and nonnegative")
    return scale


def _sparse_decoder(rows):
    return tuple(tuple((i, -q if negative else q) for i, (negative, q) in row) for row in rows)


def _fit_noise(bound, draw, scale, *, measured=False):
    # Both the measurement and the import constructor return a checked draw.
    physical = tuple(draw)
    width = len(physical)
    _, rows = _decode(_Value(_call("moment_views", bound._h)))
    source = None if scale is None else 'measurement' if measured else 'external'
    return FitMomentNoise(MomentView(_sparse_decoder(rows), width, _FitDraw(physical)), scale, source)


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
    """A tagged release of the plan's decoded logical sufficient statistics.

    An out-of-range decoded statistic is marked NaN, not clipped. Readers
    that do not require that statistic can still use the retained release.
    """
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
        return _pair(_linear_schema_value(self._schema), _encode(_Code.F64_ARRAY, self.statistics))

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


def _read_retained_fit(visible, target, *, kind=0, source=None, space=None, data=None, scale=None, mode=None):
    args = (None if source is None else source._h, None if space is None else space._h,
            visible._h, target._h)
    if mode is None:
        result = _call('project_retained_fit', *args, kind)
    else:
        result = _call('refit_retained_fit', *args, None if data is None else data._h,
                       _bits(-1. if scale is None else scale), kind, mode)
    return _decode(_Value(result))


def _select_fit_moments(schema, release):
    value, indices = _read_retained_fit(release._value(), schema)
    noise = release.noise
    if noise is not None:
        noise = noise._with_rows(noise.view.rows[i] for i in indices)
    return value, noise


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
    _has_iv: bool = False
    _parameters: object = None

    def _states(self, values):
        vector, linear = values
        vectors = iter(_states(vector))
        formulas = iter(linear)
        def state(consumer):
            if consumer is None:
                return next(vectors)
            value = next(formulas)
            return None if value is None else _linear_state(value, *consumer)
        return tuple(map(state, self._consumers))

    def _released(self, retained, scale, *, measured=True):
        value, draw = retained
        return self._released_with_noise(value, _fit_noise(self._bound, draw, scale, measured=measured))

    def _released_with_noise(self, value, noise):
        if self._linear_release is None:
            return ReleasedMoments._from_value(value, noise, self.transformation.input_domain.columns)
        return ReleasedLinearMoments(value, self, noise)

    _fit_kind = "consumers"

    @property
    def _equation_names(self):
        formula = None if self._parameters is None else self._parameters.get("formula")
        return tuple(formula) if isinstance(formula, Mapping) else getattr(self, "_panel", ())

    def _format_states(self, states):
        names = self._equation_names
        return dict(zip(names, states, strict=True)) if names else states[0]

    def _measurement_specification(self):
        return self._specifications

    def _measurement_states(self, value):
        return (None,) * len(self._consumers) if value is None else self._states(value)

    def _require_workload(self):
        if self._bound is None:
            raise ValueError("A retained projection does not define a new measurement")

    def _finish_fit(self, value, scale, retain_moments):
        if not retain_moments:
            return self._measurement_states(value if self._fit_kind == "mixed" else _completed(value))
        states, moments = _completed(value)
        return self._measurement_states(states), self._released(moments, scale)

    def make_measurement(self, *, scale, retain_moments=False):
        """Return fitted states in model order, optionally with the selected moments.

        An unavailable state is None in a multi-model workload or when
        retaining moments. A strict single-model fit without retention can raise.
        """
        retain_moments = bool(retain_moments)
        scale = _fit_scale(scale)
        self._require_workload()
        handle = self._fit_handle(self._fit_kind, scale, retain_moments, self._measurement_specification())
        return _with_domain(Measurement(handle, lambda v: self._finish_fit(v, scale, retain_moments)),
                            self.transformation.input_domain)

    def _fit_handle(self, kind, scale, retain, specification=None):
        wire_kind = ("consumers", "linear", "mixed", "temporal").index(kind)
        if specification is None:
            specification = _encode(_Code.NAT, 0)
        return _call("make_checked_fit", self._bound._h, specification._h, _bits(scale), int(bool(retain)), wire_kind)

    def make_moment_measurement(self, *, scale):
        """Release the selected moments with their known Gaussian scale."""
        self._require_workload()
        scale = _fit_scale(scale)
        handle = _call("make_fit_moment_release", self._bound._h, _bits(scale))
        return _with_domain(Measurement(handle, lambda value: self._released(_completed(value), scale)),
                            self.transformation.input_domain)

    def moments_from_release(self, release, *, scale=None):
        """Decode an external draw with an optional caller-supplied Gaussian scale."""
        self._require_workload()
        scale = None if scale is None else _fit_scale(scale)
        draw = self._import_release(tuple(map(float, release)))
        return self._released(draw, scale, measured=False)

    def _import_release(self, draw):
        vector = _encode(_Code.F64_ARRAY, draw)
        return _decode(_Value(_call("decode_fit_moment_release", self._bound._h, vector._h)))

    def fit_from_moments(self, release):
        """Reconstruct this plan's fitted states from compatible released moments."""
        if not isinstance(release, (ReleasedMoments, ReleasedLinearMoments)):
            raise TypeError("Expected tagged released moments")
        self._check_linear_names(release)
        return self._states(_read_retained_fit(release._value(), self._specifications,
                                               kind=1, source=self._bound, mode=0))

    def _refit_current(self, release, *, first_stage=False):
        return self.fit_from_moments(release)

    def project_moments(self, release):
        """Select this plan's tagged statistics from a compatible retained draw.

        The projected release keeps the source's physical noise coordinates
        and scale. Further projections can use the statistics retained here.
        """
        if not isinstance(release, (ReleasedMoments, ReleasedLinearMoments)):
            raise TypeError("Expected tagged released moments")
        self._check_linear_names(release)
        return self._released_with_noise(*_select_fit_moments(self._release_schema(), release))

    def _release_schema(self):
        views = _Value(_call("moment_views", self._bound._h))
        return _Value(_call("value_first", views._h))

    def _refit_linear(self, release, penalties):
        if not isinstance(release, (ReleasedMoments, ReleasedLinearMoments)):
            raise TypeError("Expected tagged linear moments")
        self._check_linear_names(release)
        return _LinearProjection(self._release_schema(), self._linear_release)._refit_linear(release, penalties)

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
        """Ordered normalized predictors (for the first consumer on a joint plan)."""
        design = self._linear_release[0]
        if design is None:
            design = self._consumers[0][0]
        terms = design[1][1]
        return tuple(tuple(zip(term[::2], term[1::2])) for term in terms)

    def fit_from_moments(self, release, *, penalties=None):
        if penalties is None:
            return super().fit_from_moments(release)
        if self._has_iv:
            raise ValueError("IV does not support penalties")
        return self._refit_linear(release, penalties)


def _fit_space(input_domain, input_metric):
    if isinstance(input_domain, Space) and input_metric is None:
        return input_domain
    metric = symmetric_distance() if input_metric is None else input_metric
    space = _space(input_domain, metric)
    if isinstance(input_domain, (MomentDatasetDomain, MomentGroupedDomain)):
        space._declared_domain = input_domain  # Keep host column labels; the native handle fixes the carrier.
    return space


def _penalty_matrix(matrix):
    try:
        matrix = tuple(tuple(map(float, row)) for row in matrix)
    except (TypeError, ValueError, OverflowError) as error:
        raise ValueError("Expected a finite symmetric PSD penalty matrix") from error
    if any(len(row) != len(matrix) or not all(map(math.isfinite, row)) for row in matrix):
        raise ValueError("Expected a finite square penalty matrix")
    return matrix


def _configured_equations(params):
    formula = params['formula']
    equations = formula.values() if isinstance(formula, Mapping) else (formula,)
    defaults = tuple(params[k] for k in ('alpha', 'response_gram', 'penalty_matrix'))
    for equation in equations:
        text, alpha, gram, matrix, weight, sample = (
            (equation, *defaults, None, None) if isinstance(equation, str) else equation)
        yield (text, alpha, gram, matrix, params['weight'] if weight is None else None if weight is False else weight,
               params['sample'] if sample is None else sample)


def _configured_models(params):
    shared = {k: v for k, v in params.items()
              if k not in {"formula", "alpha", "response_gram", "penalty_matrix", "weight", "sample"}}
    return [LinearModel(text, alpha=alpha, response_gram=gram, penalty_matrix=matrix, weight=weight, sample=sample,
                        **shared)
            for text, alpha, gram, matrix, weight, sample in _configured_equations(params)]


def _fit_specifications(domain, models, feature, response, response_gram, allow_unavailable=False):
    models = tuple(models)
    vectors, formulas, labels, order = [], [], [], []
    has_iv = False
    multi_factor = False
    for model in models:
        linear = isinstance(model, LinearModel)
        order.append(linear)
        if linear:
            if model.sample is not None or model.panel_formula is not None:
                raise ValueError('sample and panel_formula require a timed person model')
            if model.pooled_gain != 1:
                raise ValueError("pooled_gain is only available on composed covariance fits")
            if model.panel is not None:
                raise ValueError("Panel fits require a whole-person plan")
            parsed, iv = _parse_formula(model.formula) if isinstance(model.formula, str) else (None, None)
            if iv is not None and (model.weight is not None or model.alpha != 0 or model.design_clip is not None or
                                   model.penalty_matrix is not None):
                raise ValueError("IV requires unweighted unpenalized ordinary rows without design clipping")
            has_iv |= iv is not None
            flags, responses, terms, names, penalty, factor, offset = model._design(domain, parsed=parsed, iv=iv)
            multi_factor |= len(_factor_columns(factor)) > 1
            config = _encode(_Code.FLOAT, penalty)
            if model.penalty_matrix is not None:
                if penalty != 0:
                    raise ValueError("Supply either alpha or a penalty matrix")
                matrix = _penalty_matrix(model.penalty_matrix)
                config = _pair(_encode(_Code.NAT_LIST, [9]), _moment_vectors(matrix))
            if iv is not None:
                responses, refs = responses[:2], responses[2:]
                iv_header = [8, len(iv[0])]
                config = _pair(_encode(_Code.NAT_LIST, iv_header), _encode(_Code.NAT_LIST, refs))
            elif model.design_clip is not None:
                config = _pair(config, _design_clip_value(model.design_clip))
            if offset is not None:
                config = _pair(_encode(_Code.NAT_LIST, [10]), _pair(_encode(_Code.NAT_LIST, offset[1]), config))
            gram = model.response_gram if response_gram is None else response_gram
            design = _linear_design_value(([*flags, 1] if gram else flags, (responses, terms)))
            if factor is not None:
                design = _pair(design, _factor_value(factor))
            formulas.append(_pair(design, config))
            labels.append((tuple(names.items()), (factor, domain.columns) if factor else None,
                           len(domain.fields), domain.columns, offset))
        else:
            if getattr(domain, "factor", None) is not None:
                raise ValueError("Use a formula with factor() for the declared factor column")
            vectors.append(model)

    response_id = None if response is None else index(response)
    if response_id is not None and response_id < 0:
        raise ValueError("Expected a nonnegative response field index")
    # Multi-consumer results keep independent states, even within one fit family.
    allow_unavailable = allow_unavailable or len(models) > 1
    roles = _encode(_Code.NAT_LIST, [index(feature), 0 if response_id is None else response_id + 1,
                                    int(bool(response_gram)), *([1] if allow_unavailable else [])])
    specs = _pair(roles, _pair(_model_args(_specifications(vectors)), _moment_list(formulas)))
    return specs, labels, order, multi_factor, has_iv


def _fit_adapter(tag, labels):
    if tag[0][0] == 4:
        tag = tag[1][0]
    if tag[0][0] == 3:
        tag = tag[1][0]
    return (tag[1][1], *labels)


def _fit_info(space, models, feature, response, response_gram, *, include_requests=True, allow_unavailable=False):
    domain = space.domain
    specs, labels, order, multi_factor, has_iv = _fit_specifications(
        domain, models, feature, response, response_gram, allow_unavailable)
    try:
        info = _Value(_call("fit_plan_info", space._h, specs._h, int(include_requests)))
    except OpenDPException as error:
        if multi_factor:
            raise ValueError("Invalid fit plan; multiple factors require an intercept and hierarchical interactions") from error
        raise
    schema, (tags, groups) = _decode(info)
    linear_adapters = tuple(_fit_adapter(output, label) for (_, output), label in zip(tags, labels, strict=True))
    consumers = iter(linear_adapters)
    adapters = tuple(next(consumers) if linear else None for linear in order)
    linear_release = None
    if schema[0][0] == 6:
        linear_release = (None, (), None, len(domain.fields), domain.columns)
    elif schema[0][0] in (2, 3, 4):
        label = next(label for pair, label in zip(tags, labels, strict=True) if schema in pair)
        linear_release = _fit_adapter(schema, (*label[:-1], None))
    mapped = schema[0][0] in (3, 4) or schema[0] == [6, 3]
    return (specs, _Value(_call("value_first", info._h)), adapters, linear_release,
            tuple(_fit_request(blocks, monomials) for blocks, monomials in groups), mapped, has_iv)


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
    _, schema, _, _, requests, mapped, _ = _fit_info(
        _fit_space(input_domain, input_metric), models, feature, response, response_gram)
    if _decode(schema)[0] == [6, 4]:
        raise ValueError("This plan has multiple row maps; use compile_fit to bind its workload")
    if mapped:
        raise ValueError("Use the plan's mapped_requests on design_rows.output_space")
    return requests


def _fit_plan(transformation, bound, specifications, consumers, linear_release, design_rows=None, requests=(),
              has_iv=False):
    cls = LinearFitPlan if all(c is not None for c in consumers) else FitPlan
    return cls(transformation, bound, specifications, consumers, linear_release, design_rows, requests, has_iv)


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
    if space._carrier == _Code.MOMENT_BATCH:
        space = _space(space.domain, space.metric)
    specs, schema, consumers, linear_release, requests, mapped, has_iv = _fit_info(
        space, models, feature, response, response_gram, include_requests=2)
    if _decode(schema)[0] == [6, 4]:
        raise ValueError("This plan has multiple row maps; use compile_fit to bind its workload")
    if mapped != (design_rows is not None):
        raise ValueError("A configured formula requires its certified design_rows for binding")
    if mapped:
        bound = _with_domain(Transformation(_call("bind_mapped_fit_layout", design_rows._h, transformation._h, schema._h)),
                             space.domain)
        return _fit_plan(bound, bound, specs, consumers, linear_release, design_rows, requests, has_iv)
    bound = _with_domain(Transformation(_call("bind_fit_layout", transformation._h, schema._h)), space.domain)
    return _fit_plan(transformation, bound, specs, consumers, linear_release, has_iv=has_iv)


def compile_fit(input_domain, input_metric=None, *, models, feature=0, response=None, response_gram=False):
    """Plan one fit on bounded rows for compatible models in request order.

    Formula models keep their declared field roles. The zero-based feature
    and response arguments apply to vector models, and vector ridge requires
    an explicit scalar response. Noncovering ordinary formulas use the union
    of their requested products with compatible row maps.
    For example, a plan containing `y ~ x * factor(g)` and `y ~ x` can fit
    both from one draw. Equations with different clipping maps use separate
    moment blocks in that same draw. Retain the moments to fit compatible submodels later
    with their own plans' `fit_from_moments` or `project_moments` methods.
    An IV formula may be included as an unweighted, unpenalized consumer;
    its result is None if the IV system is unavailable.
    For multiple consumers, a numerically unavailable state is None; even
    if all states are unavailable, the requested moments are retained.
    Set response_gram=True to include the response Gram in the workload.
    A supplied Space keeps its native carrier for composition.
    """
    return _compile_fit(input_domain, input_metric, models, feature, response, response_gram)


def _compile_fit(input_domain, input_metric, models, feature=0, response=None, response_gram=False,
                 allow_unavailable=False):
    space = _fit_space(input_domain, input_metric)
    specs, schema, consumers, linear_release, requests, mapped, has_iv = _fit_info(
        space, models, feature, response, response_gram, include_requests=2,
        allow_unavailable=allow_unavailable)
    extra = _linear_terms_value(())
    factors = sorted({f.column for adapter in consumers if adapter is not None and adapter[2] is not None
                      for f in _factor_columns(adapter[2][0])})
    # An explicit space is the actual composition input. Only a standalone
    # plan on a domain can choose a new input transport.
    fit_space = (_moment_batch_space(space, factors=factors)
                 if not isinstance(input_domain, Space) and space._carrier == _Code.MOMENT_ROWS else space)
    tx = _with_domain(Transformation(_call("make_fit_layout", fit_space._h, schema._h, extra._h)), space.domain)
    design_rows = (_with_domain(Transformation(_call("make_design_rows", fit_space._h, schema._h)), space.domain)
                   if mapped else None)
    return _fit_plan(tx, tx, specs, consumers, linear_release, design_rows, requests, has_iv)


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
        return self._array_measurement(self._array_space(input_domain, input_metric), output_measure, d_in, d_out)

    @staticmethod
    def _array_space(domain, metric):
        if not isinstance(domain, MomentDatasetDomain):
            raise TypeError("Estimator fitting requires a bounded moment row domain")
        return _space(domain, metric)

    def _array_measurement(self, source, measure, distance, allowance):
        budget = privacy_budget(measure, allowance)
        domain = source.domain
        distance = input_distance(domain, source.metric, distance)
        bounded, preprocessing, offsets = self._bounded_space(source)
        fit_space = source
        if preprocessing is not None:
            fit_space = preprocessing._output_space
            fit_space._declared_domain = bounded
        plan = self._fit_plan(fit_space)

        def make(scale):
            measurement = plan.make_measurement(scale=scale)
            if preprocessing is not None:
                measurement = preprocessing >> measurement
            return measurement

        measurement = calibrate(make, distance, budget)
        return _with_domain(record_budget_certificate(measurement, budget).postprocess(
            lambda states: _restore_response_units(states[0], offsets)), domain)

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
        measurement = model._make_direct_measurement(domain, metric, measure, distance, budget)
        state = _checked_fit(measurement, model._records(X, y, domain), distance, budget)
        self._ingest_release(state)
        return self

    def _make_direct_measurement(self, domain, metric, measure, distance, budget):
        return self.make_measurement(domain, metric, measure, distance, budget)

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

    def _make_direct_measurement(self, domain, metric, measure, distance, budget):
        source = _moment_batch_space(self._array_space(domain, metric))
        return self._array_measurement(source, measure, distance, budget)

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

    def _bounded_space(self, domain, metric=None):
        source = _space(domain, metric)
        domain = source.domain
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
        target = _space(bounded, source.metric)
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

    def _fit_plan(self, domain, metric=None):
        return _compile_fit(_space(domain, metric), None, models=[self], response=1 if self._requires_y else None)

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


def _lag_ref(name):
    if name.startswith('lag('):
        field, horizon = name[4:-1].split(', ')
        return field, int(horizon)
    return name, 0


def _parse_formula(formula):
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
    random = []
    iv = None
    offset = None

    def numeric(node):
        match node:
            case ast.Name(id=name):
                return name
            case ast.Call(func=ast.Name(id='lag'), args=[ast.Name(id=name), ast.Constant(value=k)], keywords=[]):
                if type(k) is int and k > 0:
                    return f'lag({name}, {k})'
        raise ValueError('Expected a numeric column or lag(column, positive integer)')

    def product(node):
        match node:
            case ast.Name() | ast.Call(func=ast.Name(id='lag')):
                return (numeric(node),)
            case ast.Call(func=ast.Name(id="factor"), args=[column], keywords=[]):
                return ((numeric(column),),)
            case ast.BinOp(left=a, op=ast.MatMult(), right=b):
                return (*product(a), *product(b))
            case _:
                raise ValueError("Expected a column, factor(column), or an explicit product")

    def star_terms(node):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mult):
            left, right = star_terms(node.left), star_terms(node.right)
            return [*left, *right, *(a + b for a in left for b in right)]
        return [product(node)]

    def random_block(design, group):
        keys = product(group)
        names = []
        include_intercept = True

        def add(node):
            nonlocal include_intercept
            match node:
                case ast.Constant(value=n) if type(n) is int and n in (0, 1):
                    include_intercept = bool(n)
                case ast.BinOp(left=a, op=ast.Add(), right=b):
                    add(a)
                    add(b)
                case ast.BinOp(left=a, op=ast.Sub(), right=ast.Constant(value=1)):
                    add(a)
                    include_intercept = False
                case _:
                    names.extend(star_terms(node))

        add(design)
        if not all(isinstance(v, str) for v in keys) or len(set(keys)) != len(keys):
            raise ValueError("Expected grouping column names without repetition")
        if any(not isinstance(v, str) or _lag_ref(v)[1] for term in names for v in term):
            raise ValueError("Expected numeric random terms")
        axes = (((),) if include_intercept else ()) + tuple(names)
        if not axes:
            raise ValueError("Expected a nonempty random block")
        random.append((keys, axes))

    def add_terms(node):
        nonlocal intercept, iv, offset
        match node:
            case ast.Call(func=ast.Name(id="offset"), args=[ast.Name(id=name)], keywords=[]):
                if offset is not None:
                    raise ValueError("Expected one offset column")
                offset = name
            case ast.BinOp(left=a, op=ast.BitOr(), right=b):
                random_block(a, b)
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
            case ast.Call(func=ast.Name(id="iv"), args=[endogenous, instruments], keywords=[]):
                if iv is not None:
                    raise ValueError("Expected one IV term")
                def collect(item):
                    match item:
                        case ast.BinOp(left=a, op=ast.Add(), right=b):
                            return collect(a) + collect(b)
                        case _:
                            return [numeric(item)]
                iv = (collect(endogenous), collect(instruments))
            case _:
                terms.append(product(node))

    add_terms(right)
    if iv is not None:
        endogenous, instruments = iv
        names = [item if isinstance(item, str) else item[0] for term in terms for item in term]
        roles = (*responses, *endogenous, *instruments)
        if (len(responses) != 1 or random or len(set(roles)) != len(roles) or
                any(name in names for name in (*endogenous, *instruments))):
            raise ValueError("IV roles must be distinct numeric columns")
        if len(instruments) < len(endogenous):
            raise ValueError("IV needs at least as many instruments as endogenous columns")
    if offset is not None and (len(responses) != 1 or iv is not None or random):
        raise ValueError("An offset requires an ordinary single-response least-squares fit")
    return (responses, terms, intercept, tuple(random), offset), iv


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


def _schema_fields_value(fields):
    return _moment_list(_pair(_encode(_Code.NAT_LIST, shape), _encode(_Code.RADIUS, radius))
                        for shape, radius in fields)


def _schema_factors_value(factors):
    shape, labels = factors
    if shape == [7]:
        return _pair(_encode(_Code.NAT_LIST, shape), _moment_list(_factor_wire_value(*f) for f in labels))
    return _factor_wire_value(shape, labels)


def _schema_clip_value(clip):
    radius, (center, scale) = clip
    return _design_clip_value({"radius": radius, "center": center, "scale": scale})


def _row_map_schema_value(schema):
    header, (fields, (clip, factors)) = schema
    zero = _encode(_Code.NAT, 0)
    if header[2]:
        terms, config = clip
        clip = _pair(_moment_list(_encode(_Code.NAT_LIST, term) for term in terms), _schema_clip_value(config))
    else:
        clip = zero
    factors = _schema_factors_value(factors) if header[3] else zero
    return _pair(_encode(_Code.NAT_LIST, header), _pair(_schema_fields_value(fields), _pair(clip, factors)))


def _linear_schema_value(schema):
    header, payload = schema
    tag = _encode(_Code.NAT_LIST, header)
    if header[0] == 6:
        if len(header) > 1 and header != [6, 4]:
            source, layouts = payload
            source_value = _row_map_schema_value(source) if header == [6, 3] else _linear_schema_value(source)
            return _pair(tag, _pair(source_value, _moment_list(_linear_schema_value(layout) for layout in layouts)))
        return _pair(tag, _moment_list(_linear_schema_value(layout) for layout in payload))
    if header[0] == 15:
        (person, columns), source = payload
        names = _pair(_encode(_Code.NAT_LIST, person),
                      _moment_list(_encode(_Code.NAT_LIST, name) for name in columns))
        return _pair(tag, _pair(names, _linear_schema_value(source)))
    if header[0] == 4:
        source, factors = payload
        return _pair(tag, _pair(_linear_schema_value(source), _schema_factors_value(factors)))
    if header[0] == 3:
        source, clip = payload
        return _pair(tag, _pair(_linear_schema_value(source), _schema_clip_value(clip)))
    fields_value = _schema_fields_value(payload if header[0] == 1 else payload[0])
    if header[0] == 1:
        return _pair(tag, fields_value)
    return _pair(tag, _pair(fields_value, _linear_design_value(payload[1])))


def _linear_state(value, design, names, factor, field_count, domain_columns, offset=None):
    schema, value = value
    flags, (responses, terms) = design
    response_refs = tuple(zip(responses[::2], responses[1::2]))
    predictors = tuple(tuple(zip(term[::2], term[1::2])) for term in terms)
    labels = dict(names)
    columns = None
    if factor is not None:
        factor, columns = factor
        for slot, f in enumerate(_factor_columns(factor)):
            name = columns[f.column]
            labels.update(((field_count+slot, j), f"factor({name})[{level}]") for j, level in enumerate(f.levels))

    def label(ref):
        return labels.get(ref, f"x{ref[0]}[{ref[1]}]")

    features = tuple(":".join(map(label, term)) for term in predictors)
    rank, (intercept, coefficients) = value
    return LinearState(tuple(intercept), tuple(map(tuple, coefficients)), rank, features,
                       tuple(map(label, response_refs)), predictors, names, bool(flags[0]), factor, columns, field_count,
                       _schema=schema, _domain_columns=domain_columns,
                       _offset=None if offset is None else offset[0],
                       _offset_ref=None if offset is None else offset[1])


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
    _panel_effect: str | None = None
    _offset: str | None = None
    _offset_ref: tuple | None = None
    fixed_status: tuple = ()
    temporal_slots: int | None = None
    temporal_offsets: tuple = ()
    temporal_diagnostics: tuple | None = None
    _temporal_person: str | None = None
    _mixed_diagnostics: tuple | None = field(default=None, repr=False, compare=False)

    @property
    def named_coefficients(self):
        """One mapping of coefficient names to values per response."""
        names = ("(Intercept)", *self.feature_names_) if self._intercept else self.feature_names_
        return {y: dict(zip(names, (a, *b) if self._intercept else b, strict=True))
                for y, a, b in zip(self.response_names_, self.intercept_, self.coef_, strict=True)}

    def predict(self, X):
        """Predict on public rows, as named mappings or original bounded field layout."""
        if self.temporal_slots is not None:
            raise ValueError('Use predict_temporal with explicit targets and public history')
        if self._panel_effect == "within":
            raise ValueError("A within fit predicts changes, not levels; use predict_change")
        if self._panel_effect == "between":
            raise ValueError("Use predict_group_means with means of the expanded design columns")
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

        offsets = None
        if self._offset is not None:
            X = list(X)
            if any(not isinstance(row, Mapping) for row in X):
                raise ValueError("Offset predictions require named public rows")
            offsets = [float(row[self._offset]) for row in X]
            if not all(map(math.isfinite, offsets)):
                raise ValueError("Expected finite prediction offsets")
        state = self._native_state()
        terms = _prediction_terms(self._terms, factor)
        data = _moment_list(_moment_vectors(fields(row)) for row in X)
        predictions = _decode(_Value(_call("apply_linear_fit", state._h, terms._h, data._h)))
        if offsets is not None:
            return [row[0] + o for row, o in zip(predictions, offsets, strict=True)]
        return [row[0] for row in predictions] if len(self.response_names_) == 1 else predictions

    def predict_temporal(self, targets, history, *, recursive=False):
        """Predict from public (slot, fields) pairs for one trajectory per call.

        Person IDs may be omitted. If supplied under the fitted person column,
        they must be nonmissing and agree across targets and history.
        """
        if self.temporal_slots is None:
            raise ValueError('Expected a temporal state')
        return _predict_temporal(self, targets, history, recursive)

    def predict_change(self, rows, reference):
        """Predict paired changes using differences of expanded design rows."""
        if self._panel_effect != "within":
            raise ValueError("Expected a within-person fit")
        model = replace(self, _panel_effect=None)
        return [y - ref for y, ref in zip(model.predict(rows), model.predict(reference), strict=True)]

    def predict_group_means(self, design_means):
        """Predict size-weighted between-person levels from expanded design means."""
        if self._panel_effect != "between":
            raise ValueError("Expected a between-person fit")
        state = self._native_state()
        terms = _linear_terms_value((((0,j),) for j in range(len(self._terms))))
        rows = _moment_list(_moment_vectors([row]) for row in design_means)
        return [row[0] for row in _decode(_Value(_call("apply_linear_fit", state._h, terms._h, rows._h)))]

    def _inference_args(self, method, domain):
        if (method != "predict" or self.temporal_slots is not None or self._offset is not None or self._panel_effect in ("within", "between")
                or isinstance(self.variance_components, MixedVarianceComponents)):
            raise ValueError("This fit does not support certified rowwise level prediction")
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
        """Logical coordinates in release order; NaN marks an out-of-range statistic."""
        return tuple(self._payload[1])

    @property
    def coordinate_system(self):
        """Feature blocks use the mapped training coordinates for a clipped design."""
        schema = self._payload[0]
        if schema[0][0] == 15:
            schema = schema[1][1]
        if schema[0] == [6, 4]:
            return "blockwise"
        if schema[0] == [6, 3]:
            return "mapped" if schema[1][0][0][2] else "original"
        if schema[0][0] == 4:
            schema = schema[1][0]
        return "mapped" if schema[0][0] == 3 else "original"

    def _value(self):
        schema, stats = self._payload
        return _pair(_linear_schema_value(schema), _encode(_Code.F64_ARRAY, stats))

    def panel_moments(self, effect):
        """Return a panel statistic vector and its composed sparse decoder."""
        if effect not in _PANEL_EFFECTS:
            raise ValueError("Expected pooled, within, or between")
        raw = self._value()
        value = _Value(_call("grouped_panel_moments", raw._h, _PANEL_EFFECTS.index(effect)))
        return self._statistic_view(value)

    def offset_moments(self, state):
        """Return the fitted offset equation's y-minus-offset statistics and decoder."""
        if state._offset is None or state._domain_columns != self._plan._linear_release[4]:
            raise ValueError("Expected a compatible offset fit")
        raw = self._value()
        schema = _linear_schema_value(state._schema)
        ref = _encode(_Code.NAT_LIST, state._offset_ref)
        return self._statistic_view(_Value(_call("linear_offset_moments", raw._h, schema._h, ref._h)))

    def _statistic_view(self, value):
        stats, rows = _decode(value)
        noise = self.noise
        if noise is not None:
            def compose(row):
                combined = {}
                for i, (negative, q) in row:
                    for j, weight in noise.view.rows[i]:
                        combined[j] = combined.get(j, 0) + (-q if negative else q) * weight
                return tuple(sorted((j, w) for j, w in combined.items() if w))
            noise = noise._with_rows(map(compose, rows))
        return tuple(stats), noise

    def residual_crossproducts(self, state):
        """Evaluate residual cross-products for a state with the same design and named domain."""
        if state._domain_columns != self._plan._linear_release[4]:
            raise ValueError("Fitted state has an incompatible design for these moments")
        if state._offset is not None or state._panel_effect is not None:
            fitted = _pair(_linear_schema_value(state._schema), state._native_state())
            raw = self._value()
            ref = _encode(_Code.NAT_LIST, state._offset_ref or ())
            panel = 0 if state._panel_effect is None else 1 + _PANEL_EFFECTS.index(state._panel_effect)
            residual = _decode(_Value(_call("linear_fit_diagnostics", raw._h, fitted._h, ref._h, panel)))[1]
            if residual is None:
                raise ValueError("Residual cross-products require the response Gram")
            return tuple(map(tuple, residual))
        if self.summary.response_gram is None:
            raise ValueError("Residual cross-products require the response Gram")
        if state._schema is None:
            raise ValueError("Fitted state has no design identity; refit it from tagged moments")
        raw = self._value()
        fitted = _pair(_linear_schema_value(state._schema), state._native_state())
        value = _Value(_call("fit_residual_crossproducts", raw._h, fitted._h))
        result = _decode(value)
        if result is None:
            raise ValueError("Fitted state has an incompatible design for these moments")
        return tuple(map(tuple, result))

    def fit(self, *penalties):
        """Refit at sum-of-squares penalties using the same release.

        In a penalty path, an unavailable result is None in its own slot.
        """
        return self._plan._refit_linear(self, penalties)


_PANEL_EFFECTS = ("pooled", "within", "between")


def _panel_options(panel):
    if panel is None:
        return ()
    options = (panel,) if isinstance(panel, str) else tuple(panel)
    ordered = tuple(effect for effect in _PANEL_EFFECTS if effect in options)
    if not ordered or len(options) != len(ordered):
        raise ValueError("Select distinct pooled, within or between panel effects")
    return ordered


@dataclass(frozen=True)
class _GroupedLinearPlan(FitPlan):
    _alpha: float = 0.
    _panel: tuple = ()

    def _states(self, values):
        return _linear_path_states(values, self._linear_release, self._panel, grouped=True)

    _fit_kind = "linear"

    def _measurement_specification(self):
        return _encode(_Code.F64_ARRAY, [self._alpha])

    def _measurement_states(self, value):
        return (None,) * (len(self._panel) or 1) if value is None else self._states(value)

    def fit_from_moments(self, release):
        return self._refit_linear(release, (self._alpha,))

    def _refit_linear(self, release, penalties):
        if not isinstance(release, ReleasedLinearMoments):
            raise TypeError("Expected tagged released linear moments")
        self._check_linear_names(release)
        return self._states(_refit_linear_values(self._release_schema(), release._value(), penalties))


def _linear_path_states(values, adapter, panel=(), *, grouped=False):
    def state(value, effect=None):
        if value is None:
            return None
        checked = _fit_adapter(value[0][1][1], adapter[1:]) if grouped else adapter
        fitted = _linear_state(value, *checked)
        return fitted if effect is None else replace(
            fitted, _panel_effect=effect, _intercept=fitted._intercept and effect != "within")
    if panel:
        return tuple(state(value, effect) for value, effect in zip(values, panel, strict=True))
    return tuple(map(state, values))


def _refit_linear_values(schema, moments, penalties):
    alphas = _encode(_Code.F64_ARRAY, penalties)
    return _read_retained_fit(moments, schema, data=alphas, mode=0)


@dataclass(frozen=True)
class _LinearProjection:
    schema: _Value
    _linear_release: tuple
    panel: tuple = ()
    grouped: bool = False

    def _refit_linear(self, release, penalties):
        values = _refit_linear_values(self.schema, release._value(), penalties)
        return _linear_path_states(values, self._linear_release, self.panel, grouped=self.grouped)


def _grouped_linear_spec(model, domain, panel):
    if model.person is None:
        raise ValueError("Declare the protected person column to use a grouped domain")
    if model.design_clip is not None or model.penalty_matrix is not None:
        raise ValueError("Design clipping and matrix penalties require ordinary row fits")
    if panel and model.alpha != 0:
        raise ValueError("Panel fits require unpenalized OLS")
    rows = domain.row_domain
    if model.person in (rows.columns or ()) or (model.columns is not None and model.person in model.columns):
        raise ValueError("The protected person column cannot be a design field")
    flags, responses, terms, labels, alpha, factor, _ = model._design(rows, grouped=True)
    flags = (*flags, 1) if model.response_gram else flags
    design = _linear_design_value((flags, (responses, terms)))
    if factor is not None:
        design = _pair(design, _factor_value(factor))
    columns = rows.columns or tuple(model.columns or ())
    names = _pair(_encode(_Code.NAT_LIST, model.person.encode()),
                  _moment_list(_encode(_Code.NAT_LIST, name.encode()) for name in columns))
    mode = _encode(_Code.NAT, sum(1 << _PANEL_EFFECTS.index(effect) for effect in panel))
    spec = _pair(mode, names)
    factor_labels = None if factor is None else (factor, rows.columns)
    return design, spec, alpha, factor, (tuple(labels.items()), factor_labels, len(rows.fields), rows.columns)


def _grouped_linear_plan(model, input_domain, metric, panel):
    space = _fit_space(input_domain, metric)
    domain = space.domain
    design, spec, alpha, factor, labels = _grouped_linear_spec(model, domain, panel)
    if not isinstance(input_domain, Space):
        space = _moment_batch_space(space, factors=tuple(f.column for f in _factor_columns(factor)))
    wire = _pair(_encode(_Code.NAT, int(domain.shared_inner)), spec)
    tx = _with_domain(Transformation(_call("make_grouped_linear_layout", space._h, design._h, wire._h)), domain)
    return _GroupedLinearPlan(tx, tx, spec, (), (None, *labels),
                              _alpha=alpha, _panel=panel)


@dataclass(frozen=True)
class MixedVarianceComponents:
    """Experimental constrained method-of-moments covariance estimates."""
    status: str
    rank: int | None
    condition: float | None
    noise_ratio: float | None
    blocks: dict | None = None
    residual: float | None = None
    lag_one: float | None = None

    @property
    def correlations(self):
        if self.blocks is None:
            return None
        return {group: {(a,b): value / math.sqrt(cov[a,a]) / math.sqrt(cov[b,b])
                        for (a,b), value in cov.items() if a != b and cov[a,a] > 0 and cov[b,b] > 0}
                for group, cov in self.blocks.items()}


@dataclass(frozen=True)
class _PhysicalFitRelease:
    _plan: object
    _source: object
    noise: FitMomentNoise

    @property
    def _draw(self):
        return self.noise._draw

    def _with_decoder(self, target, rows):
        return replace(self, _plan=target, noise=self.noise._with_rows(_sparse_decoder(rows)))


class _PhysicalFitPlan(FitPlan):
    """Plans that read their checked decoder against the retained draw."""

    def _measurement_specification(self):
        return None

    def _released_with_noise(self, _cache, noise):
        return self._release_type(self, self, noise)

    def _retained_space(self):
        return None

    def _read_retained(self, release, *, mode=None, penalties=None):
        draw = None if mode is None else _encode(_Code.F64_ARRAY, release._draw)
        if penalties is not None:
            draw = _pair(draw, _encode(_Code.F64_ARRAY, penalties))
        return _read_retained_fit(release._plan._retained_tag, self._retained_tag,
                                  kind=self._retained_kind, source=release._source._bound,
                                  space=self._retained_space(), data=draw, scale=release.noise.scale, mode=mode)

    def _project_retained(self, release):
        return release._with_decoder(self, self._read_retained(release))

    project_moments = _project_retained


@dataclass(frozen=True)
class ReleasedMixedMoments(_PhysicalFitRelease):
    """The physical draw and its original checked covariance decoder."""

    @property
    def statistics(self):
        return self._draw

    def _panel(self, effects, *, fit):
        source = self._plan
        if source._specifications is not source._root_spec:
            raise ValueError("Select panel effects from the original mixed release")
        physical = _encode(_Code.F64_ARRAY, self.noise._draw)
        mask = sum(1 << _PANEL_EFFECTS.index(e) for e in effects)
        if fit:
            root = source._retained_tag
            panels = _read_retained_fit(root, root, kind=4, source=source._bound, data=physical, mode=mask)
            return source._panel_states(panels, effects)
        value = _Value(_call("mixed_panel_projection", source._bound._h, physical._h, mask))
        payload, rows = _decode(value)
        plan = source._panel_plan(effects)
        return ReleasedLinearMoments(payload, plan, self.noise._with_rows(_sparse_decoder(rows)))

    def panel_moments(self, effect):
        """Select a covered panel statistic view on the original physical draw."""
        if effect not in _PANEL_EFFECTS:
            raise ValueError("Expected pooled, within, or between")
        return self._panel((effect,), fit=False).panel_moments(effect)


@dataclass(frozen=True)
class _MixedFitPlan(_PhysicalFitPlan):
    _fit_kind = "mixed"
    _retained_kind = 2
    _release_type = ReleasedMixedMoments
    _groups: tuple = ()
    _blocks: tuple = ()
    _lag: bool = False
    _root_spec: object = None
    _panel: tuple = ()
    _fixed_labels: tuple = ()
    _raw_panel_labels: tuple | None = None
    _projected_keys: bool = False
    _window: tuple | None = None
    _person: str | None = None

    @property
    def _equation_names(self):
        return ("mixed", *self._panel) if self._panel else ()

    def _panel_plan(self, effects):
        labels = self._raw_panel_labels or self._fixed_labels
        return _GroupedLinearPlan(self.transformation, self._bound, self._specifications,
                                  (), (None, *labels), _panel=effects)

    def _panel_states(self, panels, effects):
        return self._panel_plan(effects)._measurement_states(panels)

    def _measurement_states(self, result):
        if not self._panel:
            return self._states(result)
        covariance, panels = result
        return (*self._states(covariance), *self._panel_states(panels, self._panel))

    def _states(self, result):
        if result is None:
            return (None,)
        fixed, (status, rank, condition, noise_ratio, parameters, invalid_mass, fixed_rank, diagnostics) = result
        fixed_status = tuple(name for name, flag in (("invalid_mass", invalid_mass), ("fixed_rank", fixed_rank)) if flag)
        blocks = residual = lag = None
        if parameters is not None:
            blocks = {}
            coefficients = iter(parameters)
            for label, names in self._blocks:
                cov = {}
                for i, left in enumerate(names):
                    for right in names[i:]:
                        cov[left, right] = next(coefficients)
                blocks[label] = cov
            residual = next(coefficients)
            lag = next(coefficients) if self._lag else None
        names = ("fixed_rank", "component_rank", "nonconvergence", "boundary", "interior", "noise_dominated",
                 "unavailable_counts", "invalid_mass")
        variance = MixedVarianceComponents(names[status], rank, condition, noise_ratio, blocks, residual, lag)
        tag = fixed[0]
        names, factor, width, columns = self._fixed_labels
        adapter = _fit_adapter(tag, (names, factor if tag[0][0] == 4 else None, width, columns))
        state = replace(_linear_state(fixed, *adapter), fixed_status=fixed_status, _mixed_diagnostics=diagnostics,
                        variance_components=variance if self._blocks or self._lag else None)
        if self._window is not None:
            state = replace(state, temporal_slots=self.transformation.input_domain.slots,
                            _temporal_person=self._person, temporal_offsets=(0, *self._window[0]))
        return (state,)

    @property
    def _retained_tag(self):
        return self._specifications

    def moments_from_release(self, physical, *, scale=None):
        if self._specifications is not self._root_spec:
            raise ValueError("Import a physical draw using the original mixed plan")
        return super().moments_from_release(physical, scale=scale)

    def _require_workload(self):
        if self._specifications is not self._root_spec:
            raise ValueError("A retained projection does not define a new measurement")
        super()._require_workload()

    def _target(self, release):
        if not isinstance(release, ReleasedMixedMoments):
            raise ValueError("Expected retained mixed moments")
        source = release._plan
        if source._bound is self._bound:
            return self
        domain, metric = self.transformation.input_domain, self.transformation.input_metric
        if (domain != source.transformation.input_domain or metric != source.transformation.input_metric
                or any(self._parameters[k] != source._parameters[k] for k in ("person", "time", "slots"))):
            raise ValueError("Incompatible grouped domain, protected person or time roles")
        model = LinearModel(**self._parameters)
        return _mixed_fit_plan(model, domain, metric, model._random_blocks(), source)

    def fit_from_moments(self, release):
        target = self._target(release)
        source = release._plan
        if self._panel:
            # Numeric design and visibility are checked by boundMixedConsumers?.
            if (self._fixed_labels != source._fixed_labels or
                    self._raw_panel_labels != source._raw_panel_labels):
                raise ValueError("Panel refits must preserve the original fixed design labels")
            target = replace(target, _panel=self._panel)
        mask = sum(1 << _PANEL_EFFECTS.index(e) for e in self._panel)
        return target._measurement_states(target._read_retained(release, mode=mask))

    def project_moments(self, release):
        target = self._target(release)
        if self._panel:
            if target is not self or release._plan._specifications is not self._root_spec:
                raise ValueError("Select panel statistics from the original mixed release")
            return release
        return target._project_retained(release)


def _mixed_key_columns(groups, time, time_key):
    names = list(dict.fromkeys(n for group in groups for n in group))
    if time is not None:
        names.extend([None] * max(0, time_key - len(names)))
        names.insert(time_key, time)
    return names


def _window_coordinates(names, aliases, fields):
    coords = {}
    for name in sorted(names):
        field, h = _lag_ref(name)
        if field not in aliases:
            raise ValueError(f'Unknown temporal column: {field!r}')
        i, j = aliases[field]
        if not 0 <= i < len(fields) or not 0 <= j < fields[i][0]:
            raise ValueError(f'Invalid bounded numeric component: {field!r}')
        coords[name] = i, j, h
    return coords


def _window_row_domain(source, refs, aliases, factors):
    flat = moments_domain([source.fields[i] for i, _ in refs], max_rows=source.max_rows, fixed=False)
    columns = tuple(next((name for name, ref in aliases.items() if ref == (k,0)), '') for k in range(len(refs)))
    local = tuple(replace(factors[i], column=k, name=columns[k]) for k, (i, _) in enumerate(refs) if i in factors)
    return replace(flat, columns=columns, factor=local[0] if len(local) == 1 else local) if local else flat


def _uses_lag(terms):
    return any(_lag_ref(name if isinstance(name, str) else name[0])[1] for term in terms for name in term)


def _mixed_fit_plan(model, input_domain, metric, blocks, source=None, *, physical_gains=None, batch_roles=None):
    space = _fit_space(input_domain, metric)
    domain = space.domain
    rows = domain.row_domain
    _, raw_refs = model._column_refs(rows)
    window = header = None
    source_factors = ()
    windowed = model.time is not None and model.residual_covariance is None
    if windowed:
        if model.schema is not None and rows.factor != model._default_domain(None).row_domain.factor:
            raise ValueError('The estimator and domain factor schemas disagree')
        parsed, iv = _parse_formula(model.formula)
        ys, terms, _, _, offset = parsed
        random_terms = tuple(term for _, axes in blocks for term in axes)
        if (iv is not None or offset is not None or _uses_lag(random_terms) or any(_lag_ref(y)[1] for y in ys)):
            raise ValueError('Lagged covariance requires current responses and current numeric random terms')
        names = set(ys).union(n if isinstance(n, str) else n[0] for t in (*terms, *random_terms) for n in t)
        coords = _window_coordinates(names, raw_refs, rows.fields)
        factors = {f.column: f for f in _factor_columns(rows.factor)}
        hs = tuple(sorted({h for _, _, h in coords.values() if h}))
        fields = tuple(sorted({(i, h) for i, _, h in coords.values()}))
        window = hs, fields
        header = _pair(_encode(_Code.NAT_LIST, hs), _linear_term_value(fields))
        local = {ref: k for k, ref in enumerate(fields)}
        aliases = {n: (local[i,h], j) for n, (i,j,h) in coords.items()}
        rows = _window_row_domain(rows, fields, aliases, factors)
        source_factors = tuple(i for i in factors if any(j == i for j, _ in fields))
        design_model = model.__sklearn_clone__()
        design_model.columns, design_model.schema = aliases, None
        design = design_model._design(rows, grouped=True)
        columns, refs = design_model._column_refs(rows)
    else:
        design = model._design(rows, grouped=True)
        columns, refs = model._column_refs(rows)
    flags, responses, terms, labels, _, factor, _ = design
    if (not domain.shared_inner or model.weight is not None or model.alpha != 0
            or model.design_clip is not None or model.penalty_matrix is not None or len(responses) != 2):
        raise ValueError("Composed covariance requires shared-key protected people and one unweighted OLS response")
    blocked = {name for name in (model.person, model.time) if name is not None}
    pairs = tuple(tuple(sorted(keys)) for keys, _ in blocks)
    groups = tuple(sorted(set(pairs) - {(model.person,)}))
    if (any(blocked.intersection(keys) for keys in groups)
            or any(name in domain.row_domain.columns or name in raw_refs for name in blocked.union(*groups))):
        raise ValueError("Grouping and time roles must be distinct from design fields")
    if source is None and ((domain.time_key is None) != (model.time is None) or domain.slots != model.slots):
        raise ValueError("The grouped domain must match the declared time axis and slot count")
    if source is not None:
        if not set(groups).issubset(source._groups) or dict(source._fixed_labels[0]) != labels:
            raise ValueError("The mixed release does not cover these named grouping or design roles")
        groups = source._groups
    projected = (source._projected_keys if source is not None else
                 not isinstance(input_domain, Space) and batch_roles is None)
    value = _linear_design_value((flags, (responses, terms)))
    if factor is not None:
        value = _pair(value, _factor_value(factor))
    native_blocks, label_blocks = [], []
    for (keys, axes), group in zip(blocks, pairs, strict=True):
        for term in axes:
            for name in term:
                if name not in refs:
                    raise ValueError(f"Unknown public random term {name!r}")
                i, j = refs[name]
                if (not 0 <= i < len(rows.fields) or not 0 <= j < rows.fields[i][0] or
                        (rows.fields[i][0] != 1 and not isinstance(columns[name], (tuple, list))) or
                        any(f.column == i for f in _factor_columns(rows.factor))):
                    raise ValueError(f"Expected an unambiguous bounded numeric random term, got {name!r}")
        j = 0 if group == (model.person,) else groups.index(group)
        slot = 0 if group == (model.person,) else j + 1
        native_blocks.append(_pair(_encode(_Code.NAT, slot), _linear_terms_value(tuple(refs[n] for n in t) for t in axes)))
        names = tuple(":".join(term) if term else "(Intercept)" for term in axes)
        label = ":".join(keys)
        if pairs.count(group) > 1:
            label += "[" + ",".join(names) + "]"
        label_blocks.append((label, names))
    desc = _moment_list(native_blocks)
    lag = model.residual_covariance == 'lag_one'
    if source is not None:
        specs = _moment_list([value, desc, _encode(_Code.BOOL, lag)] + ([] if header is None else [header]))
        return replace(source, _specifications=specs, _blocks=tuple(label_blocks), _lag=lag, _panel=())
    panel = _panel_options(model.panel)
    panel_request = panel_labels = None
    if model.panel_formula is not None:
        parsed, iv = _parse_formula(model.panel_formula)
        if (not windowed or not panel or parsed[3] or iv is not None or parsed[4] is not None
                or _uses_lag(parsed[1]) or any(_lag_ref(y)[1] for y in parsed[0])):
            raise ValueError('panel_formula needs raw unweighted OLS alongside windowed covariance')
        panel_model = LinearModel(model.panel_formula, columns=raw_refs, person=model.person,
                                  response_gram=model.response_gram)
        design, settings, _, panel_factor, panel_labels = _grouped_linear_spec(
            panel_model, domain, panel)
        panel_request = _pair(design, settings)
        source_factors = tuple(sorted(set(source_factors).union(f.column for f in _factor_columns(panel_factor))))
    if projected:
        names = _mixed_key_columns(groups, model.time, domain.time_key)
        batch_roles = tuple(int(n is not None and n == model.time) for n in names)
        key_slots = [[names.index(n) for n in group] for group in groups]
    else:
        # The logical oracle and explicit batch adapters supply one lane per group.
        time = domain.time_key
        key_slots = [[j + int(time is not None and j >= time)] for j in range(len(groups))]
    request = [desc, _moment_list(_encode(_Code.NAT_LIST, lanes) for lanes in key_slots)]
    if header is not None:
        request.append(header)
    if panel_request is not None:
        request.append(panel_request)
    if batch_roles is not None:
        lanes = source_factors if windowed else tuple(f.column for f in _factor_columns(factor))
        space = _moment_batch_space(space, batch_roles, factors=lanes if projected else ())
    allocation = (_encode(_Code.FLOAT, float(model.pooled_gain)) if physical_gains is None else
                  _encode(_Code.F64_ARRAY, physical_gains))
    mode = int(lag) + (0 if panel_request is not None else sum(2 << _PANEL_EFFECTS.index(e) for e in panel))
    spec = _moment_list(request)
    tx = _with_domain(Transformation(_call("make_mixed_fit_layout", space._h, value._h, spec._h,
                                          allocation._h, mode)), domain)
    labels = (tuple(labels.items()), None if factor is None else (factor, rows.columns), len(rows.fields), rows.columns)
    root = _encode(_Code.NAT, 0)
    return _MixedFitPlan(tx, tx, root, (), None, _groups=groups, _blocks=tuple(label_blocks), _lag=lag,
                         _root_spec=root, _panel=panel, _fixed_labels=labels, _raw_panel_labels=panel_labels,
                         _projected_keys=projected, _window=window, _person=model.person)


def _predict_temporal(state, targets, history, recursive):
    people = set()

    def record(pair):
        t, fields = pair
        t = index(t)
        if not 0 <= t < state.temporal_slots or not isinstance(fields, Mapping):
            raise ValueError('Expected an in-range integer slot and named public fields')
        if state._temporal_person in fields:
            person = fields[state._temporal_person]
            try:
                if person is None or not bool(person == person):
                    raise ValueError
                people.add(person)
            except (TypeError, ValueError) as err:
                raise ValueError('Expected a nonmissing hashable public person identifier') from err
            if len(people) > 1:
                raise ValueError('Temporal prediction requires a single person per call')
        return t, fields

    targets = list(map(record, targets))
    seen = {}
    for t, fields in map(record, history):
        seen[t] = None if t in seen else fields
    labels = dict(state._labels)
    factors = _factor_columns(state._factor)
    categorical = {state._columns[f.column] for f in factors}
    used = {labels[ref] for term in state._terms for ref in term if ref[0] < state._field_count} | categorical
    if state._offset is not None:
        used.add(state._offset)
    refs = {label: _lag_ref(label) for label in sorted(used)}
    order = sorted(range(len(targets)), key=lambda i: targets[i][0]) if recursive else range(len(targets))
    if recursive:
        if len({t for t, _ in targets}) != len(targets) or any(_lag_ref(y)[1] for y in state.response_names_):
            raise ValueError('Recursive forecasts need distinct slots and current-slot response equations')
        for t, _ in targets:
            seen.pop(t, None)
        if targets:
            first = targets[order[0]][0]
            for t, fields in seen.items():
                if t >= first and fields is not None:
                    seen[t] = {k: v for k, v in fields.items() if k not in state.response_names_}
    out = [None]*len(targets)
    evaluator = replace(state, temporal_slots=None)
    for i in order:
        t, fields = targets[i]
        row = {}
        reason = None
        for label, (name, h) in refs.items():
            source = fields if not h else seen.get(t-h, ())
            if source is None:
                reason = f'ambiguous history at slot {t-h}'
            elif name not in source:
                reason = f'missing {name} at slot {t-h}'
            elif label not in categorical and not math.isfinite(float(source[name])):
                reason = f'nonfinite {name} at slot {t-h}'
            else:
                row[label] = source[name]
                continue
            break
        prediction = None if reason is not None else evaluator.predict([row])[0]
        out[i] = {'value': prediction, 'reason': reason}
        if recursive:
            seen[t] = {k: v for k, v in fields.items() if k not in state.response_names_}
            if reason is None:
                values = (prediction,) if len(state.response_names_) == 1 else prediction
                seen[t].update(zip(state.response_names_, values, strict=True))
    return out


@dataclass(frozen=True)
class ReleasedTemporalMoments(_PhysicalFitRelease):
    """One tagged temporal draw; projected views retain the original noise coordinates."""

    @property
    def statistics(self):
        return tuple(self.noise.view(self.noise._draw))


@dataclass(frozen=True)
class _TemporalFitPlan(_PhysicalFitPlan):
    _fit_kind = "temporal"
    _retained_kind = 3
    _release_type = ReleasedTemporalMoments
    _order: tuple = ()
    _offsets: tuple = ()
    _roles: tuple = ()
    _logical_space: object = None
    _partitions: object = None

    def _measurement_states(self, value):
        return self._temporal_states(_completed(value))

    @property
    def _retained_tag(self):
        return self._partitions

    def _retained_space(self):
        return self._logical_space

    def _read_retained(self, release, *, mode=None, penalties=None):
        if not isinstance(release, ReleasedTemporalMoments) or self._roles != release._plan._roles:
            raise ValueError('Expected compatible protected person, time and numeric roles')
        try:
            return super()._read_retained(release, mode=mode, penalties=penalties)
        except OpenDPException as err:
            raise ValueError('The release does not cover this temporal sample and design') from err

    def fit_from_moments(self, release, *, first_stage=False):
        """Reconstruct temporal states, or the IV first stages on the same windows."""
        values = self._read_retained(release, mode=int(bool(first_stage)))
        return self._temporal_states(values)

    _refit_current = fit_from_moments

    def _fit_from_path(self, release, penalties, *, first_stage):
        path = self._read_retained(release, mode=int(bool(first_stage)), penalties=penalties)
        return tuple(map(self._temporal_states, path))

    def _temporal_states(self, groups):
        values = [value for group in groups for value in group]
        states = [None]*len(values)
        for (value, (invalid_mass, diagnostics)), position, label, offsets in zip(
                values, self._order, self._consumers, self._offsets, strict=True):
            if value is not None:
                adapter = _fit_adapter(value[0], label)
                states[position] = replace(_linear_state(value, *adapter), temporal_slots=self._roles[2],
                                           _temporal_person=self._roles[0],
                                           temporal_offsets=(0, *offsets), temporal_diagnostics=diagnostics,
                                           fixed_status=('invalid_mass',) if invalid_mass else ())
        return tuple(states)


def _temporal_fit_plan(model, input_domain, metric, *, projection=False):
    input_space = _fit_space(input_domain, metric)
    domain = input_space.domain
    if model.pooled_gain != 1 or isinstance(model.pooled_gain, bool):
        raise ValueError('pooled_gain is only available on composed covariance fits')
    if (not isinstance(domain, MomentGroupedDomain) or domain.time_key is None or domain.slots != model.slots
            or domain.row_domain.fixed or model.design_clip is not None or model.panel is not None
            or model.residual_covariance is not None):
        raise ValueError('Temporal formulas need variable-size timed person records')
    if any(v is not None for v in (model.responses, model.terms, model.intercept)):
        raise ValueError('Supply a formula or an explicit design; timed fits require a formula')
    params = model._parameter_snapshot()
    formula = params['formula']
    if not isinstance(formula, (str, Mapping)):
        raise ValueError('Timed fits require a formula')
    source = domain.row_domain
    if model.schema is not None and source.factor != model._default_domain(None).row_domain.factor:
        raise ValueError('The estimator and domain factor schemas disagree')
    factors = {f.column: f for f in _factor_columns(source.factor)}
    _, aliases = model._column_refs(source)
    if model.person in aliases or model.time in aliases:
        raise ValueError('Person and time are not numeric design fields')
    partitions = {}
    for pos, (text, alpha, gram, matrix, weight, sample) in enumerate(_configured_equations(params)):
        if sample not in (None, 'rows', 'windows'):
            raise ValueError("sample must be 'rows' or 'windows'")
        if weight is not None and (not isinstance(weight, str) or _lag_ref(weight)[1]):
            raise ValueError('Temporal weights need a named contemporaneous field')
        parsed, iv = _parse_formula(text)
        ys, terms, _, random, offset = parsed
        if random:
            raise ValueError('Temporal predictors do not support random effects')
        names = {*ys, *(ref if isinstance(ref, str) else ref[0] for term in terms for ref in term),
                 *(iv[0]+iv[1] if iv else ()),
                 *(name for name in (weight, offset) if name is not None)}
        coords = _window_coordinates(names, aliases, source.fields)
        hs = tuple(sorted({h for _, _, h in coords.values() if h}))
        raw = sample == 'rows'
        if raw and hs:
            raise ValueError("sample='rows' does not support lagged terms")
        partitions.setdefault((not raw, hs), []).append((pos, text, alpha, gram, matrix, weight, coords))
    wire, consumers, order, offsets = [], [], [], []
    for (window, hs), part in sorted(partitions.items()):
        refs = sorted({(i, h) for *_, coords in part for i, _, h in coords.values()})
        aliases_flat = {name: (refs.index((i,h)), j) for *_, coords in part for name, (i,j,h) in coords.items()}
        flat = _window_row_domain(source, refs, aliases_flat, factors)
        models = [LinearModel(text, columns={name: aliases_flat[name] for name in coords} |
                              (aliases_flat if flat.factor else {}), alpha=alpha, response_gram=gram,
                              penalty_matrix=matrix, weight=weight)
                  for _, text, alpha, gram, matrix, weight, coords in part]
        specs, labels, _, _, _ = _fit_specifications(flat, models, 0, None, None, allow_unavailable=True)
        support = _encode(_Code.NAT_LIST, hs) if window else _encode(_Code.NAT, 0)
        wire.append(_pair(_pair(support, _linear_term_value(refs)), specs))
        consumers.extend(labels)
        order.extend(row[0] for row in part)
        offsets.extend([hs]*len(part))
    logical_space = (_space(domain, input_space.metric)
                     if input_space._carrier == _Code.MOMENT_BATCH else input_space)
    partitions = _moment_list(wire)
    bound = None
    if factors:
        partitions = _pair(_factor_value(source.factor), partitions)
    if not projection:
        space = (input_space if isinstance(input_domain, Space) else
                 _moment_batch_space(input_space, (0,) * domain.time_key + (1,), factors=tuple(factors)))
        bound = _with_domain(Transformation(_call('make_temporal_fit_layout', space._h, partitions._h)), domain)
    roles = (model.person, model.time, domain.slots, tuple(sorted(aliases.items())))
    return _TemporalFitPlan(bound, bound, None, tuple(consumers), None, _parameters=params,
                            _order=tuple(order), _offsets=tuple(offsets), _roles=roles,
                            _logical_space=logical_space, _partitions=partitions)


class _LinearPrediction:
    coef_ = property(lambda self: self.state_.coef_[0] if len(self.state_.coef_) == 1 else self.state_.coef_)
    intercept_ = property(lambda self: self.state_.intercept_[0]
                          if len(self.state_.intercept_) == 1 else self.state_.intercept_)
    rank_ = property(lambda self: self.state_.rank_)
    named_coefficients = property(lambda self: self.state_.named_coefficients)

    def _inference_args(self, method, domain):
        return self.state_._inference_args(method, domain)


_UNAVAILABLE_FIT = object()


class LinearModel(_LinearPrediction, MeasurementMixin, TransformationMixin):
    """Bounded least squares or ridge with one or more numeric responses.

    Supply a numeric formula or a mapping of equation names to formulas, and a public schema mapping names to field or
    (field, component) indices, or specify the responses and product terms
    explicitly. Indices are zero-based. A sequence of column names denotes
    scalar fields in order. Weight, when supplied, must be a separate
    nonnegative scalar field. For named ordinary equations, a nested
    LinearModel inherits the outer weight by default, can select a separate
    weight field, or can set weight=False for an unweighted equation.
    Alpha is a sum-of-squares penalty.
    An optional design_clip maps the expanded predictors into a bounded
    training field using a radius and ordered public center and scale.
    Use factor(column) for named fields with public vocabularies declared
    in moments_domain. Timed equations also accept factor(lag(column, k)),
    including as IV controls and in interactions. In a timed fixed-effect
    model, an equation with sample='rows' uses every original row, including
    duplicate slots, and cannot contain lags. By default (sample='windows'),
    even a zero-lag equation uses only unique occupied slots. Named equations
    can request both samples in one calibrated release. With windowed mixed
    covariance, panel_formula specifies a lag-free unweighted OLS panel design
    on all original rows; omit it to use the covariance window sample for the
    panel effects. Multiple factors require
    an intercept and hierarchical interactions, including in the fixed
    design of composed covariance fits. The convenience bounds route
    also accepts schema, with None as the bound for each factor slot. For whole-person records,
    declare person and public max_units and max_rows_per_unit, or supply a
    grouped domain. A matching (1 | person) adds moment variance components
    to pooled OLS. Use (1 + t | id) for a correlated random block and add
    blocks with distinct axes, including crossed keys or nested key tuples.
    In data-frame fits, statistical grouping columns use exact signed
    64-bit integer IDs. The protected person identifier may also be a label.
    With time and slots, a formula such as y ~ lag(x, 1) + (1 | site)
    fits both terms on the same complete windows using one moment release.
    Grouping and random axes come from the current row. Fixed predictors
    may include public factors at current or lagged slots. This combination
    supports unweighted OLS and optional panel views of the same complete
    windows, but not residual_covariance='lag_one'. Use predict_temporal for population-mean
    predictions with public history. Experimental lag-one residual covariance
    without lagged predictors also requires time and slots.
    On a composed fit, pooled_gain is a positive public gain on the physical
    coordinates used by the pooled normal equations, before calibration.
    With composed covariance, panel requests share the draw and return
    named states for "mixed" and the requested panel effects.
    Set retain_moments to project or refit on the same draw. Grouped fits use the released positive row mass for centering, including
    after projection to a fixed-only model.
    Set response_gram to retain the block for residual cross-products.
    Use iv(d, z1 + z2) for one endogenous column and excluded instruments.
    An unavailable IV solve returns None in the named results.
    """

    def __init__(self, formula=None, *, columns=None, responses=None, terms=None,
                 intercept=None, weight=None, alpha=0., bounds=None, max_rows=None, design_clip=None, schema=None,
                 response_gram=False, retain_moments=False, person=None, max_units=None, max_rows_per_unit=None,
                 panel=None, penalty_matrix=None, time=None, slots=None, residual_covariance=None, pooled_gain=1.,
                 sample=None, panel_formula=None):
        self.panel_formula = panel_formula
        self.sample = sample
        self.pooled_gain = pooled_gain
        self.time, self.slots = time, slots
        self.residual_covariance = residual_covariance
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
        self.panel = panel
        self.penalty_matrix = penalty_matrix

    def _random_blocks(self):
        parsed = _parse_formula(self.formula)[0] if isinstance(self.formula, str) else None
        blocks = parsed[3] if parsed is not None else ()
        if (self.person is not None and (not isinstance(self.person, str) or not self.person)) or (blocks and self.person is None):
            raise ValueError("Random effects require an explicitly declared protected person")
        if self.residual_covariance not in (None, 'lag_one') or (self.residual_covariance == 'lag_one' and
                (not blocks or self.time is None or _uses_lag(parsed[1]))) or (
                blocks and self.time is not None and self.residual_covariance is None and not _uses_lag(parsed[1])):
            raise ValueError("Timed random effects require lagged predictors or residual_covariance='lag_one', not both")
        if (self.time is None) != (self.slots is None) or (self.time is not None and (
                self.person is None or not isinstance(self.time, str) or not self.time or self.time == self.person
                or isinstance(self.slots, bool) or index(self.slots) < 2)):
            raise ValueError('Timed fits require a distinct time column and at least two public slots')
        return blocks

    @staticmethod
    def _coordinate(ref):
        if isinstance(ref, (list, tuple)):
            i, j = ref
            return index(i), index(j)
        return index(ref), 0

    def _column_refs(self, domain):
        columns = self.columns
        if columns is None:
            columns = getattr(domain, "columns", ()) or (() if self.bounds is None else self.bounds)
        if self.columns is None or not isinstance(columns, Mapping):
            columns = {name: i for i, name in enumerate(columns)}
        return columns, {name: self._coordinate(ref) for name, ref in columns.items()}

    def _design(self, domain=None, *, grouped=False, parsed=None, iv=None):
        blocks = self._random_blocks() if parsed is None else parsed[3]
        if not grouped and (self.person is not None or blocks):
            raise ValueError("Use a whole-person domain with a declared protected person")
        columns, schema = self._column_refs(domain)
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
            return self._coordinate(ref)

        responses, terms, intercept = self.responses, self.terms, self.intercept
        if parsed is not None:
            if responses is not None or terms is not None or intercept is not None:
                raise ValueError("Supply a formula or an explicit design")
            responses, terms, intercept, _, _ = parsed
        elif self.formula is not None:
            if responses is not None or terms is not None or intercept is not None:
                raise ValueError("Supply a formula or an explicit design")
            parsed, iv = _parse_formula(self.formula)
            if grouped and parsed[4] is not None:
                raise ValueError("Offsets require ordinary rows")
            if iv is not None:
                raise ValueError("IV requires an ordinary row fit")
            responses, terms, intercept, _, _ = parsed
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

        if iv is not None:
            endogenous, instruments = iv
            responses = (*responses, *endogenous, *instruments)
        ys = tuple(x for ref in responses for x in numeric(ref))
        xs = tuple(tuple(x for ref in ([term] if isinstance(term, str) else term) for x in predictor(ref))
                   for term in terms)
        weight = () if self.weight is None else numeric(self.weight)
        offset = None
        if parsed is not None and parsed[4] is not None:
            name = parsed[4]
            i, j = numeric(name)
            if not 0 <= i < len(domain.fields) or not 0 <= j < domain.fields[i][0] or (
                    domain.fields[i][0] != 1 and not isinstance(columns[name], (tuple, list))):
                raise ValueError("An offset needs an unambiguous bounded numeric column reference")
            offset = (name, (i, j))
        used = tuple(f for f in factors if any(i == f.column for term in xs for i in term[::2]))
        factor = None if not used else used[0] if len(used) == 1 else used
        alpha = float(self.alpha)
        if not math.isfinite(alpha) or alpha < 0:
            raise ValueError("Alpha must be finite and nonnegative")
        labels = {}
        for name, ref in schema.items():
            labels.setdefault(ref, name)
        return (int(intercept is None or bool(intercept)), *weight), ys, xs, labels, alpha, factor, offset

    def _default_domain(self, X):
        self._random_blocks()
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
        weights = ([(e.weight if type(e) is LinearModel and e.weight is not None else self.weight)
                    for e in self.formula.values()] if isinstance(self.formula, Mapping) else [self.weight])
        def weight_column(weight):
            ref = weight[0] if isinstance(weight, (tuple, list)) else weight
            return ref if isinstance(ref, str) else tuple(self.bounds)[index(ref)]
        nonnegative = tuple(dict.fromkeys(weight_column(w) for w in weights if w is not None and w is not False))
        if grouped:
            return grouped_moments_domain(self.bounds, max_units=cap, max_rows_per_unit=self.max_rows_per_unit,
                                          shared_inner=True, schema=self.schema, nonnegative=nonnegative,
                                          time_key=None if self.time is None else 0, slots=self.slots)
        return moments_domain(self.bounds, max_rows=cap, fixed=False, schema=self.schema, nonnegative=nonnegative)

    def _bounded_space(self, domain, metric):
        return domain, None, ()

    def _parameter_snapshot(self):
        params = self.get_params(deep=False)
        if params["penalty_matrix"] is not None:
            params["penalty_matrix"] = _penalty_matrix(params["penalty_matrix"])
        if isinstance(self.formula, Mapping):
            defaults = signature(LinearModel).parameters
            equations = {}
            for name, equation in self.formula.items():
                if not isinstance(name, str) or not name:
                    raise ValueError("Expected nonempty equation names")
                if type(equation) is LinearModel:
                    child = equation.get_params(deep=False)
                    for key in child.keys() - {"formula", "alpha", "response_gram", "penalty_matrix", "weight", "sample"}:
                        if child[key] is not defaults[key].default:
                            raise ValueError(f"Set {key} on the shared model, not equation {name!r}")
                    if not isinstance(child["formula"], str):
                        raise ValueError("An equation must specify one formula")
                    matrix = child["penalty_matrix"]
                    matrix = None if matrix is None else _penalty_matrix(matrix)
                    equation = (child["formula"], child["alpha"], bool(child["response_gram"]), matrix,
                                child["weight"], child["sample"])
                elif not isinstance(equation, str):
                    raise ValueError("Expected a formula or single-formula LinearModel")
                equations[name] = equation
            if not equations:
                raise ValueError("Expected at least one named equation")
            params["formula"] = equations
        return deepcopy(params)

    def __sklearn_clone__(self):
        params = self._parameter_snapshot()
        if isinstance(params["formula"], Mapping):
            params["formula"] = {name: equation if isinstance(equation, str) else
                                 LinearModel(equation[0], alpha=equation[1], response_gram=equation[2],
                                             penalty_matrix=equation[3], weight=equation[4], sample=equation[5])
                                 for name, equation in params["formula"].items()}
        return type(self)(**params)

    def _fit_plan(self, input_domain, metric=None):
        domain = _fit_space(input_domain, metric).domain if isinstance(input_domain, Space) else input_domain
        grouped = isinstance(domain, MomentGroupedDomain)
        blocks = self._random_blocks()
        covariance = grouped and bool(blocks)
        if self.panel_formula is not None and not (covariance and isinstance(self.panel_formula, str)
                and self.time is not None and self.residual_covariance is None and self.panel):
            raise ValueError('panel_formula requires a windowed mixed model and panel effects')
        if (not isinstance(self.pooled_gain, Real) or isinstance(self.pooled_gain, bool)
                or not 2.**-32 <= self.pooled_gain <= 2.**32):
            raise ValueError("pooled_gain must be a number in [2^-32, 2^32]")
        if self.pooled_gain != 1 and not covariance:
            raise ValueError("pooled_gain is only available on composed covariance fits")
        if self.time is not None and not blocks:
            return _temporal_fit_plan(self, input_domain, metric)
        if self.sample is not None:
            raise ValueError('sample is only available on timed fixed-effect equations')
        if isinstance(self.formula, Mapping):
            if grouped or self.person is not None or self.panel is not None:
                raise ValueError("Named formula plans require an ordinary row domain")
            params = self._parameter_snapshot()
            plan = _compile_fit(input_domain, metric, _configured_models(params), response_gram=None,
                                allow_unavailable=True)
            return replace(plan, _parameters=params)
        if covariance:
            return _mixed_fit_plan(self, input_domain, metric, blocks)
        if grouped:
            return _grouped_linear_plan(self, input_domain, metric, _panel_options(self.panel))
        if self.panel is not None:
            raise ValueError("Panel fits require a whole-person domain")
        if self.person is not None:
            raise ValueError("Use a whole-person domain with a declared protected person")
        return _compile_fit(input_domain, metric, models=[self], response_gram=self.response_gram)

    def plan(self, domain=None, input_metric=None):
        """Build an explicit checked plan for the public formula and domain."""
        domain = self._default_domain(None) if domain is None else domain
        plan = self._fit_plan(domain, symmetric_distance() if input_metric is None else input_metric)
        return plan if plan._parameters is not None else replace(plan, _parameters=self._parameter_snapshot())

    def make_measurement(self, input_domain, input_metric, output_measure, d_in, d_out):
        return self._formula_measurement(_fit_space(input_domain, input_metric), None, output_measure, d_in, d_out)

    def _make_direct_measurement(self, domain, metric, measure, distance, budget):
        return self._formula_measurement(domain, metric, measure, distance, budget)

    def _formula_measurement(self, source, metric, output_measure, d_in, d_out):
        budget = privacy_budget(output_measure, d_out)
        input_domain, input_metric = (source.domain, source.metric) if isinstance(source, Space) else (source, metric)
        distance = input_distance(input_domain, input_metric, d_in)
        plan = self._fit_plan(source, metric)
        if plan._parameters is None:
            plan = replace(plan, _parameters=self._parameter_snapshot())
        # Named equations share this estimator's input column aliases. The
        # release itself has no single equation's design or prediction labels.
        if isinstance(plan, _TemporalFitPlan):
            self._record_labels = {ref: name for name, ref in reversed(plan._roles[3])}
        elif isinstance(plan, _MixedFitPlan):
            if plan._window is None:
                self._record_labels = dict(plan._fixed_labels[0])
            else:
                _, refs = self._column_refs(input_domain.row_domain)
                self._record_labels = {ref: name for name, ref in reversed(tuple(refs.items()))}
        else:
            adapter = plan._linear_release
            if adapter[0] is None and plan._consumers:
                adapter = plan._consumers[0]
            self._record_labels = dict(adapter[1])
        retain = bool(self.retain_moments)
        measurement = calibrate(lambda scale: plan.make_measurement(scale=scale, retain_moments=retain),
                                distance, budget)
        finish = (lambda x: (plan._format_states(x[0]), x[1])) if retain else plan._format_states
        return _with_domain(record_budget_certificate(measurement, budget).postprocess(finish), input_domain)

    def _ingest_release(self, state):
        if self.retain_moments:
            fitted, self.moments_ = state
        else:
            fitted, self.moments_ = state, None
        self._state = _UNAVAILABLE_FIT if fitted is None else fitted

    @property
    def state_(self):
        state = super().state_
        return None if state is _UNAVAILABLE_FIT else state

    @property
    def variance_components_(self):
        state = self.state_
        if self.panel is not None and isinstance(state, dict):
            state = state.get("mixed")
        return getattr(state, "variance_components", None)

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
        return self._project(formula, response_gram=response_gram)

    def _project(self, formula, *, response_gram=None, structural=False):
        if getattr(self, "moments_", None) is None:
            raise ValueError("Fit with retain_moments=True to project a release")
        if isinstance(self.moments_, ReleasedMixedMoments):
            return self._mixed_target(formula).project_moments(self.moments_)
        submodel = self._formula_target(formula, response_gram)
        if isinstance(self.moments_, ReleasedTemporalMoments):
            return self._temporal_target(submodel).project_moments(self.moments_)
        target = self._linear_target(submodel, structural=structural)
        payload, noise = _select_fit_moments(target.schema, self.moments_)
        return ReleasedLinearMoments(payload, target, noise)

    def _formula_target(self, formula, response_gram, *, alpha=None, penalty_matrix=None):
        model = self.__sklearn_clone__()
        if formula is not None:
            model.formula, model.alpha, model.penalty_matrix = formula, 0., None
            model.responses = model.terms = model.intercept = None
        if alpha is not None:
            model.alpha = alpha
        if penalty_matrix is not None:
            model.penalty_matrix = penalty_matrix
        if response_gram is not None:
            model.response_gram = response_gram
        return model

    def _temporal_target(self, submodel):
        source = self.moments_._source.transformation
        return _temporal_fit_plan(submodel, source.input_domain, source.input_metric, projection=True)

    def _linear_target(self, submodel, *, structural=False):
        source = self.moments_._plan.transformation
        domain, metric = source.input_domain, source.input_metric
        space = _fit_space(domain, metric)
        panel = ()
        grouped = isinstance(domain, MomentGroupedDomain)
        if grouped:
            if submodel._random_blocks():
                raise ValueError("Select a fixed-effects target on a grouped linear release")
            panel = _panel_options(submodel.panel)
            design, spec, _, _, labels = _grouped_linear_spec(submodel, domain, panel)
            schema = _Value(_call("grouped_projection_target", space._h, design._h, spec._h))
            adapter = (None, *labels)
        else:
            specs, labels, _, _, _ = _fit_specifications(domain, [submodel], 0, None, submodel.response_gram)
            schema = _Value(_call("fit_projection_target", space._h, specs._h, int(structural)))
            adapter = _fit_adapter(_decode(schema), (*labels[0][:-1], None))
        if adapter[4] != self.moments_._plan._linear_release[4]:
            raise ValueError("Incompatible named columns in linear moments")
        return _LinearProjection(schema, adapter, panel, grouped=grouped)

    def _refit_row_formulas(self, release, model, *, penalties=None):
        source = release._plan.transformation
        domain = source.input_domain
        if isinstance(domain, MomentGroupedDomain) or any(
                v is not None for v in (model.time, model.slots, model.residual_covariance)):
            raise ValueError("This refit requires an ordinary row release")
        named = isinstance(model.formula, Mapping)
        models = _configured_models(model._parameter_snapshot()) if named else [model]
        gram = None if named else model.response_gram
        space = _fit_space(domain, source.input_metric)
        allow_unavailable = named or (penalties is not None and len(penalties) > 1)
        specs, labels, _, _, _ = _fit_specifications(domain, models, 0, None, gram, allow_unavailable=allow_unavailable)
        columns = release._plan._linear_release[4]
        if any(label[3] != columns for label in labels):
            raise ValueError("Incompatible named columns in linear moments")
        path = None if penalties is None else _encode(_Code.F64_ARRAY, penalties)
        values = _read_retained_fit(release._value(), specs, kind=1, space=space, data=path, mode=0)

        def states(value):
            fitted = tuple(None if state is None else _linear_state(state, *_fit_adapter(state[0], label))
                           for state, label in zip(value[1], labels, strict=True))
            return dict(zip(model.formula, fitted, strict=True)) if named else fitted[0]
        return states(values) if path is None else tuple(map(states, values))

    def _mixed_target(self, formula):
        source = self.moments_._plan
        if formula is None and self._parameter_snapshot() == source._parameters:
            return source
        formula = self.formula if formula is None else formula
        model = self._formula_target(formula, None)
        blocks = _parse_formula(formula)[0][3]
        if not blocks and source._window is None:
            model.time = model.slots = model.residual_covariance = None
        params = source._parameters
        if model.person != params["person"] or (model.time is not None and
                (model.time, model.slots) != (params["time"], params["slots"])):
            raise ValueError("A mixed refit must preserve the protected person and time roles")
        return _mixed_fit_plan(model, source.transformation.input_domain, source.transformation.input_metric, blocks, source)

    def refit(self, formula=None, *, alpha=None, penalties=None, response_gram=None, penalty_matrix=None,
              panel=None, first_stage=False):
        """Fit a projected formula or a ridge path using this one retained draw."""
        moments = getattr(self, "moments_", None)
        if moments is None:
            raise ValueError("Fit with retain_moments=True to refit a release")
        if isinstance(formula, Mapping):
            raise ValueError("A target refit requires a single formula")
        if first_stage and not isinstance(moments, ReleasedTemporalMoments):
            raise ValueError('first_stage requires a temporal IV release')
        if isinstance(moments, ReleasedMixedMoments):
            if alpha not in (None, 0.) or penalties is not None or penalty_matrix is not None:
                raise ValueError("Mixed refits require unpenalized OLS")
            if panel is not None:
                ordered = _panel_options(panel)
                if formula is not None:
                    raise ValueError("Select distinct panel effects on the original mixed formula")
                states = moments._panel(ordered, fit=True)
                return dict(zip(ordered, states, strict=True))
            target = self._mixed_target(formula)
            return target._format_states(target.fit_from_moments(moments))
        if panel is not None:
            raise ValueError("Use a panel plan for a non-mixed release")
        plan = moments._plan
        parameters = plan._parameters
        current = self._parameter_snapshot()
        try:
            unchanged = parameters is not None and bool(parameters == current)
            if unchanged and isinstance(self.formula, Mapping):
                unchanged = tuple(parameters["formula"].items()) == tuple(current["formula"].items())
        except (TypeError, ValueError):
            unchanged = False
        if unchanged and all(v is None for v in (formula, alpha, penalties, response_gram, penalty_matrix)):
            return plan._format_states(plan._refit_current(moments, first_stage=first_stage))
        if alpha is not None and penalties is not None:
            raise ValueError('Supply alpha or penalties')
        path = None if penalties is None else tuple(penalties)
        if path == ():
            raise ValueError('Supply at least one penalty')
        if isinstance(moments, ReleasedTemporalMoments):
            target = self._formula_target(formula, response_gram, alpha=0. if path is not None else alpha,
                                          penalty_matrix=penalty_matrix)
            if isinstance(target.formula, Mapping) and (alpha is not None or penalties is not None) and any(
                    isinstance(e, LinearModel) for e in target.formula.values()):
                raise ValueError('Supply a target formula to override independently configured equations')
            logical = self._temporal_target(target)
            if path is None:
                return logical._format_states(logical._refit_current(moments, first_stage=first_stage))
            return tuple(map(logical._format_states, logical._fit_from_path(moments, path, first_stage=first_stage)))
        if getattr(plan, "_panel", ()) or self.panel is not None:
            if any(v is not None for v in (alpha, penalties, formula, response_gram, penalty_matrix)):
                raise ValueError("Use an explicit panel target plan to change a panel refit")
            target = self._linear_target(self)
            states = target._refit_linear(moments, (self.alpha,))
            names = getattr(target, "_panel", ())
            return dict(zip(names, states, strict=True)) if names else states[0]
        if formula is None and isinstance(self.formula, Mapping):
            if response_gram is not None or penalty_matrix is not None:
                raise ValueError("Supply a single target formula when changing its response Gram or penalty matrix")
            if self.penalty_matrix is not None and (alpha is not None or penalties is not None):
                raise ValueError("Supply either scalar penalties or a penalty matrix")
            if (alpha is not None or path is not None) and any(not isinstance(e, str) for e in self.formula.values()):
                raise ValueError("Supply a target formula to override penalties on independently configured equations")
            if (path is not None or alpha not in (None, 0.)) and any(
                    _parse_formula(f)[1] is not None for f in self.formula.values()):
                raise ValueError("IV does not support penalties")
            model = self._formula_target(None, None, alpha=0. if path is not None else alpha)
            return self._refit_row_formulas(moments, model, penalties=path)
        target_formula = self.formula if formula is None else formula
        matrix = self.penalty_matrix if penalty_matrix is None and formula is None else penalty_matrix
        parsed, iv = _parse_formula(target_formula) if isinstance(target_formula, str) else (None, None)
        has_offset = parsed is not None and parsed[4] is not None
        if matrix is not None or has_offset:
            if (matrix is not None and alpha is not None and alpha != 0) or penalties is not None:
                raise ValueError("Supply either scalar penalties or a penalty matrix")
        elif iv is not None and (penalties is not None or (alpha is not None and alpha != 0)):
            raise ValueError("IV does not support penalties")
        if formula is None and response_gram is not None:
            raise ValueError("Supply a target formula when changing its response Gram")
        special = matrix is not None or has_offset or iv is not None
        changed = formula is not None or (parameters is not None and not unchanged)
        if special or changed:
            model = self._formula_target(formula, response_gram,
                                         alpha=0. if matrix is not None or iv is not None or path is not None else alpha,
                                         penalty_matrix=matrix)
            domain = moments._plan.transformation.input_domain
            if special or not isinstance(domain, MomentGroupedDomain):
                return self._refit_row_formulas(moments, model, penalties=path)
            target = self._linear_target(model)
            states = target._refit_linear(moments, (model.alpha,) if path is None else path)
        else:
            states = moments.fit(self.alpha if alpha is None else alpha) if path is None else moments.fit(*path)
        return states[0] if path is None else states

    def summary(self, equation=None):
        """Describe a fitted equation and diagnostics from its released moments.

        For row and grouped fits, request ``retain_moments`` for conditioning.
        Residual cross-products and per-response R-squared require a response
        Gram, which mixed covariance fits already include.
        No-intercept R-squared uses uncentered response squares.
        """
        state = self.state_
        if isinstance(state, dict):
            if equation not in state:
                raise ValueError("Select a fitted equation")
            state = state[equation]
        elif equation is not None:
            raise ValueError("A single fit has no equation name")
        if state is None:
            return {"unavailable": "The equation solve was unavailable"}
        result = {"coefficients": state.named_coefficients, "rank": state.rank_}
        if isinstance(state.variance_components, MixedVarianceComponents):
            result["variance_components"] = state.variance_components
        if state.temporal_slots is not None:
            result["temporal_offsets"] = state.temporal_offsets
        if state._mixed_diagnostics is not None or state.temporal_slots is not None:
            result["fixed_status"] = state.fixed_status
            info = state._mixed_diagnostics if state._mixed_diagnostics is not None else state.temporal_diagnostics
            return self._diagnostic_summary(state, result, info)
        moments = getattr(self, "moments_", None)
        if moments is None:
            return {**result, "unavailable": "Fit with retain_moments=True for moment diagnostics"}
        if isinstance(moments, ReleasedMixedMoments) and state._panel_effect is not None:
            try:
                moments = moments._panel((state._panel_effect,), fit=False)
            except OpenDPException:
                return {**result, "unavailable": "The release lacks usable panel moments for diagnostics"}
        if state._domain_columns != moments._plan._linear_release[4]:
            raise ValueError("Fitted state has incompatible named columns")
        fitted = _pair(_linear_schema_value(state._schema), state._native_state())
        release = moments._value()
        offset = _encode(_Code.NAT_LIST, state._offset_ref or ())
        panel = 0 if state._panel_effect is None else 1 + _PANEL_EFFECTS.index(state._panel_effect)
        try:
            info = _decode(_Value(
                _call("linear_fit_diagnostics", release._h, fitted._h, offset._h, panel)))
        except OpenDPException:
            return {**result, "unavailable": "The release lacks checked structural moments for diagnostics"}
        if panel and state.rank_ < len(state.feature_names_):
            result["rank_warning"] = "Some panel directions are not estimable from this release"
        if state._panel_effect == "within" and moments.noise is not None and moments.noise.scale is not None:
            handle = _call("grouped_within_noise_ratio", moments._plan._bound._h, release._h, _bits(moments.noise.scale))
            ratio = None if not handle else _decode(_Value(handle))
            result["gram_noise_ratio"] = ratio
            if ratio is not None and ratio > .1:
                result["rank_warning"] = "The weakest within direction is noise dominated"
        return self._diagnostic_summary(state, result, info)

    @staticmethod
    def _diagnostic_summary(state, result, info):
        if info is None:
            return {**result, "unavailable": "The release lacks checked structural moments for diagnostics"}
        condition, residual, ratios, centered = info
        if state.temporal_slots is not None and state._mixed_diagnostics is None:
            reason = "No usable response Gram" if residual is None else None
        else:
            reason = ("The fitted equation did not retain a usable response Gram" if residual is None
                      else "Invalid response scatter or residual variance" if
                      ratios is None or any(x is None for x in ratios) else None)
        return {**result, "condition_number": condition, "residual_crossproducts": residual,
                "r_squared": None if ratios is None else dict(zip(state.response_names_, ratios, strict=True)),
                "r_squared_kind": "centered" if centered else "uncentered", "unavailable": reason}

    def contrast(self, weights, *, equation=None, response=None, level=0.95):
        """Approximate prespecified OLS contrast for bounded, independent homoskedastic rows.

        Weights follow coefficient order (intercept first). Request retained
        moments and a response Gram for intervals; noise-only SE needs no Gram.
        Screening on the release can affect coverage.
        """
        level = float(level)
        if not 0 < level < 1:
            raise ValueError("level must be between zero and one")
        moments = getattr(self, "moments_", None)
        if moments is None:
            return {"unavailable": "Fit with retain_moments=True for contrasts"}
        if isinstance(moments, ReleasedMixedMoments):
            return {"unavailable": "Independent-row inference does not apply to grouped fits"}
        state = self.state_
        params = moments._plan._parameters
        formula, alpha, matrix = params["formula"], params["alpha"], params["penalty_matrix"]
        weight = params["weight"]
        if isinstance(state, dict):
            if equation not in state:
                raise ValueError("Select a fitted equation")
            state = state[equation]
            if isinstance(formula, Mapping):
                spec = formula[equation]
                if isinstance(spec, str):
                    formula = spec
                else:
                    formula, alpha, _, matrix, override = spec
                    if override is not None:
                        weight = None if override is False else override
        elif equation is not None:
            raise ValueError("A single fit has no equation name")
        if state is None:
            return {"unavailable": "The equation solve was unavailable"}
        if (alpha != 0 or matrix is not None or weight is not None or
                params["design_clip"] is not None or params["person"] is not None or
                state._offset is not None or state._panel_effect is not None or
                (isinstance(formula, str) and _parse_formula(formula)[1] is not None)):
            return {"unavailable": "Inference requires ordinary unweighted, unclipped OLS without an offset"}
        if response is None and len(state.response_names_) == 1:
            response = state.response_names_[0]
        if response not in state.response_names_:
            raise ValueError("Select one fitted response by name")
        weights = tuple(map(float, weights))
        if len(weights) != len(state.feature_names_) + int(state._intercept) or not all(map(math.isfinite, weights)):
            raise ValueError("Expected one finite contrast weight per coefficient")
        scale = None if moments.noise is None else moments.noise.scale
        encoded_scale = _encode(_Code.NAT_LIST, []) if scale is None else _encode(_Code.FLOAT, scale)
        options = _moment_list([_encode(_Code.NAT, state.response_names_.index(response)),
                                _encode(_Code.F64_ARRAY, weights), encoded_scale])
        raw = moments._value()
        fit = _pair(_linear_schema_value(state._schema), state._native_state())
        try:
            result = _decode(_Value(_call("linear_fit_contrast", moments._plan._bound._h, raw._h, fit._h, options._h, 0)))
        except OpenDPException:
            return {"unavailable": "Nonfinite or unstable contrast calculation"}
        estimate, gradient, noise, sampling, df, gram_ratio, residual_ratio, reason, public_mass = result
        if estimate is None:
            return {"unavailable": "The contrast estimate is not finite"}
        reasons = ("Non-full-rank or unstable solve, or intercept mass was clamped", "Gram noise dominates weak directions",
                   "No mass was retained", "Nonpositive degrees of freedom", "No response Gram was retained",
                   "Nonpositive residual scatter", "Residual scatter is noise dominated", "Gaussian scale is unknown")
        noise_se = None if noise is None else math.sqrt(noise)
        sampling_se = None if sampling is None else math.sqrt(sampling)
        se = interval = unavailable = None
        if reason is None and noise is not None and sampling is not None:
            se = math.sqrt(noise + sampling)
            if scale == 0:
                try:
                    from scipy.stats import t
                except ImportError:
                    unavailable = "Install SciPy for the Student interval"
                else:
                    q = -t.ppf((1 - level) / 2, df)
                    interval = (estimate - q * se, estimate + q * se)
            else:
                from statistics import NormalDist
                q = -NormalDist().inv_cdf((1 - level) / 2)
                interval = (estimate - q * se, estimate + q * se)
        return dict(estimate=estimate, noise_se=noise_se, sampling_se=sampling_se, se=se, interval=interval,
                    df=df, mass_kind="public" if public_mass else "released", gram_noise_ratio=gram_ratio,
                    residual_noise_ratio=residual_ratio,
                    physical_gradient=tuple((i, -q if negative else q) for i, (negative, q) in gradient),
                    unavailable=reasons[reason] if reason is not None else unavailable)

    def residual_crossproducts(self, equation=None):
        if getattr(self, "moments_", None) is None:
            raise ValueError("Fit with retain_moments=True and response_gram=True for residual cross-products")
        diagnostics = self.summary(equation)
        residual = diagnostics.get("residual_crossproducts")
        if residual is None:
            raise ValueError(diagnostics.get("unavailable") or "Residual cross-products require a response Gram")
        return tuple(map(tuple, residual))

    def _records(self, X, y, domain):
        if isinstance(domain, MomentGroupedDomain):
            if hasattr(X, "itertuples"):
                if self.person not in X or X[self.person].isna().any():
                    raise ValueError("Expected a nonmissing protected person column")
                if not X.columns.is_unique:
                    raise ValueError("Expected distinct column names")
                blocks = self._random_blocks()
                key_roles = tuple(sorted({tuple(sorted(names)) for names, _ in blocks} - {(self.person,)}))
                keys = repeat(() if domain.shared_inner else 0, len(X))
                if domain.shared_inner:
                    names = _mixed_key_columns(key_roles, self.time, domain.time_key)
                    key_columns = []
                    for name in names:
                        if name is None:
                            key_columns.append(repeat(0, len(X)))
                            continue
                        if name not in X or X[name].isna().any():
                            raise ValueError("Expected nonmissing grouping keys and time")
                        values = list(X[name])
                        if not all(isinstance(v, Integral) for v in values):
                            raise ValueError("Grouping keys and time must be exact signed 64-bit integers")
                        key_columns.append(values)
                    if names:
                        keys = zip(*key_columns, strict=True)
                people = {}
                for person, row, key in zip(X[self.person], self._records(X, y, domain.row_domain), keys, strict=True):
                    people.setdefault(person, []).append((key, row))
                yield from people.values()
            else:
                yield from X
            return
        if domain.factor is not None:
            yield from _factor_records(domain, X)
            return
        labels = getattr(self, "_record_labels", None)
        if labels is None:
            formula = next(iter(self.formula.values())) if isinstance(self.formula, Mapping) else self.formula
            if type(formula) is LinearModel:
                formula = formula.formula
            parsed = _parse_formula(formula)[0] if isinstance(formula, str) else None
            labels = self._design(domain, grouped=self.person is not None, parsed=parsed)[3]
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

    def predict_temporal(self, targets, history, *, recursive=False, equation=None):
        """Predict for one public trajectory; see :meth:`LinearState.predict_temporal`."""
        state = self.state_
        if isinstance(state, dict):
            if equation not in state:
                raise ValueError('Select one fitted temporal equation')
            state = state[equation]
        elif equation is not None:
            raise ValueError('A single fit has no equation name')
        if state is None:
            return [{'value': None, 'reason': 'unavailable fit'} for _ in targets]
        return state.predict_temporal(targets, history, recursive=recursive)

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

    def _fit_plan(self, domain, metric=None):
        space = _space(domain, metric)
        domain = space.domain
        if len(domain.fields) < 2 or any(w != 1 for w, _, _ in domain.fields[1:]):
            raise ValueError("LinearRegression requires one feature field and scalar response fields")
        model = LinearModel(terms=[[(0, j)] for j in range(domain.fields[0][0])],
                            responses=range(1, len(domain.fields)), intercept=self.fit_intercept)
        return _compile_fit(space, None, models=[model])

    def predict(self, X):
        return self.state_.predict([row] for row in X)
