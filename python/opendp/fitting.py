"""Fitting measurements built from one checked native moment release."""
import ast
import math
from collections.abc import Mapping
from dataclasses import dataclass
from operator import index

from ._backend import (
    Measurement, OpenDPException, Transformation, _Code, _Value, _bits, _call,
    _decode, _encode, _moment_list, _space, compile_moment_views, symmetric_distance,
)

__all__ = ["StandardScaler", "Ridge", "PCA", "LinearModel", "compile_fit",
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
    models = tuple(models)
    space = _fit_space(input_domain, input_metric)
    if _uses_linear_models(models, feature, response):
        return _linear_requirements(space, models)[1]
    return _fit_requests(space, _fit_roles(feature, response),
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
    models = tuple(models)
    if _uses_linear_models(models, feature, response):
        design, _, names, penalties = _linear_requirements(transformation._input_space, models)
        return _bind_linear(transformation, design, names, penalties)
    specifications = _specifications(models)
    return _bind_fit(transformation, _fit_roles(feature, response),
                     specifications, _model_args(specifications))


def compile_fit(input_domain, input_metric=None, *, models, feature=0, response=None):
    """Plan a standalone or joint fit on bounded rows in request order.

    Field indices are zero-based. Supply a scalar response field when a
    ridge model is requested. The plan snapshots model configuration.
    """
    models = tuple(models)
    if _uses_linear_models(models, feature, response):
        space = _fit_space(input_domain, input_metric)
        design, requests, names, penalties = _linear_requirements(space, models)
        tx, _ = compile_moment_views(space, consumers={"fit": requests})
        return _bind_linear(tx, design, names, penalties)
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


def _linear_requirements(space, models):
    if not all(isinstance(model, LinearModel) for model in models):
        raise TypeError("A linear fit plan requires linear models with the same design")
    descriptions = [model._design() for model in models]
    canonical = None
    for flags, responses, terms, labels, penalty in descriptions:
        spec = _linear_design_value((flags, (responses, terms)))
        layout, (blocks, monomials) = _decode(
            _Value(_call("linear_fit_info", space._h, spec._h)))
        if canonical is None:
            canonical = layout
            names = labels
            requests = [{"blocks": [(1., fields, off) if kind == 1 else (1., fields)
                                    for (kind, *fields), off in blocks]}] if blocks else []
            if monomials:
                requests.append({"coordinates": [[(1., list(zip(term[::2], term[1::2])))]
                                                for term in monomials]})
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

        state = _pair(_encode(_Code.NAT, self.rank_), _pair(
            _encode(_Code.F64_ARRAY, self.intercept_), _moment_vectors(self.coef_)))
        terms = _linear_terms_value(self._terms)
        data = _moment_list(_moment_vectors(fields(row)) for row in X)
        predictions = _decode(_Value(_call("apply_linear_fit", state._h, terms._h, data._h)))
        return [row[0] for row in predictions] if len(self.response_names_) == 1 else predictions


@dataclass(frozen=True)
class ReleasedLinearMoments:
    """Explicitly retained sufficient statistics with their checked design."""
    _payload: tuple
    _plan: object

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
        penalties = _encode(_Code.F64_ARRAY, self._penalties)
        handle = _call("make_linear_fit", self._bound._h, penalties._h, _bits(scale),
                       int(retain_moments))

        def finish(value):
            completed = _completed(value)
            if retain_moments:
                states, release = completed
                return self._states(states), ReleasedLinearMoments(release, self)
            return self._states(completed)

        return Measurement(handle, finish)

    def make_moment_measurement(self, *, scale):
        """Release tagged sufficient statistics without fitting any model."""
        from .measurements import then_gaussian
        noisy = self.transformation >> then_gaussian(scale=scale)
        return noisy.postprocess(self.moments_from_release)

    def moments_from_release(self, release):
        """Decode a draw from this plan's exact transformation."""
        z = _encode(_Code.F64_ARRAY, release)
        result = _decode(_Value(_call("decode_linear_release", self._bound._h, z._h)))
        return ReleasedLinearMoments(result, self)

    def fit_from_moments(self, release, *, penalties=None):
        """Reconstruct fitted states from a compatible tagged release."""
        if not isinstance(release, ReleasedLinearMoments):
            raise TypeError("Expected tagged linear moments")
        data = release._value()
        alphas = _encode(_Code.F64_ARRAY, self._penalties if penalties is None else penalties)
        return self._states(_decode(_Value(_call("refit_linear", self._bound._h, data._h, alphas._h))))

    def fit(self, records, *, scale, d_in, budget, retain_moments=False):
        """Check the privacy allowance before invoking the joint measurement."""
        return _checked_fit(self.make_measurement(scale=scale, retain_moments=retain_moments),
                            records, d_in, budget)


class LinearModel(_Estimator):
    """Bounded numeric least squares or ridge with one or more responses.

    Supply a numeric formula and a public schema mapping names to field or
    (field, component) indices, or specify the responses and product terms
    explicitly. Indices are zero-based. A sequence of column names denotes
    scalar fields in order. Weight, when supplied, must be a separate
    nonnegative scalar field. Alpha is a sum-of-squares penalty.
    """

    def __init__(self, formula=None, *, columns=None, responses=None, terms=None,
                 intercept=None, weight=None, alpha=0.):
        self.formula = formula
        self.columns = columns
        self.responses = responses
        self.terms = terms
        self.intercept = intercept
        self.weight = weight
        self.alpha = alpha

    def _design(self):
        def coordinate(ref):
            if isinstance(ref, (list, tuple)):
                i, j = ref
                return index(i), index(j)
            return index(ref), 0

        columns = self.columns if isinstance(self.columns, Mapping) else {
            name: i for i, name in enumerate(() if self.columns is None else self.columns)
        }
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

    def make_measurement(self, input_domain, input_metric=None, *, scale, retain_moments=False):
        """Build a measurement on records in the declared bounded field order."""
        plan = compile_fit(input_domain, input_metric, models=[self])
        measurement = plan.make_measurement(scale=scale, retain_moments=retain_moments)
        if retain_moments:
            return measurement.postprocess(lambda result: (result[0][0], result[1]))
        return measurement.postprocess(lambda states: states[0])

    def fit(self, records, *, domain, scale, d_in, budget, input_metric=None, retain_moments=False):
        """Check the allowance, then fit bounded rows or records with named fields."""
        plan = compile_fit(domain, input_metric, models=[self])
        labels = dict(plan._labels)
        widths = tuple(field[0] for field in plan.transformation.input_domain.fields)

        def layout_rows():
            for row in records:
                if isinstance(row, Mapping):
                    yield [[row[labels[i, j]] for j in range(width)] for i, width in enumerate(widths)]
                else:
                    yield row

        result = plan.fit(layout_rows(), scale=scale, d_in=d_in, budget=budget,
                          retain_moments=retain_moments)
        if retain_moments:
            states, released = result
            self._state = states[0]
            return self._state, released
        self._state = result[0]
        return self._state

    def predict(self, X):
        return self.state_.predict(X)
