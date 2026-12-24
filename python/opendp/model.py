"""One model over the moment table (MOMENT_MODEL_DESIGN.md, "Host surface").

A model is a mapping of names to formulas over named columns. Parsing,
planning, compiling and fitting happen in Lean; this module packs rows,
builds the JSON specification, calibrates the Gaussian scale, and displays
states.

    model = Model({"wage": "y ~ x + lag(x, 1) + iv(d, z) + (1 | site)"},
                  columns={"x": 1, "d": 3, "z": 1, "y": 16},
                  keys={"id": "equality", "site": "equality", "t": "index"},
                  max_rows=48, series=(["id"], "t"), penalty={"lasso": 0.05})
    fit = model.fit(rows, bounds=[{"by": ["id"], "num_groups": 1, "exclusive": True}],
                    privacy_loss=("zCDP", 0.5))
    fit["wage"].coefficients
    fit.refit({"wage": "y ~ x + (1 | site)"})     # same draw, no privacy cost
"""
import json
import math
import struct
from array import array
from collections.abc import Mapping

from ._backend import (
    Measurement, Transformation, _Value, _bits, _call, _decode, _moment_batch_value,
    _moment_table_space, _word,
)
from ._estimator import MeasurementMixin, TransformationMixin
from ._privacy import calibrate, privacy_budget, record_budget_certificate, unit_of

__all__ = ["Model", "Release", "Fit", "EquationFit", "LinearRegression", "Ridge", "StandardScaler", "PCA"]

_OPTIONS = ("weight", "penalty", "series", "rows", "residual_lag", "response_gram", "standardize",
            "priority", "levels", "estimator", "variances", "clip")
_KEY_ROLES = {"equality": 0, "index": 1}


def _bytes(text):
    data = text.encode()
    buf = bytearray(data)
    import ctypes as c
    raw = (c.c_uint8 * len(buf)).from_buffer(buf)
    return _Value(_call("value_bytes", raw, len(buf)))


def _text(value):
    return bytes(_decode(value)).decode()


def _penalty(p):
    if p is None or p == "none":
        return None
    if isinstance(p, Mapping):
        return dict(p)
    if isinstance(p, tuple) and len(p) == 2 and isinstance(p[0], str):
        kind, value = p
        return {kind: list(value) if isinstance(value, tuple) else value}
    raise ValueError("Expected a penalty such as {'ridge': 1.0}, {'lasso': 0.1}, {'elastic_net': [a, r]}")


def _equation(name, formula, options):
    spec = {"name": name, "formula": formula}
    for key, value in options.items():
        if key not in _OPTIONS:
            raise ValueError(f"Unknown equation option '{key}'")
        if value is None:
            continue
        if key == "penalty":
            value = _penalty(value)
        elif key == "series":
            keys, time = value
            value = [list(keys), time]
        spec[key] = value
    return spec


class Model(MeasurementMixin):
    """Named equations on one table.

    columns: ordered mapping of numeric column names to bounds (|value| ≤
    bound); a factor column has bound None and is declared in `factors` with
    ordered `levels`, an optional `reference` and an `other` label for unknown
    values. keys: ordered mapping of key columns to "equality" or "index"
    (index keys are nonnegative integers, such as time slots). invariants:
    public facts per key grouping (`by`, `key_range`, `lengths`,
    `max_length`). Options given here apply to every equation; an equation
    given as (formula, options) overrides them. space: an existing table
    space to fit on instead, such as the output of a rowwise prediction;
    `columns` and `keys` then name its fields and key columns in order.
    """

    def __init__(self, equations, *, columns, keys=None, factors=None, max_rows, fixed=False,
                 nonnegative=(), invariants=(), space=None, **options):
        if isinstance(equations, str):
            equations = {"y": equations}
        if not isinstance(equations, Mapping) or not equations:
            raise ValueError("Expected a mapping of equation names to formulas")
        self.columns = dict(columns)
        self.keys = dict(keys or {})
        self.factors = {name: dict(spec) for name, spec in (factors or {}).items()}
        self.max_rows = max_rows
        self.fixed = fixed
        self.nonnegative = frozenset(nonnegative)
        self.invariants = list(invariants)
        self.options = dict(options)
        self.equations = {}
        for name, value in equations.items():
            formula, local = (value, {}) if isinstance(value, str) else value
            self.equations[name] = (formula, {**self.options, **local})
        for name in self.factors:
            if self.columns.get(name, 0) is not None:
                raise ValueError(f"Factor '{name}' needs a column with bound None")
        if any(bound is None and name not in self.factors for name, bound in self.columns.items()):
            raise ValueError("A column with bound None must be a declared factor")
        if any(role not in _KEY_ROLES for role in self.keys.values()):
            raise ValueError("Key roles are 'equality' or 'index'")
        self._space = self._table_space() if space is None else space
        self._plan = None

    # The table

    def _lane(self, name):
        try:
            return list(self.keys).index(name)
        except ValueError:
            raise ValueError(f"Unknown key column '{name}'") from None

    def _table_space(self):
        fields = []
        for name, bound in self.columns.items():
            if bound is None:
                fields.append((1, len(self.factors[name]["levels"]) - 1, True))
            else:
                fields.append((1, bound, name in self.nonnegative))
        invariants = [{**inv, "by": [self._lane(k) for k in inv["by"]]} for inv in self.invariants]
        roles = [_KEY_ROLES[role] for role in self.keys.values()]
        return _moment_table_space(fields, max_rows=self.max_rows, fixed=self.fixed, roles=roles,
                                   invariants=invariants)

    def _specification(self, equations=None):
        equations = self.equations if equations is None else {
            name: (value, self.options) if isinstance(value, str) else (value[0], {**self.options, **value[1]})
            for name, value in equations.items()}
        factors = []
        for name, spec in self.factors.items():
            levels = list(spec["levels"])
            reference = spec.get("reference", levels[0])
            other = spec.get("other", reference)
            factors.append({"column": name, "levels": levels, "reference": levels.index(reference),
                            "other": levels.index(other)})
        return json.dumps({"fields": list(self.columns), "keys": list(self.keys), "factors": factors,
                           "equations": [_equation(n, f, o) for n, (f, o) in equations.items()]})

    def _pack(self, rows, fill=False):
        """Rows as a moment batch: numeric columns in order, factor labels as
        level indices (unknown labels as `other`), keys as signed words."""
        rows = list(rows)
        numeric = array("d")
        key_columns = [bytearray() for _ in self.keys]
        for row in rows:
            for name, bound in self.columns.items():
                # Prediction reads only the terms: other columns may be absent.
                value = row.get(name, 0.) if fill else row[name]
                if bound is None:
                    spec = self.factors[name]
                    levels = list(spec["levels"])
                    label = value if value in levels else spec.get("other", spec.get("reference", levels[0]))
                    value = levels.index(label)
                number = float(value)
                if isinstance(value, int) and number != value:
                    raise ValueError(f"Column '{name}': {value} is not exactly representable as a binary64 float")
                numeric.append(number)
            for column, name in zip(key_columns, self.keys):
                column.extend(struct.pack("<Q", _word(int(row[name]), signed=True)))
        roles = [_KEY_ROLES[role] for role in self.keys.values()]
        return _moment_batch_value(len(rows), [1] * len(self.columns), roles, numeric,
                                   bytearray().join(key_columns))

    def _bounds(self, bounds):
        out = []
        for bound in bounds:
            bound = dict(bound)
            bound["by"] = [self._lane(k) for k in bound.get("by", ())]
            out.append(bound)
        return out

    # The plan and its measurement

    def plan(self):
        """The checked plan: the table to the released vector."""
        if self._plan is None:
            spec = _bytes(self._specification())
            handle = _call("compile_model", self._space._h, spec._h)
            if not handle:
                error = _text(_Value(_call("model_error", self._space._h, spec._h)))
                raise ValueError(f"The model does not compile: {error}")
            self._plan = Transformation(handle)
        return self._plan

    def map(self, bounds):
        """The plan's L2 sensitivity under contribution bounds."""
        return self.plan().map(self._bounds(bounds))

    def measurement(self, scale):
        """One Gaussian measurement of the plan at `scale`, returning a Release."""
        plan = self.plan()
        handle = _call("make_model_measurement", plan._h, _bits(float(scale)))
        if not handle:
            raise ValueError("Expected a finite nonnegative scale")
        measurement = Measurement(handle, lambda draw: Release(self, list(draw), float(scale)))
        return measurement

    def fit(self, rows, *, bounds, scale=None, privacy_loss=None):
        """Release once and fit every equation. Give `scale`, or a
        `privacy_loss` = (measure, allowance) to calibrate it against the
        native privacy map under `bounds`."""
        if (scale is None) == (privacy_loss is None):
            raise ValueError("Give exactly one of scale and privacy_loss")
        # The plan, its bounds and the calibration are public: settle them
        # before the private rows are read.
        if scale is not None:
            measurement = self.measurement(scale)
        else:
            measure, allowance = privacy_loss
            budget = privacy_budget(measure, allowance)
            distance = self._bounds(bounds)
            measurement = calibrate(self.measurement, distance, budget)
            measurement = record_budget_certificate(measurement, budget)
        return measurement(self._pack(rows)).fit()

    def release(self, draw, scale):
        """A release from an external draw of this plan and its scale."""
        return Release(self, list(map(float, draw)), float(scale))

    # Composition with a Context

    @property
    def space(self):
        """The moment table space: build a `Context` on it to fit there."""
        return self._space

    def pack(self, rows):
        """Rows as the table's moment batch (the data of a `Context` on `space`)."""
        return self._pack(rows)

    def privacy_unit(self, bounds):
        """Contribution bounds by key name, as a `Context` privacy unit."""
        return unit_of(bounds=self._bounds(bounds))

    def make_measurement(self, input_domain, input_metric, output_measure, d_in, d_out):
        """The calibrated measurement of the plan, releasing the `Fit` of every
        equation; `d_in` is the bounds (by key lane) of the input space."""
        budget = privacy_budget(output_measure, d_out)
        measurement = record_budget_certificate(calibrate(self.measurement, list(d_in), budget), budget)
        return measurement.postprocess(lambda release: release.fit())


class Release:
    """A draw of a model's plan and its Gaussian scale. Every fit and read of
    it is postprocessing."""

    def __init__(self, model, draw, scale):
        self.model = model
        self.draw = draw
        self.scale = scale

    def _args(self):
        spec = _bytes(self.model._specification())
        draw = array("d", self.draw)
        import ctypes as c
        raw = (c.c_double * len(draw)).from_buffer(draw)
        vector = _Value(_call("value_array", raw, len(draw)))
        return spec, vector

    def fit(self, equations=None):
        """States of the model's equations, or of other equations on the same
        columns (a refit; no privacy cost)."""
        spec, vector = self._args()
        target = _bytes(self.model._specification(equations))
        handle = _call("fit_release", self.model._space._h, spec._h, vector._h, _bits(self.scale), target._h)
        if not handle:
            raise ValueError("The draw does not match the plan, or a specification is invalid")
        names = self.model.equations if equations is None else equations
        states = json.loads(_text(_Value(handle)))
        return Fit(self, {s["name"]: EquationFit(s) for s in states}, names, equations)

    def read(self, equation, *product):
        """The product of columns (one equation's sample and weight): value
        and noise variance."""
        spec, vector = self._args()
        request = _bytes(json.dumps({"equation": equation, "product": list(product)}))
        handle = _call("read_release", self.model._space._h, spec._h, vector._h, _bits(self.scale), request._h)
        if not handle:
            raise ValueError("The product is not in the release")
        out = json.loads(_text(_Value(handle)))
        return out["value"], out["variance"]


class EquationFit:
    """One equation's fitted state."""

    def __init__(self, state):
        self.raw = state
        self.name = state["name"]
        self.error = state.get("error")
        self.terms = state.get("terms", [])
        states = state.get("states") or ([state["state"]] if "state" in state else [])
        self.states = states
        self.status = state.get("status")
        self.covariance = state.get("covariance")
        self.diagnostics = state.get("diagnostics")
        self.variances = state.get("variances")
        self.levels = state.get("levels")
        for key in ("mean", "variance", "scale", "components"):
            if key in state:
                setattr(self, key, state[key])

    @property
    def ok(self):
        return self.error is None

    @property
    def intercept(self):
        return self.states[0]["intercept"][0] if self.states else None

    @property
    def coefficients(self):
        """Coefficients by term name (the first response)."""
        if not self.states:
            return None
        return dict(zip(self.terms, self.states[0]["coefficients"][0]))

    @property
    def rank(self):
        return self.states[0]["rank"] if self.states else None

    def __repr__(self):
        if self.error:
            return f"EquationFit({self.name!r}, error={self.error!r})"
        return f"EquationFit({self.name!r}, intercept={self.intercept}, coefficients={self.coefficients})"


class Fit(Mapping):
    """States by equation name, from one release."""

    def __init__(self, release, states, names, equations=None):
        self.release = release
        self._states = states
        self._names = list(names)
        self._equations = equations

    def __getitem__(self, name):
        return self._states[name]

    def __iter__(self):
        return iter(self._names)

    def __len__(self):
        return len(self._names)

    def refit(self, equations):
        """Other equations on the same draw (no privacy cost)."""
        return self.release.fit(equations)

    def predict(self, equation, rows, response=0):
        """Predictions of one response (by position) on public rows, lags read
        from earlier rows of the same series; NaN where a row's window is
        incomplete."""
        model = self.release.model
        text = self._state(equation, response)
        data = model._pack(rows, fill=True)
        handle = _call("predict", model._space._h, text._h, data._h)
        if not handle:
            raise ValueError("Rows do not match the table")
        return list(_decode(_Value(handle)))

    def _state(self, equation, response):
        model = self.release.model
        fitted = self[equation]
        if not fitted.ok or not fitted.states:
            raise ValueError(f"Equation '{equation}' has no fitted state")
        state = {"specification": json.loads(model._specification()), "equation": equation,
                 "intercept": fitted.states[0]["intercept"][response],
                 "coefficients": fitted.states[0]["coefficients"][response]}
        if equation not in model.equations:
            state["specification"] = json.loads(model._specification({equation: self._source(equation)}))
        return _bytes(json.dumps(state))

    def inference(self, equation, response=0):
        """The verified rowwise prediction of one equation on the private
        table: a transformation to a table with the model's mapped fields
        and the prediction as its last field, clipped to a public bound. An
        equation with lags is refused (a rowwise stage sees one row)."""
        model = self.release.model
        handle = _call("make_model_inference", model._space._h, self._state(equation, response)._h)
        if not handle:
            raise ValueError(f"Equation '{equation}' has no rowwise prediction (lags, or a state that does not match)")
        return Transformation(handle)

    def _source(self, equation):
        if self._equations is not None and equation in self._equations:
            return self._equations[equation]
        raise ValueError(f"Equation '{equation}' is not in the model")

    def contrast(self, equation, weights, response=0):
        """A linear combination of one response's intercept ("1") and
        coefficients (by term name): its value and noise standard error. The
        equation needs `variances=True`."""
        fitted = self[equation]
        cov = fitted.raw.get("noise_covariance")
        if cov is None:
            raise ValueError(f"Equation '{equation}' has no noise covariance: fit it with variances=True")
        state = fitted.states[0]
        r = len(state["intercept"])
        p = len(fitted.terms)
        c = [0.] * (r + r * p)
        for name, w in weights.items():
            if name == "1":
                c[response] += w
            else:
                c[r + response * p + fitted.terms.index(name)] += w
        vector = list(state["intercept"]) + [b for row in state["coefficients"] for b in row]
        value = sum(a * b for a, b in zip(c, vector))
        variance = sum(c[i] * cov[i][j] * c[j] for i in range(len(c)) for j in range(len(c)))
        return value, math.sqrt(max(variance, 0.))


# Thin sklearn-style wrappers that build a model.

def _feature_columns(n, bound):
    """`x0 … x{n-1}` with one bound each (a number, or one per column)."""
    bounds = list(bound) if isinstance(bound, (list, tuple)) else [bound] * n
    if len(bounds) != n:
        raise ValueError("Expected one bound per feature")
    return {f"x{i}": b for i, b in enumerate(bounds)}


class _Estimator(MeasurementMixin, TransformationMixin):
    _formula = None
    _requires_y = True

    def get_params(self, deep=True):
        return dict(self._params)

    def set_params(self, **params):
        self._params.update(params)
        return self

    def _model(self, n_features, bound, y_bound, max_rows, options, fixed=False):
        columns = _feature_columns(n_features, bound)
        if y_bound is not None:
            columns["y"] = y_bound
        terms = " + ".join(k for k in columns if k != "y") if n_features else "1"
        formula = self._template().format(terms=terms)
        return Model({"m": formula}, columns=columns, max_rows=max_rows, fixed=fixed, **options)

    def model(self, n_features, *, bound=1.0, y_bound=None, max_rows, fixed=False):
        """The model this estimator fits on `n_features` columns `x0 …` (and
        `y`). To fit inside a `Context`, build the context on its `space`, with
        rows packed by its `pack`, and pass this estimator to
        `query.sklearn`."""
        return self._model(n_features, bound, y_bound, max_rows, self._options(), fixed)

    def make_measurement(self, input_domain, input_metric, output_measure, d_in, d_out):
        """A calibrated measurement releasing a fitted clone of this estimator.
        The input space is the table of `self.model(...)`; its field bounds
        give the model (the last field is `y` when the estimator needs one)."""
        declared = getattr(input_domain, "_declared_domain", input_domain)
        fields = getattr(declared, "fields", None)
        if fields is None:
            raise TypeError("Expected the table space of this estimator's model")
        radii = [radius for _, radius, _ in fields]
        xs, y_bound = (radii[:-1], radii[-1]) if self._requires_y else (radii, None)
        model = self._model(len(xs), xs, y_bound, declared.max_rows, self._options(), declared.fixed)
        params = dict(self._params)

        def finish(fit):
            fitted = type(self)(**params)
            if not fit["m"].ok:
                raise ValueError(f"The fit failed on this release: {fit['m'].error}")
            fitted.fit_, fitted.state_ = fit, fit["m"]
            return fitted
        return model.make_measurement(input_domain, input_metric, output_measure, d_in, d_out).postprocess(finish)

    def _rowwise_transformation(self, domain, metric, method):
        if method != "predict":
            raise ValueError("The rowwise method is 'predict'")
        if getattr(self, "fit_", None) is None:
            raise ValueError("The estimator is not fitted")
        return self.fit_.inference("m")

    def _template(self):
        return self._formula

    def _rows(self, X, y=None):
        X = [list(map(float, row)) for row in X]
        rows = [{f"x{i}": v for i, v in enumerate(row)} for row in X]
        if y is not None:
            for row, target in zip(rows, y, strict=True):
                row["y"] = float(target)
        return rows

    def fit(self, X, y=None, *, privacy_loss, bound=1.0, y_bound=None, max_rows=None, scale=None):
        # Only the public shape is read before the model is built and calibrated.
        shape = getattr(X, "shape", None)
        n, width = (shape[0], shape[1]) if shape is not None and len(shape) == 2 else (len(X), len(X[0]) if len(X) else 0)
        model = self._model(width, bound, y_bound, max_rows or n, self._options())
        model.plan()
        rows = self._rows(X, y)
        fit = model.fit(rows, bounds=[{"per_group": 1}], privacy_loss=None if scale is not None else privacy_loss,
                        scale=scale)
        if not fit["m"].ok:
            raise ValueError(f"The fit failed on this release: {fit['m'].error}")
        self.fit_, self.state_ = fit, fit["m"]
        return self


class LinearRegression(_Estimator):
    _formula = "y ~ {terms}"

    def __init__(self, *, fit_intercept=True):
        self._params = {"fit_intercept": fit_intercept}

    def _options(self):
        return {}

    def _template(self):
        return self._formula if self._params["fit_intercept"] else "y ~ 0 + {terms}"

    @property
    def coef_(self):
        return [self.state_.coefficients[t] for t in self.state_.terms]

    @property
    def intercept_(self):
        return self.state_.intercept

    def predict(self, X):
        return [self.intercept_ + sum(b * x for b, x in zip(self.coef_, row)) for row in X]


class Ridge(LinearRegression):
    def __init__(self, alpha=1.0, *, fit_intercept=True):
        self._params = {"alpha": alpha, "fit_intercept": fit_intercept}

    def _options(self):
        return {"penalty": {"ridge": self._params["alpha"]}}


class StandardScaler(_Estimator):
    _formula = "{terms} ~ 1"

    def __init__(self):
        self._params = {}

    def _options(self):
        return {"estimator": "scaler"}

    _requires_y = False

    def _model(self, n, bound, y_bound, max_rows, options, fixed=False):
        columns = _feature_columns(n, bound)
        terms = " + ".join(columns)
        return Model({"m": f"x0 ~ {terms}"}, columns=columns, max_rows=max_rows, fixed=fixed, **options)

    def _rowwise_transformation(self, domain, metric, method):
        raise ValueError("A scaler has no verified rowwise stage")

    @property
    def mean_(self):
        return self.state_.mean

    @property
    def scale_(self):
        return self.state_.scale

    def transform(self, X):
        return [[(x - m) / s if s else 0.0 for x, m, s in zip(row, self.mean_, self.scale_)] for row in X]


class PCA(StandardScaler):
    def __init__(self, n_components):
        self._params = {"n_components": n_components}

    def _options(self):
        return {"estimator": {"pca": self._params["n_components"]}}

    @property
    def components_(self):
        return self.state_.components

    @property
    def mean_(self):
        return self.state_.mean

    def transform(self, X):
        """Project centered rows onto the components."""
        return [[sum((x - m) * c for x, m, c in zip(row, self.mean_, comp)) for comp in self.components_]
                for row in X]
