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
from array import array
from collections.abc import Mapping

from ._backend import (
    Measurement, Transformation, _Value, _bits, _call, _decode, _pack_table,
    _moment_table_space, _word,
)
from ._estimator import MeasurementMixin, TransformationMixin
from ._privacy import calibrate, privacy_budget, record_budget_certificate, unit_of

__all__ = ["Model", "Release", "Fit", "EquationFit", "LinearRegression", "Ridge", "StandardScaler", "PCA"]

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


def _statistic(product, by, left, right):
    """A statistic as the native read names it: column names, or a per-group
    product over key columns."""
    if by is None:
        return list(product)
    if product:
        raise ValueError("A per-group read takes `left` and `right`, not a product")
    return {"by": list(by), "left": list(left), "right": list(right)}


def _equation(name, formula, options):
    spec = {"name": name, "formula": formula}
    for key, value in options.items():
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
        level indices (unknown labels as `other`), keys as signed words.
        Numeric columns are clamped to their bounds; prediction rows (`fill`)
        are packed as given."""
        rows = list(rows)

        def coordinates(row):
            out = []
            for name, bound in self.columns.items():
                # Prediction reads only the terms: other columns may be absent.
                value = row.get(name, 0.) if fill else row[name]
                if bound is None:
                    spec = self.factors[name]
                    levels = list(spec["levels"])
                    label = value if value in levels else spec.get("other", spec.get("reference", levels[0]))
                    value = levels.index(label)
                out.append(value)
            return out

        keys = [[row[name] for name in self.keys] for row in rows]
        return _pack_table(self._space, map(coordinates, rows), keys, clamp=not fill, flat=True)

    def _bounds(self, bounds):
        out = []
        for bound in bounds:
            bound = dict(bound)
            bound["by"] = [self._lane(k) for k in bound.get("by", ())]
            out.append(bound)
        return out

    # The plan and its measurement

    def _error(self, spec):
        """Why a specification does not compile on this table, or ""."""
        error = _text(_Value(_call("model_error", self._space._h, spec._h)))
        return f"The model does not compile: {error}" if error else ""

    def plan(self):
        """The checked plan: the table to the released vector."""
        if self._plan is None:
            spec = _bytes(self._specification())
            handle = _call("compile_model", self._space._h, spec._h)
            if not handle:
                raise ValueError(self._error(spec))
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

    def preview(self, *, bounds=None, scale=None, privacy_loss=None, rows=None):
        """The noise to expect before fitting, from public information only.

        Give `scale`, or `privacy_loss` and `bounds` to calibrate it as `fit`
        does. Returns `{"scale": s, "statistics": {equation: [(statistic, sd),
        ...]}}`: the exact noise standard deviation of each statistic an
        equation reads, which does not depend on the data. With public or
        made-up `rows`, also `"coefficients": {equation: {name: sd}}`: the noise
        standard deviation of each coefficient if the private data had these
        rows' statistics. That part is approximate, since a coefficient's noise
        depends on the data through its Gram."""
        if (scale is None) == (privacy_loss is None):
            raise ValueError("Give exactly one of scale and privacy_loss")
        if scale is None:
            if bounds is None:
                raise ValueError("Calibrating a scale needs contribution bounds")
            measure, allowance = privacy_loss
            chosen = {}

            def make(s):
                chosen[id(m := self.measurement(s))] = s
                return m
            measurement = calibrate(make, self._bounds(bounds), privacy_budget(measure, allowance))
            scale = chosen[id(measurement)]
        spec = _bytes(self._specification())
        handle = _call("model_preview", self._space._h, spec._h, _bits(float(scale)))
        if not handle:
            raise ValueError(self._error(spec) or "The model does not compile, or the scale is invalid")
        out = {"scale": float(scale), "statistics": {
            e["name"]: [(x["statistic"], x["sd"]) for x in e["statistics"]] for e in json.loads(_text(_Value(handle)))}}
        if rows is not None:
            packed = self.pack(rows)
            draw = self.plan().invoke(packed)
            equations = {n: (f, {**o, "variances": True}) for n, (f, o) in self.equations.items()}
            fit = self.release(draw, scale).fit(equations)
            coefficients = {}
            for name, state in fit.items():
                if not state.ok or state.variances is None:
                    coefficients[name] = None
                    continue
                labels = ["intercept"] + list(state.raw.get("terms", []))
                coefficients[name] = {label: math.sqrt(max(v, 0.)) for label, v in zip(labels, state.variances)}
            out["coefficients"] = coefficients
        return out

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
            raise ValueError(self.model._error(target) or "The draw does not match the plan, or a specification is invalid")
        names = self.model.equations if equations is None else equations
        states = json.loads(_text(_Value(handle)))
        return Fit(self, {s["name"]: EquationFit(s) for s in states}, names, equations)

    def read(self, equation, *product, by=None, left=(), right=()):
        """A statistic of one equation (its sample and weight): value and
        noise variance. With column names, the product summed over the
        sample; with `by` (key columns), the per-group product
        Σ_g (Σ left)(Σ right) / n_g, as a within (absorbed) fit reads it."""
        out = self._read({"equation": equation, "product": _statistic(product, by, left, right)})
        return out["value"], out["variance"]

    def read_joint(self, equation, statistics):
        """Several statistics of one equation: their values and noise
        covariance matrix. Each statistic is a list of column names, or a
        dict with `by`, `left` and `right` as in `read`."""
        out = self._read({"equation": equation, "products": [
            _statistic((), s["by"], s.get("left", ()), s.get("right", ())) if isinstance(s, Mapping)
            else _statistic(s, None, (), ()) for s in statistics]})
        return out["values"], out["covariance"]

    def _read(self, request):
        spec, vector = self._args()
        request = _bytes(json.dumps(request))
        handle = _call("read_release", self.model._space._h, spec._h, vector._h, _bits(self.scale), request._h)
        if not handle:
            raise ValueError("The statistic is not in the release")
        return json.loads(_text(_Value(handle)))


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
        # every other output of an estimator, by its name (mean, components,
        # precision, classes, priors, means, ...)
        for key, value in state.items():
            if key not in ("name", "error", "terms", "states", "state", "intercept", "coefficients"):
                setattr(self, key, value)

    @property
    def ok(self):
        return self.error is None

    @property
    def intercept(self):
        """The intercept of the first response; for an estimator of several
        outputs, one per output."""
        if not self.states:
            return self.raw.get("intercept")
        return self.states[0]["intercept"][0]

    @property
    def coefficients(self):
        """Coefficients by term name (the first response); for an estimator
        of several outputs or classes, one row per output or class."""
        if not self.states:
            return self.raw.get("coefficients")
        return dict(zip(self.terms, self.states[0]["coefficients"][0]))

    @property
    def rank(self):
        return self.states[0]["rank"] if self.states else None

    @property
    def r_squared(self):
        """R² per response from the released summary (1 - RSS/TSS), when the
        equation reads its response Gram."""
        return (self.diagnostics or {}).get("r_squared")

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

    def predict(self, equation, rows, response=0, forecast=()):
        """Predictions of one response (by position) on public rows, lags read
        from earlier rows of the same series; NaN where a row's window is
        incomplete. `forecast` lists rows (by index) whose response is
        unknown: each takes its own prediction as the response, so later
        rows' lags read it (a recursive multi-step forecast of the first
        response)."""
        model = self.release.model
        text = self._state(equation, response, forecast=[int(i) for i in forecast])
        data = model._pack(rows, fill=True)
        handle = _call("predict", model._space._h, text._h, data._h)
        if not handle:
            raise ValueError("Rows do not match the table")
        return list(_decode(_Value(handle)))

    def _state(self, equation, response, **extra):
        model = self.release.model
        fitted = self[equation]
        if not fitted.ok or not fitted.states:
            raise ValueError(f"Equation '{equation}' has no fitted state")
        state = {"specification": json.loads(model._specification()), "equation": equation,
                 "intercept": fitted.states[0]["intercept"][response],
                 "coefficients": fitted.states[0]["coefficients"][response]}
        if equation not in model.equations:
            state["specification"] = json.loads(model._specification({equation: self._source(equation)}))
        state.update(extra)
        return _bytes(json.dumps(state))

    def inference(self, equation, response=0):
        """The verified rowwise prediction of one equation on the private
        table: a transformation to a table with the model's mapped fields
        and the prediction as its last field, clipped to a public bound. An
        equation with lags is refused (a rowwise stage sees one row)."""
        model = self.release.model
        # keep the state alive across the call: a temporary's handle is freed first
        state = self._state(equation, response)
        handle = _call("make_model_inference", model._space._h, state._h)
        if not handle:
            raise ValueError(f"Equation '{equation}' has no rowwise prediction (lags, or a state that does not match)")
        return Transformation(handle)

    def _source(self, equation):
        if self._equations is not None and equation in self._equations:
            return self._equations[equation]
        raise ValueError(f"Equation '{equation}' is not in the model")

    def _covariance(self, equation, covariance):
        """The coefficient covariance in state order: "noise" (needs
        `variances=True`), "sampling" or "total" (sampling plus noise; needs
        `standard_errors=True`)."""
        fitted = self[equation]
        noise = fitted.raw.get("noise_covariance")
        sampling = fitted.raw.get("sampling_covariance")
        if covariance == "noise":
            if noise is None:
                raise ValueError(f"Equation '{equation}' has no noise covariance: fit it with variances=True")
            return [list(row) for row in noise]
        if covariance in ("sampling", "total"):
            if sampling is None or noise is None:
                raise ValueError(f"Equation '{equation}' has no sampling covariance: fit it with standard_errors=True "
                                 "(least squares without blocks, instruments, offset, penalty, measurement error or sigma)")
            if covariance == "sampling":
                return [list(row) for row in sampling]
            return [[a + b for a, b in zip(u, v)] for u, v in zip(sampling, noise)]
        raise ValueError("covariance is 'noise', 'sampling' or 'total'")

    def _weights(self, equation, weights, response):
        """A linear combination of one response's intercept ("1") and
        coefficients (by term name), as a vector in state order."""
        fitted = self[equation]
        state = fitted.states[0]
        r = len(state["intercept"])
        p = len(fitted.terms)
        c = [0.] * (r + r * p)
        for name, w in weights.items():
            if name == "1":
                c[response] += w
            elif name in fitted.terms:
                c[r + response * p + fitted.terms.index(name)] += w
            else:
                raise ValueError(f"'{name}' is not a term of equation '{equation}': {fitted.terms}")
        return c

    def _vector(self, equation):
        state = self[equation].states[0]
        return list(state["intercept"]) + [b for row in state["coefficients"] for b in row]

    def contrast(self, equation, weights, response=0, covariance="noise"):
        """A linear combination of one response's intercept ("1") and
        coefficients (by term name): its value and standard error under the
        chosen covariance ("noise", "sampling" or "total")."""
        cov = self._covariance(equation, covariance)
        c = self._weights(equation, weights, response)
        value = sum(a * b for a, b in zip(c, self._vector(equation)))
        variance = sum(c[i] * cov[i][j] * c[j] for i in range(len(c)) for j in range(len(c)))
        return value, math.sqrt(max(variance, 0.))

    def wald(self, equation, hypotheses, response=0, covariance="total"):
        """The Wald test of linear hypotheses on one response, jointly: each
        hypothesis is a weights dict (its combination is 0) or a pair
        (weights, value). Returns the statistic, its degrees of freedom and
        the chi-square p-value."""
        import numpy as np
        cov = np.array(self._covariance(equation, covariance))
        rows, values = [], []
        for h in hypotheses:
            weights, value = (h, 0.) if isinstance(h, Mapping) else h
            rows.append(self._weights(equation, weights, response))
            values.append(float(value))
        L = np.array(rows)
        d = L @ np.array(self._vector(equation)) - np.array(values)
        V = L @ cov @ L.T
        statistic = float(d @ np.linalg.pinv(V) @ d)
        df = int(np.linalg.matrix_rank(V))
        return {"statistic": statistic, "df": df, "p_value": _chi2_sf(statistic, df), "estimates": list(L @ np.array(self._vector(equation)))}

    def effects(self, equation, rows, response=0, covariance="total"):
        """Predictions of one response at public rows with their standard
        errors under the chosen covariance: (predictions, standard errors).
        The design at each row is the model's own (factors, products, lags,
        clips): it is read from predictions with unit states."""
        import numpy as np
        fitted = self[equation]
        cov = np.array(self._covariance(equation, covariance))
        state = fitted.states[0]
        r, p = len(state["intercept"]), len(fitted.terms)
        model = self.release.model
        data = model._pack(rows, fill=True)

        def column(intercept, coefficients):
            text = self._state(equation, response, intercept=intercept, coefficients=coefficients)
            handle = _call("predict", model._space._h, text._h, data._h)
            if not handle:
                raise ValueError("Rows do not match the table")
            return list(_decode(_Value(handle)))
        # predict may add an affine part (an offset): read it with the zero state
        base = np.array(column(0., [0.] * p))
        X = np.array([column(1., [0.] * p)] + [column(0., [float(i == j) for i in range(p)]) for j in range(p)]).T
        X = X - base[:, None]
        index = [response] + [r + response * p + j for j in range(p)]
        C = cov[np.ix_(index, index)]
        prediction = base + X @ np.array([state["intercept"][response], *state["coefficients"][response]])
        se = np.sqrt(np.maximum(np.einsum("ij,jk,ik->i", X, C, X), 0.))
        return list(prediction), list(se)


def _chi2_sf(x, df):
    """P(χ²_df ≥ x): the regularized upper incomplete gamma Q(df/2, x/2)."""
    if df <= 0:
        return float("nan")
    if x <= 0:
        return 1.
    a, z = df / 2., x / 2.
    if z < a + 1:
        # series for the lower function P, then Q = 1 - P
        term = total = 1. / a
        k = a
        for _ in range(1000):
            k += 1
            term *= z / k
            total += term
            if abs(term) < abs(total) * 1e-16:
                break
        return max(0., 1. - total * math.exp(-z + a * math.log(z) - math.lgamma(a)))
    # continued fraction for Q (modified Lentz)
    tiny = 1e-300
    b = z + 1. - a
    c = 1. / tiny
    d = 1. / b
    h = d
    for i in range(1, 1000):
        an = -i * (i - a)
        b += 2.
        d = an * d + b
        d = tiny if abs(d) < tiny else d
        c = b + an / c
        c = tiny if abs(c) < tiny else c
        d = 1. / d
        delta = d * c
        h *= delta
        if abs(delta - 1.) < 1e-16:
            break
    return math.exp(-z + a * math.log(z) - math.lgamma(a)) * h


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
