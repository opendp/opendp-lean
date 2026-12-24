"""Build and release queries through native privacy accountants."""

from dataclasses import dataclass
from fractions import Fraction
from inspect import signature
from operator import index
from threading import RLock
from types import SimpleNamespace
from typing import get_args, get_origin

from ._backend import (Measurement, OpenDPException, PrivacyBudget, Space, Transformation, _Partial,
                       _budget_float, _space, absolute_distance, atom_domain, directional_distance,
                       discrete_distance, l01inf_distance, l02inf_distance, l1_distance, l2_distance,
                       length_distance, linf_distance, make_adaptive_composition,
                       make_fully_adaptive_composition, make_privacy_filter, map_domain,
                       symmetric_distance, vector_domain)
from ._privacy import input_distance, loss_of, privacy_budget, record_budget_certificate, unit_of

__all__ = ["Context", "Query", "domain_of", "metric_of", "space_of", "loss_of", "unit_of", "register"]

_registered = {}


def register(constructor, name=None):
    """Register a public constructor for use as a :class:`Query` method.

    Constructors beginning with ``input_domain, input_metric`` are partially
    applied to the query's current space. Other constructors must return a
    native transformation or measurement.
    """
    if not callable(constructor):
        raise TypeError("Expected a callable constructor")
    if name is None:
        name = getattr(constructor, "__name__", "")
        if not name.startswith("make_"):
            raise ValueError("Constructor name must start with 'make_'")
        name = name[5:]
    if not isinstance(name, str) or not name.isidentifier():
        raise ValueError("Expected a valid constructor name")
    from . import transformations, measurements
    if (name in _registered or hasattr(Query, name) or
        hasattr(transformations, "then_" + name) or hasattr(measurements, "then_" + name)):
        raise ValueError(f"'{name}' is already registered")
    parameters = list(signature(constructor).parameters)
    _registered[name] = (constructor, parameters[:2] == ["input_domain", "input_metric"])


def domain_of(T, infer=False):
    """Construct a supported domain from a carrier type or an example.

    When ``infer`` is true, the type and structure of the supplied example are
    treated as public. Inferring them from sensitive data may violate privacy.
    This backend supports numeric and Boolean scalars, homogeneous vectors,
    and integer-keyed numeric maps.
    """
    from ._backend import Domain
    if isinstance(T, Domain):
        return T
    if infer:
        if isinstance(T, dict):
            if not T:
                raise ValueError("Cannot infer map types from an empty example")
            key, value = next(iter(T.items()))
            return map_domain(domain_of(key, infer=True), domain_of(value, infer=True))
        if isinstance(T, (list, tuple)):
            if not T:
                raise ValueError("Cannot infer a vector element type from an empty example")
            return vector_domain(domain_of(T[0], infer=True))
        T = type(T)
    if get_origin(T) is list:
        args = get_args(T)
        if len(args) != 1:
            raise TypeError("Expected a vector element type")
        return vector_domain(domain_of(args[0]))
    if get_origin(T) is dict:
        args = get_args(T)
        if len(args) != 2:
            raise TypeError("Expected map key and value types")
        return map_domain(domain_of(args[0]), domain_of(args[1]))
    if isinstance(T, str) and T.startswith("Vec<") and T.endswith(">"):
        return vector_domain(domain_of(T[4:-1].strip()))
    if isinstance(T, str) and T.startswith("HashMap<") and T.endswith(">"):
        args = T[8:-1].split(",")
        if len(args) != 2:
            raise TypeError("Expected map key and value types")
        return map_domain(*(domain_of(arg.strip()) for arg in args))
    aliases = {"int": int, "float": float, "bool": bool, "f64": float}
    if isinstance(T, str):
        T = aliases.get(T, T)
    return atom_domain(T=T, nan=(T is float or T == "f32"))


def metric_of(M):
    """Construct a supported metric from its conventional name or descriptor."""
    from ._backend import Metric
    if isinstance(M, Metric):
        return M
    untyped = {"SymmetricDistance": symmetric_distance, "DiscreteDistance": discrete_distance,
               "DirectionalDistance": directional_distance, "LengthDistance": length_distance}
    typed = {"AbsoluteDistance": absolute_distance, "L1Distance": l1_distance,
             "L2Distance": l2_distance, "LInfDistance": linf_distance,
             "L01InfDistance": l01inf_distance, "L02InfDistance": l02inf_distance}
    if not isinstance(M, str):
        raise TypeError("Unsupported metric")
    name, sep, arg = M.strip().partition("<")
    if not sep and name in untyped:
        return untyped[name]()
    if name not in typed or (sep and not arg.endswith(">")):
        raise TypeError("Unsupported metric type")
    if not sep:
        return typed[name]()
    atom = arg[:-1].strip()
    return typed[name](T={"int": int, "Nat": int, "float": float}.get(atom, atom))


def space_of(T, M=None, infer=False):
    """Construct a supported domain and its default metric.

    Inferring from an example treats its type and structure as public.
    """
    from ._backend import BoolDomain, FloatDomain, IntDomain, VectorDomain
    domain = domain_of(T, infer=infer)
    if M is not None:
        metric = metric_of(M)
    elif isinstance(domain, VectorDomain):
        metric = symmetric_distance()
    elif isinstance(domain, FloatDomain):
        metric = absolute_distance(T=domain.T)
    elif isinstance(domain, IntDomain):
        metric = absolute_distance()
    elif isinstance(domain, BoolDomain):
        metric = discrete_distance()
    else:
        raise TypeError("No default metric for this domain")
    return domain, metric


def _normalize_compositor(domain, metric, distance, measure, budget, split_evenly_over, split_by_weights):
    if split_evenly_over is not None and split_by_weights is not None:
        raise ValueError("Specify at most one of split_evenly_over and split_by_weights")
    if split_evenly_over is None and split_by_weights is None:
        odometer = make_fully_adaptive_composition(domain, metric, distance)
        return make_privacy_filter(odometer, distance, budget), None
    if split_evenly_over is not None:
        count = index(split_evenly_over)
        if isinstance(split_evenly_over, bool) or count <= 0:
            raise ValueError("Expected a positive allocation count")
        weights = [Fraction(1)] * count
    else:
        weights = [Fraction(w) for w in split_by_weights]
        if not weights or any(w < 0 for w in weights) or not any(weights):
            raise ValueError("Expected nonnegative weights with a positive total")
    total = sum(weights)
    shares = [PrivacyBudget(**{measure: tuple(_budget_float(value * weight / total)
                                              for value in budget._parameters)})
              for weight in weights]
    accountant = make_adaptive_composition(domain, metric, distance, shares)
    if not accountant.check(distance, budget):
        raise ValueError("The composed allocations exceed the declared privacy allowance")
    return accountant, shares


class Context:
    """A dataset managed by a native fixed-allocation compositor or privacy filter."""

    def __init__(self, accountant, queryable, distance, measure, allowance, *,
                 allocations=None, filter_budget=None, unbounded=False, total_budget=None, domain=None):
        self.accountant = accountant
        # A factor schema, or a native space (a moment table), is kept as the
        # query domain: the accountant's native space does not carry it.
        keep = getattr(domain, "factor", None) is not None or isinstance(domain, Space)
        self._domain = domain if keep else None
        self._queryable = queryable
        self._distance = distance
        self._measure = measure
        self._allowance = allowance
        self._allocations = None if allocations is None else list(allocations)
        self._filter_budget = filter_budget
        self._unbounded = unbounded
        self._total_budget = total_budget
        self._consumed = []
        self._lock = RLock()
        self._submitting = False

    @classmethod
    def compositor(cls, data, privacy_unit, privacy_loss, split_evenly_over=None,
                   split_by_weights=None, domain=None, margins=None):
        """Create a compositor, privacy filter, or unbounded odometer.

        Supply a positive allocation count or nonnegative weights with a
        positive total for fixed allocations. With neither, use a native
        adaptive privacy filter, or an unbounded odometer if privacy loss is
        infinite. Domain inference treats the data's type and structure as
        public. Polars margins are not currently supported.
        """
        if domain is None:
            domain = domain_of(data, infer=True)
        if margins is not None:
            raise NotImplementedError("Polars margins are not supported")
        metric, distance = privacy_unit
        measure, allowance = privacy_loss
        if measure not in ("approx_dp", "zCDP"):
            raise ValueError("Expected approximate DP or zCDP")
        distance = input_distance(domain, metric, distance)
        if allowance == float("inf"):
            if split_evenly_over is not None or split_by_weights is not None:
                raise ValueError("An unbounded odometer cannot have fixed allocations")
            accountant = make_fully_adaptive_composition(domain, metric, distance)
            return cls(accountant, accountant(data), distance, measure, None, unbounded=True, total_budget=float("inf"), domain=domain)
        budget = privacy_budget(measure, allowance)
        accountant, shares = _normalize_compositor(domain, metric, distance, measure, budget,
                                                    split_evenly_over, split_by_weights)
        return cls(accountant, accountant(data), distance, measure,
                   None if shares is None else shares[0], allocations=shares,
                   filter_budget=budget if shares is None else None, total_budget=budget, domain=domain)

    @property
    def d_in(self):
        """The public input distance used for accounting."""
        return self._distance

    @property
    def d_out(self):
        """The public total budget, or infinity for an unbounded odometer."""
        return self._total_budget

    @property
    def d_mids(self):
        """A snapshot of fixed unreserved allocations, or None for adaptive accounting."""
        with self._lock:
            return None if self._allocations is None else self._allocations.copy()

    @property
    def d_mids_consumed(self):
        """A snapshot of fixed reservations; adaptive contexts report realized loss separately."""
        with self._lock:
            return self._consumed.copy()

    @property
    def query_space(self):
        """The public metric space on which the next query is built."""
        if isinstance(self._domain, Space):
            return self._domain, self._domain.metric
        domain, metric = self.accountant.input_space
        return (self._domain if self._domain is not None else domain), metric

    @property
    def queryable(self):
        """The native queryable; direct use bypasses Context's allocation reports."""
        return self._queryable

    def query(self, **kwargs):
        """Start a query with the next allocation or an optional filter allowance.

        For filter contexts, keyword arguments are passed to :func:`loss_of`.
        Parameter search and estimator fitting require a per-query allowance.
        """
        if self._filter_budget is not None or self._unbounded:
            if kwargs:
                measure, allowance = loss_of(**kwargs)
                if measure != self._measure:
                    raise ValueError("Query privacy measure does not match the context")
                if allowance == float("inf"):
                    raise ValueError("A per-query allowance must be finite")
            else:
                allowance = None
            return Query._bound(self, allowance=allowance)
        if kwargs:
            raise ValueError("Fixed-allocation contexts do not accept per-query privacy arguments")
        with self._lock:
            if self._allocations is not None and not self._allocations:
                raise ValueError("Privacy allowance has been exhausted")
            allowance = self._allowance if self._allocations is None else self._allocations[0]
            return Query._bound(self, allowance=allowance)

    def __call__(self, measurement):
        """Submit a measurement to the context's native accountant."""
        return self._submit(measurement, None)

    def _submit(self, measurement, declared, *, record_certificate=True):
        if not isinstance(measurement, Measurement):
            raise TypeError("Expected a measurement")
        supplied = measurement.input_domain
        if getattr(supplied, "factor", None) is not None and (
                self._domain is None or (supplied.factor, supplied.columns) != (self._domain.factor, self._domain.columns)):
            raise ValueError("The context and measurement factor schemas disagree")
        if _space(measurement.input_space) != _space(self.query_space):
            raise ValueError("The context and measurement input spaces disagree")
        if self._filter_budget is not None or self._unbounded:
            if declared is not None:
                if not measurement.check(self._distance, declared):
                    raise ValueError("The query exceeds its declared privacy allowance")
                if record_certificate:
                    measurement = record_budget_certificate(measurement, declared)
            return self._queryable(measurement)

        # Fixed allocations must reach native admission in reservation order.
        # Reject overlapping submissions, as the native queryable does, but
        # before reserving a second binding-level slot. Run the host finish
        # outside this guard: native admission has already completed by then.
        with self._lock:
            if self._submitting:
                raise OpenDPException("FailedFunction", "The context is already answering a query")
            if self._allocations is not None and not self._allocations:
                raise OpenDPException("FailedFunction", "Privacy allowance has been exhausted")
            allowance = self._allowance if self._allocations is None else self._allocations[0]
            self._submitting = True
        try:
            if not measurement.check(self._distance, allowance):
                raise ValueError("The query exceeds the next privacy allowance")
            if record_certificate:
                measurement = record_budget_certificate(measurement, allowance)
            with self._lock:
                if self._allocations is not None:
                    self._consumed.append(self._allocations.pop(0))
            answer = self._queryable._eval(measurement)
        finally:
            with self._lock:
                self._submitting = False
        return answer if measurement._finish is None else measurement._finish(answer)

    def current_privacy_loss(self):
        """Return reserved fixed allocations or the filter's realized-loss report.

        Reservations include allocations of executions that failed after
        admission; fixed-allocation reports can be conservative after errors.
        """
        if self._filter_budget is not None or self._unbounded:
            return self._queryable.privacy_loss(self._distance)
        with self._lock:
            return self._consumed.copy()

    def remaining_privacy_loss(self):
        """Return unreserved allocations or a conservative remaining filter budget."""
        if self._unbounded:
            raise ValueError("The privacy loss is unbounded")
        if self._filter_budget is not None:
            report = self._queryable.privacy_loss(self._distance)
            spent = report.approx_dp() if self._measure == "approx_dp" else report.approx_zcdp()
            remaining = tuple(_budget_float(max(Fraction(0), cap - Fraction(cost)))
                              if cost != float("inf") else 0.0
                              for cap, cost in zip(self._filter_budget._parameters, spent))
            return PrivacyBudget(**{self._measure: remaining})
        with self._lock:
            return None if self._allocations is None else self._allocations.copy()


@dataclass(frozen=True)
class _Deferred:
    """A query chain with one public constructor parameter to calibrate."""
    make: object


class Query:
    """A public query chain, optionally bound to a Context.

    Stand-alone queries may be resolved without data and released by passing
    ``data`` explicitly. ``output_measure`` is ``'approx_dp'`` or ``'zCDP'``.
    """
    def __init__(self, chain, output_measure, d_in=None, d_out=None, context=None, _wrap_release=None):
        if isinstance(chain, tuple) and len(chain) == 2:
            space = chain
        elif isinstance(chain, (Transformation, Measurement)):
            space = chain.input_space
        else:
            raise TypeError("Expected an input space, transformation, or measurement")
        if context is not None:
            if not isinstance(context, Context):
                raise TypeError("Expected a Context")
            if output_measure != context._measure:
                raise ValueError("Query privacy measure does not match the context")
            if _space(space) != _space(context.query_space):
                raise ValueError("The query and context input spaces disagree")
            env = context
        else:
            if output_measure not in ("approx_dp", "zCDP"):
                raise ValueError("Expected approximate DP or zCDP")
            env = SimpleNamespace(accountant=SimpleNamespace(input_space=space),
                                  _distance=d_in, _measure=output_measure)
        self._context = env
        self._chain = None if isinstance(chain, tuple) else chain
        self._allowance = None if d_out is None else privacy_budget(output_measure, d_out)
        self._wrap_release = _wrap_release
        self._standalone = context is None

    @classmethod
    def _bound(cls, context, chain=None, allowance=None, wrap=None, standalone=False):
        obj = object.__new__(cls)
        obj._context, obj._chain, obj._allowance = context, chain, allowance
        obj._wrap_release, obj._standalone = wrap, standalone
        return obj

    @property
    def output_space(self):
        if self._chain is None:
            return (self._context.accountant.input_space if self._standalone
                    else self._context.query_space)
        if isinstance(self._chain, Transformation):
            return self._chain.output_space
        raise ValueError("A measurement ends the transform chain")

    def _with_chain(self, chain):
        return self._bound(self._context, chain, self._allowance, self._wrap_release, self._standalone)

    def then(self, stage):
        """Append a native computation, partial constructor, or release postprocessor."""
        if self._wrap_release is not None or getattr(self._chain, "_nested_wrap", None) is not None:
            raise TypeError("A nested compositor ends the query")
        if isinstance(self._chain, _Deferred):
            def build(value):
                return self._with_chain(self._chain.make(value)).then(stage)._chain
            return self._with_chain(_Deferred(build))
        if isinstance(self._chain, Measurement):
            if not callable(stage) or isinstance(stage, (Measurement, Transformation, _Partial)):
                raise TypeError("Expected a release postprocessor after a measurement")
            return self._with_chain(self._chain.postprocess(stage))
        if isinstance(stage, _Partial):
            stage = stage(self.output_space)
        if not isinstance(stage, (Transformation, Measurement)):
            raise TypeError("Expected a native transformation or measurement")
        if self._chain is None and _space(stage.input_space) != _space(self.output_space):
            raise ValueError("The query and stage input spaces disagree")
        return self._with_chain(stage if self._chain is None else self._chain >> stage)

    __rshift__ = then

    def __array__(self, dtype=None, copy=None):
        raise TypeError("Query is symbolic; compose an OpenDP operation or call release()")

    def __dir__(self):
        from . import transformations, measurements
        names = (name[5:] for module in (transformations, measurements)
                 for name in dir(module) if name.startswith("then_"))
        return sorted(set(super().__dir__()) | set(_registered) | set(names))

    def __getattr__(self, name):
        """Expose supported ``then_*`` constructors as query methods."""
        from . import transformations, measurements

        constructor = getattr(transformations, "then_" + name, None) or getattr(measurements, "then_" + name, None)
        partial = False
        if constructor is None and name in _registered:
            constructor, partial = _registered[name]
        if constructor is None:
            raise AttributeError(f"Unrecognized constructor: '{name}'. Did you mean to '.release()' first?")

        def make(*args, **kwargs):
            sig = signature(constructor)
            if partial:
                sig = sig.replace(parameters=list(sig.parameters.values())[2:])
            def construct(*a, **kw):
                if partial:
                    def apply(domain, metric):
                        space = domain if isinstance(domain, tuple) and metric is None else (domain, metric)
                        return constructor(*space, *a, **kw)
                    return _Partial(apply)
                return constructor(*a, **kw)
            bound = sig.bind_partial(*args, **kwargs)
            missing = [p.name for p in sig.parameters.values()
                       if p.name not in bound.arguments and p.default is p.empty
                       and p.kind not in (p.VAR_POSITIONAL, p.VAR_KEYWORD)]
            if len(missing) > 1 or (missing and isinstance(self._chain, _Deferred)):
                raise ValueError(f"{name} has unresolved parameters")
            if not missing:
                return self.then(construct(*args, **kwargs))

            def build(value):
                values = sig.bind_partial(*args, **kwargs)
                values.arguments[missing[0]] = value
                return self.then(construct(*values.args, **values.kwargs))._chain
            return self._with_chain(_Deferred(build))
        return make

    def sklearn(self, estimator, *, method=None):
        """Fit an estimator from one calibrated release, or append a fitted
        estimator's verified rowwise stage (`method`, such as "predict").

        The estimator builds its own measurement (or transformation) from the
        query's output space; composing it checks that the spaces agree. A
        `Model` and the wrappers in `opendp.model` fit on a moment table: build
        the context on `model.space` with `unit_of(bounds=...)`.
        """
        from ._estimator import MeasurementMixin, TransformationMixin

        domain, metric = self.output_space
        if method is not None:
            if not isinstance(estimator, TransformationMixin):
                raise TypeError("Expected an estimator with verified rowwise inference")
            return self.then(estimator._rowwise_transformation(domain, metric, method))
        if not isinstance(estimator, MeasurementMixin):
            raise TypeError("Expected an estimator with OpenDP fitting capability")

        distance = self._context._distance
        if self._chain is not None:
            distance = self._chain.map(distance)
        measure, allowance = self._context._measure, self._allowance
        if allowance is None:
            raise ValueError("Estimator fitting requires a per-query privacy allowance")
        return self.then(estimator.make_measurement(domain, metric, measure, distance, allowance))

    def compositor(self, split_evenly_over=None, split_by_weights=None, d_out=None,
                   output_measure=None, alpha=None):
        """Build a nested context, reserving its full cap in the parent on release.

        The returned query does not access data until released. The child may
        continue answering queries after the parent has answered other queries.
        Cross-measure conversion is not supported. A deferred transformation
        is calibrated against the composed child measurement.
        """
        measure = self._context._measure if output_measure is None else output_measure
        if measure != self._context._measure or alpha is not None:
            raise NotImplementedError("Nested measure conversion is not supported")
        budget = self._allowance if d_out is None else privacy_budget(measure, d_out)
        if budget is None:
            raise ValueError("A nested compositor requires a privacy allowance")
        if isinstance(self._chain, _Deferred):
            if split_by_weights is not None:
                split_by_weights = tuple(split_by_weights)

            def build(value):
                transformation = self._chain.make(value)
                if not isinstance(transformation, Transformation):
                    raise ValueError("A nested compositor must follow a transformation")
                nested = self._with_chain(transformation).compositor(
                    split_evenly_over, split_by_weights, budget, output_measure, alpha)
                nested._chain._nested_wrap = nested._wrap_release
                return nested._chain
            return self._with_chain(_Deferred(build))
        if self._chain is not None and not isinstance(self._chain, Transformation):
            raise ValueError("A nested compositor must follow a transformation or input space")
        domain, metric = self.output_space
        if self._context._distance is None:
            raise ValueError("A nested compositor requires an input distance")
        distance = self._context._distance if self._chain is None else self._chain.map(self._context._distance)
        distance = input_distance(domain, metric, distance)
        accountant, shares = _normalize_compositor(domain, metric, distance, measure, budget,
                                                    split_evenly_over, split_by_weights)
        measurement = accountant if self._chain is None else self._chain >> accountant
        def wrap(queryable):
            return Context(accountant, queryable, distance, measure,
                           None if shares is None else shares[0], allocations=shares,
                           filter_budget=budget if shares is None else None, total_budget=budget, domain=domain)
        return Query._bound(self._context, measurement, self._allowance, wrap, self._standalone)

    def resolve(self, allow_transformations=False, bounds=None, T=None):
        """Return the resolved computation without accessing data or spending budget.

        Transformations are returned only when ``allow_transformations`` is true.
        For a missing constructor parameter, ``bounds`` and ``T`` control the
        public binary search used to satisfy the allocated privacy allowance.
        """
        chain = self._chain
        if isinstance(chain, _Deferred):
            if self._allowance is None or self._context._distance is None:
                raise ValueError("Parameter search requires input distance and privacy allowance")
            from ._search import binary_search_param
            def checkable(value):
                result = chain.make(value)
                if not isinstance(result, Measurement):
                    raise ValueError("A measurement is required for parameter search")
                return result
            value = binary_search_param(checkable, self._context._distance,
                                        self._allowance, bounds, T)
            chain = checkable(value)
            chain.param = value
        if isinstance(chain, Transformation) and allow_transformations:
            return chain
        if not isinstance(chain, Measurement):
            raise ValueError("A protected measurement is required before releasing a query")
        if self._allowance is not None and self._context._distance is not None and not chain.check(self._context._distance, self._allowance):
            raise ValueError("The query exceeds its allocated privacy allowance")
        return chain

    def param(self, allow_transformations=False, bounds=None, T=None):
        """Return the discovered parameter, if there is one, without spending budget."""
        return getattr(self.resolve(allow_transformations, bounds, T), "param", None)

    def release(self, data=None, bounds=None, T=None):
        """Execute one measurement and charge its allowance in the native queryable."""
        if not self._standalone and data is not None:
            raise ValueError("Cannot specify data when the query is part of a context")
        if self._standalone and data is None:
            raise ValueError("Cannot release a stand-alone query without data")
        measurement = self.resolve(bounds=bounds, T=T)
        wrap = getattr(measurement, "_nested_wrap", self._wrap_release)
        answer = measurement(data) if self._standalone else self._context._submit(
            measurement, self._allowance, record_certificate=wrap is None)
        return answer if wrap is None else wrap(answer)
