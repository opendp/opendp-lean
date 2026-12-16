"""Fit estimators through a native sequential privacy compositor."""

from dataclasses import dataclass
from operator import index

from ._backend import Measurement, PrivacyBudget, Transformation, _budget_float, make_adaptive_composition
from ._privacy import input_distance, loss_of, privacy_budget, record_budget_certificate, unit_of

__all__ = ["Context", "loss_of", "unit_of"]


class Context:
    """A bounded dataset and equal allocations managed by a native queryable."""

    def __init__(self, accountant, queryable, distance, measure, allowance):
        self.accountant = accountant
        self._queryable = queryable
        self._distance = distance
        self._measure = measure
        self._allowance = allowance

    @classmethod
    def compositor(cls, data, privacy_unit, privacy_loss, *, domain, split_evenly_over):
        """Create a compositor on an explicit domain with equal query allowances."""
        metric, distance = privacy_unit
        measure, allowance = privacy_loss
        budget = privacy_budget(measure, allowance)
        distance = input_distance(domain, metric, distance)
        count = index(split_evenly_over)
        if isinstance(split_evenly_over, bool) or count <= 0:
            raise ValueError("Expected a positive allocation count")
        share = PrivacyBudget(**{measure: tuple(_budget_float(value/count) for value in budget._parameters)})
        accountant = make_adaptive_composition(domain, metric, distance, [share]*count)
        if not accountant.check(distance, budget):
            raise ValueError("The composed allocations exceed the declared privacy allowance")
        return cls(accountant, accountant(data), distance, measure, share)

    def query(self):
        """Start a query with one native allocation."""
        return Query(self)


@dataclass(frozen=True)
class Query:
    _context: Context
    _chain: object = None

    @property
    def output_space(self):
        if self._chain is None:
            return self._context.accountant.input_space
        if isinstance(self._chain, Transformation):
            return self._chain.output_space
        raise ValueError("A measurement ends the transform chain")

    def then(self, stage):
        if isinstance(self._chain, Measurement) or not isinstance(stage, (Transformation, Measurement)):
            raise TypeError("Expected a native transformation or measurement")
        if self._chain is None and stage.input_space != self.output_space:
            raise ValueError("The query and stage input spaces disagree")
        return Query(self._context, stage if self._chain is None else self._chain >> stage)

    __rshift__ = then

    def sklearn(self, estimator, *, method=None):
        """Fit an independent clone or append a verified rowwise inference stage."""
        from .fitting import MeasurementMixin, TransformationMixin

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
        prototype = estimator.__sklearn_clone__()
        measure, allowance = self._context._measure, self._context._allowance
        measurement = prototype.make_measurement(domain, metric, measure, distance, allowance)

        def finish(state):
            fitted = prototype.__sklearn_clone__()
            fitted._ingest_release(state)
            return fitted

        return self.then(measurement.postprocess(finish))

    def release(self):
        """Execute one measurement and charge its allowance in the native queryable."""
        if not isinstance(self._chain, Measurement):
            raise ValueError("A protected measurement is required before releasing a query")
        if not self._chain.check(self._context._distance, self._context._allowance):
            raise ValueError("The query exceeds its allocated privacy allowance")
        return self._context._queryable(record_budget_certificate(self._chain, self._context._allowance))
