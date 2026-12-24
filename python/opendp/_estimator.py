"""Fitting and rowwise inference protocols used by `Context.sklearn`.

An estimator that learns from one calibrated release implements
`make_measurement`, returning a measurement whose release is the fitted
estimator. A fitted estimator with a verified rowwise stage implements
`_rowwise_transformation`. `opendp.model.Model`, its `EquationFit`s and the
sklearn-style wrappers implement them.
"""

__all__ = ["MeasurementMixin", "TransformationMixin"]


class MeasurementMixin:
    """Learns from one calibrated native release."""

    def make_measurement(self, input_domain, input_metric, output_measure, d_in, d_out):
        """Calibrate a measurement from the input space to the fitted state."""
        raise NotImplementedError


class TransformationMixin:
    """A fitted, bounded, rowwise stage."""

    def _rowwise_transformation(self, domain, metric, method):
        raise NotImplementedError
