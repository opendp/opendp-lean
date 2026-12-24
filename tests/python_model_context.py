"""Fitting inside a Context and the verified rowwise prediction (the sklearn
mixins of MOMENT_MODEL_DESIGN.md, "Host surface"). Ports the `.sklearn(`
checks of the old suite: tests/python_api.py test_formula_design_rows (the
protected rowwise prediction at the end), test_formula_factor_rows (the
trained context and the label prediction), test_estimator_api (context
accounting, resolution, clones, failed ingest), check_mixed_covariance and
tests/temporal_regression.py (a mixed and a lagged model fitted in a context).

A Context is built on a model's table space (`model.space`), with rows
packed by `model.pack` and bounds as the privacy unit (`model.privacy_unit`).

Run: OPENDP_LEAN_LIBRARY=build/libopendp.dylib PYTHONPATH=python:tests python3 tests/python_model_context.py
"""
from python_model import *
import python_model

from opendp._estimator import MeasurementMixin, TransformationMixin


def _rows(name):
    with (FIXTURES / name).open() as fixture:
        reader = csv.reader(fixture)
        names = next(reader)
        return [dict(zip(names, (v if not v.replace(".", "").replace("-", "").isdigit() else float(v)
                                 for v in row))) for row in reader]


def _context(model, rows, rho, bounds=ROW, split=1):
    return dp.Context.compositor(model.pack(rows), model.privacy_unit(bounds), dp.loss_of(rho=rho),
                                 domain=model.space, split_evenly_over=split)


def section_model_in_context():
    rows = _rows("design_rows.csv")
    model = Model({"m": "y ~ x1*x2"}, columns={"x1": 3., "x2": 2., "y": 7., "w": 2.}, nonnegative=["w"],
                  weight="w", max_rows=5)
    check("Model and the wrappers are fitting estimators",
          isinstance(model, MeasurementMixin) and isinstance(LinearRegression(), MeasurementMixin)
          and isinstance(LinearRegression(), TransformationMixin))
    context = _context(model, rows, 1e30, split=2)
    query = context.query().sklearn(model)
    resolved = query.resolve()
    check("resolution consumes no allocation", not context.current_privacy_loss()
          and len(context.remaining_privacy_loss()) == 2)
    allowance = context.remaining_privacy_loss()[0]
    direct = model.make_measurement(model.space, model.space.metric, "zCDP", model._bounds(ROW), allowance)
    probes = [0., .5, 1.]
    for k in (1, 2, 3):
        check(f"the context's measurement is the model's calibrated measurement (map at per_group {k})",
              resolved.map([{"per_group": k}]).delta(probes) == direct.map([{"per_group": k}]).delta(probes))
    fit = query.release()
    check("one release consumes one allocation", len(context.current_privacy_loss()) == 1
          and len(context.remaining_privacy_loss()) == 1)
    expected = exact(model, rows)["m"]
    check("a context fit at rho 1e30 is the weighted least squares fit (1e-8)",
          close([fit["m"].intercept, *fit["m"].coefficients.values()],
                [expected.intercept, *expected.coefficients.values()], 1e-8))
    check("a context fit refits from its own release", fit.refit({"a": "y ~ x1"})["a"].ok)
    other = Model({"m": "y ~ x1"}, columns={"x1": 3., "x2": 2., "y": 7., "w": 2.}, max_rows=5)
    check("a model on a different table is refused by the context", raises(lambda: context.query().sklearn(other)))


def section_wrappers_in_context():
    X = [[3., 4.], [6., 8.], [0., -1.], [1., 0.], [2., 2.], [-1., 3.]]
    y = [2. + x1 - x2 for x1, x2 in X]
    estimator = LinearRegression()
    model = estimator.model(2, bound=8., y_bound=10., max_rows=8)
    rows = [{"x0": a, "x1": b, "y": t} for (a, b), t in zip(X, y)]
    context = _context(model, rows, 1e30, split=3)
    query = context.query().sklearn(estimator)
    estimator.set_params(fit_intercept=False)
    first, second = query.release(), query.release()
    check("two releases: two allocations", len(context.current_privacy_loss()) == 2)
    check("each release is a fitted clone; the prototype stays unfitted",
          first is not second and first is not estimator and getattr(estimator, "fit_", None) is None)
    check("parameters are captured when the query is built", first.get_params()["fit_intercept"])
    check("the clone's coefficients: 1, -1 and intercept 2 (1e-6)",
          close(first.coef_, [1., -1.], 1e-6) and abs(first.intercept_ - 2.) < 1e-6, (first.coef_, first.intercept_))
    scaler = StandardScaler()
    scaled = scaler.model(2, bound=8., max_rows=8)
    sc = _context(scaled, [{"x0": a, "x1": b} for a, b in X], 1e30)
    fitted = sc.query().sklearn(scaler).release()
    check("a scaler fitted in a context: means (1.833.., 2.666..) (1e-6)",
          close(fitted.mean_, np.mean(X, axis=0), 1e-6), fitted.mean_)
    check("a scaler has no rowwise stage", raises(lambda: fitted._rowwise_transformation(None, None, "predict")))

    class Failing(LinearRegression):
        pass
    failing = Failing()
    tiny = _context(model, rows, 1e-12)
    query = tiny.query().sklearn(failing)
    try:
        out = query.release()
        failed = False
    except (ValueError, dp.OpenDPException):
        failed = True
        out = None
    check("a release at rho 1e-12 gives a fitted clone or a stated failure", failed or out is not failing)
    check("the allocation is spent either way", len(tiny.current_privacy_loss()) == 1)


def section_rowwise_prediction():
    rows = _rows("design_rows.csv")
    clip = {"radius": 1.5, "center": [1., 0., 2.], "scale": [2., 1., 2.]}
    model = Model({"ols": ("y ~ x1*x2", {"clip": clip})}, columns={"x1": 3., "x2": 2., "y": 7., "w": 2.},
                  nonnegative=["w"], weight="w", max_rows=5)
    fit = exact(model, rows)
    rowwise = fit.inference("ols")
    out = rowwise(model.pack(rows))
    public = fit.predict("ols", rows)
    check("rowwise prediction: the last field of each row = the public prediction",
          close([row[-1][0] for row in out], public, 1e-12), ([row[-1] for row in out], public))
    check("rowwise prediction at the last row = 8 (the old literal)", abs(out[-1][-1][0] - 8.) < 3e-13)
    check("the source fields pass through", [row[:4] for row in out] ==
          [[[r["x1"]], [r["x2"]], [r["y"]], [r["w"]]] for r in rows])
    check("rowwise map: the bounds pass through", rowwise.map([{"per_group": 2}]) == [{"by": (), "per_group": 2}])
    check("the output rows are members of its output domain", rowwise.output_domain.member(out))
    # Inside a context: fit a model on the predicted table (rho 1e30: near exact).
    context = _context(model, rows, 1e30)
    query = context.query() >> rowwise
    # The output fields: the source columns, the mapped design fields, then the prediction.
    names = ["x1", "x2", "y", "w"] + [f"m{i}" for i in range(sum(map(len, out[0])) - 5)] + ["p"]
    after = Model({"p": "p ~ x1"}, columns=dict.fromkeys(names, 1.), max_rows=5, space=query.output_space[0])
    after_fit = query.sklearn(after).release()["p"]
    x1 = [r["x1"] for r in rows]
    n, sx, sy = len(x1), sum(x1), sum(public)
    sxx, sxy = sum(x * x for x in x1), sum(x * y for x, y in zip(x1, public))
    slope = (n * sxy - sx * sy) / (n * sxx - sx * sx)
    check("a fit on the predicted table = least squares of the public predictions on x1",
          after_fit.ok and close([after_fit.intercept, *after_fit.coefficients.values()],
                                 [(sy - slope * sx) / n, slope], 1e-6),
          (after_fit.intercept, after_fit.coefficients))
    # Factors: a label prediction through the model's indicator fields.
    frows = _rows("factor_rows.csv")
    levels = ["B", "C", "A"]
    fmodel = Model({"f": "y ~ x * factor(g)"}, columns={"g": None, "x": 2., "y": 4., "w": 2.},
                   factors={"g": {"levels": levels, "reference": "A", "other": "C"}}, nonnegative=["w"],
                   weight="w", max_rows=8)
    ffit = exact(fmodel, frows)
    fout = ffit.inference("f")(fmodel.pack(frows))
    check("factor model: rowwise = public predictions",
          close([row[-1][0] for row in fout], ffit.predict("f", frows), 1e-12))
    check("factor model: prediction for label C at x = 2 is 2",
          abs(ffit.inference("f")(fmodel.pack([{"g": "C", "x": 2., "y": 0., "w": 0.}]))[0][-1][0] - 2.) < 3e-13)
    # The wrappers: a fitted clone's rowwise stage through Context.sklearn(method="predict").
    estimator = LinearRegression()
    emodel = estimator.model(1, bound=2., y_bound=5., max_rows=6)
    erows = [{"x0": x, "y": 2 * x + 1} for x in (-1., -.5, 0., .5, 1., 1.5)]
    fitted = _context(emodel, erows, 2.**40).query().sklearn(estimator).release()
    inference = _context(emodel, erows, .5).query().sklearn(fitted, method="predict")
    check("Context.sklearn(method='predict') is the fitted clone's rowwise stage",
          close([r[-1][0] for r in inference._chain(emodel.pack(erows))], fitted.predict([[r["x0"]] for r in erows]), 1e-9))
    check("an unfitted estimator has no rowwise stage",
          raises(lambda: LinearRegression()._rowwise_transformation(None, None, "predict")))
    # Lags are refused: a rowwise stage sees one row.
    series = Model({"ar": "y ~ lag(y, 1)"}, columns={"y": 4.}, keys={"id": "equality", "t": "index"},
                   max_rows=8, series=(["id"], "t"), invariants=[{"by": ["t"], "key_range": [4]}])
    srows = [{"id": 0, "t": t, "y": float(t)} for t in range(4)]
    sfit = series.fit(srows, bounds=[{"by": ["id"], "num_groups": 1, "per_group": 4}], scale=0.)
    check("an equation with lags has no rowwise prediction", raises(lambda: sfit.inference("ar")))


def section_mixed_in_context():
    frame = [dict(id=i, site=s, slot=t, x=x, t=tt, y=yy) for i, s, t, x, tt, yy in
             zip([0, 0, 0, 1, 1, 2, 2, 2], [0, 1, 0, 0, 1, 1, 0, 1], [0, 1, 2, 0, 3, 2, 3, 1],
                 [2, 1, 2, 0, 1, 1, 0, 3], [-1, 0, 1, -1, 2, 1, 2, 0], [1, 2, 4, 3, 1, 2, -2, 1])]
    model = Model({"m": "y ~ x + t + (1 + t | id) + (1 | site)"}, columns={"x": 3., "t": 4., "y": 4.},
                  keys={"id": "equality", "site": "equality", "slot": "index"}, max_rows=9)
    bounds = [{"by": ["id"], "num_groups": 1, "per_group": 3, "exclusive": True}]
    fit = _context(model, frame, 1e30, bounds).query().sklearn(model).release()
    check("mixed model in a context at rho 1e30: fixed effects (207/142, 18/71, -39/71) (1e-8)",
          close([fit["m"].intercept, *fit["m"].coefficients.values()], [207 / 142, 18 / 71, -39 / 71], 1e-8))
    check("mixed model in a context: variance components reported", fit["m"].covariance is not None)


if __name__ == "__main__":
    for section in (section_model_in_context, section_wrappers_in_context, section_rowwise_prediction,
                    section_mixed_in_context):
        section()
        print(f"{section.__name__}: ok")
    print(f"python model context: {python_model.checks} checks passed")
