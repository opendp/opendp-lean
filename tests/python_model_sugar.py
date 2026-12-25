"""Formula sugar, effects and tests (experiments/improvements.md, batch F1).

The sugar is parsing only: each sugared formula must give the same plan (map)
and the same fit as its hand expansion. Effects and tests are host arithmetic
on released covariances, checked against numpy and scipy."""
import math

import numpy as np

from python_model import *
from python_model_mixed import COV_COLUMNS, TIMED, PLAIN, PERSON3, ragged, table
from opendp.model import Model


XS = [-2., -1., 0., 1., 2., 3., .5, -1.5]
ROWS = [dict(x=x, z=-1 - x + i % 3, y=3 + 2 * x - .5 * x * x + (-1) ** i * .25, o=.5 * i)
        for i, x in enumerate(XS)]
COLUMNS = {"x": 3., "z": 6., "y": 20., "o": 4.}
N = len(ROWS)


def same(sugar, plain, columns=COLUMNS, rows=ROWS, bounds=ROW, **cfg):
    a = Model({"m": sugar}, columns=columns, **cfg)
    b = Model({"m": plain}, columns=columns, **cfg)
    fa = a.fit(rows, bounds=bounds, scale=0.)["m"].raw
    fb = b.fit(rows, bounds=bounds, scale=0.)["m"].raw
    fitted = "error" not in fa and (fa.get("states") or fa.get("state"))
    return bool(fitted) and float(a.map(bounds)) == float(b.map(bounds)) and fa == fb, (fa, fb)


def error(formula, columns=COLUMNS, **cfg):
    try:
        Model({"m": formula}, columns=columns, max_rows=N, **cfg).plan()
    except ValueError as e:
        return str(e)
    return ""


def section_sugar_is_its_expansion():
    for sugar, plain in [("y ~ poly(x, 3)", "y ~ x + I(x^2) + I(x^3)"),
                         ("y ~ I(x*z) + x", "y ~ x:z + x"),
                         ("y ~ I(x^2*z)", "y ~ x:x:z"),
                         ("y ~ x/z", "y ~ x + x:z"),
                         ("y ~ (x + z)*o", "y ~ x + z + o + x:o + z:o"),
                         ("y ~ x:poly(z, 2)", "y ~ x:z + x:I(z^2)")]:
        ok, detail = same(sugar, plain, max_rows=N)
        check(f"{sugar} = {plain}: same map and exact fit", ok, detail)
    rows = table(ragged)
    for sugar, plain in [("y ~ x + (1 + t || id)", "y ~ x + (1 | id) + (0 + t | id)"),
                         ("y ~ x + (1 | id/site)", "y ~ x + (1 | id) + (1 | id:site)"),
                         ("y ~ x + (1 + t || id/site)",
                          "y ~ x + (1 | id) + (0 + t | id) + (1 | id:site) + (0 + t | id:site)")]:
        ok, detail = same(sugar, plain, COV_COLUMNS, rows, PERSON3, **PLAIN)
        check(f"{sugar} = {plain}: same map and exact fit", ok, detail)
    # `||` drops the covariance between the intercept and the slope: one parameter fewer
    def components(formula):
        f = exact(Model({"m": formula}, columns=COV_COLUMNS, **PLAIN), rows)["m"]
        return f.covariance and len(f.covariance["parameters"])
    full, split = components("y ~ x + (1 + t | id)"), components("y ~ x + (1 + t || id)")
    check("(1 + t || id) has one variance parameter fewer than (1 + t | id)",
          full and split and split == full - 1, (full, split))
    nested = components("y ~ x + (1 | id/site)")
    check("(1 | id/site) fits two variance components and the residual", nested == 3, nested)
    timed = {k: v for k, v in TIMED.items() if k != "residual_lag"}
    ok, detail = same("y ~ x + t + (1 | id) + ar(slot, id)", ("y ~ x + t + (1 | id)", {"residual_lag": True}),
                      COV_COLUMNS, rows, PERSON3, **timed)
    check("ar(slot, id) = the lag-one residual on the series (id, slot)", ok, detail)
    ok, detail = same("y ~ x + t + (1 | id) + ar(time = slot, gr = id, p = 1)",
                      "y ~ x + t + (1 | id) + ar(slot, id)", COV_COLUMNS, rows, PERSON3, **timed)
    check("ar() with named arguments = positional", ok, detail)
    fit = exact(Model({"m": "y ~ x + t + (1 | id) + ar(slot, id)"}, columns=COV_COLUMNS, **timed), rows)["m"]
    check("ar(): the fit has the lag-one variance component", fit.ok and fit.covariance is not None, fit.raw)


def section_sugar_against_numpy():
    x = np.array(XS)
    y = np.array([r["y"] for r in ROWS])
    f = exact(Model({"m": "y ~ poly(x, 2)"}, columns=COLUMNS, max_rows=N), ROWS)["m"]
    want = np.polynomial.polynomial.polyfit(x, y, 2)
    check("poly(x, 2): raw-power coefficients = numpy polyfit", close([f.intercept, *f.coefficients.values()], want, 1e-9),
          (f.raw, want))
    check("poly(x, 2): terms are named x and x^2", f.terms == ["x", "x^2"], f.terms)
    z = np.array([r["z"] for r in ROWS])
    f = exact(Model({"m": "y ~ x + I(x*z)"}, columns=COLUMNS, max_rows=N), ROWS)["m"]
    X = np.c_[np.ones(N), x, x * z]
    check("I(x*z) = OLS on the product column", close([f.intercept, *f.coefficients.values()],
                                                       np.linalg.lstsq(X, y, rcond=None)[0], 1e-9), f.raw)


def section_sugar_errors():
    for formula, needle in [("y ~ poly(x, 0)", "positive degree"),
                            ("y ~ I(x + z)", "products and whole powers"),
                            ("y ~ x^2", "I(x^2)"),
                            ("y ~ x + ar(slot, id, 2)", "p = 1"),
                            ("y ~ x + ar(slot, id, lag = 1)", "unknown ar() argument 'lag'")]:
        cfg = {k: v for k, v in TIMED.items() if k not in ("residual_lag", "max_rows")} if "ar(" in formula else {}
        got = error(formula, {**COLUMNS, "t": 4.}, **cfg)
        check(f"{formula} is refused: {needle}", needle in got, got)
    cfg = {k: v for k, v in TIMED.items() if k != "max_rows"}
    got = error("y ~ x + ar(slot, id)", {**COLUMNS, "t": 4.}, **cfg)
    check("ar() and residual_lag together are refused", "not both" in got, got)


def section_effects_and_tests():
    x = np.array(XS)
    z = np.array([r["z"] for r in ROWS])
    y = np.array([r["y"] for r in ROWS])
    X = np.c_[np.ones(N), x, z]
    b = np.linalg.lstsq(X, y, rcond=None)[0]
    e = y - X @ b
    S = e @ e / (N - 3) * np.linalg.inv(X.T @ X)
    model = Model({"m": ("y ~ x + z", {"standard_errors": True, "variances": True, "response_gram": True})},
                  columns=COLUMNS, max_rows=N)
    fit = exact(model, ROWS)
    value, se = fit.contrast("m", {"x": 1., "z": -1.}, covariance="total")
    c = np.array([0., 1., -1.])
    check("contrast with the total covariance = numpy OLS (exact release)",
          math.isclose(value, c @ b, abs_tol=1e-9) and math.isclose(se, math.sqrt(c @ S @ c), rel_tol=1e-9),
          (value, se, c @ b, math.sqrt(c @ S @ c)))
    wald = fit.wald("m", [{"x": 1.}, ({"z": 1.}, .5)])
    L = np.array([[0., 1., 0.], [0., 0., 1.]])
    d = L @ b - np.array([0., .5])
    W = d @ np.linalg.inv(L @ S @ L.T) @ d
    from scipy.stats import chi2
    check("Wald test of two hypotheses = numpy statistic, df 2",
          math.isclose(wald["statistic"], W, rel_tol=1e-9) and wald["df"] == 2, (wald, W))
    check("Wald p-value = scipy chi2.sf", math.isclose(wald["p_value"], chi2.sf(W, 2), rel_tol=1e-9, abs_tol=1e-300),
          (wald["p_value"], chi2.sf(W, 2)))
    for stat, df in [(.3, 1), (3.8, 1), (12., 3), (40., 5), (200., 7), (2., 10)]:
        from opendp.model import _chi2_sf
        check(f"chi-square tail at {stat} on {df} df = scipy", math.isclose(_chi2_sf(stat, df), chi2.sf(stat, df),
                                                                         rel_tol=1e-10, abs_tol=1e-300))
    at = [dict(x=v, z=1., y=0., o=0.) for v in (-1., 0., 2.)]
    pred, se = fit.effects("m", at)
    A = np.c_[np.ones(3), [-1., 0., 2.], np.ones(3)]
    check("effects: predictions at public rows = A b", close(pred, A @ b, 1e-9), (pred, A @ b))
    check("effects: standard errors = sqrt(diag(A S A'))", close(se, np.sqrt(np.diag(A @ S @ A.T)), 1e-9),
          (se, np.sqrt(np.diag(A @ S @ A.T))))
    tss = np.sum((y - y.mean()) ** 2)
    check("R² = 1 - RSS/TSS", close(fit["m"].r_squared, [1 - e @ e / tss], 1e-9), fit["m"].r_squared)
    noisy = model.fit(ROWS, bounds=ROW, scale=.01)  # small noise: the released RSS stays positive
    _, se_noise = noisy.contrast("m", {"x": 1.})
    _, se_total = noisy.contrast("m", {"x": 1.}, covariance="total")
    _, se_sampling = noisy.contrast("m", {"x": 1.}, covariance="sampling")
    check("with noise: total variance = sampling + noise",
          math.isclose(se_total ** 2, se_noise ** 2 + se_sampling ** 2, rel_tol=1e-9), (se_noise, se_sampling, se_total))
    check("an unknown term is refused by name", raises(lambda: fit.contrast("m", {"w": 1.})))
    plain = exact(Model({"m": "y ~ x"}, columns=COLUMNS, max_rows=N), ROWS)
    check("the total covariance needs standard_errors", raises(lambda: plain.wald("m", [{"x": 1.}])))
    # effects read the model's own design: a product term at the row
    inter = exact(Model({"m": ("y ~ x*z", {"standard_errors": True, "variances": True})}, columns=COLUMNS,
                        max_rows=N), ROWS)
    pred, _ = inter.effects("m", at)
    want = inter.predict("m", at)
    check("effects: predictions = predict on a product design", close(pred, want, 1e-9), (pred, want))
    # with an offset, predictions add it; the design for the SEs does not include it
    off = exact(Model({"m": ("y ~ x + offset(o)", {"variances": True})}, columns=COLUMNS, max_rows=N), ROWS)
    rows = [dict(x=v, z=0., y=0., o=w) for v, w in ((-1., .5), (0., 1.), (2., 3.))]
    pred, se = off.effects("m", rows, covariance="noise")
    C = np.array(off["m"].raw["noise_covariance"])
    A = np.c_[np.ones(3), [-1., 0., 2.]]
    check("effects with an offset: predictions = predict", close(pred, off.predict("m", rows), 1e-9),
          (pred, off.predict("m", rows)))
    check("effects with an offset: SEs from the design without the offset",
          close(se, np.sqrt(np.maximum(np.diag(A @ C @ A.T), 0.)), 1e-12), (se, np.diag(A @ C @ A.T)))
