"""B-spline bases bs() (experiments/improvements.md, batch F2)."""
import numpy as np
from scipy.interpolate import BSpline

from python_model import *
from opendp.model import Model
from python_model_estimators import KEYS


RNG = np.random.default_rng(7)
XS = np.r_[np.linspace(-3., 3., 25), [3., 3., -3., 2.5, -.4]]
ROWS = [dict(x=float(x), y=float(np.sin(x) + .1 * RNG.standard_normal())) for x in XS]
COLUMNS = {"x": 3., "y": 5.}
N = len(ROWS)


def basis(x, lo, hi, knots, degree=3):
    """scipy's B-spline functions at x clamped to [lo, hi], less the first (R's intercept = FALSE)."""
    t = np.r_[[lo] * (degree + 1), knots, [hi] * (degree + 1)]
    n = len(t) - degree - 1
    x = np.clip(x, lo, hi)
    B = np.column_stack([BSpline(t, np.eye(n)[i], degree, extrapolate=False)(x) for i in range(n)])
    return np.nan_to_num(B)[:, 1:]


def fit(formula, rows=ROWS, scale=0., **options):
    model = Model({"m": (formula, options)}, columns=COLUMNS, max_rows=N)
    return model.fit(rows, bounds=ROW, scale=scale)["m"]


def ols(B, y):
    X = np.c_[np.ones(len(y)), B]
    return np.linalg.lstsq(X, y, rcond=None)[0]


def coef(f):
    return np.array([f.intercept, *f.coefficients.values()])


Y = np.array([r["y"] for r in ROWS])


def section_bs_knots():
    f = fit("y ~ bs(x, knots = c(-1, 0.5), Boundary.knots = c(-3, 3))")
    B = basis(XS, -3, 3, [-1, .5])
    check("bs(x, knots, Boundary.knots) = OLS on scipy's basis", f.ok and close(coef(f), ols(B, Y), 1e-8),
          (f.raw, ols(B, Y)))
    check("bs() has df = knots + degree coefficients, named bs(x)[j]",
          list(f.coefficients) == [f"bs(x)[{j}]" for j in range(1, 6)], list(f.coefficients))
    g = fit("y ~ bs(x, knots = c(-1, 0.5))")
    check("without Boundary.knots the boundary is the column bound [-3, 3]", close(coef(g), coef(f), 1e-12))


def section_bs_df_degree():
    f = fit("y ~ bs(x, df = 6)")
    B = basis(XS, -3, 3, [-1.5, 0., 1.5])
    check("bs(x, df = 6): three interior knots evenly spaced on the boundary", close(coef(f), ols(B, Y), 1e-8),
          (coef(f), ols(B, Y)))
    f = fit("y ~ bs(x, 4, degree = 1)")
    B = basis(XS, -3, 3, [-1.5, 0., 1.5], degree=1)
    check("bs(x, 4, degree = 1): positional df, linear pieces", close(coef(f), ols(B, Y), 1e-8))


def section_bs_clamps():
    # rows beyond the boundary read the boundary's basis (the last span is closed)
    f = fit("y ~ bs(x, knots = 0, Boundary.knots = c(-2, 2))")
    B = basis(XS, -2, 2, [0.])
    check("x beyond Boundary.knots is clamped to it (x = hi reads the last function)",
          close(coef(f), ols(B, Y), 1e-8), (coef(f), ols(B, Y)))
    check("a clamped basis row at hi is (0, …, 0, 1)", close(basis(np.array([2.5]), -2, 2, [0.])[0], [0, 0, 0, 1]))


def section_bs_composes():
    rows = [dict(r, z=float(i % 3 - 1)) for i, r in enumerate(ROWS)]
    model = Model({"m": ("y ~ bs(x, df = 4):z + bs(x, df = 4)", {})}, columns={**COLUMNS, "z": 1.}, max_rows=N)
    f = model.fit(rows, bounds=ROW, scale=0.)["m"]
    B = basis(XS, -3, 3, [0.])
    z = np.array([r["z"] for r in rows])
    X = np.c_[np.ones(N), B * z[:, None], B]
    ref = np.linalg.lstsq(X, Y, rcond=None)[0]
    check("bs(x):z and bs(x) share one basis field", f.ok and close(coef(f), ref, 1e-8), (f.raw, ref))
    lagged = [dict(r, id=0, t=i) for i, r in enumerate(sorted(ROWS, key=lambda r: r["x"]))]
    model = Model({"m": "y ~ bs(lag(x, 1), df = 4)"}, columns=COLUMNS, keys=KEYS, max_rows=N,
                  series=(["id"], "t"))
    f = exact(model, lagged)["m"]
    xs = np.array([r["x"] for r in lagged]); ys = np.array([r["y"] for r in lagged])
    ref = ols(basis(xs[:-1], -3, 3, [0.]), ys[1:])
    check("bs(lag(x, 1)) reads the basis at the previous row", f.ok and close(coef(f), ref, 1e-8), (f.raw, ref))
    noisy = fit("y ~ bs(x, df = 5)", scale=1.)
    check("a noisy bs() fit releases and fits", noisy.raw is not None)


def section_bs_errors():
    for formula, message in [
        ("y ~ bs(x, df = 2)", "df ≥ degree"),
        ("y ~ bs(x, df = 5, knots = 0)", "not both"),
        ("y ~ bs(x, knots = c(1, 0))", "must increase"),
        ("y ~ bs(x, knots = 4, Boundary.knots = c(-3, 3))", "lo < every knot < hi"),
        ("y ~ bs(x, spar = 1)", "unknown bs() argument"),
    ]:
        try:
            fit(formula)
            check(f"{formula} refused", False)
        except Exception as e:
            check(f"{formula} refused: {message}", message in str(e), str(e))




def difference_penalty(w, sp):
    """λ D′D for second differences of w coefficients, the first fixed at 0."""
    D = np.diff(np.eye(w), 2, axis=0)[:, 1:]
    return sp * D.T @ D


def penalized(B, y, S, extra=None):
    X = np.c_[np.ones(len(y)), B]
    P = np.zeros((X.shape[1],) * 2)
    P[1:, 1:] = S + (0 if extra is None else extra)
    return np.linalg.solve(X.T @ X + P, X.T @ y)


def section_s_pspline():
    B = basis(XS, -3, 3, [-1., 1.])          # k = 6: two interior knots, five coefficients
    S = difference_penalty(6, 2.)
    f = fit("y ~ s(x, k = 6, sp = 2)")
    check("s(x, k, sp) = (X′X + λD′D)⁻¹X′y on the cubic basis", f.ok and close(coef(f), penalized(B, Y, S), 1e-8),
          (f.raw, penalized(B, Y, S)))
    check("s(x, k = 6) has k − 1 coefficients, named s(x)[j]",
          list(f.coefficients) == [f"s(x)[{j}]" for j in range(1, 6)], list(f.coefficients))
    check("s(x, sp = 0) = bs(x) on the same knots",
          close(coef(fit("y ~ s(x, k = 6, sp = 0)")), coef(fit("y ~ bs(x, df = 5)")), 1e-9))
    wiggly, smooth = coef(fit("y ~ s(x, sp = 0.01)")), coef(fit("y ~ s(x, sp = 1000)"))
    check("a large sp flattens the second differences",
          np.abs(np.diff(np.r_[0, smooth[1:]], 2)).max() < np.abs(np.diff(np.r_[0, wiggly[1:]], 2)).max())


def section_s_with_penalties():
    B = basis(XS, -3, 3, [-1., 1.])
    S = difference_penalty(6, 2.)
    f = fit("y ~ s(x, k = 6, sp = 2)", penalty={"ridge": .5})
    check("s() + ridge: the two quadratic penalties add", close(coef(f), penalized(B, Y, S, .5 * np.eye(5)), 1e-8))
    f = fit("y ~ s(x, k = 6, sp = 2)", prior={"sd": 2., "sigma": .5})
    check("s() + prior: S joins the prior precision σ²/sd²",
          close(coef(f), penalized(B, Y, S, .25 / 4 * np.eye(5)), 1e-8))
    X = np.c_[np.ones(N), B]
    A = X.T @ X
    A[1:, 1:] += S + .25 / 4 * np.eye(5)
    check("s() + prior: posterior covariance σ²(X′X + S + σ²/sd²)⁻¹", close(f.posterior["covariance"], .25 * np.linalg.inv(A), 1e-9))
    plain = coef(fit("y ~ s(x, k = 6, sp = 2)"))
    check("s() + lasso at α = 0 is s() alone (coordinate descent)",
          close(coef(fit("y ~ s(x, k = 6, sp = 2)", penalty={"lasso": 0.})), plain, 1e-7))
    lasso = fit("y ~ s(x, k = 6, sp = 2)", penalty={"lasso": .02})
    check("s() + lasso fits", lasso.ok, lasso.raw)
    var = B.var(axis=0)
    f = fit("y ~ s(x, k = 6, sp = 2)", penalty={"ridge": .5}, standardize=True)
    check("s() + standardize: the standardized ridge is α·var per coefficient in raw units",
          close(coef(f), penalized(B, Y, S, np.diag(.5 * var)), 1e-8), (coef(f), penalized(B, Y, S, np.diag(.5 * var))))
    clip = fit("y ~ s(x, k = 6, sp = 2)", clip={"radius": 1e6, "center": [0.] * 5, "scale": [2.] * 5})
    check("s() under a clip that clips nothing = s()", close(coef(clip), plain, 1e-8), (coef(clip), plain))
    check("s() has no sampling covariance (a penalized fit)",
          raises(lambda: Model({"m": ("y ~ s(x, k = 6, sp = 2)", {"standard_errors": True})}, columns=COLUMNS,
                               max_rows=N).fit(ROWS, bounds=ROW, scale=0.)._covariance("m", "sampling")))
    for formula, needle in [("y ~ s(x)", "smoothing parameter"), ("y ~ s(x, k = 3, sp = 1)", "k ≥ 4"),
                            ("y ~ s(x, sp = -1)", "sp ≥ 0")]:
        try:
            fit(formula)
            check(f"{formula} refused", False)
        except Exception as e:
            check(f"{formula} refused: {needle}", needle in str(e), str(e))


def section_spline_names_errors_refits():
    f = fit("y ~ bs(x, df = 4) + bs(x, df = 6)")
    names = list(f.coefficients)
    check("two bases of one column have distinct names", len(names) == 10 and len(set(names)) == 10
          and names[4] == "bs(x)#2[1]", names)
    B = np.c_[basis(XS, -3, 3, [0.]), basis(XS, -3, 3, [-1.5, 0., 1.5])]
    X = np.c_[np.ones(N), B]
    ref = np.linalg.lstsq(X, Y, rcond=None)[0]     # rank deficient: compare fitted values
    check("two bases of one column fit as their union", np.allclose(X @ coef(f), X @ ref, atol=1e-7))
    for cols, formula in [(COLUMNS, "y ~ bs(x, knots = 4)"), ({"x": 0., "y": 5.}, "y ~ bs(x, df = 4)")]:
        got = message(lambda: Model({"m": formula}, columns=cols, max_rows=N).plan())
        check(f"{formula} with bound {cols['x']}: the error names the spline and its boundary",
              "spline basis of 'x'" in got and "column bound" in got, got)
    # a refit keeps the compiled row map: the same bases refit, others are refused
    full = Model({"a": "y ~ bs(x, df = 5)"}, columns={**COLUMNS, "z": 1.}, max_rows=N)
    rows = [dict(r, z=0.) for r in ROWS]
    fitted = exact(full, rows)
    again = fitted.refit({"a": "y ~ 0 + bs(x, df = 5)", "b": "y ~ bs(x, df = 5)"})
    check("a refit with the compiled basis reads its statistics", close(coef(again["b"]), coef(fitted["a"]), 1e-12))
    check("a refit with a basis that was not compiled is refused",
          raises(lambda: fitted.refit({"a": "y ~ bs(z, df = 4)"})))


def section_spline_predict_iv():
    f = fit("y ~ bs(x, knots = c(-1, 0.5))")
    model = Model({"m": "y ~ bs(x, knots = c(-1, 0.5))"}, columns=COLUMNS, max_rows=N)
    fitted = exact(model, ROWS)
    grid = np.r_[-3.5, -3., -1., 0., .7, 3., 4.]
    got = fitted.predict("m", [dict(x=float(x), y=0.) for x in grid])
    ref = np.c_[np.ones(len(grid)), basis(grid, -3, 3, [-1, .5])] @ coef(f)
    check("predictions at public rows = the clamped basis times the coefficients (beyond the bound too)",
          close(got, ref, 1e-9), (got, ref))
    # IV with s(): penalized two-stage least squares on the projected design
    rng = np.random.default_rng(3)
    w = rng.uniform(-1, 1, N)
    d = np.clip(w + .5 * rng.standard_normal(N), -3, 3)
    y = np.clip(Y + d, -5, 5)
    rows = [dict(r, w=float(a), d=float(b), y=float(c)) for r, a, b, c in zip(ROWS, w, d, y)]
    m = Model({"m": "y ~ s(x, k = 6, sp = 2) + iv(d, w)"}, columns={**COLUMNS, "w": 1., "d": 3.}, max_rows=N)
    f = exact(m, rows)["m"]
    B = basis(XS, -3, 3, [-1., 1.])
    Zm = np.c_[np.ones(N), B, w]
    dhat = Zm @ np.linalg.lstsq(Zm, d, rcond=None)[0]
    Xh = np.c_[np.ones(N), B, dhat]
    P = np.zeros((7, 7)); P[1:6, 1:6] = difference_penalty(6, 2.)
    ref = np.linalg.solve(Xh.T @ Xh + P, Xh.T @ y)
    check("s() + iv(): penalized 2SLS on the projected design", f.ok and close(coef(f), ref, 1e-7), (f.raw, ref))
