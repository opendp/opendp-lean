"""Host suite for the one model class (MOMENT_MODEL_DESIGN.md, stage 6).

Every check goes through the new exports only: `compile_model`,
`make_model_measurement`, `fit_release`, `read_release`, `predict`, and the
table constructors. The checks port the fitting assertions of the old suite
(`tests/python_api.py`, `tests/temporal_regression.py`) by section; the
mapping from each old function to its section here is in
`experiments/hosts.md`.

Run with OPENDP_LEAN_LIBRARY=build/libopendp.dylib PYTHONPATH=python python3 tests/python_model.py
"""
import csv
import math
from pathlib import Path

import numpy as np

import opendp.prelude as dp
from opendp.model import Model, LinearRegression, Ridge, StandardScaler, PCA

FIXTURES = Path(__file__).parent / "fixtures"
checks = 0


def check(label, ok, detail=""):
    global checks
    checks += 1
    if not ok:
        raise AssertionError(f"{label}: {detail}")


def coef(f):
    """An equation fit's intercept, then its coefficients."""
    return np.array([f.intercept, *f.coefficients.values()])


def close(a, b, atol=1e-10):
    a, b = np.asarray(a, dtype=float), np.asarray(b, dtype=float)
    return a.shape == b.shape and bool(np.all(np.abs(a - b) <= atol))


def raises(f):
    try:
        f()
    except (ValueError, dp.OpenDPException):
        return True
    return False


def message(f):
    """The error message of a call that must fail."""
    try:
        f()
    except (ValueError, dp.OpenDPException) as e:
        return str(e)
    raise AssertionError("expected an error")


ROW = [{"per_group": 1}]


def exact(model, rows, equations=None):
    fit = model.fit(rows, bounds=ROW, scale=0.0)
    return fit if equations is None else fit.refit(equations)


# A. Estimators: scaler, ridge, standardized ridge and PCA against numpy
#    (test_native_fitting).

def section_estimators():
    response = [1., 1., 2., 4.]
    for X, fixed in (([[0., 1.], [1., 0.], [2., -1.], [0., 0.]], True),
                     ([[0., -1., 1.], [1., 1., 1.], [2., 3., 1.], [3., 5., 1.]], False)):
        p = len(X[0])
        names = [f"x{i}" for i in range(p)]
        rows = [{**dict(zip(names, x)), "y": y} for x, y in zip(X, response)]
        terms = " + ".join(names)
        model = Model({"scaler": (f"x0 ~ {terms}", {"estimator": "scaler"}),
                       "ridge": (f"y ~ {terms}", {"penalty": {"ridge": 1}}),
                       "standardized": (f"y ~ {terms}", {"penalty": {"ridge": 1}, "standardize": True}),
                       "pca": (f"x0 ~ {terms}", {"estimator": {"pca": 1}})},
                      columns={**{n: 6. for n in names}, "y": 6.}, max_rows=4 if fixed else 6, fixed=fixed)
        fit = exact(model, rows)
        Xn, yn = np.array(X), np.array(response)
        mean, variance = Xn.mean(axis=0), Xn.var(axis=0)
        scales = np.where(variance == 0, 1., np.sqrt(variance))
        centered = Xn - mean
        scatter = centered.T @ centered
        s = fit["scaler"]
        check(f"scaler mean (fixed={fixed})", close(s.mean, mean, 5e-12), s.mean)
        check(f"scaler variance (fixed={fixed})", close(s.variance, variance, 5e-12), s.variance)
        check(f"scaler scale (fixed={fixed})", close(s.scale, scales, 5e-12), s.scale)
        beta = np.linalg.solve(scatter + np.eye(p), centered.T @ yn)
        r = fit["ridge"]
        check(f"ridge coefficients (fixed={fixed})", close(list(r.coefficients.values()), beta, 5e-12), r)
        check(f"ridge intercept (fixed={fixed})", close(r.intercept, yn.mean() - mean @ beta, 5e-12), r)
        Z = centered / scales
        beta_raw = np.linalg.solve(Z.T @ Z + np.eye(p), Z.T @ yn) / scales
        st = fit["standardized"]
        check(f"standardized ridge (fixed={fixed})", close(list(st.coefficients.values()), beta_raw, 5e-12), st)
        check(f"standardized intercept (fixed={fixed})", close(st.intercept, yn.mean() - mean @ beta_raw, 5e-12))
        values, vectors = np.linalg.eigh(scatter)
        loading = np.array(fit["pca"].components).T
        check(f"PCA direction (fixed={fixed})", close(loading @ loading.T, vectors[:, -1:] @ vectors[:, -1:].T, 5e-12))
        check(f"PCA variance (fixed={fixed})", close(fit["pca"].raw["variances"], [values[-1] / 3], 5e-12))
        if fixed:
            check("ridge intercept literal 73/29", math.isclose(r.intercept, 73 / 29, abs_tol=5e-14), r.intercept)
        # One measurement: its map is the plan's then one Gaussian.
        scale = 2.0
        measurement = model.measurement(scale)
        gaussian = model.plan() >> dp.m.then_gaussian(scale=scale)
        bounds = model._bounds([{"per_group": 2 if fixed else 1}])
        check(f"measurement map = plan then Gaussian (fixed={fixed})",
              measurement.map(bounds).delta([0., 1., 2.]) == gaussian.map(bounds).delta([0., 1., 2.]))
        noisy = model.fit(rows, bounds=ROW, scale=scale)
        check(f"a fit is the refit of its own release (fixed={fixed})",
              all(noisy[n].raw == noisy.refit(model.equations)[n].raw for n in model.equations))
    # A release without the response cannot fit a regression of it.
    pca_only = Model({"pca": ("x0 ~ x0 + x1", {"estimator": {"pca": 1}})}, columns={"x0": 6., "x1": 6., "y": 6.},
                     max_rows=6)
    fit = exact(pca_only, [{"x0": 1., "x1": 0., "y": 2.}, {"x0": 0., "x1": 1., "y": 1.}])
    check("refit needing absent statistics fails alone", not fit.refit({"r": "y ~ x0 + x1"})["r"].ok)
    # A width-one zero-scatter PCA still has one direction.
    one = Model({"pca": ("x ~ x", {"estimator": {"pca": 1}})}, columns={"x": 1.}, max_rows=1)
    state = exact(one, [{"x": 1.}])["pca"]
    check("PCA of one zero-scatter column", state.components == [[1.0]] and state.raw["variances"] == [0.0], state.raw)
    # An unrelated large eigenvalue must not hide a trailing rank-one block.
    block = Model({"ridge": ("y ~ a + b + c", {"penalty": {"ridge": 1}}),
                   "pca": ("a ~ a + b + c", {"estimator": {"pca": 3}})},
                  columns={"a": 2.**24, "b": 2., "c": 2., "y": 1.}, max_rows=4)
    rows = [{"a": 2**24, "b": 0, "c": 0, "y": 0}, {"a": -2**24, "b": 0, "c": 0, "y": 0},
            {"a": 0, "b": 1, "c": 1, "y": 1}, {"a": 0, "b": -1, "c": -1, "y": -1}]
    fit = exact(block, rows)
    b0, b1, b2 = fit["ridge"].coefficients.values()
    check("block ridge: b0 = 0", b0 == 0., b0)
    check("block ridge: normal equations of the rank-one block",
          math.isclose(3 * b1 + 2 * b2, 2., abs_tol=5e-14) and math.isclose(2 * b1 + 3 * b2, 2., abs_tol=5e-14),
          (b1, b2))
    second = np.array(fit["pca"].components[1])
    direction = np.array([0., 1., 1.]) / np.sqrt(2.)
    check("block PCA second direction", close(np.outer(second, second), np.outer(direction, direction), 5e-14))
    check("block PCA variances", close(fit["pca"].raw["variances"], np.array([2**49, 4., 0.]) / 3, 5e-14 * 2**49))


# B. One release shared by several equations; refits and reads
#    (test_fitting_from_checked_views).

def section_shared():
    columns = {"x0": 3., "x1": 3., "y": 4., "u": 2.}
    rows = [{"x0": 0., "x1": 1., "y": 1., "u": .5}, {"x0": 1., "x1": 0., "y": 3., "u": 1.},
            {"x0": 2., "x1": -1., "y": 2., "u": -1.}]
    ridge = Model({"ridge": "y ~ x0 + x1"}, columns=columns, max_rows=5)
    shared = Model({"scaler": ("x0 ~ x0 + x1", {"estimator": "scaler"}),
                    "pca": ("x0 ~ x0 + x1", {"estimator": {"pca": 2}}),
                    "ridge3": ("y ~ x0 + x1", {"penalty": {"ridge": 3}}),
                    "ridge": "y ~ x0 + x1"}, columns=columns, max_rows=5)
    alone = exact(ridge, rows)
    joint = exact(shared, rows)
    check("a statistic shared by equations is released once: same fit alone and jointly",
          alone["ridge"].raw["states"] == joint["ridge"].raw["states"])
    refit = alone.refit({"ridge3": ("y ~ x0 + x1", {"penalty": {"ridge": 3}}),
                         "scaler": ("x0 ~ x0 + x1", {"estimator": "scaler"}),
                         "pca": ("x0 ~ x0 + x1", {"estimator": {"pca": 2}})})
    for name in ("ridge3", "scaler", "pca"):
        a = {k: v for k, v in refit[name].raw.items() if k != "variances"}
        b = {k: v for k, v in joint[name].raw.items() if k != "variances"}
        check(f"refit of {name} from the ridge release = its joint fit", a == b, (a, b))
    scaler_only = Model({"scaler": ("x0 ~ x0 + x1", {"estimator": "scaler"})}, columns=columns, max_rows=5)
    diagonal = exact(scaler_only, rows)
    check("the scaler releases squares, not cross products: PCA cannot refit from it",
          not diagonal.refit({"pca": ("x0 ~ x0 + x1", {"estimator": {"pca": 2}})})["pca"].ok)
    check("the scaler's release reads Σx0² = 5", math.isclose(diagonal.release.read("scaler", "x0", "x0")[0], 5.))
    # A noisy release: a statistic read twice is read with no more variance
    # than one column of it.
    noisy = ridge.fit(rows, bounds=ROW, scale=1.0)
    value, variance = noisy.release.read("ridge", "x0", "y")
    check("read: Σ x0·y with its noise variance", variance > 0 and math.isfinite(value), (value, variance))
    check("read: an absent product raises", raises(lambda: noisy.release.read("ridge", "u", "u")))


# C. Weighted least squares and ridge with two responses (test_linear_models).

def section_linear_models():
    with (FIXTURES / "linear_models.csv").open() as fixture:
        reader = csv.reader(fixture)
        names = next(reader)
        public = [list(map(float, row)) for row in reader]
    rows = [dict(zip(names, row)) for row in public]
    columns = {"x1": 2., "x2": 2., "y1": 6., "y2": 3., "w": 1.}
    model = Model({"ols": "y1 + y2 ~ x1 * x2", "ridge": ("y1 + y2 ~ x1 + x2 + x1:x2", {"penalty": {"ridge": 0.125}})},
                  columns=columns, nonnegative=["w"], max_rows=6, weight="w", response_gram=True)
    fit = exact(model, rows)
    ols, ridge = fit["ols"], fit["ridge"]
    check("OLS rank 3 (w = 0 on one row)", ols.rank == 3, ols.rank)
    check("term names", ols.terms == ["x1", "x2", "x1:x2"], ols.terms)
    x1, x2, y1, y2, w = np.array(public).T
    X = np.column_stack((np.ones(len(w)), x1, x2, x1 * x2))
    Y = np.column_stack((y1, y2))
    # The released sums (read through the equation's weight) recover the
    # weighted residual cross products of each fit.
    read = lambda *product: fit.release.read("ols", *product)[0]
    basis = [(), ("x1",), ("x2",), ("x1", "x2")]
    A = np.array([[read(*a, *b) for b in basis] for a in basis])
    B = np.array([[read(*a, y) for y in ("y1", "y2")] for a in basis])
    C = np.array([[read(a, b) for b in ("y1", "y2")] for a in ("y1", "y2")])
    check("released weight total 3/4", A[0, 0] == .75, A[0, 0])
    check("response gram [[17/4, 11/8], [11/8, 2]]", close(C, [[17 / 4, 11 / 8], [11 / 8, 2.]], 1e-14), C)
    expected_residuals = (np.diag([25 / 156, 0.]), [[11 / 54, 91 / 5400], [91 / 5400, 23 / 540]])
    for alpha, state, expected_residual in zip((0., .125), (ols, ridge), expected_residuals):
        check(f"one state for both responses (α={alpha})", len(state.states) == 1, state.states)
        s0 = state.states[0]
        H = np.column_stack((s0["intercept"], s0["coefficients"])).T
        augmented = np.vstack((X * np.sqrt(w[:, None]), np.diag([0., *([alpha ** .5] * 3)])))
        target = np.vstack((Y * np.sqrt(w[:, None]), np.zeros((4, 2))))
        reference = np.linalg.lstsq(augmented, target, rcond=None)[0]
        check(f"weighted fit α={alpha} = augmented least squares (2e-12)", close(H, reference, 2e-12), H)
        residuals = Y - X @ H
        recovered = C - B.T @ H - H.T @ B + H.T @ A @ H
        check(f"residual cross products from the release (α={alpha})",
              close(recovered, residuals.T @ (w[:, None] * residuals), 2e-12) and
              close(recovered, expected_residual, 2e-12), recovered)
        prediction = H.T @ np.array([1., 2., -1., -2.])
        want = (449 / 78, 9 / 2) if alpha == 0 else (5., 19 / 5)
        check(f"prediction at x1=2, x2=-1 = {want}", close(prediction, want, 2e-12), prediction)
    mean = exact(model, rows, {"mean": ("y1 ~ 1", {"weight": "w"})})["mean"]
    check("weighted mean: rank 0, Σ w y1 / 0.75",
          mean.rank == 0 and math.isclose(mean.intercept, sum(r[2] * r[4] for r in public) / .75, abs_tol=1e-14))
    origin = exact(model, rows, {"a": ("y1 ~ 0 + x1", {"weight": "w"}), "b": ("y1 ~ x1 - 1", {"weight": "w"})})
    expected = sum(r[0] * r[2] * r[4] for r in public) / sum(r[0] ** 2 * r[4] for r in public)
    check("no intercept: y1 ~ 0 + x1 = y1 ~ x1 - 1, intercept 0, slope Σwxy/Σwx²",
          origin["a"].raw["states"] == origin["b"].raw["states"] and origin["a"].intercept == 0 and
          math.isclose(origin["a"].coefficients["x1"], expected, abs_tol=1e-14))
    # Predictions through the native predict.
    unweighted = Model({"ols": "y1 ~ x1 + x2"}, columns=columns, max_rows=6)
    ufit = exact(unweighted, rows)
    got = ufit.predict("ols", [{"x1": 2., "x2": -1., "y1": 0., "y2": 0., "w": 0.}])
    s = ufit["ols"]
    want = s.intercept + 2 * s.coefficients["x1"] - s.coefficients["x2"]
    check("predict = intercept + Σ b x", math.isclose(got[0], want, abs_tol=1e-12), (got, want))


# C'. The rest of test_linear_models: unions of equations, local failure,
#     labels, response order, rank.

def section_linear_unions():
    with (FIXTURES / "linear_models.csv").open() as fixture:
        reader = csv.reader(fixture)
        names = next(reader)
        public = [list(map(float, row)) for row in reader]
    rows = [dict(zip(names, row)) for row in public]
    columns = {"x1": 4., "x2": 4., "y": 6., "w": 1.}
    for row in rows:
        row["y"] = row["y1"]
    equations = {"scaler": ("x1 ~ x1 + x2", {"estimator": "scaler"}),
                 "ordinary": ("y ~ x1 + x2", {"penalty": {"ridge": 0.125}}),
                 "pca": ("x1 ~ x1 + x2", {"estimator": {"pca": 1}}),
                 "weighted": ("y ~ x1 + x2", {"weight": "w"})}
    for fixed in (True, False):
        union = Model(equations, columns=columns, nonnegative=["w"], max_rows=6, fixed=fixed)
        reordered = Model(dict(reversed(list(equations.items()))), columns=columns, nonnegative=["w"],
                          max_rows=6, fixed=fixed)
        parts = {n: Model({n: e}, columns=columns, nonnegative=["w"], max_rows=6, fixed=fixed)
                 for n, e in equations.items()}
        joint = exact(union, rows)
        for n, part in parts.items():
            check(f"union fit of {n} = its own plan's fit (fixed={fixed})",
                  joint[n].raw == exact(part, rows)[n].raw, (joint[n].raw, exact(part, rows)[n].raw))
        bounds = [{"per_group": d} for d in (1, 2)]
        check(f"equation order does not change the map (fixed={fixed})",
              all(union.map([b]) == reordered.map([b]) for b in bounds))
        # A noisy draw: each equation of the union equals the same equation
        # refit alone from that draw (a projection, no privacy cost).
        noisy = union.fit(rows, bounds=ROW, scale=0.125)
        for n in equations:
            alone = noisy.refit({n: equations[n]})[n]
            check(f"refit of {n} alone from the union draw = its union fit (fixed={fixed})",
                  {k: v for k, v in alone.raw.items() if k != "variances"} ==
                  {k: v for k, v in noisy[n].raw.items() if k != "variances"})
        sigma = float(union.map([{"per_group": 2}]))
        gaussian = union.plan() >> dp.m.then_gaussian(scale=sigma)
        for d in (1, 2):
            b = union._bounds([{"per_group": d}])
            check(f"measurement map = plan then Gaussian at d={d} (fixed={fixed})",
                  union.measurement(sigma).map(b).delta([0., 1., 2.]) == gaussian.map(b).delta([0., 1., 2.]))

    # A failed statistic fails only the equations that read it: a draw whose
    # weighted mass is negative withholds the weighted fit, not the others.
    union = Model(equations, columns=columns, nonnegative=["w"], max_rows=6)
    clean = exact(union, rows)
    draw = list(clean.release.draw)
    # Find the coordinate of the weighted mass by perturbing each coordinate.
    mass = clean.release.read("weighted")[0]
    target = None
    for j in range(len(draw)):
        probe = list(draw)
        probe[j] = draw[j] - 1e3
        if union.release(probe, 0.).read("weighted")[0] != mass:
            target = j
            break
    check("the weighted mass has a coordinate", target is not None)
    bad = list(draw)
    bad[target] = -1. - (mass - draw[target])
    broken = union.release(bad, 0.).fit()
    check("a nonpositive weighted mass fails the weighted fit", not broken["weighted"].ok, broken["weighted"].raw)
    check("the other equations still fit from that draw",
          all(broken[n].ok for n in ("scaler", "ordinary", "pca")), {n: broken[n].raw for n in broken})

    # Labels: the same columns under other names give the same coefficients.
    relabeled = Model({"r": ("target ~ a + b", {"penalty": {"ridge": 0.125}})},
                      columns={"a": 4., "b": 4., "target": 6.}, max_rows=6)
    renamed = [{"a": r["x1"], "b": r["x2"], "target": r["y"]} for r in rows]
    r = exact(relabeled, renamed)["r"]
    o = clean["ordinary"]
    check("relabeled columns: same coefficients, own names",
          list(r.coefficients.values()) == list(o.coefficients.values()) and r.terms == ["a", "b"])

    # Several responses read one response Gram; permuting responses and terms
    # permutes the state.
    vector = Model({"full": "y1 + y2 ~ x1 + x2", "permuted": "y2 + y1 ~ x2 + x1", "subset": "y2 ~ 0 + x1"},
                   columns={"x1": 4., "x2": 4., "y1": 7., "y2": 7.}, max_rows=6, response_gram=True)
    fit = exact(vector, rows)
    gram = np.array([[fit.release.read("full", a, b)[0] for b in ("y1", "y2")] for a in ("y1", "y2")])
    Y = np.array([[r["y1"], r["y2"]] for r in rows])
    check("response Gram = Σ y yᵀ", close(gram, Y.T @ Y, 1e-12), gram)
    full, permuted = fit["full"].states[0], fit["permuted"].states[0]
    check("permuted responses and terms permute the coefficients",
          close(np.array(permuted["coefficients"]), np.array(full["coefficients"])[::-1, ::-1], 2e-14) and
          close(permuted["intercept"], full["intercept"][::-1], 2e-14))
    x1 = np.array([r["x1"] for r in rows])
    y2 = Y[:, 1]
    check("subset y2 ~ 0 + x1 = Σ x1 y2 / Σ x1²",
          math.isclose(fit["subset"].coefficients["x1"], (x1 @ y2) / (x1 @ x1), abs_tol=1e-14))
    check("y1 ~ y2 refits from the response Gram",
          fit.refit({"swap": "y1 ~ y2"})["swap"].ok)

    # Collinear columns: rank one, the minimum-norm split, the simple slope.
    collinear = Model({"c": "y ~ x1 + x2"}, columns={"x1": 4., "x2": 4., "y": 6.}, max_rows=6)
    least = exact(collinear, [{"x1": r["x1"], "x2": r["x1"], "y": r["y"]} for r in rows])["c"]
    b1, b2 = least.coefficients.values()
    xbar = x1.mean()
    slope = ((x1 - xbar) @ Y[:, 0]) / ((x1 - xbar) @ (x1 - xbar))
    check("collinear: rank 1", least.rank == 1, least.rank)
    check("collinear: equal split summing to the slope",
          math.isclose(b1, b2, abs_tol=2e-14) and math.isclose(b1 + b2, slope, abs_tol=2e-14), (b1, b2, slope))
    # Rank is scale-free: a 2^-25 relative column is dropped, 2^-20 is kept.
    rank_model = Model({"r": "y ~ 0 + x1 + x2"}, columns={"x1": 2.**19, "x2": 2.**19, "y": 1.}, max_rows=2)
    for shift, expected_rank in ((25, 1), (20, 2)):
        for scale in (2.**-10, 2.**18):
            state = exact(rank_model, [{"x1": scale, "x2": 0., "y": 1.},
                                       {"x1": 0., "x2": scale * 2.**-shift, "y": 1.}])["r"]
            check(f"rank {expected_rank} at relative 2^-{shift}, scale {scale}", state.rank == expected_rank, state.rank)

    # The weighted two-response plan's map is no larger than the old plan's
    # recorded map (5.198661249786566e-13, same, 79.14543574963804).
    columns5 = {"x1": 2., "x2": 2., "y1": 6., "y2": 3., "w": 1.}
    weighted = Model({"ols": "y1 + y2 ~ x1 * x2", "ridge": ("y1 + y2 ~ x1 * x2", {"penalty": {"ridge": 0.125}})},
                     columns=columns5, nonnegative=["w"], max_rows=6, weight="w")
    sens = float(weighted.map([{"per_group": 2}]))
    check("map at d=2 no larger than the old 79.14543574963804", sens <= 79.14543574963804 * (1 + 1e-12), sens)


# Design clipping (old `design_clip`, test_formula_design_rows): the fixed
# terms are centered, scaled and pulled into an L2 ball in the row map. The
# state is reported in the raw terms' units (a penalty applies there), and
# predictions read the raw terms.

def section_clip():
    with (FIXTURES / "design_rows.csv").open() as fixture:
        reader = csv.reader(fixture)
        names = next(reader)
        rows = [dict(zip(names, map(float, row))) for row in reader]
    clip = {"radius": 1.5, "center": [1., 0., 2.], "scale": [2., 1., 2.]}
    expected = {"ols": (2., 2., -3., 1.), "ridge": (5 / 18, 283 / 159, -140 / 159, 479 / 477)}
    predictions = {"ols": 8., "ridge": 9427 / 954}
    for fixed in (True, False):
        model = Model({"ols": ("y ~ x1*x2", {"clip": clip}),
                       "ridge": ("y ~ x1*x2", {"clip": clip, "penalty": {"ridge": 0.5}})},
                      columns={"x1": 3., "x2": 2., "y": 7., "w": 2.}, nonnegative=["w"], weight="w",
                      max_rows=5, fixed=fixed)
        fit = exact(model, rows)
        for name in ("ols", "ridge"):
            got = [fit[name].intercept, *fit[name].coefficients.values()]
            check(f"clipped {name}: old literal {expected[name]} (fixed={fixed})", close(got, expected[name], 3e-13), got)
            prediction = fit.predict(name, rows[-1:])[0]
            check(f"clipped {name}: prediction at the last raw row = {predictions[name]} (fixed={fixed})",
                  math.isclose(prediction, predictions[name], abs_tol=3e-13), prediction)
        check(f"clipped terms keep their labels (fixed={fixed})", fit["ols"].terms == ["x1", "x2", "x1:x2"])
    # The old independent check: the effective design t·scale + center.
    expected_t = np.array([[0., 1., -.5], [.5, 1., 0.], [0., .5, -.75], [-.5, 1., -1.], [.5, 1., 1.]])
    effective = expected_t * clip["scale"] + clip["center"]
    design = np.column_stack((np.ones(len(rows)), effective))
    w = np.array([r["w"] for r in rows])
    y = np.array([r["y"] for r in rows])
    gram = design.T @ (w[:, None] * design)
    check("clipped weighted Gram determinant 20", math.isclose(np.linalg.det(gram), 20., abs_tol=1e-11))
    for penalty, name in ((0., "ols"), (.5, "ridge")):
        independent = np.linalg.solve(gram + penalty * np.diag([0, 1, 1, 1]), design.T @ (w * y))
        check(f"clipped {name} = numpy on the effective design", close(independent, expected[name], 3e-13))
    # A clip that clips nothing, with unit scale and zero center, is the plain fit.
    plain = Model({"plain": "y ~ x1 + x2", "wide": ("y ~ x1 + x2", {"clip": {"radius": 100}})},
                  columns={"x1": 3., "x2": 2., "y": 7., "w": 2.}, max_rows=5)
    pf = exact(plain, rows)
    check("an inactive clip is the plain fit",
          close([pf["wide"].intercept, *pf["wide"].coefficients.values()],
                [pf["plain"].intercept, *pf["plain"].coefficients.values()], 1e-12))
    # The noise covariance is reported in the raw units too: β = J γ.
    noisy = Model({"c": ("y ~ x1*x2", {"clip": clip, "variances": True})},
                  columns={"x1": 3., "x2": 2., "y": 7., "w": 2.}, nonnegative=["w"], weight="w", max_rows=5)
    nf = noisy.fit(rows, bounds=ROW, scale=.01)
    if nf["c"].ok:
        cov = np.array(nf["c"].raw["noise_covariance"])
        check("clipped noise covariance is symmetric PSD with variances on its diagonal",
              close(cov, cov.T, 1e-12) and np.all(np.linalg.eigvalsh(cov) > -1e-9) and
              close(np.diag(cov), nf["c"].variances, 1e-15))
    check("a clip with the wrong number of centers is refused",
          raises(lambda: Model({"c": ("y ~ x1 + x2", {"clip": {"radius": 1, "center": [0.]}})},
                               columns={"x1": 3., "x2": 2., "y": 7.}, max_rows=5).plan()))
    check("a clip with a zero scale is refused",
          raises(lambda: Model({"c": ("y ~ x1 + x2", {"clip": {"radius": 1, "scale": [1., 0.]}})},
                               columns={"x1": 3., "x2": 2., "y": 7.}, max_rows=5).plan()))


PARTS = ("python_model_rows", "python_model_estimators", "python_model_mixed", "python_model_formula",
         "python_model_temporal", "python_model_context", "python_model_extras",
         "python_model_moments", "python_model_sugar", "python_model_priors",
         "python_model_splines", "python_model_distributional", "python_model_guide")


if __name__ == "__main__":
    import importlib
    import sys
    sys.path.insert(0, str(Path(__file__).parent))
    for section in (section_estimators, section_shared, section_linear_models, section_linear_unions, section_clip):
        section()
        print(f"{section.__name__}: ok")
    total = checks
    for name in PARTS:
        module = importlib.import_module(name)
        sections = [v for k, v in vars(module).items() if k.startswith("section_") and callable(v)
                    and getattr(v, "__module__", None) == name]
        for section in sections:
            section()
            print(f"{name}.{section.__name__}: ok")
    import python_model
    total += python_model.checks
    print(f"python model suites: {total} checks passed")
