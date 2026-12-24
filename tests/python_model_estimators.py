"""Port of tests/python_api.py lines 3219-4198 (test_estimator_api, the
moment-workload and calendar checks after it, check_bound_fit_overflow,
check_formula_fit_availability, check_penalty_path_availability) onto
opendp.model. The mapping is in e_estimators.map.md.

Run: OPENDP_LEAN_LIBRARY=build/libopendp.dylib PYTHONPATH=python:tests python3 e_estimators.py
"""
from python_model import *
import python_model

from opendp._privacy import calibrate, privacy_budget

KEYS = {"id": "equality", "t": "index"}


def _calibrated(model, bounds, budget):
    """Calibrate a model's measurement, remembering the chosen scale."""
    scales = {}

    def make(scale):
        measurement = model.measurement(scale)
        scales[measurement] = scale
        return measurement

    passing = calibrate(make, model._bounds(bounds), budget)
    return passing, scales[passing]


# E. The sklearn-like wrappers and the calibrated fit (test_estimator_api).

def section_estimator_api():
    # Privacy declarations used by the wrappers.
    check("loss_of(epsilon=1) = loss_of(epsilon=1, delta=0)", dp.loss_of(epsilon=1.) == dp.loss_of(epsilon=1., delta=0.))
    check("unit_of(absolute=1)", dp.unit_of(absolute=1.) == (dp.absolute_distance(T=float), 1.))
    check("unit_of(l1=2)", dp.unit_of(l1=2.) == (dp.l1_distance(T=float), 2.))
    check("unit_of(l2=3)", dp.unit_of(l2=3.) == (dp.l2_distance(T=float), 3.))
    check("unit_of(local=True)", dp.unit_of(local=True) == (dp.discrete_distance(), 1))
    check("loss_of rejects epsilon with rho", raises(lambda: dp.loss_of(epsilon=1., rho=.5, delta=1e-6)))
    check("unit_of rejects two distances", raises(lambda: dp.unit_of(contributions=1, changes=1)))
    check("unit_of(changes=1) is two edits", dp.unit_of(changes=1)[1] == 2)

    loss = dp.loss_of(epsilon=1., delta=1e-6)
    X = [[3., 4.], [6., 8.], [0., -1.], [1., 0.]]
    y = [2., 120., -1., 40.]
    # Four rows: at epsilon 1 the noisy count is often nonpositive, which
    # fails the fit (it raises); a strong budget keeps this check deterministic.
    strong = dp.loss_of(epsilon=1e9, delta=1e-6)
    model = LinearRegression()
    check("fit returns the estimator", model.fit(X, y, privacy_loss=strong, bound=8., y_bound=120.) is model)
    check("two coefficients, two predictions",
          len(model.coef_) == 2 and len(model.predict(X[:2])) == 2 and all(map(math.isfinite, model.predict(X[:2]))))
    previous = model.state_
    model.fit(X, y, privacy_loss=strong, bound=8., y_bound=120.)
    check("a second fit replaces the state", model.state_ is not previous)
    previous = model.state_
    check("a zero budget is rejected",
          raises(lambda: model.fit(X, y, privacy_loss=dp.loss_of(rho=0.), bound=8., y_bound=120.)))
    check("a rejected fit keeps the previous state", model.state_ is previous)
    params = model.get_params()
    params["fit_intercept"] = False
    check("get_params returns a copy (clone does not alias)", model.get_params() == {"fit_intercept": True})

    # Calibration: the passing measurement is the least passing scale, and
    # for zCDP it is Δ/√(2ρ) up to the map's rounding allowance.
    rows = [{"x": x, "y": t} for (x, _), t in zip([[.5, 0], [1., 0], [-1., 0]], [1., -2., 2.])]
    plain = Model({"e": "y ~ 0 + x"}, columns={"x": 1., "y": 2.}, max_rows=4)
    check("map of y ~ 0 + x with |x| ≤ 1, |y| ≤ 2 is √(1 + 4)", math.isclose(plain.map(ROW), 5 ** .5, rel_tol=1e-12),
          plain.map(ROW))
    budget = privacy_budget("zCDP", 1.)
    measurement, scale = _calibrated(plain, ROW, budget)
    check("calibrated measurement passes", measurement.check(plain._bounds(ROW), budget))
    check("calibrated scale = Δ/√(2ρ) (rel 1e-9)", math.isclose(scale, plain.map(ROW) / 2 ** .5, rel_tol=1e-9), scale)
    check("the next smaller scale fails",
          not plain.measurement(math.nextafter(scale, 0.)).check(plain._bounds(ROW), budget))
    approx = privacy_budget("approx_dp", (1., 1e-6))
    measurement, _ = _calibrated(plain, ROW, approx)
    check("approx-DP calibration passes", measurement.check(plain._bounds(ROW), approx))
    check("fit with privacy_loss succeeds", plain.fit(rows, bounds=ROW, privacy_loss=loss)["e"].ok)
    # Calibration at a grouped distance (the old calendar pack's 2d map):
    # bounds by person scale the Gaussian with the grouped map.
    grouped = Model({"e": "y ~ 0 + x"}, columns={"x": 1., "y": 2.}, keys={"id": "equality"}, max_rows=4)
    person = [{"by": ["id"], "num_groups": 1, "per_group": 2, "exclusive": True}]
    _, row_scale = _calibrated(grouped, ROW, budget)
    _, person_scale = _calibrated(grouped, person, budget)
    check("grouped calibration: scale ratio = map ratio (rel 1e-9)",
          person_scale > row_scale and math.isclose(person_scale / row_scale, grouped.map(person) / grouped.map(ROW),
                                                    rel_tol=1e-9), (person_scale, row_scale))
    check("person per_group 2 map = 2 × row map", math.isclose(grouped.map(person), 2 * grouped.map(ROW), rel_tol=1e-12))

    # Public fixtures at scale 0.
    features, response = [[-1.], [0.], [1.]], [40., 50., 60.]
    ols = LinearRegression().fit(features, response, privacy_loss=None, scale=0., bound=5., y_bound=100.)
    check("OLS slope 10, intercept 50", ols.coef_ == [10.] and ols.intercept_ == 50., (ols.coef_, ols.intercept_))
    shifted = LinearRegression().fit(features, [v + 32. for v in response], privacy_loss=None, scale=0., bound=5.,
                                     y_bound=132.)
    check("translating y by 32 keeps the slope", shifted.coef_ == ols.coef_)
    check("translated prediction at 2 is the original + 32", shifted.predict([[2.]]) == [ols.predict([[2.]])[0] + 32.])
    multi = Model({"m": "y1 + y2 ~ x"}, columns={"x": 5., "y1": 100., "y2": 40.}, max_rows=3)
    state = exact(multi, [{"x": x, "y1": a, "y2": b} for (x,), a, b in zip(features, response, [-26., -20., -14.])])["m"]
    s0 = state.states[0]
    check("two responses: intercepts (50, -20)", s0["intercept"] == [50., -20.], s0)
    check("two responses: slopes (10, 6)", s0["coefficients"] == [[10.], [6.]], s0)
    H = np.column_stack((s0["intercept"], s0["coefficients"])).T
    check("two-response prediction at x = 6 is (110, 16), unclipped", close(H.T @ [1., 6.], [110., 16.], 1e-12))

    shifted_features = [[x + 2.] for (x,) in features]
    ridge = Ridge(1.).fit(features, response, privacy_loss=None, scale=0., bound=5., y_bound=100.)
    check("ridge(1): slope 20/3, intercept 50",
          math.isclose(ridge.coef_[0], 20 / 3) and math.isclose(ridge.intercept_, 50.), (ridge.coef_, ridge.intercept_))
    standardized = Model({"m": ("y ~ x", {"penalty": {"ridge": 1}, "standardize": True})},
                         columns={"x": 5., "y": 100.}, max_rows=3)
    st = exact(standardized, [{"x": x, "y": t} for (x,), t in zip(shifted_features, response)])["m"]
    check("standardized ridge(1) on x + 2: slope 7.5, intercept 35",
          math.isclose(st.coefficients["x"], 7.5) and math.isclose(st.intercept, 35.), st)
    origin = LinearRegression(fit_intercept=False).fit(shifted_features, response, privacy_loss=None, scale=0.,
                                                         bound=5., y_bound=100.)
    check("through the origin on x + 2: intercept 0, slope 160/7",
          origin.intercept_ == 0. and math.isclose(origin.coef_[0], 160 / 7), (origin.coef_, origin.intercept_))
    constant = LinearRegression().fit(features, [3.] * 3, privacy_loss=None, scale=0., bound=5., y_bound=3.)
    check("constant response 3: intercept 3, slope 0", constant.intercept_ == 3. and constant.coef_ == [0.])

    # The formula estimator on a 10 000-row public cap (old pandas block).
    frame = [{"y": 2., "x2": 1., "x1": 0.}, {"y": 3., "x2": 2., "x1": 1.}, {"y": 1., "x2": -1., "x1": 2.}]
    config = Model({"m": "y ~ x1 * x2"}, columns={"x1": 2., "x2": 3., "y": 10.}, max_rows=10_000)
    check("y ~ x1 * x2 has three coefficients", exact(config, frame)["m"].terms == ["x1", "x2", "x1:x2"])
    # A noisy fit of three rows may fail (a nonpositive noisy count); it then
    # says so instead of returning a state.
    fit = config.fit(frame, bounds=ROW, privacy_loss=loss)
    check("a private fit returns a state or a stated failure", fit["m"].ok or bool(fit["m"].error), fit["m"].raw)
    if fit["m"].ok:
        check("finite intercept and three predictions",
              math.isfinite(fit["m"].intercept) and len(fit.predict("m", frame)) == 3)

    # PCA through the wrapper: two orthonormal components.
    rows_pca = [[1., 2.], [0., 1.], [3., -1.], [-2., 0.]]
    pca = PCA(2)
    check("PCA fit returns the estimator", pca.fit(rows_pca, privacy_loss=None, scale=0., bound=5.) is pca)
    C = np.array(pca.components_)
    centered = np.array(rows_pca) - np.mean(rows_pca, axis=0)
    values, vectors = np.linalg.eigh(centered.T @ centered)
    check("PCA(2): two orthonormal components", C.shape == (2, 2) and close(C @ C.T, np.eye(2), 1e-12), C)
    check("PCA(2): leading component = top eigenvector of the scatter",
          close(np.outer(C[0], C[0]), np.outer(vectors[:, -1], vectors[:, -1]), 1e-12))
    zero = Ridge().fit(rows_pca, [1., 0., 1., 0.], privacy_loss=None, scale=0., bound=5., y_bound=1.)
    check("Ridge fits with an explicit zero scale", zero.state_.ok)
    check("Ridge rejects a zero budget",
          raises(lambda: Ridge().fit(rows_pca, [1., 0., 1., 0.], privacy_loss=dp.loss_of(rho=0.), bound=5., y_bound=1.)))


# F. Windows, duplicates, within/between and shared statistics (the
#    calendar and moment-workload checks between test_estimator_api and
#    check_bound_fit_overflow, and after check_penalty_path_availability).

def section_windows():
    columns = {"x": 1., "y": 1.}
    # iv_units: unit 0 at slots 0..2, unit 1 at slots 1..2 (fields x, target).
    units = [(0, 0, 1., 0.), (0, 1, 0., .5), (0, 2, 0., .25), (1, 1, 1., 0.), (1, 2, 0., .5)]
    rows = [{"id": i, "t": t, "x": x, "y": y} for i, t, x, y in units]
    lagged = Model({"e": "y ~ 0 + lag(x, 1)"}, columns=columns, keys=KEYS, max_rows=8, series=(["id"], "t"))
    fit = exact(lagged, rows)["e"]
    check("lag window: Σ x_{t-1} y_t = 1 over Σ x_{t-1}² = 2, slope 1/2", fit.coefficients == {"lag(x, 1)": .5}, fit)
    blocks = Model({"within": "y ~ x + absorb(id)", "between": "y ~ x + between(id)"},
                   columns=columns, keys=KEYS, max_rows=8)
    fit = exact(blocks, rows)
    # within scatter of x: 2/3 + 1/2 = 7/6; within xy: -1/4 - 1/4.
    check("within slope = -(1/2)/(7/6) = -3/7",
          math.isclose(fit["within"].coefficients["x"], -3 / 7, abs_tol=1e-14), fit["within"])
    # between: unit means (1/3, 1/4) with 3 rows and (1/2, 1/4) with 2.
    xb, yb, n = np.array([1 / 3, 1 / 2]), np.array([1 / 4, 1 / 4]), np.array([3., 2.])
    A = np.column_stack((np.ones(2), xb)) * np.sqrt(n)[:, None]
    reference = np.linalg.lstsq(A, yb * np.sqrt(n), rcond=None)[0]
    check("between = size-weighted regression of unit means (slope 0, intercept 1/4)",
          close([fit["between"].intercept, fit["between"].coefficients["x"]], reference, 1e-14), fit["between"])

    # Duplicate slots invalidate the slot (old calendar duplicate suppression).
    local = [{"id": 0, "t": s, "x": 1., "y": 1.} for s in range(3)]
    duplicate = local + [{"id": 0, "t": 1, "x": -1., "y": -1.}]
    ar = Model({"e": "x ~ 0 + lag(x, 1)"}, columns=columns, keys=KEYS, max_rows=8, series=(["id"], "t"))
    check("lag product on three slots: slope Σ x_t x_{t-1} / Σ x_{t-1}² = 2/2", exact(ar, local)["e"].coefficients
          == {"lag(x, 1)": 1.})
    check("a duplicate at slot 1 removes both windows (rank 0)", exact(ar, duplicate)["e"].rank == 0)
    lag0 = Model({"e": "y ~ 0 + x"}, columns=columns, keys=KEYS, max_rows=8, series=(["id"], "t"))
    check("lag zero: Σ x² over unique slots = 3", exact(lag0, local).release.read("e", "x", "x")[0] == 3.)
    check("lag zero with a duplicate at slot 1 = 2", exact(lag0, duplicate).release.read("e", "x", "x")[0] == 2.)
    within = Model({"w": "y ~ x + absorb(id)"}, columns={"x": 1., "y": 5.}, keys=KEYS, max_rows=8, series=(["id"], "t"))
    center = [{"id": 0, "t": s, "x": x, "y": y} for s, x, y in ((0, -1., 0.), (1, 1., 1.), (2, 1., 3.))]
    check("within slope on x = (-1, 1, 1), y = (0, 1, 3): (8/3)/(8/3) = 1",
          math.isclose(exact(within, center)["w"].coefficients["x"], 1., abs_tol=1e-14))
    check("a duplicate at slot 0 leaves x constant within: rank 0",
          exact(within, center + [{"id": 0, "t": 0, "x": 1., "y": 5.}])["w"].rank == 0)
    # Raw-row calendar: two groups; order of rows does not matter.
    raw = [{"id": 0, "t": 0, "x": 1., "y": 0.}, {"id": 0, "t": 1, "x": .5, "y": 0.}, {"id": 1, "t": 1, "x": 1., "y": 0.}]
    check("raw-row lag: Σ x_{t-1} x_t = 1/2 over 1", exact(ar, raw)["e"].coefficients == {"lag(x, 1)": .5})
    check("row order does not change the fit", exact(ar, raw[::-1])["e"].raw == exact(ar, raw)["e"].raw)
    check("a duplicate at group 0 slot 0 removes the window",
          exact(ar, [{"id": 0, "t": 0, "x": -1., "y": 0.}] + raw)["e"].rank == 0)

    # Length independence: a row touches a bounded number of window products.
    maps = [Model({"e": "x ~ 0 + lag(x, 1)"}, columns={"x": 1.}, keys=KEYS, max_rows=n,
                  series=(["id"], "t")).map(ROW) for n in (64, 6400, 100_000_100)]
    check("lag map does not grow with the row cap (rel 1e-7)", max(maps) / min(maps) < 1 + 1e-7, maps)
    large = Model({"e": "x ~ 0 + lag(x, 1)"}, columns={"x": 1.}, keys=KEYS, max_rows=100_000_100, series=(["id"], "t"))
    at_zero = large.map([{"per_group": 0}])
    check("rounding allowance at distance 0 is positive and small (< 1e-6)", 0 < at_zero < 1e-6, at_zero)
    # Closed-form maps. A person (exclusive, ≤ 3 rows) has ≤ 2 windows, each
    # moving Σ lag² and Σ lag·x by ≤ 1: 2√2, attained by x ≡ 1.
    per_person = Model({"e": "x ~ 0 + lag(x, 1)"}, columns={"x": 1.}, keys=KEYS, max_rows=6, series=(["id"], "t"))
    person3 = [{"by": ["id"], "num_groups": 1, "per_group": 3, "exclusive": True}]
    check("person-exclusive lag map = 2√2 (tight; old single-product bound < 2.01)",
          math.isclose(per_person.map(person3), 2 * 2 ** .5, rel_tol=1e-9), per_person.map(person3))
    scaler = Model({"e": ("x ~ x", {"estimator": "scaler"})}, columns={"x": 1.}, keys=KEYS, max_rows=64)
    check("row-level scaler map (count, Σx, Σx²) = √3", math.isclose(scaler.map(ROW), 3 ** .5, rel_tol=1e-9),
          scaler.map(ROW))

    # Shared statistics: one physical coordinate per statistic.
    pooled = Model({"w": "y ~ x + absorb(id)", "b": "y ~ x + between(id)", "p": "y ~ x"}, columns=columns, keys=KEYS,
                   max_rows=8)
    alone = Model({"w": "y ~ x + absorb(id)"}, columns=columns, keys=KEYS, max_rows=8)
    person = [{"by": ["id"], "num_groups": 1, "per_group": 3, "exclusive": True}]
    check("pooled and between views add no coordinates to the absorbed release",
          pooled.plan().output_domain.size == alone.plan().output_domain.size and pooled.map(person) == alone.map(person))
    two = Model({"a": "y ~ 0 + lag(x, 1)", "b": ("y ~ 0 + lag(x, 1)", {"penalty": {"ridge": 2}})}, columns=columns,
                keys=KEYS, max_rows=8, series=(["id"], "t"))
    check("two equations on one lag product share it: same size and map",
          two.plan().output_domain.size == lagged.plan().output_domain.size and two.map(ROW) == lagged.map(ROW))


# G. Failures stay local to the equations that read a bad statistic
#    (check_bound_fit_overflow, check_formula_fit_availability,
#    check_penalty_path_availability).

def section_availability():
    model = Model({"pca": ("x0 ~ x0 + x1", {"estimator": {"pca": 1}}),
                   "scaler": ("x0 ~ x0 + x1", {"estimator": "scaler"}),
                   "mean": "u ~ 1", "linear": "y ~ x0"},
                  columns={"x0": 3., "x1": 3., "y": 5., "u": 5.}, max_rows=2, fixed=True)
    rows = [{"x0": -1., "x1": 0., "y": 1., "u": 2.}, {"x0": 1., "x1": 2., "y": 5., "u": 4.}]
    clean = exact(model, rows)
    check("all four fit; linear slope 2", all(clean[n].ok for n in clean) and clean["linear"].coefficients == {"x0": 2.})
    check("scale-0 fit = refit of its own release",
          all(clean[n].raw == clean.release.fit()[n].raw for n in model.equations))
    # The table has a fixed size, so the row count is public: no equation
    # reads its coordinate.
    needs = {"pca": [("x0",), ("x1",), ("x0", "x0"), ("x0", "x1"), ("x1", "x1")],
             "scaler": [("x0",), ("x1",), ("x0", "x0"), ("x1", "x1")],
             "mean": [("u",)], "linear": [("x0",), ("y",), ("x0", "x0"), ("x0", "y")]}
    products = sorted({p for ps in needs.values() for p in ps})
    draw = clean.release.draw
    for i in range(len(draw)):
        unit = [0.] * len(draw)
        unit[i] = 1.
        release = model.release(unit, 0.)
        touched = {p for p in products if release.read("pca" if "u" not in p and "y" not in p else
                                                       ("mean" if "u" in p else "linear"), *p)[0] != 0}
        expected = {n for n, ps in needs.items() if touched & set(ps)}
        bad = list(draw)
        bad[i] = math.inf
        broken = model.release(bad, 0.).fit()
        failed = {n for n in broken if not broken[n].ok}
        check(f"coordinate {i} nonfinite: exactly the equations reading {sorted(touched)} fail", failed == expected,
              (failed, expected))
        check(f"coordinate {i} nonfinite: the other equations keep their clean states",
              all(broken[n].raw == clean[n].raw for n in model.equations if n not in failed))
        if "linear" not in failed:
            check(f"coordinate {i}: refit of linear alone from the broken release = clean",
                  model.release(bad, 0.).fit({"linear": "y ~ x0"})["linear"].raw == clean["linear"].raw)

    # Zero weights: the weighted equation fails alone.
    columns = {"x": 2., "y": 5., "w": 1.}
    zero = [{"x": -1., "y": 1., "w": 0.}, {"x": 0., "y": 3., "w": 0.}, {"x": 1., "y": 5., "w": 0.}]
    mixed = Model({"weighted": ("y ~ x", {"weight": "w"}), "plain": "y ~ x"}, columns=columns, nonnegative=["w"],
                  max_rows=3, fixed=True)
    fit = exact(mixed, zero)
    check("zero weights: the weighted equation fails", not fit["weighted"].ok)
    check("zero weights: the unweighted equation fits slope 2", fit["plain"].coefficients == {"x": 2.})
    check("zero weights: released weighted mass is 0", fit.release.read("weighted")[0] == 0.)
    both = Model({"a": ("y ~ x", {"weight": "w"}), "b": ("y ~ x", {"weight": "w"})}, columns=columns,
                 nonnegative=["w"], max_rows=3, fixed=True)
    fit = exact(both, zero)
    check("two zero-weight equations both fail", not fit["a"].ok and not fit["b"].ok)
    for k in range(3):
        bounds = mixed._bounds([{"per_group": 2 * k}])
        gaussian = mixed.plan() >> dp.m.then_gaussian(scale=100.)
        check(f"weighted model: measurement map = plan then Gaussian (d = {2 * k})",
              mixed.measurement(100.).map(bounds).delta([0., 1., 2.]) == gaussian.map(bounds).delta([0., 1., 2.]))

    # A penalty path on one release: OLS overflows, ridge is finite.
    for keys, bounds in ((None, ROW), ({"id": "equality"},
                                       [{"by": ["id"], "num_groups": 1, "per_group": 1, "exclusive": True}])):
        label = "grouped" if keys else "rows"
        path = Model({"e": "y ~ 0 + x"}, columns={"x": 1., "y": 2.}, keys=keys, max_rows=1)
        release = path.fit([{"x": 1., "y": 2., "id": 0}], bounds=bounds, scale=0.).release
        check(f"{label}: the release is (Σx², Σxy) = (1, 2)", release.draw == [1., 2.], release.draw)
        index = {}
        for i in range(2):
            unit = [0., 0.]
            unit[i] = 1.
            probe = path.release(unit, 0.)
            index["xx" if probe.read("e", "x", "x")[0] == 1. else "xy"] = i
        draw = [0., 0.]
        draw[index["xx"]], draw[index["xy"]] = 1e-100, 1e250
        states = path.release(draw, 0.).fit({"ridge": ("y ~ 0 + x", {"penalty": {"ridge": 1}}), "ols": "y ~ 0 + x",
                                             "repeat": ("y ~ 0 + x", {"penalty": {"ridge": 1}})})
        check(f"{label}: unpenalized coefficient 1e350 overflows: OLS fails alone", not states["ols"].ok)
        check(f"{label}: ridge(1) coefficient 1e250/(1e-100 + 1) = 1e250, rank 1",
              states["ridge"].coefficients == {"x": 1e250} and states["ridge"].rank == 1, states["ridge"])
        check(f"{label}: a repeated ridge equation gives the same state",
              states["ridge"].states == states["repeat"].states)


if __name__ == "__main__":
    for section in (section_estimator_api, section_windows, section_availability):
        section()
        print(f"{section.__name__}: ok")
    print(f"e_estimators: {python_model.checks} checks passed")
