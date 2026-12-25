"""Port of tests/python_api.py test_formula_design_rows (2730-2898) and
test_formula_factor_rows (2899-3218) onto opendp.model.

Run: cd /Users/shoebox/OpenDP/opendp-lean-2 && OPENDP_LEAN_LIBRARY=build/libopendp.dylib \
     PYTHONPATH=python:tests python3 <this file>

Design clipping (`design_clip`) has no counterpart in the new model, so every
clip-dependent literal of the design test is a GAP (see d_rows.map.md). The
parts that do not depend on the clip (weighted interaction fits, ridge, the
response Gram, response projection, aliasing of shared statistics, the
measurement map, external draws) are ported on the unclipped design and
compared with numpy.
"""
from python_model import *
import json
import struct
from array import array

import python_model

from opendp._backend import _moment_batch_value
from opendp.model import _bytes, _call, _Value, _decode

SCALE = .125


def _wls(X, y, w, penalty=0.):
    """Weighted ridge with an unpenalized first column."""
    X, y, w = np.asarray(X, float), np.asarray(y, float), np.asarray(w, float)
    gram = X.T @ (w[:, None] * X)
    reg = penalty * np.diag([0.] + [1.] * (X.shape[1] - 1))
    return np.linalg.solve(gram + reg, X.T @ (w * y))


def _coefs(state):
    return [state.intercept, *state.states[0]["coefficients"][0]]


def _bits(xs):
    return [struct.pack(">d", float(x)) for x in xs]


# D1. test_formula_design_rows (python_api.py 2730-2898)

def _design_rows():
    with (FIXTURES / "design_rows.csv").open() as f:
        reader = csv.reader(f)
        names = next(reader)
        return [dict(zip(names, map(float, row))) for row in reader]


def section_design_rows():
    rows = _design_rows()
    columns = {"x1": 3., "x2": 2., "y": 7., "w": 2.}
    x1, x2, y, w = (np.array([r[k] for r in rows]) for k in ("x1", "x2", "y", "w"))
    X = np.column_stack((np.ones(len(rows)), x1, x2, x1 * x2))

    def model(fixed=False, **extra):
        return Model({"ols": "y ~ x1*x2", "ridge": ("y ~ x1*x2", {"penalty": {"ridge": .5}}), **extra},
                     columns=columns, nonnegative=["w"], weight="w", max_rows=5, fixed=fixed)

    lengths = []
    for fixed in (True, False):
        m = model(fixed)
        fit = exact(m, rows)
        lengths.append(len(fit.release.draw))
        for name, penalty in (("ols", 0.), ("ridge", .5)):
            ref = _wls(X, y, w, penalty)
            check(f"design rows: {name} (ridge {penalty}) y ~ x1*x2 weighted = numpy (fixed={fixed}, 3e-13)",
                  close(_coefs(fit[name]), ref, 3e-13), (_coefs(fit[name]), ref))
            check(f"design rows: {name} terms x1, x2, x1:x2", fit[name].terms == ["x1", "x2", "x1:x2"],
                  fit[name].terms)
            pred = fit.predict(name, [rows[-1]])[0]
            check(f"design rows: {name} prediction at the last row = X[-1]·b (fixed={fixed})",
                  math.isclose(pred, X[-1] @ ref, abs_tol=3e-13), (pred, X[-1] @ ref))
        check(f"design rows: OLS rank 3 (fixed={fixed})", fit["ols"].rank == 3, fit["ols"].rank)
        check(f"design rows: scale-0 release is the plan's output (fixed={fixed})",
              _bits(fit.release.draw) == _bits(m.plan()(m._pack(rows))))
    check("design rows: fixed and free plans release the same 13 statistics", lengths == [13, 13], lengths)

    m = model()
    data = m._pack(rows)
    # The model's measurement is its plan then one Gaussian.
    measurement = m.measurement(SCALE)
    gaussian = m.plan() >> dp.m.then_gaussian(scale=SCALE)
    for d in (1, 2, 3):
        bounds = m._bounds([{"per_group": d}])
        sens = float(m.plan().map(bounds))
        probes = [0., 1., .5 * (sens / SCALE) ** 2]
        check(f"design rows: measurement map = plan then Gaussian (per_group={d})",
              measurement.map(bounds).delta(probes) == gaussian.map(bounds).delta(probes))
    release = measurement(data)
    noisy = release.fit()
    check("design rows: a noisy fit is the refit of its own release",
          all(noisy[n].raw == release.fit(m.equations)[n].raw for n in m.equations))
    draw = gaussian(data)
    external = m.release(draw, SCALE)
    ext = external.fit()
    check("design rows: an external draw of plan>>Gaussian has the plan's length and fits every equation",
          len(draw) == len(release.draw) == 13 and all(ext[n].ok for n in m.equations))

    # Aliasing: an equation whose statistic is already a Gram entry adds no
    # coordinate; an unweighted interaction is an independent statistic.
    alias = model(alias="y ~ x1:x2")
    check("design rows: a weighted x1:x2 equation aliases the Gram entry (still 13 statistics)",
          len(exact(alias, rows).release.draw) == 13)
    raw = model(raw=("x1 ~ x2", {"weight": None}))
    fit_raw = exact(raw, rows)
    check("design rows: unweighted Σ x1·x2 = 9.5 (independent of the weighted entry)",
          fit_raw.release.read("raw", "x1", "x2") == (9.5, 0), fit_raw.release.read("raw", "x1", "x2"))
    check("design rows: weighted Σ w·x1·x2 = 11.5", fit_raw.release.read("ols", "x1", "x2")[0] == 11.5)
    check("design rows: the unweighted equation adds statistics", len(fit_raw.release.draw) > 13)
    check("design rows: the shared fit is unchanged by the extra equations",
          fit_raw["ols"].raw["states"] == exact(m, rows)["ols"].raw["states"] ==
          exact(alias, rows)["ols"].raw["states"])

    # Two responses with the response Gram (python_api.py 2840-2862).
    mcols = {**columns, "other": 7.}
    mrows = [dict(r, other=-r["y"]) for r in rows]
    multi = Model({"m": "y + other ~ x1*x2"}, columns=mcols, nonnegative=["w"], weight="w", max_rows=5,
                  response_gram=True)
    base = Model({"m": "y + other ~ x1*x2"}, columns=mcols, nonnegative=["w"], weight="w", max_rows=5)
    fm, fb = exact(multi, mrows), exact(base, mrows)
    gram = [fm.release.read("m", a, b)[0] for a, b in (("y", "y"), ("y", "other"), ("other", "other"))]
    check("design rows: response Gram ((114, -114), (-114, 114))", gram == [114, -114, 114], gram)
    s = fm["m"].states[0]
    check("design rows: other's coefficients are minus y's",
          s["coefficients"][1] == [-v for v in s["coefficients"][0]] and s["intercept"][1] == -s["intercept"][0], s)
    check("design rows: y's coefficients = numpy", close([s["intercept"][0], *s["coefficients"][0]],
                                                         _wls(X, y, w), 3e-13))
    check("design rows: the refit of the multi model from its release is its fit",
          fm.refit({"m": "y + other ~ x1*x2"})["m"].raw["states"] == fm["m"].raw["states"])
    check("design rows: the fit without the response Gram is the same state",
          fb["m"].raw["states"] == fm["m"].raw["states"])
    check("design rows: a response-Gram equation cannot be refitted from a release without it",
          not fb.refit({"m": ("y + other ~ x1*x2", {"response_gram": True})})["m"].ok)
    check("design rows: response-Gram release is larger (20 vs 17)",
          (len(fm.release.draw), len(fb.release.draw)) == (20, 17), (len(fm.release.draw), len(fb.release.draw)))
    sub = fm.refit({"o": "other ~ x1*x2"})["o"]
    check("design rows: the response subset other ~ x1*x2 refits to the second response",
          sub.states[0]["coefficients"][0] == s["coefficients"][1] and sub.intercept == s["intercept"][1])
    blocks = Model({"small": "y ~ x1", "m": "y + other ~ x1*x2"}, columns=mcols, nonnegative=["w"], weight="w",
                   max_rows=5, response_gram=True)
    check("design rows: the multi equation fitted beside y ~ x1 is the same state",
          exact(blocks, mrows)["m"].raw["states"] == fm["m"].raw["states"])

    # Through the origin (2864-2868), unclipped.
    origin = exact(model(), rows, {"o": "y ~ x1 - 1"})["o"]
    slope = (w * x1 * y).sum() / (w * x1 * x1).sum()
    check("design rows: y ~ x1 - 1 has intercept 0 and slope Σwxy/Σwx²",
          origin.intercept == 0 and math.isclose(origin.coefficients["x1"], slope, abs_tol=1e-14), origin)

    # Without a clip, the square of a 2^600-bounded column is refused at
    # compile time (the old clipped version maps it to [0], [1]: GAP).
    huge = Model({"s": "y ~ x:x"}, columns={"x": math.ldexp(1., 600), "y": 1.}, max_rows=2)
    check("design rows: unclipped x:x with |x| ≤ 2^600 does not compile", raises(huge.plan))
    why = message(huge.plan)
    check("the refusal names the product and the reason", "x·x" in why and "too large" in why, why)

    # Prediction ignores the response and weight values (but the host needs
    # them present: GAP).
    fit = exact(m, rows)
    a = fit.predict("ols", [dict(rows[-1], y=0., w=0.)])
    b = fit.predict("ols", [dict(rows[-1], y=99., w=1.)])
    check("design rows: prediction does not depend on response or weight values", a == b, (a, b))

    # A private fit (rho = 2^32) is finite.
    private = m.fit(rows, bounds=ROW, privacy_loss=("zCDP", 2. ** 32))
    check("design rows: private fit at rho=2^32 has a finite intercept and positive scale",
          math.isfinite(private["ols"].intercept) and private.release.scale > 0, private["ols"])


# D2. test_formula_factor_rows (python_api.py 2899-3218)

LEVELS = ["B", "C", "A"]
FACTORS = {"g": {"levels": LEVELS, "reference": "A", "other": "C"}}
FCOLS = {"g": None, "x": 2., "y": 4., "w": 2.}
NAMES = ["x", "factor(g)[B]", "factor(g)[C]", "x:factor(g)[B]", "x:factor(g)[C]"]
FULL = ((1, 2, -2, 3, -1, -3),
        tuple(n / d for n, d in [(314, 271), (683, 542), (-411, 271), (679, 542), (-126, 271), (-91, 271)]))


def _factor_rows():
    with (FIXTURES / "factor_rows.csv").open() as f:
        return [dict(g=r["g"], **{k: float(r[k]) for k in ("x", "y", "w")}) for r in csv.DictReader(f)]


def _fmodel(equations, *, fixed=False, factors=FACTORS, weight="w", max_rows=None, **options):
    rows = 6
    return Model(equations, columns=FCOLS, factors=factors, max_rows=max_rows or (rows if fixed else 8),
                 fixed=fixed, nonnegative=["w"], weight=weight, **options)


def _design(rows, basis):
    return np.array([basis(r["x"], r["g"]) for r in rows], float)


def _label(g):
    return g if g in LEVELS else "C"


def full_basis(x, g):
    g = _label(g)
    b, c = float(g == "B"), float(g == "C")
    return (1., x, b, c, x * b, x * c)


def section_factor_rows():
    rows = _factor_rows()
    w = np.array([r["w"] for r in rows])
    y = np.array([r["y"] for r in rows])
    X = _design(rows, full_basis)
    check("factor rows: the closed-form literals equal numpy WLS (alpha 0 and 1)",
          close(_wls(X, y, w), FULL[0], 1e-12) and close(_wls(X, y, w, 1.), FULL[1], 1e-12))

    for fixed in (False, True):
        m = _fmodel({"ols": "y ~ x * factor(g)", "ridge": ("y ~ x * factor(g)", {"penalty": {"ridge": 1}})},
                    fixed=fixed)
        ols_only = _fmodel({"ols": "y ~ x * factor(g)"}, fixed=fixed)
        fit = exact(m, rows)
        check(f"factor rows: 15 released statistics (fixed={fixed})", len(fit.release.draw) == 15,
              len(fit.release.draw))
        check(f"factor rows: ridge adds no statistic: same plan map as OLS alone (fixed={fixed})",
              all(m.map([{"per_group": d}]) == ols_only.map([{"per_group": d}]) for d in (1, 2)) and
              len(exact(ols_only, rows).release.draw) == 15)
        mass = fit.release.read("ols")
        check(f"factor rows: weighted mass 8, exact at scale 0 (fixed={fixed})", mass == (8, 0), mass)
        sums = [fit.release.read("ols", *p)[0] for p in (("x",), ("y",), ("x", "x"), ("x", "y"))]
        check(f"factor rows: Σwx, Σwy, Σwx², Σwxy = 4, 11, 8, 12 (sums over the level partition; fixed={fixed})",
              sums == [4, 11, 8, 12], sums)
        for name, expected, prediction in zip(("ols", "ridge"), FULL, (2., 2309 / 542)):
            state = fit[name]
            check(f"factor rows: {name} terms x, B, C, x:B, x:C (fixed={fixed})", state.terms == NAMES, state.terms)
            check(f"factor rows: {name} coefficients = {expected} (fixed={fixed}, 3e-13)",
                  close(_coefs(state), expected, 3e-13), _coefs(state))
            preds = fit.predict(name, [{"x": 2., "g": g, "y": 0., "w": 1.} for g in ("C", "unseen", None)])
            check(f"factor rows: {name} prediction at x=2 for C, unseen, None = {prediction} (fixed={fixed})",
                  close(preds, [prediction] * 3, 3e-13), preds)

    # The response Gram adds Σwy² = 47.
    m = _fmodel({"e": "y ~ x * factor(g)"})
    plan_len = len(exact(m, rows).release.draw)
    rg = exact(_fmodel({"e": "y ~ x * factor(g)"}, response_gram=True), rows)
    check("factor rows: the response Gram adds one statistic (16)", len(rg.release.draw) == 16 and plan_len == 15)
    check("factor rows: Σwy² = 47", rg.release.read("e", "y", "y") == (47, 0), rg.release.read("e", "y", "y"))

    # Aliases of indicator products: e_B² = e_B and e_B·e_C = 0 add nothing.
    repeat = _fmodel({"e": "y ~ x * factor(g)", "r": "y ~ factor(g):factor(g)"})
    check("factor rows: indicator squares alias indicators and cross products vanish (still 15)",
          len(repeat.plan()(repeat._pack(rows))) == 15)

    # One noisy measurement.
    data = m._pack(rows)
    measurement = m.measurement(SCALE)
    gaussian = m.plan() >> dp.m.then_gaussian(scale=SCALE)
    for d in (1, 2, 3):
        bounds = m._bounds([{"per_group": d}])
        check(f"factor rows: measurement map = plan then Gaussian (per_group={d})",
              measurement.map(bounds).delta([0., 1., 512.]) == gaussian.map(bounds).delta([0., 1., 512.]))
    release = measurement(data)
    check("factor rows: a noisy fit is the refit of its release",
          release.fit()["e"].raw == release.fit({"e": "y ~ x * factor(g)"})["e"].raw)
    draw = gaussian(data)
    check("factor rows: an external draw is accepted at its scale and fits",
          m.release(draw, SCALE).fit()["e"].ok)

    # Five nested formulas on one release (2994-3024).
    formulas = ("y ~ 1", "y ~ x", "y ~ factor(g)", "y ~ x + factor(g)", "y ~ x * factor(g)")
    keys = [f"f{i}" for i in range(5)]
    joint = _fmodel(dict(zip(keys, formulas)))
    reverse = _fmodel(dict(zip(keys[::-1], formulas[::-1])))
    check("factor rows: joint and reversed models release 15 statistics with the full model's map",
          len(joint.plan()(data)) == len(reverse.plan()(data)) == 15 and
          all(joint.map([{"per_group": d}]) == reverse.map([{"per_group": d}]) == m.map([{"per_group": d}])
              for d in (1, 2, 3)))
    full = exact(joint, rows)
    expected = [
        [(11 / 8,), (11 / 8,)],
        [(5 / 6, 13 / 12), (51 / 56, 13 / 14)],
        [(5 / 3, -2, 11 / 6), (85 / 53, -77 / 53, 67 / 53)],
        [(26 / 21, 9 / 7, -17 / 7, 34 / 21), (214 / 183, 383 / 366, -302 / 183, 147 / 122)],
        FULL,
    ]
    predictors = ((), (0,), (1, 2), (0, 1, 2), (0, 1, 2, 3, 4))
    for key, formula, pair, selected in zip(keys, formulas, expected, predictors):
        plain = full.refit({key: formula})[key]
        ridged = full.refit({key: (formula, {"penalty": {"ridge": 1}})})[key]
        check(f"factor rows: refit {formula} at ridge 0 = its joint fit", plain.raw["states"] == full[key].raw["states"])
        for alpha, state, solution in zip((0, 1), (plain, ridged), pair):
            check(f"factor rows: {formula} terms", state.terms == [NAMES[i] for i in selected], state.terms)
            check(f"factor rows: {formula} at ridge {alpha} = {solution} (3e-13)",
                  close(_coefs(state), solution, 3e-13), _coefs(state))
        # and against numpy on the selected columns
        cols = [0, *(i + 1 for i in selected)]
        check(f"factor rows: {formula} = numpy WLS", close(_coefs(plain), _wls(X[:, cols], y, w), 3e-13))
    rev = exact(reverse, rows)
    check("factor rows: the reversed model gives the same states by name",
          all(rev[k].raw["states"] == full[k].raw["states"] for k in keys))
    no_int = full.refit({"o": "y ~ 0 + x"})["o"]
    check("factor rows: y ~ 0 + x has coefficient 1.5", no_int.coefficients == {"x": 1.5} and no_int.intercept == 0,
          no_int)
    p = full.predict("f1", [{"x": 2., "g": "A", "y": 0., "w": 1.}])[0]
    check("factor rows: y ~ x predicts 3 at x = 2", math.isclose(p, 3., abs_tol=3e-13), p)
    check("factor rows: y ~ 1 is the weighted mean 11/8 with no terms",
          full["f0"].terms == [] and math.isclose(full["f0"].intercept, 11 / 8, abs_tol=3e-13))

    # Noisy joint release at sigma = 1/64 (3026-3047).
    sigma = 1 / 64
    jm = joint.measurement(sigma)
    base = joint.plan() >> dp.m.then_gaussian(scale=sigma)
    for d in (1, 2, 3):
        bounds = joint._bounds([{"per_group": d}])
        probes = [0., 1., .5 * (float(joint.plan().map(bounds)) / sigma) ** 2]
        check(f"factor rows: joint measurement map = plan then Gaussian (per_group={d})",
              jm.map(bounds).delta(probes) == base.map(bounds).delta(probes))
    same = jm(data)
    states = same.fit()
    rstates = same.fit(dict(zip(keys[::-1], formulas[::-1])))
    check("factor rows: the reversed refit of the noisy release gives the same states",
          all(rstates[k].raw == states[k].raw for k in keys))
    for key, formula in zip(keys, formulas):
        check(f"factor rows: noisy refit of {formula} alone = its joint state",
              same.fit({key: formula})[key].raw == states[key].raw)
    # numpy on the noisy reads (numeric terms only; factor products cannot be read: GAP)
    r = lambda *prod: same.read("f1", *prod)[0]
    gram = np.array([[r(), r("x")], [r("x"), r("x", "x")]])
    rhs = np.array([r("y"), r("x", "y")])
    for alpha in (0., 1.):
        ref = np.linalg.solve(gram + alpha * np.diag([0., 1.]), rhs)
        got = same.fit({"f1": ("y ~ x", {"penalty": {"ridge": alpha}})})["f1"]
        check(f"factor rows: noisy y ~ x at ridge {alpha} = numpy on the released reads (2e-12)",
              close(_coefs(got), ref, 2e-12), (_coefs(got), ref))
    ref0 = r("y") / r()
    check("factor rows: noisy y ~ 1 = released Σwy / Σw", math.isclose(states["f0"].intercept, ref0, rel_tol=1e-12))
    v_mass, v_xy = same.read("f1")[1], same.read("f1", "x", "y")[1]
    check("factor rows: noisy reads carry a positive noise variance", v_mass > 0 and v_xy > 0, (v_mass, v_xy))
    check("factor rows: scale-0 draw = plan output = plan>>Gaussian(0) bitwise",
          _bits(joint.measurement(0.)(data).draw) == _bits(joint.plan()(data)) ==
          _bits((joint.plan() >> dp.m.then_gaussian(scale=0.))(data)))

    # A release lacking statistics cannot fit a bigger model; equations the
    # old projection refused but the release does cover now refit.
    x_only = exact(_fmodel({"x": "y ~ x"}), rows)
    check("factor rows: y ~ x * factor(g) cannot be refitted from the y ~ x release",
          not x_only.refit({"e": "y ~ x * factor(g)"})["e"].ok)
    zero_int = full.refit({"z": "y ~ 0 + factor(g)"})["z"]
    # Without an intercept a factor is fully coded (every level): the
    # coefficients are the weighted level means B, C, A = -1/3, 7/2, 5/3.
    check("factor rows: y ~ 0 + factor(g) is fully coded: level means (-1/3, 7/2, 5/3)",
          close(list(zero_int.coefficients.values()), [-1 / 3, 7 / 2, 5 / 3], 3e-13) and zero_int.intercept == 0 and
          zero_int.terms == ["factor(g)[B]", "factor(g)[C]", "factor(g)[A]"], zero_int)
    check("factor rows: an unweighted y ~ x cannot be refitted from the weighted release",
          not full.refit({"u": ("y ~ x", {"weight": None})})["u"].ok)
    check("factor rows: a response-Gram y ~ x cannot be refitted from the joint release",
          not full.refit({"u": ("y ~ x", {"response_gram": True})})["u"].ok)

    # Separate equations and duplicated equations share statistics (3091-3096).
    sep = _fmodel({"a": formulas[1], "b": formulas[2]})
    sep_rev = _fmodel({"b": formulas[2], "a": formulas[1], "c": formulas[1]})
    sep_fit = exact(sep, rows)
    check("factor rows: separate fits equal the joint states",
          sep_fit["a"].raw["states"] == full["f1"].raw["states"] and
          sep_fit["b"].raw["states"] == full["f2"].raw["states"])
    # The coordinate order follows the equation order; the statistics are the same.
    check("factor rows: reordered and duplicated equations release the same 9 statistics (as a set) and map",
          len(sep.plan()(data)) == len(sep_rev.plan()(data)) == 9 and
          sorted(_bits(sep.plan()(data))) == sorted(_bits(sep_rev.plan()(data))) and
          sep.map([{"per_group": 1}]) == sep_rev.map([{"per_group": 1}]))

    # check_summary (3098-3134): fits on explicit bases against numpy.
    def interactions_only(x, g):
        g = _label(g)
        b, c, a = float(g == "B"), float(g == "C"), float(g == "A")
        return (b, c, a, x * b, x * c, x * a)
    sm = _fmodel({"e": "y ~ 0 + factor(g) + x:factor(g)"})
    st = exact(sm, rows)
    # Both terms lack their margins (the intercept, x), so both are fully coded.
    check("factor rows: y ~ 0 + factor(g) + x:factor(g) = numpy WLS on (B, C, A, xB, xC, xA)",
          close(st["e"].states[0]["coefficients"][0], _wls(_design(rows, interactions_only), y, w), 3e-13) and
          st["e"].intercept == 0 and len(st["e"].terms) == 6)
    check("factor rows: that model releases the old 15 statistics", len(st.release.draw) == 15, len(st.release.draw))

    def main_effects(x, g):
        g = _label(g)
        return (1., x, float(g == "B"), float(g == "C"))
    absent = [dict(r, g=None if r["g"] == "B" else r["g"]) for r in rows]
    mm = _fmodel({"e": "y ~ x + factor(g)"})
    fa = exact(mm, absent)
    A = _design(absent, main_effects)
    ref = np.linalg.lstsq(A * np.sqrt(w)[:, None], y * np.sqrt(w), rcond=None)[0]
    check("factor rows: absent level B (None → other C): 11 statistics, rank 2",
          len(fa.release.draw) == 11 and fa["e"].rank == 2, (len(fa.release.draw), fa["e"].rank))
    check("factor rows: absent-level main effects = numpy min-norm WLS (B coefficient 0)",
          close(_coefs(fa["e"]), ref, 3e-13), (_coefs(fa["e"]), ref))
    pub = _fmodel({"e": "y ~ x + factor(g)"}, fixed=True, weight=None)
    fp = exact(pub, rows)
    ref = _wls(_design(rows, main_effects), y, np.ones(len(rows)))
    check("factor rows: fixed unweighted main effects: 11 statistics, = numpy OLS",
          len(fp.release.draw) == 11 and close(_coefs(fp["e"]), ref, 3e-13), _coefs(fp["e"]))
    check("factor rows: fixed unweighted mass reads 6", fp.release.read("e") == (6, 0), fp.release.read("e"))
    order = exact(_fmodel({"e": "y ~ x:factor(g) + factor(g) + x"}), rows)["e"]
    ols = exact(m, rows)["e"]
    check("factor rows: terms follow the formula's order (x:B, x:C first)", order.terms[:2] == NAMES[3:], order.terms)
    check("factor rows: reordered formula gives the same coefficients by name",
          all(math.isclose(order.coefficients[k], v, abs_tol=3e-13) for k, v in ols.coefficients.items()))
    for k in (2, 5, 9):
        labels = [str(j) for j in range(k)]
        large = _fmodel({"e": "y ~ x * factor(g)"}, factors={"g": {"levels": labels, "other": labels[-1]}})
        n = len(large.plan()(large._pack(rows)))
        check(f"factor rows: {k} levels release 5k = {5 * k} statistics", n == 5 * k, n)

    # Schema and formula validation (3136-3149).
    check("factor rows: 'other' not among the levels is refused",
          raises(lambda: _fmodel({"e": "y ~ x"}, factors={"g": {"levels": ["B"], "other": "C"}}).plan()))
    check("factor rows: a None level is refused",
          raises(lambda: _fmodel({"e": "y ~ x"}, factors={"g": {"levels": ["B", None], "other": "B"}}).plan()))
    check("factor rows: factor(x) of a numeric column is refused",
          raises(lambda: _fmodel({"e": "y ~ factor(g) + factor(x)"}).plan()))

    # A raw level code that is not an integer level maps to 'other' (C), not
    # to a rounded level; code 0 is B (3150-3151). Through the native predict
    # on a raw table batch.
    z = _fmodel({"z": "y ~ 0 + factor(g)"}, weight=None)
    state = {"specification": json.loads(z._specification()), "equation": "z", "intercept": 0.,
             "coefficients": [10., 20., 0.]}  # fully coded: B, C, A
    text = _bytes(json.dumps(state))
    codes = [.5, 0., 2., 2.5, 1.75, .25]
    numeric = array("d", [v for c in codes for v in (c, 0., 0., 1.)])
    batch = _moment_batch_value(len(codes), [1] * 4, [], numeric, bytearray())
    out = list(_decode(_Value(_call("predict", z._space._h, text._h, batch._h))))
    check("factor rows: level codes .5, 0, 2, 2.5, 1.75, .25 → C, B, A, C, C, C (fractions pool into other)",
          out == [20., 10., 0., 20., 20., 20.], out)

    # A vector field is two scalar columns: unweighted Σ a·b = .25 (3153-3156).
    vec = Model({"e": "b ~ a"}, columns={"a": 1., "b": 1., "c": 4.}, max_rows=1)
    check("factor rows: Σ a·b over [[.5, .5]] = .25",
          exact(vec, [{"a": .5, "b": .5, "c": 1.}]).release.read("e", "a", "b")[0] == .25)

    # Two responses on a product with a factor (3177-3184, vector field as scalar columns).
    vcols = {"g": None, "a": 3., "b": 3., "y": 4., "z": 4.}
    vm = Model({"e": "y + z ~ a:b * factor(g)"}, columns=vcols, factors=FACTORS, max_rows=8, response_gram=True)
    vrows = [dict(g=r["g"], a=r["x"], b=1., y=r["y"], z=-r["y"]) for r in rows]
    fv = exact(vm, vrows)
    sv = fv["e"].states[0]
    check("factor rows: y + z ~ a:b * factor(g) with response Gram releases 3·7+3 = 24 statistics",
          len(fv.release.draw) == 24, len(fv.release.draw))
    check("factor rows: z's coefficients are minus y's",
          sv["coefficients"][1] == [-v for v in sv["coefficients"][0]], sv)

    # Private fits (3186-3203) and prediction with an unknown label.
    m2 = _fmodel({"e": "y ~ x * factor(g)"})
    private = m2.fit(rows, bounds=ROW, privacy_loss=("zCDP", 2. ** 32))
    pr = private.predict("e", [{"g": "C", "x": 2., "y": 0., "w": 1.}])[0]
    check("factor rows: private fit at rho=2^32 predicts a finite value", math.isfinite(pr), pr)
    p = exact(m2, rows).predict("e", [{"g": None, "x": 2., "y": 0., "w": 1.}])[0]
    check("factor rows: refitted prediction at g=None, x=2 is 2", math.isclose(p, 2., abs_tol=3e-13), p)


if __name__ == "__main__":
    for section in (section_design_rows, section_factor_rows):
        section()
        print(f"{section.__name__}: ok")
    print(f"d_rows: {python_model.checks} checks passed")
